<?php
/*
 * Adapter for `lake exe difftest`: the escapers of the Slim app, through Twig and Orders.
 *
 * usage: php adapter.php escape|quote
 */
declare(strict_types=1);

use Shop\Orders;
use Slim\Views\Twig;

require __DIR__ . '/vendor/autoload.php';

$twig = Twig::create(__DIR__ . '/templates')->getEnvironment()->createTemplate('{{ v }}', 'v.html');
$orders = new Orders();

$function = $argv[1] ?? '';
while (($line = fgets(STDIN)) !== false) {
    $value = json_decode($line, true, 512, JSON_THROW_ON_ERROR)['input'];
    try {
        $answer = ['output' => match ($function) {
            'escape' => $twig->render(['v' => $value]),
            'quote' => $orders->quote($value),
        }];
    } catch (InvalidArgumentException) {
        $answer = ['accept' => false];
    }
    echo json_encode($answer, JSON_THROW_ON_ERROR), "\n";
}
