<?php
declare(strict_types=1);

use Psr\Http\Message\ResponseInterface as Response;
use Psr\Http\Message\ServerRequestInterface as Request;
use Shop\Orders;
use Slim\Factory\AppFactory;
use Slim\Views\Twig;

require __DIR__ . '/../vendor/autoload.php';

$app = AppFactory::create();
$app->addErrorMiddleware(displayErrorDetails: false, logErrors: true, logErrorDetails: false);
$twig = Twig::create(__DIR__ . '/../templates');

// The pages: each renders the template of its name with the query parameters.
foreach (['search', 'profile', 'widget', 'comment', 'badge', 'website'] as $page) {
    $app->get("/$page", fn(Request $request, Response $response): Response =>
        $twig->render($response, "$page.html.twig", $request->getQueryParams()));
}

// The queries: the SQL text and the rows it gives, as JSON.
foreach (['customer', 'find'] as $query) {
    $app->get("/$query", function (Request $request, Response $response) use ($query): Response {
        $orders = new Orders();
        $sql = $orders->$query($request->getQueryParams()['q']);
        $response->getBody()->write(json_encode(['sql' => $sql, 'rows' => $orders->run($sql)], JSON_THROW_ON_ERROR));
        return $response->withHeader('Content-Type', 'application/json');
    });
}

$app->run();
