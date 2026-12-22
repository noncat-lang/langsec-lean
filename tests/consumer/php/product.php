<?php
/** The product page. PHP drops the line break right after a closing tag. */
?>
<h1><?= htmlspecialchars($title) ?></h1>
<img src="/img/product.png" alt="<?= htmlspecialchars($title) ?>">
<a href="/search?tag=<?= htmlspecialchars(urlencode($tag)) ?>">more</a>
