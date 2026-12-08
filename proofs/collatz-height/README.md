# コラッツ軌道の3項の高さ

[解説記事「コラッツ軌道を1ビットずつ読むと、どの初期値を区別できるか」](https://caprest.github.io/caprest-blog/posts/2026-12-08-collatz-triple-height-lean/)

このディレクトリで次のコマンドを実行すると、Lean 4.33.1 の標準ライブラリを使って証明を検証し、1から65,536までの計算を再現できる。

```sh
lake build
lake exe checkHeights
```

計算で得られる記録は、最初の30ビットで65,521種類、31ビットで65,522種類になる。

- [CollatzHeightCode.lean](CollatzHeightCode.lean#L395) に、有限個のビットで初期値を見分ける定理と、無限列が一致する組の分類がある。
- [HeightChecks.lean](HeightChecks.lean#L21) に、記事の最大公約数の式と証明中の高さが一致する定理、通常のコラッツ予想との同値定理、有限範囲を調べる実行コードがある。
- [CollatzCrossingError.lean](CollatzCrossingError.lean#L173) に、高さ3と高さ5の回数から初期値を下回る条件を導く定理と、その条件をコラッツ予想に結びつける同値定理がある。
- [CollatzCrossingCertificate.lean](CollatzCrossingCertificate.lean#L72) に、係数が初めて1を下回るのが2,592手目までなら、同じ手で初めて初期値を下回ることの証明がある。
