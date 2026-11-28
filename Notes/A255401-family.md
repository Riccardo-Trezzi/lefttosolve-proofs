> Historical working note from 28 November 2026. The dated registry audit in the repository README supersedes its submission status and priority discussion.

I numeri 1291788726080073 e 5167154897130057 confutano la seconda congettura associata alla successione OEIS A255401, presente nel catalogo Left to Solve con identificatore oeis-a255401 e ancora indicata come aperta alla verifica del 28 novembre 2026.

L'enunciato considera gli interi positivi m i cui divisori positivi d_1 < d_2 < ... < d_r hanno rispettivamente 1, 2, ..., r cifre uno nella loro rappresentazione binaria, e afferma che il massimo possibile di r sia 8, mentre entrambi i numeri esibiti soddisfano la proprietà con r = 16.

Poniamo B = 9399 = 3 × 13 × 241 e consideriamo i suoi otto divisori in ordine crescente, che sono D = (1, 3, 13, 39, 241, 723, 3133, 9399), per i quali i numeri di cifre uno sono rispettivamente (1, 2, 3, 4, 5, 6, 7, 8).

Moltiplicando gli elementi di D per 255 si ottengono (255, 765, 3315, 9945, 61455, 184365, 798915, 2396745), ciascuno dei quali contiene esattamente otto cifre uno in base due, come verificabile con otto semplici conversioni di base.

I numeri q_1 = 137438953727 = 2^37 + 255 e q_2 = 549755814143 = 2^39 + 255 sono primi, come certificato per divisione intera esaustiva da ogni intero dispari compreso rispettivamente fra 3 e 370727 e fra 3 e 741455, dopo avere escluso la divisibilità per 2, dove i limiti sono le parti intere delle rispettive radici quadrate.

Per t uguale a 37 oppure 39 e per ogni d in D, la disuguaglianza 255d ≤ 2396745 < 2^t implica che i due addendi di d(2^t + 255) = 2^t d + 255d occupano blocchi disgiunti di cifre binarie e quindi il numero di cifre uno di dq è il numero di cifre uno di d aumentato di otto.

Poiché q_1 e q_2 sono primi distinti da 3, 13 e 241 e maggiori di B, i sedici divisori di Bq_i sono esattamente D seguiti da q_i D in ordine crescente, e hanno numeri di cifre uno rispettivamente da 1 a 16.

I prodotti sono Bq_1 = 1291788726080073 e Bq_2 = 5167154897130057, per cui ciascuno costituisce da solo un controesempio al limite superiore di otto divisori.

Il programma verify_fresh_witnesses.py, che utilizza esclusivamente la libreria standard di Python, riproduce le prove di primalità per divisione intera esaustiva, enumera tutti i divisori mediante le fattorizzazioni in quattro primi distinti e ricontrolla i pesi binari con due algoritmi distinti, salvando ogni divisore e la sua espansione binaria in fresh_witnesses_verified.json, mentre una verifica indipendente in C# enumera direttamente tutti i divisori dei due numeri mediante divisioni fino alla radice quadrata e salva il risultato in ../a255401_independent_verification.json.

La costruzione amplia una famiglia di controesempi già presente nei documenti locali della ricerca, senza rivendicare priorità storica, minimalità dei numeri o un massimo assoluto pari a sedici, e questi due nuovi valori sono verificati con aritmetica intera esatta senza una certificazione specifica del kernel Lean.

La fonte matematica è https://oeis.org/A255401 e la scheda del catalogo è https://lefttosolve.com/p/oeis-a255401, mentre le copie consultate durante questa verifica sono conservate in current_oeis.html e current.json.
