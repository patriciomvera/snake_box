import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s16602 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 91268994875406) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 34638441930803) (lf 15638257831) (lf 3539321)) (node (node (lf 1677893651) (lf 96768029491236) (lf 1677893651) (lf 1677893651)) (lf 106115691421873) (lf 1080995317913796814) (lf 109963242962996)) (node (node (lf 3691323431) (lf 15972810808) (lf 3691323431) (lf 3691323431)) (lf 663625) (lf 16577880247) (lf 7822230229749414133804)) (node (lf 3288653839) (lf 16711950553) (lf 3490073) (lf 1826872))) (node (node (node (lf 13221666949) (lf 9002803822876323872788) (lf 13221666949) (lf 13221666949)) (lf 1107986125593821334) (lf 132506789388489) (lf 92369177608216)) (node (node (lf 3691192343) (lf 96768163708966) (lf 3691192343) (lf 3691192343)) (lf 13893181639) (lf 132507057856689) (lf 1572928)) (node (lf 57727649128485) (lf 1745107) (lf 8523849851) (lf 113261777895476)) (node (lf 925745) (lf 2056395) (lf 3350935) (lf 765693309909024788))) (node (node (node (lf 756688309476966532) (lf 11007164452) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737953443865) (lf 16846282987) (lf 98966247473176)) (node (node (lf 119307817394313) (lf 107763548586026) (lf 119307817394313) (lf 119307817394313)) (lf 128107132035209) (lf 139104933028083) (lf 136352864600136)) (node (lf 1044928033423917192) (lf 729111) (lf 139104664527037) (lf 116561118134336)) (node (lf 1466419) (lf 193520556818512) (lf 3408207) (lf 11007000612))) (node (node (node (lf 122891) (lf 1540256) (lf 122891) (lf 122891)) (lf 69823350956087) (lf 1135039063399416036) (lf 1376296)) (node (node (lf 15033958561) (lf 129754184122416) (lf 15033958561) (lf 15033958561)) (lf 131405666967755) (lf 9298276040563618513076) (lf 136355548954736)) (node (lf 130304007577771) (lf 1777753) (lf 1148553160883421374) (lf 139654083887216)) (node (lf 64324987297813) (lf 7047258149) (lf 3539297) (lf 1146936)))) (node (node (node (node (lf 1138823) (lf 9002893891570336563214) (lf 1138823) (lf 1138823)) (lf 93694038668630720082395158) (lf 15503777959) (lf 3391869)) (node (node (lf 46732801155093) (lf 1044925280483213348) (lf 46732801155093) (lf 46732801155093)) (lf 869299194305052832) (lf 62129856946281) (lf 131953475846196)) (node (node (lf 1035927981128999046) (lf 1071961177536184382) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 62128917192777) (lf 2039929) (lf 7822239236948668891180)) (node (lf 7449436199) (lf 16711884953) (lf 3473693) (lf 9396355080))) (node (node (node (lf 13355786375) (lf 103364025581588) (lf 13355786375) (lf 13355786375)) (lf 66524279136309) (lf 136905372803241) (lf 1245208)) (node (node (lf 12282159239) (lf 11140530214) (lf 12282159239) (lf 12282159239)) (lf 1646665) (lf 16577896691) (lf 1835104)) (node (lf 57728186064937) (lf 64327135043605) (lf 16980599019) (lf 136351522422836)) (node (lf 7583703085) (lf 16980386013) (lf 3473729) (lf 1062930885316018196))) (node (node (node (lf 900812294652502148) (lf 103365905481776) (lf 900812294652502148) (lf 900812294652502148)) (lf 94300641405253634983526424) (lf 15772246187) (lf 109961363914776)) (node (node (lf 972865490711134344) (lf 801737494453698608) (lf 972865490711134344) (lf 972865490711134344)) (lf 8560262142083443769480) (lf 139104664576181) (lf 131955220676686)) (node (lf 11544125578) (lf 103367511432038938879508502) (lf 1139548161054572732) (lf 139650862661696)) (node (lf 133053122248883) (lf 1013431976714698912) (lf 3391829) (lf 1062942979943923754))) (node (node (node (lf 13825597578) (lf 15973220462) (lf 13825597578) (lf 13825597578)) (lf 12886466742) (lf 1135039063399366828) (lf 123156577386536)) (node (node (lf 99517413531813) (lf 11945836594) (lf 99517413531813) (lf 99517413531813)) (lf 8191291231262545068174) (lf 9298276040562678857908) (lf 139654620758136)) (node (lf 130304812916909) (lf 5973385241) (lf 3514795) (lf 9372026958916594040896)) (node (lf 99517816152213) (lf 15638241477) (lf 3285391) (lf 1540236)))) (node (node (node (node (lf 9463472261) (lf 103364831641620) (lf 9463472261) (lf 9463472261)) (lf 105015642841255) (lf 66527500509225) (lf 3506557)) (node (node (lf 117110136316053) (lf 1062952877159186468) (lf 117110136316053) (lf 117110136316053)) (lf 106115489988768) (lf 13577312604388730732592) (lf 1490998)) (node (node (lf 31338833174565) (lf 13960183888) (lf 31338833174565) (lf 31338833174565)) (lf 123709085573321) (lf 13872496543862660726840) (lf 123156845821996)) (node (lf 7449600015) (lf 1007691) (lf 3326245) (lf 90169080578056))) (node (node (node (lf 13356032135) (lf 855787293226024980) (lf 13356032135) (lf 13356032135)) (lf 31339772715033) (lf 9150666052579048063144) (lf 116558433779736)) (node (node (lf 10330573011789929414664) (lf 127554489745446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135754527527676485877768) (lf 16846315699) (lf 2080894)) (node (lf 97318121824393) (lf 134704470204565) (lf 2072701) (lf 105565330604086)) (node (lf 7583834161) (lf 1040479) (lf 3375433) (lf 107762878087236))) (node (node (node (lf 13624254603) (lf 11946688562) (lf 13624254603) (lf 13624254603)) (lf 139100905971885) (lf 7584194605) (lf 131951596797976)) (node (node (lf 19059130388) (lf 1098975073886732336) (lf 19059130388) (lf 19059130388)) (lf 182524299526212) (lf 136905641205973) (lf 123159530176596)) (node (lf 15704875146) (lf 1728711) (lf 14093884496544902529118) (lf 131955623329876)) (node (lf 31339638579237) (lf 1892581) (lf 3539285) (lf 103365905317936))) (node (node (node (lf 149538950479886) (lf 91270471270436) (lf 149538950479886) (lf 149538950479886)) (lf 17047216310) (lf 7584211023) (lf 139649252048936)) (node (node (lf 99517413499013) (lf 104465550524466) (lf 99517413499013) (lf 99517413499013)) (lf 5436465225) (lf 8523800691) (lf 8264952085320225423400)) (node (lf 130304812884109) (lf 8120901705) (lf 3440913) (lf 1728672)) (node (lf 134702859460773) (lf 15906676901) (lf 3506545) (lf 15570403432)))) (node (node (node (node (lf 10000375941) (lf 90169885884436) (lf 10000375941) (lf 10000375941)) (lf 135802505322663) (lf 132506789404841) (lf 3408255)) (node (node (lf 954862087250813074) (lf 129753378816036) (lf 954862087250813074) (lf 954862087250813074)) (lf 116561655931012) (lf 132507192074449) (lf 123157516910646)) (node (node (lf 31338833174537) (lf 130854635290686) (lf 31338833174537) (lf 31338833174537)) (lf 131955422773448) (lf 1121531563521933528) (lf 100067638165556)) (node (lf 4362477609) (lf 1810635) (lf 3359031) (lf 9127264264))) (node (node (node (lf 4899282953) (lf 129752305074196) (lf 4899282953) (lf 4899282953)) (lf 35737953542169) (lf 16040960235) (lf 138548666662936)) (node (node (lf 88520954929301) (lf 7674647268860702900266) (lf 88520954929301) (lf 88520954929301)) (lf 128107132035269) (lf 68727597867061) (lf 136352327729216)) (node (lf 128104984289445) (lf 9002984002601856041108) (lf 208915598835820) (lf 136351656640566)) (node (lf 132504104607913) (lf 1843297) (lf 3391821) (lf 792723703766319140))) (node (node (node (lf 9463480452) (lf 130852622024760) (lf 9463480452) (lf 9463480452)) (lf 138551150149804) (lf 139104396091621) (lf 9371954879332323426328)) (node (node (lf 123708011454617) (lf 104465416306736) (lf 123708011454617) (lf 123708011454617)) (lf 100948774286038799349235726) (lf 139104664461493) (lf 139652204838996)) (node (lf 59926403964965) (lf 2023623) (lf 140204578824383) (lf 138553498501216)) (node (lf 64324987412517) (lf 1990887) (lf 3440993) (lf 936846588423831602))) (node (node (node (lf 10403094675) (lf 792723698129174564) (lf 10403094675) (lf 10403094675)) (lf 175926223028280) (lf 140203907735759) (lf 136350985551916)) (node (node (lf 1026915284316102788) (lf 1540152) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5436465225) (lf 17114800375) (lf 123156577386536)) (node (lf 8707709976289488486540) (lf 14564368585) (lf 3375385) (lf 14161412144)) (node (lf 1098981675319574692) (lf 6912794663) (lf 3408249) (lf 16375709812))))) (node (node (node (node (node (lf 1106053) (lf 96766553096206) (lf 1106053) (lf 1106053)) (lf 31339772796967) (lf 16040911047) (lf 3187075)) (node (node (lf 5704425491) (lf 8707664933691781955620) (lf 5704425491) (lf 5704425491)) (lf 106115691421857) (lf 1144046262788374734) (lf 113261777895476)) (node (node (lf 100066833784966) (lf 16375513144) (lf 100066833784966) (lf 100066833784966)) (lf 7584096337) (lf 17114783975) (lf 8264952087519248678956)) (node (lf 7449600049) (lf 15101272217) (lf 3375389) (lf 14161526846))) (node (node (node (lf 13221798021) (lf 96766955749396) (lf 13221798021) (lf 13221798021)) (lf 1107989974220062870) (lf 136904835899593) (lf 94568200896536)) (node (node (lf 10268893331) (lf 846774597621006374) (lf 10268893331) (lf 10268893331)) (lf 15503794375) (lf 1085498367919587504) (lf 1638472)) (node (lf 31338833158153) (lf 1990867) (lf 8523833451) (lf 116560312827956)) (node (lf 3288703017) (lf 2056347) (lf 3375425) (lf 792714907673296916))) (node (node (node (lf 900803497552822404) (lf 91270202982438) (lf 900803497552822404) (lf 900803497552822404)) (lf 66524816023593) (lf 16040943819) (lf 8264952076524132401176)) (node (node (lf 720660063086346376) (lf 114360618450986) (lf 720660063086346376) (lf 720660063086346376)) (lf 8560262142083443769540) (lf 136905641320661) (lf 138551887888456)) (node (lf 1044931881915957384) (lf 974919) (lf 139104127525053) (lf 131954281152576)) (node (lf 1378164161628233746) (lf 123709622460577) (lf 3457359) (lf 103365234229286))) (node (node (node (lf 122887) (lf 1044939577892864062) (lf 122887) (lf 122887)) (lf 8523358271) (lf 1080994218402152620) (lf 105564391079976)) (node (node (lf 123158188531864) (lf 130853695766576) (lf 123158188531864) (lf 123158188531864)) (lf 131405666967751) (lf 9298276040563618382004) (lf 138554572243056)) (node (lf 130304812884139) (lf 6510288981) (lf 9408965512754617893054) (lf 138555109113976)) (node (lf 11363716797751741530132) (lf 7852564549) (lf 3162467) (lf 104466222252094)))) (node (node (node (node (lf 1204359) (lf 114358739402766) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855654) (lf 1908841) (lf 3416479)) (node (node (lf 5704425477) (lf 1062939679261130788) (lf 5704425477) (lf 5704425477)) (lf 106115624304816) (lf 13577312605488510992432) (lf 136351522422836)) (node (node (lf 126456052375686) (lf 1098982775300456510) (lf 126456052375686) (lf 126456052375686)) (lf 6510223433) (lf 66528306077753) (lf 8264961094718503436332)) (node (lf 7449600043) (lf 680011) (lf 3490077) (lf 81372987424776))) (node (node (node (lf 10134610055) (lf 1062930883168108564) (lf 10134610055) (lf 10134610055)) (lf 35737953558569) (lf 132506789159081) (lf 105563317338136)) (node (node (lf 819738705199775878) (lf 12617826342) (lf 819738705199775878) (lf 819738705199775878)) (lf 57729259970569) (lf 16846332147) (lf 1966192)) (node (lf 97318121824421) (lf 12544308436063486623812) (lf 17114816755) (lf 139650057355316)) (node (lf 4362477609) (lf 16980353237) (lf 3506497) (lf 1098959682335047700))) (node (node (node (lf 9597722763) (lf 1098975076840013872) (lf 9597722763) (lf 9597722763)) (lf 106115557138605) (lf 1941613) (lf 113259898847256)) (node (node (lf 972865490711117960) (lf 9002812845468741419056) (lf 972865490711117960) (lf 972865490711117960)) (lf 647243) (lf 139104933028069) (lf 136353267253326)) (node (lf 15704883371) (lf 1777863) (lf 1139548160517701820) (lf 123158724870216)) (node (lf 133052988022930) (lf 1013431976446263456) (lf 3424597) (lf 11409653802))) (node (node (node (lf 13825597574) (lf 6494001601647080685604) (lf 13825597574) (lf 13825597574)) (lf 139650863194294) (lf 1957999) (lf 131952670539816)) (node (node (lf 95119098552453) (lf 855787295239290930) (lf 95119098552453) (lf 95119098552453)) (lf 8781650092566125265038) (lf 2023543) (lf 139654889193596)) (node (lf 103915460010125) (lf 6510288969) (lf 3211529) (lf 8855365006862502707272)) (node (lf 134702322573477) (lf 15638241445) (lf 3375473) (lf 12751831102)))) (node (node (node (node (lf 10000343173) (lf 10738630676) (lf 10000343173) (lf 10000343173)) (lf 105015642841239) (lf 108807751488355205487591464) (lf 3539325)) (node (node (lf 117110136283269) (lf 1098981674178215972) (lf 117110136283269) (lf 117110136283269)) (lf 1613893) (lf 132507192107241) (lf 109963377180726)) (node (node (lf 57727112241189) (lf 15570796648) (lf 57727112241189) (lf 57727112241189)) (lf 132505178595529) (lf 1121531563521933528) (lf 131952938975276)) (node (lf 11142328850567661928462) (lf 614427) (lf 3457327) (lf 91268592222216))) (node (node (node (lf 1122313) (lf 1098981673104474132) (lf 1122313) (lf 1122313)) (lf 66524279136297) (lf 8855486620552901755048) (lf 123155503644696)) (node (node (lf 10330573028832560988180) (lf 846773498377797674) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 99135754527527676485861384) (lf 9224480056519836713138) (lf 109964048269376)) (node (lf 128104984289447) (lf 9003002018649834406084) (lf 1711436586065756268) (lf 116560447045686)) (node (lf 106114751766697) (lf 1843423) (lf 3408201) (lf 129753110642796))) (node (node (node (lf 11476885643) (lf 12617777208) (lf 11476885643) (lf 11476885643)) (lf 105565801316524) (lf 8389500973) (lf 136349643374616)) (node (node (lf 2326554) (lf 11811618864) (lf 2326554) (lf 2326554)) (lf 182526178623562) (lf 136905641205941) (lf 131955623329876)) (node (lf 1417261) (lf 2023635) (lf 14093884496544902398014) (lf 136353669906516)) (node (lf 31339638579221) (lf 1925349) (lf 3359063) (lf 1062946278478807088))) (node (node (node (lf 1225023082331226120) (lf 846770199440212004) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1581121) (lf 8523735119) (lf 100067101294636)) (node (node (lf 125906229502117) (lf 104466221613112) (lf 125906229502117) (lf 125906229502117)) (lf 6510223439) (lf 8523800679) (lf 100066832859176)) (node (lf 6936768500368374268044) (lf 5973286937) (lf 3457297) (lf 1004396186398179364)) (node (lf 134702859460757) (lf 16443547845) (lf 3539313) (lf 1099008060846669932)))) (node (node (node (node (lf 11074117765) (lf 93468420816916) (lf 11074117765) (lf 11074117765)) (lf 855784546461073558) (lf 136904835915977) (lf 3441023)) (node (node (lf 954862087049461892) (lf 134151425392676) (lf 954862087049461892) (lf 954862087049461892)) (lf 125357748953220) (lf 132507192074417) (lf 136351656640566)) (node (node (lf 57728185999399) (lf 134156257230956) (lf 57728185999399) (lf 57728185999399)) (lf 131956429430990) (lf 136905708339416) (lf 8264961099116549947444)) (node (lf 401449) (lf 2056413) (lf 3408183) (lf 104462731952136))) (node (node (node (lf 40134926082057) (lf 134150351650836) (lf 40134926082057) (lf 40134926082057)) (lf 66524816023605) (lf 16846266603) (lf 139648178307096)) (node (node (lf 84122774184073) (lf 11408965674) (lf 84122774184073) (lf 84122774184073)) (lf 114912455598217) (lf 66528305913909) (lf 138551351017536)) (node (lf 128104447385737) (lf 9003002017000365523092) (lf 139105067245757) (lf 138550679928886)) (node (lf 131953275011240) (lf 1585320401457315920) (lf 3457357) (lf 90169349177380))) (node (node (node (lf 11543879818) (lf 1310776) (lf 11543879818) (lf 11543879818)) (lf 1135012671898681516) (lf 132507057823917) (lf 9372080980121890029592)) (node (node (lf 12886220952) (lf 107763951239216) (lf 12886220952) (lf 12886220952)) (lf 100949364644900102929465358) (lf 139104664330421) (lf 131956428636256)) (node (lf 59926672416805) (lf 1630359) (lf 1148555360443678942) (lf 139653010145376)) (node (lf 31339638464533) (lf 1990891) (lf 3473761) (lf 1062947377990434866))) (node (node (node (lf 12013707411) (lf 846773497975144484) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 140203773485263) (lf 100067638165556)) (node (node (lf 1026919682362613892) (lf 12751192120) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 6510223439) (lf 16712130791) (lf 98967589650476)) (node (lf 8707709974640019669132) (lf 16711885013) (lf 3408153) (lf 14966718512)) (node (lf 1098981675319574676) (lf 16040927463) (lf 3424633) (lf 9002677718788222386190))))) (node (node (node (node (node (lf 1138821) (lf 9529917454) (lf 1138821) (lf 1138821)) (lf 34638307680295) (lf 16040911015) (lf 3219847)) (node (node (lf 3556974613) (lf 97867541135396) (lf 3556974613) (lf 3556974613)) (lf 106115691323553) (lf 1144046262788341966) (lf 116560312827956)) (node (node (lf 126456052383911) (lf 1044939579771912254) (lf 126456052383911) (lf 126456052383911)) (lf 794705) (lf 17114783927) (lf 9150395803058917769260)) (node (lf 4228210727) (lf 16711885001) (lf 3391773) (lf 14966833214))) (node (node (node (lf 9597689991) (lf 8707664924895688933396) (lf 9597689991) (lf 9597689991)) (lf 35737953558581) (lf 136904835899561) (lf 98966247473176)) (node (node (lf 12282175639) (lf 7674647266661679644710) (lf 12282175639) (lf 12282175639)) (lf 15503843527) (lf 1085497268139327664) (lf 1687630)) (node (lf 57728185999397) (lf 1728659) (lf 17114833147) (lf 123157382692916)) (node (lf 4362477613) (lf 9224371956932425629850) (lf 3408193) (lf 801722106928054292))) (node (node (node (lf 7379454317793297612932) (lf 11141382182) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 66524816023577) (lf 16040943787) (lf 100065759117336)) (node (node (lf 972865490711134356) (lf 129753781469226) (lf 972865490711134356) (lf 972865490711134356)) (lf 7969930299079227113608) (lf 136905641320629) (lf 139651399532616)) (node (lf 1044931881915941000) (lf 581655) (lf 1139548161054703836) (lf 136352327729216)) (node (lf 133602945179827) (lf 1013431976714764496) (lf 3490127) (lf 792727002301202474))) (node (node (node (lf 647183) (lf 15570567272) (lf 647183) (lf 647183)) (lf 8523341879) (lf 1135039063399415980) (lf 109962437656616)) (node (node (lf 29140078370853) (lf 134152230699056) (lf 29140078370853) (lf 29140078370853)) (lf 131405666967695) (lf 9150688575524852891828) (lf 139654083887216)) (node (lf 103915728511141) (lf 5973385289) (lf 3195139) (lf 139654620758136)) (node (lf 103915996995733) (lf 15906709733) (lf 3260771) (lf 114361826902096)))) (node (node (node (node (lf 1204363) (lf 130851414065166) (lf 1204363) (lf 1204363)) (lf 93696104730989123407855638) (lf 66528037642313) (lf 3441021)) (node (node (lf 5704687637) (lf 11006312484) (lf 5704687637) (lf 5704687637)) (lf 106115624304800) (lf 13577312605488510795824) (lf 138550545711156)) (node (node (lf 1384489) (lf 12752224318) (lf 1384489) (lf 1384489)) (lf 7583965257) (lf 13872496543863466164312) (lf 105564659515436)) (node (lf 7449436175) (lf 1007699) (lf 3522845) (lf 87970057486344))) (node (node (node (lf 11208351879) (lf 1098959680723943444) (lf 11208351879) (lf 11208351879)) (lf 35737953558553) (lf 136904835670185) (lf 109961363914776)) (node (node (lf 1253401) (lf 104464745218086) (lf 1253401) (lf 1253401)) (lf 99135754527527676485877828) (lf 16443662515) (lf 2031736)) (node (lf 92919941079177) (lf 12544182333624451366932) (lf 17114816747) (lf 8855364995867386429492)) (node (lf 62126769446953) (lf 794719) (lf 3522881) (lf 9933258772))) (node (node (node (lf 10403029131) (lf 11812470832) (lf 10403029131) (lf 10403029131)) (lf 139101174472885) (lf 8389533805) (lf 116558433779736)) (node (node (lf 10403070090) (lf 97868346441776) (lf 10403070090) (lf 10403070090)) (lf 128656686538890) (lf 139104933028053) (lf 138552290541646)) (node (lf 128654404575370) (lf 2023641) (lf 1139544861982818492) (lf 136352864600136)) (node (lf 133053122240658) (lf 843877) (lf 3473749) (lf 801737500090843184))) (node (node (node (lf 3288457225) (lf 747687701855387684) (lf 3288457225) (lf 3288457225)) (lf 17047224511) (lf 69826572574799) (lf 136350717116456)) (node (node (lf 125905692598437) (lf 12617924658) (lf 125905692598437) (lf 125905692598437)) (lf 8781650092016033906830) (lf 8523817079) (lf 94569274638376)) (node (lf 130304812884133) (lf 8120967257) (lf 3375377) (lf 9298167936022699835476)) (node (lf 134702322573461) (lf 16443613413) (lf 3457393) (lf 13154484292)))) (node (node (node (node (lf 11074084997) (lf 6493992585651732906004) (lf 11074084997) (lf 11074084997)) (lf 135802505322675) (lf 108807751488355205353373736) (lf 3359103)) (node (node (lf 810731505810817156) (lf 12617809956) (lf 810731505810817156) (lf 810731505810817156)) (lf 5704851525) (lf 132507192107217) (lf 113261912113206)) (node (node (lf 31339370061863) (lf 16376103028) (lf 31339370061863) (lf 31339370061863)) (lf 132506252353743) (lf 136905708437736) (lf 136350985551916)) (node (lf 1450033) (lf 1007643) (lf 3277107) (lf 93467615510536))) (node (node (node (lf 2751668233) (lf 12617678868) (lf 2751668233) (lf 2751668233)) (lf 66524279136281) (lf 9150666052579047833768) (lf 131951596797976)) (node (node (lf 10330573028832560988168) (lf 96768432144426) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 110514274869385) (lf 2007157) (lf 113262583201856)) (node (lf 128104447402121) (lf 8117540287063797563540) (lf 208915598884980) (lf 123157516910646)) (node (lf 132503030833321) (lf 1827023) (lf 3424585) (lf 1310860))) (node (node (node (lf 13624500363) (lf 104464342564920) (lf 13624500363) (lf 13624500363)) (lf 138551351550132) (lf 139104396091627) (lf 138548666662936)) (node (node (lf 19059130388) (lf 1062952877964492848) (lf 19059130388) (lf 19059130388)) (lf 182526178623556) (lf 136905641074869) (lf 136353669906516)) (node (lf 26941055131685) (lf 1728663) (lf 14093884496544365527102) (lf 131956428636256)) (node (lf 64325255864371) (lf 1990885) (lf 3375457) (lf 1098975075497836592))) (node (node (node (lf 149538950479880) (lf 93469494558756) (lf 149538950479880) (lf 149538950479880)) (lf 35738356228145) (lf 140203907735787) (lf 1409068)) (node (node (lf 810742502202318980) (lf 127555966140472) (lf 810742502202318980) (lf 810742502202318980)) (lf 7583965263) (lf 8523800631) (lf 8264961092519480180776)) (node (lf 8707709976289488486564) (lf 8120901657) (lf 3490065) (lf 14161362986)) (node (lf 134702322458773) (lf 16443547813) (lf 3178869) (lf 15838838892)))) (node (node (node (node (lf 13221601413) (lf 6567833605142233874452) (lf 13221601413) (lf 13221601413)) (lf 1107989974220161190) (lf 136904835915945) (lf 3473791)) (node (node (lf 954862087250813060) (lf 792724797640802342) (lf 954862087250813060) (lf 954862087250813060)) (lf 125358554259588) (lf 132507191877809) (lf 138550679928886)) (node (lf 31339370061861) (lf 1080987069898670280) (lf 136905574121688) (lf 105565196386356)) (node (lf 532529) (lf 2056415) (lf 3424567) (lf 134149546344456))) (node (node (node (lf 79791760605869319544422404) (lf 103365100175396) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 66524279119913) (lf 15906726091) (lf 92369177608216)) (node (node (lf 88520954929289) (lf 1062952877561839658) (lf 88520954929289) (lf 88520954929289)) (lf 128106595131529) (lf 68727329169461) (lf 123158724870216)) (node (lf 792726454291169416) (lf 729159) (lf 139105067180221) (lf 139650191573046)) (node (lf 131954281685164) (lf 1585320401457315920) (lf 3490125) (lf 103365100011556))) (node (node (node (lf 94567463469188) (lf 104466222415934) (lf 94567463469188) (lf 94567463469188)) (lf 1564735) (lf 139104396091565) (lf 98967321215016)) (node (node (lf 15033704600) (lf 114361021104176) (lf 15033704600) (lf 15033704600)) (lf 100949364644900102929432590) (lf 134705544077493) (lf 138553498501216)) (node (lf 97318390292645) (lf 2023575) (lf 1148555360443547838) (lf 136355548954736)) (node (lf 64325255864357) (lf 133056612319460) (lf 3490145) (lf 11946524722))) (node (node (node (lf 12013756563) (lf 8560081973902582349860) (lf 12013756563) (lf 12013756563)) (lf 1441187619047669808) (lf 140203773452495) (lf 1474612)) (node (node (lf 1026919682631049348) (lf 13153894456) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7583965263) (lf 16712130743) (lf 7379508371979579588652)) (node (lf 8707709976289488437388) (lf 14564368537) (lf 3424537) (lf 127557509644344)) (node (lf 1098981675319459988) (lf 16577798375) (lf 3449251) (lf 10738581518))))) (node (node (node (node (node (lf 1204357) (lf 12617629710) (lf 1204357) (lf 1204357)) (lf 34638307680279) (lf 16577781927) (lf 3375485)) (node (node (lf 5704458261) (lf 103365099323428) (lf 5704458261) (lf 5704458261)) (lf 106115557105825) (lf 1974385) (lf 123157382692916)) (node (node (lf 126455112851590) (lf 1062953978281427006) (lf 126455112851590) (lf 126455112851590)) (lf 925777) (lf 16577781943) (lf 100067101294636)) (node (lf 2886000655) (lf 14564270233) (lf 3440925) (lf 87970326577160))) (node (node (node (lf 11208302727) (lf 97866467393556) (lf 11208302727) (lf 11208302727)) (lf 31339772813337) (lf 136905372803273) (lf 100065759117336)) (node (node (lf 12282159251) (lf 1044926379994841126) (lf 12282159251) (lf 12282159251)) (lf 1035941177416278150) (lf 7852679219) (lf 1736788)) (node (lf 31339370061833) (lf 1744981) (lf 16980599027) (lf 131953475846196)) (node (lf 62126769446957) (lf 15101305045) (lf 3440961) (lf 81373256155156))) (node (node (node (lf 900812294652502150) (lf 96767761121328) (lf 900812294652502150) (lf 900812294652502150)) (lf 66524279021593) (lf 16846250155) (lf 105563317338136)) (node (node (lf 972861642219094152) (lf 134151828045866) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262138234951729288) (lf 139104664576213) (lf 116562057658446)) (node (lf 1400875) (lf 974871) (lf 1139548161054703804) (lf 138551351017536)) (node (lf 100067639189650) (lf 1013431976714764448) (lf 3375445) (lf 93467884060714))) (node (node (node (lf 9597698182) (lf 15839002732) (lf 9597698182) (lf 9597698182)) (lf 140200686117047) (lf 1135037413930598572) (lf 116559507521576)) (node (node (lf 10773348927599370633253) (lf 1062947375842525234) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 8781650092566125297862) (lf 9298262528114529304756) (lf 138555109113976)) (node (lf 130304007577765) (lf 8120901717) (lf 3285391) (lf 9150666030031676768320)) (node (lf 134702859460787) (lf 16443580645) (lf 3342697) (lf 129754989690988)))) (node (node (node (node (lf 80273610948740) (lf 87970862792724) (lf 80273610948740) (lf 80273610948740)) (lf 93696104730989123407757334) (lf 66528037642281) (lf 3473789)) (node (node (lf 117108257235077) (lf 855787294299766820) (lf 117108257235077) (lf 117108257235077)) (lf 106115624206496) (lf 13577312605488242360368) (lf 139650057355316)) (node (node (lf 26940786663461) (lf 13154877508) (lf 26940786663461) (lf 26940786663461)) (lf 7584096337) (lf 13872496543863466033208) (lf 116559775957036)) (node (lf 7449403407) (lf 679963) (lf 3260709) (lf 10738532360))) (node (node (node (lf 11208417415) (lf 9932570644) (lf 11208417415) (lf 11208417415)) (lf 66524816023607) (lf 9150666052579048063176) (lf 113259898847256)) (node (node (lf 10330428896601853558792) (lf 114360350015526) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99135164195684672269221896) (lf 16577880243) (lf 2064508)) (node (lf 128104447402149) (lf 12544308436063486623764) (lf 1144052860663513322) (lf 9372080995515052818484)) (node (lf 7583703081) (lf 778319) (lf 3547567) (lf 96767761809456))) (node (node (node (lf 11476770955) (lf 103366039699506) (lf 11476770955) (lf 11476770955)) (lf 139101174472877) (lf 68727060930605) (lf 123155503644696)) (node (node (lf 19059130388) (lf 1044931877552980016) (lf 19059130388) (lf 19059130388)) (lf 1495254455284219972) (lf 139104933028021) (lf 139651802185806)) (node (lf 128654404575370) (lf 1777815) (lf 2089087) (lf 139651399532616)) (node (lf 1482805) (lf 1594336947366314084) (lf 3490133) (lf 96766418944048))) (node (node (node (lf 149538950201352) (lf 8560036937906308562980) (lf 149538950201352) (lf 149538950201352)) (lf 139650863194294) (lf 8523751535) (lf 138549740404776)) (node (node (lf 125906229469349) (lf 7674701316454277955634) (lf 125906229469349) (lf 125906229469349)) (lf 1712209) (lf 8121147447) (lf 98967321215016)) (node (lf 130303739076749) (lf 6510288921) (lf 3408145) (lf 14161084424)) (node (lf 103915996881045) (lf 15906676933) (lf 3482023) (lf 13959790672)))) (node (node (node (node (lf 13221568645) (lf 846766899831537684) (lf 13221568645) (lf 13221568645)) (lf 105015642742935) (lf 136905372803303) (lf 3383707)) (node (node (lf 954846693886673028) (lf 104464611000356) (lf 954846693886673028) (lf 954846693886673028)) (lf 125358554284229) (lf 132507192107185) (lf 116560447045686)) (node (node (lf 57727649128487) (lf 129755123646526) (lf 57727649128487) (lf 57727649128487)) (lf 132506252353737) (lf 136905708437720) (lf 139649520484396)) (node (lf 401453) (lf 1810643) (lf 3506485) (lf 96766150443016))) (node (node (node (lf 4899151881) (lf 9003074038853966594068) (lf 4899151881) (lf 4899151881)) (lf 35737953542185) (lf 9150666052578913616040) (lf 136349643374616)) (node (node (lf 10330573028832560971784) (lf 846774597889441834) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 128107132035271) (lf 68727597867093) (lf 116561118134336)) (node (lf 97318121808009) (lf 9003002018649834406036) (lf 208915598884972) (lf 131953610063926)) (node (lf 132504104607917) (lf 2089183) (lf 3375437) (lf 765702106002047012))) (node (node (node (lf 94567463469188) (lf 127554087092280) (lf 94567463469188) (lf 94567463469188)) (lf 138551351550124) (lf 139104127639725) (lf 139648178307096)) (node (node (lf 2326548) (lf 12617908272) (lf 2326548) (lf 2326548)) (lf 100949364644900102929465414) (lf 139104664461525) (lf 138552693194836)) (node (lf 59926672416811) (lf 2023647) (lf 14093884494345342271550) (lf 136354475212896)) (node (lf 29140480991253) (lf 1925351) (lf 3408225) (lf 11812306992))) (node (node (node (lf 10134659219) (lf 6567833613938326896676) (lf 10134659219) (lf 10134659219)) (lf 1441187619047669808) (lf 140203907735783) (lf 109962706092076)) (node (node (lf 1026919682631073957) (lf 134153036005432) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 663631) (lf 16712130803) (lf 116559507521576)) (node (lf 8707655931444491223180) (lf 15101272277) (lf 3522833) (lf 14966669354)) (node (lf 846776247694688404) (lf 15369543845) (lf 3375481) (lf 15973056622)))) (node (node (node (node (lf 11074183301) (lf 792714902036152340) (lf 11074183301) (lf 11074183301)) (lf 1107989974220161174) (lf 136905372803301) (lf 3506559)) (node (node (lf 1237015) (lf 8560081975002093977638) (lf 1237015) (lf 1237015)) (lf 5302198343) (lf 132507057856721) (lf 139650191573046)) (node (lf 26940786647049) (lf 696403) (lf 2056315) (lf 109963242962996)) (node (lf 7583834161) (lf 2056403) (lf 3277113) (lf 87970460827662))) (node (node (node (lf 110512261243017) (lf 855774099891798052) (lf 110512261243017) (lf 110512261243017)) (lf 66524279119897) (lf 15906726059) (lf 94568200896536)) (node (node (lf 88520954912905) (lf 104465013653546) (lf 88520954912905) (lf 88520954912905)) (lf 128107668971721) (lf 112434676557187077582389300) (lf 131954818023496)) (node (lf 1044931881915957412) (lf 974937) (lf 139104664527069) (lf 109964048269376)) (node (lf 131954281685160) (lf 193520556818520) (lf 3359055) (lf 1062939681409040420))) (node (node (node (lf 11543879812) (lf 134153036365940) (lf 11543879812) (lf 11543879812)) (lf 4362592311) (lf 139104127590573) (lf 100066832859176)) (node (node (lf 123158188531864) (lf 127555160834096) (lf 123158188531864) (lf 123158188531864)) (lf 100949364644899552838074382) (lf 9298276040563618513108) (lf 139653010145376)) (node (lf 97318390292621) (lf 9076798002143725928598) (lf 1148555359906676926) (lf 138554572243056)) (node (lf 64325255864341) (lf 7852597349) (lf 3514795) (lf 129751768203320))) (node (node (node (lf 1220629) (lf 9002803831672416895012) (lf 1220629) (lf 1220629)) (lf 175926222979120) (lf 1144046262788374758) (lf 105565196386356)) (node (node (lf 1368103) (lf 15838576696) (lf 1368103) (lf 1368103)) (lf 6510223433) (lf 17114783987) (lf 7600869300864496861228)) (node (lf 4228259883) (lf 15101272265) (lf 3473689) (lf 1728568)) (node (lf 1499191) (lf 15638257863) (lf 3506553) (lf 90169483231246))))))
set_option maxRecDepth 524288 in
private def p16602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x267250cc22b143129d64cb85108b0f161c4ff80ae94e713f4538c4cf0a2d29be1c48516938f0ec44e34a6d89fa146a535c4cf0a2929a61198a6789de144226dc37d09b516c626c854488230b2c179836d075a104414a829f055a0b642df85b0865b0c7c1964a658766036c1e34a63810e26ca530c5850b49297e21c8a248adb16fc2b64a0986f628224bfc97f0a8d297628d83ff06bd285e27c85168c2f07e430b81fa89b7136c50b433786420eac19b4a5b806a02d230bc01f01f1173e2ef85ce8aef16bc2bb457193fe15c22dfc6170b7d296600980408bd7004402b40b7876213b42f540af816e0d0405745eb88de123c2ab89d30bd527de28989f7135103461ca80d094af02cc4ff85a694130c845044a5586820cfc1074a53863e0d9c04684bb065d294617b8070949f1784526c5ad04fd28660cc825f04ed275e1d68a1b13ae28622f6c5ef0bd9266e1a7899a949713ec20b851294930664131827c948f151c5238516941313345044a1786420eac50b4a4788b211544fe42eb86260baa2c9c5ef0b2529161908a16948726fc2d24a2b9456143a4e5c3b1139529062908a3e94670c7c0438a32947f12e44d54a3d898e0f724ccc36d124612ec4cc4a19847609e24a1c3ad0a42286210ec08d0976250a10dc21b06ba087251dc58b0bbe184251cc505144128de052837d018928861db8a20946b0c7c519c4b7065d28be1d98a2e94630b940344a2f87060f1a516c99504f528ae20985f8945313b44db49ab875a0db44d54a27863e0a5419545998c2e16622e9c9d30bed0d2630b85d30691289627f850307b90cde1be833694470ecc18b837f078916b62d785ac8b8718742f785c2944314942ae4a1f806e02d250ec4db0756152250dc36d077d28662a989d5077d285e048833687770dac18483ba942b10042194a13883e28341ee4a11868a02c2507c0370161283622a85290a89282e1f580f694130eac19b46158c2e18544e84a0788de123a4b9c32112e52816429885f03ba20f22cec5fd0b39280e1b789cf016628062ec89ff8bfa15f24fec4fb09ee0f724fdc521139309844e489d0932b265430a49ef876227ba4fcc52d0a560f724fbc3230a5612ca4fac321066d27ce12e89c293e3067c13f433386420cca2eec5df0bb925fe21c849312fd071e03d81c693df0dbc4ec83be809303442c2857a808f011c001804893db0ea42a449eb833a09ea4d4c41f135127a602d87e893cf131426983dc93cb067c13e49e3810e250e18f894293c311d423b83dc93bf0e2406249dd8712269a304c3b10c1127361d989cc93670da418f89b293b7248c4ecc27913af17742ef85aa936b0e14213851a8b9326d42e449d58baa274e30b861493a30ec427a82610aa5273e1b783be939b0dec1d383c69397154c4e4c6150c2e168c13c49c788de1552304c98f136e182419f860b0bae0efa4e2c4f504c226da4d7c3b3135d270e0cf827a938324ec29a49bf8c1618224dec5cf0bbe184429a49bb8b9216ce30585b28b9717f42e549b9863e0d8c1978415124526de1d88521131e154c30489b58c1618624d9c32f016626c62e4860b0af526be1c0899c9287250c19749ad87f6156a4d5c535077e24ee49d8608935313e41db841707ba14b423a855a934f029406249a5864213444a583dc93470e5429a49a18982132c1ee499f89fa145a2c2c60b0b0926761d483c693370d7428b49998a1e265e2ee85df0bfd265630b85a293270294282821e93230edc27c855c931f148429a498d89f2262e26a898986f6145a0a6c04f0299261e204840706bd261601381069307006402e49818bfe16062ef858092ff0f94231405f8a820fb4233405380a60e9202dc05b000a017a4bec38506bd25ee21f814a92f30fcc270443786960d3421b497787f611fa4bac07b03da25624b9c3a7066d25c627e8385085a14622b2c04f02910f5e1eb83db0216002c0e6451d87ce10ca198c0210662026a28ac515069a1472000c565000125be22383a492db150c29e80508a9b007c0f780fc8a8f151c1cd854c92d700c41af496987f610ca4b3c3fb0861259600d816b01e9258e016810692c3040c082800907ae05424afc02307ee03ea4aec4610b2b10ec21e83a48acf159c2ca495b80460fdc14d414f889201540a74959895a072a4abc3f5095a072c00380fc829b11140a64469838e072400383d501f9119623283d308d101ae1f7854480d301a4004806a92ab12b40f584e48ed70c0418382f70ed510be0a1813d07d610ba4a9c4ad07ce137a3cec7990a161e724a8c5fb0bfa169a21bc3b30786156c1d082e6886b10dc1e88434929f0ecc190837706bd25361d98381078d0bae1da82ea82bf013c0af80569297110c22083a492930e1c063494780ca18ba4a2c387019110562eb84138c1617221e6c415079a104a4a1c0cf1283172c2fe8586927f033c1de893d8b0a24ee30585d68b8b0b2c16845698ad2171249cc37f07660c4449a8399078924de04880c685d70a84175493585420ecc18882e892670e9c1d486d6890b11140a84483890a0f5c241493187120322065c50707b9030e065834f018524be029814e925b0f9c217492b83620c1c038492988ae117c1ee492786b20d3401f82c6924b0dd411a850e92470eb41b183be92430c14168491f86de0eea028c04d00a20e9248ec01900b1) (ReplayFast.packedGroup 6 0x2e0602d87b496ff00745bec04b00b12dee027805896f3007c011833496ef042c28184050ac526962a589a50a910e2e1c582d896eb0dd4059498186ea26025b9c377074e2dbe1998b6f13e92dc6494854a8963072425884af0ab92dbe010809480df0c040374b6d8032007419a49a58a4a11544d24b43944a158248fc01b16850c2e185891e86b70d3c1ad82c6924b24944cb89ce96d70fcc1634b6989ea250a2f3c363060a0ef42f385d7072616e420982d3152e0c7a59ac0a116690eb605083ac96cf004402c4b6585960b6a5b1c17516c305f45afc04f02a12d7622e854a96b70ea42a8ca210a4a13fc2a485510a952d66043881294c702845314b5786ea00dc05a4b2781122c9a4dec2cd07490b5614a82d48b2f26f418f41e3863e165c0f14b5588a614da45ec15502b622f246ac15911a92d4e03b80aa96a3007c5a7c3f501f92d3623789189697103405b4b498e722d1e13286b093ab008414e491f806e247a2e9c5d30a210afe2ab89d507790ade15f82b706bd2d161ff83fd06bd2ca61f38b2896870fc40b780fc968302840594b3f852a0cb2542ca85131d2cf614a8b0c96770c541e34b39836605f22cbc5cf0b2d0f161bf83c4966f0c3c1e04945807e02944a24b35810a0eb2591c4d90a8d28ce0428b22813b28cc29084b71379026604e800701312c9e05084bd164d2cce200810a966300140214b2f8702267a54bc4b5152d2cb604684bb045228aa595c085047e0eb2503c1a1140d2ca61f28546964f089c4d94b25849a133c14584a18942151a591c2270165296e1238a5a8943128428a4b21802e0a7258fc1b905152c7621f8466951313d45444b1b87f627e24c0c037081a260258cc55d0ac2285c28d852d0a562c5e1fd83e707b92c560d088d28a6712dc2994b13803603f2588c4ed0a1d15461f684e48a67148427685330a1a12242a8442d885a146a305c5210c15047e08f88d288fb11f423d83dc961f0fbc14d4aa7854e0d7a16ac32b154e0b52586c5c5154e0caa585c4e3097a02344194b0987b21382583c3f3052d2c162ee83be960712ac2704b018aee184a57fc2290a1d2a862c289bf15412bf61c882d295f717741e0445588b2115257cc35d01892bde2148a6a95eb0e245004af3853e24fa578c3890be310a428d42ff86c60bfc14a85f095572aac18f4aef89f2146a576c52515d713e42ad434b86960d6c0634ae989ea2a8a212c42507b92b9e1c480c687ef0fdc14e495383ee254c0fe460386ee180a572c027027d2b8e1bf8317079528ae515831e95c3007414d4adf85ae170c2a84add8bfa0512508c4290a2902c6058831e85670acc158832914212b6e04484bd063d2b66149807f06692b5e1698ad58b761622565c4ed15952b4e0218ad180160252567c4b50a2d10561b7808908292b3611f80b3068e143a565c46d0aa12b261d483b4819f16142dc80cf158f0e4c16849b1936202ba562c501038a0f22561c3910aa1154e1ca85529583148455fc4ed0aa1260605a898114cd2af600980429577003404a4ab987b2137a55bc2b3137726ec1954ab5816a26044924ab389da154a533c23514cd02d6050823501692ac62768942955f0a7c16c40a9802e0a62007c0a9001d2ab61c083b49557104c554c5d7077d2a9e2dd85cc882b12ec20a45f1865a104c2eb83bc8ad315a42f84aa589da2a8e29085529543034429a4a9f889a123254ec60d0a692a6e1f9829a89d30ea41e344e389d20f542714a9987020f2a20ac3bd082a0c7a54bc44b0a8d2a562378556952714142ae4a9187d20a6a058c9b1016129b61d383770769286e01183f701f9280e292855a934b2a2c2ad493f85960b5a0f4c1e9025e088249bc0210535182e23785508c0b11bc13285568ad70fa414b4001800215aa301c3a7078917f60098017066900a6054802906bd17ee03f8338801f029c00745ef898626922f4c38915010eb61d68a028bcf0eb449f45df875a286a197c37d126d0b661d782d8863f0c7c197432b863e0caa1e0c3ad0781154e1d885528aab0ec42aa45518762154216fc3af05bd0b761d782dc85af0ebc16b42db875e0b6a2bac5df0ae9162e2ef858a8003181400045bb8bde16ea2b9c5ef0ae517962fe85fa8b73182c2dc45a18b42179a2cfc5e90b3d178e30185e2879f17941e745e38bc60f3a1ddc3ad07750ef61d683bc8aaf0ec42ab492589de24924d6c3b7135926761c48a6c92af0edc4ce495587ea2552259c1eb12ad0f2619184b2878f0ecc1e443c587660f1a1dac3b307890cee190833a866b0c8419a433986420ce2174c3b505d10f2e1d983ca85cf0ed417342ed876a0bb22b1c3b70ac5156e1db855a8abf0edc2af4931814a24c22aec3b70ab915861db8560932314944c84a1384ce28e2500c5170a2a292c27b8a1285470a8c1af491f86de0eb405a8a01123d2a3e1c28a8d884e144a4d6c50313592a2e26b84c713c1115622a8a24951309944a1488783be078444341af835e123a543c6110b7b177c2de4a858b9e18422d9c4b50a290abe14f85c5055e16cc2dc4a83814a031a540c4f90a2e146c26289a8939f0eb44e74a3386ea28ca1dfc3ad077d29fe11984ef0a1d012602480ae946f024451b4a7d8612123a53dc5290a4e0f722dac5fd0b6916be50080ae8afb15f42fe85a704f116362d7858c94f30ea45114a778766)) (q (ReplayFast.packedGroup 6 0x10ee07e81b301f50c6e18d84610876156a3ddc307153d1dae1d383348ea32d4c03b80030129109620e84248e530da44f1444187f611041ee470b870213e458c429d803a0fbc14e40f9827203e2384c27d132a155a26cc273076e09b426c470587d604ec00a80f8821304d4200802702111c0e2028104805b00b40814701804e040a37fc0270dfb100408346f784c21a4226cc4d90f091bce136821e8a7f101408344d9876e12c613186b0826f135409b43bd86c60ef224bc40512c511ee1c4851a8417076c449420984160d1c104446392b60a6c00b814488ab0e0c06c80c486bb0d742ad855d080a085c085441580222df2208c3e707f6111449684c307b90f5e0ed81d310ed0c7618e81db03a6220a18ec88b03ae239a18dc43908c10b561bd83ab099a0cca09bc389012204dc19c42bd86ca0b52100c3e507da144a0ddcb61029504de27e80a50a32031c095c01707d20af414d40f18bda176a077c3ef07e6151a02ec137051604dc510850309fe03c402e892904010116009804480bb0c6c02e812b0fb9017602e80f1063a288427f8a130392288409b84ff142613642a383f101de06ea18ec525026e04ac2af8a13092e06dc2a384d9173612c445b88eb030a228a18dc0f1026e0c6c100c54709b2080218dc45f00b503be077823d83fa04c603d81cc81e3017409581371442140c27f8359069a14942af89911426289423e89e1087211142a5854707560ea42728131086203c447681cd001a001c11e81ba81e325540dd831b01e20a74161876b11de22940c288b88263288409b85250abe289402e81b300b611143f1805b08aa1f0a02ec12b026e28841ac834d0a4a157c509813108ea11ec21c84110a962ddc1eb83a900060024013817b00ba0a2c18d813305921dac3ec4131944228942928a21069a01ac50981370a0613fc46c810516ee04c4001800b063a0734077431d826e0a34510835d069a26445ad809b018e03720c3c005001a025a0afc0030016025a095c1c1026e14942af815f082a057c09b85250a96284c510855f040228740c385470752070426c805b09fe1f0c20886f7051a0a2c06e812b026607dc4ea892708fa0c743b587e48823140c08241878a4a04dc100815f1442157c29f84110a8e13640c3845580b606143e5441182be04dc292855f08721044594849308c51046292855f087204dc100815f0382115437b841088ab288429f81371322284c48982050de61ce422a840f0e6d14fe0af805b0fd5105646c8439092e08040dd841188c603be07784d903f1057e09b8a2109fe140c292815f16e105ee0d9828a82bf080409b8a210a0613fc1ac834d0a4a157c4c883ab0752057c07480f101e60a744f0847d0aa20c6c161876b1221057e10081c1026e057c29f81f882bf04dc0e08201144214942af854709b2057c512844502f600640fb415f826e14942af815f02ea05f42228b5e82bf080409b854709b214942af8a21036606dc0af817b030f1114512415f942628842818105132204dc2a882010a8e13641d5829d075213fc1ac834d0a4a157c0af8059009611f418d82c30ed60c6c46188af030e202a11ec05902f5080609b820107520eac3dd8a2109fe0d641a685250abe264411e84790dee23640db849709361274376854709ca0fcc16184150e021c0c38286ff0dfa019420844158e22105438746f7826e2c7a11ec13704020ea41d587bb144213ac4c88a13047a0a2c0d986fb14be1bdc38484150e151bde11489988ddf15dc2f0423d84020ea41d58a2109d6284c377823d0dee04dc3a846ef826e08041d483ab13221d5c4c18728847b26445108503026e08041d484eb14261bbc47a8229047a1bca47ac55111e9297e3ab8983882a1d4a377c7190e521c9c3778725046629d246cc1370515233606c8a768f77054c02d81370fd11bde37b840f0ddd1d463938755082a1d4237bc40f0df21bcc37b836d165915465948430882b02342f34201826e28841a685250abe26442a8854b00d6297a09bcb91082a04dc1438a13049a093c51085250abe016c10088d30cea2e6c3e3815502ae1eec46687de840312c41008229032e1bea466c43907e22892100c8d904022332399c05113051056126824f142612c409b8287082a1ccc26bc8cd11a607540e981d111ca208c5a8888080d70eac26b806b06652e1e2bd89658b0a035a399c24f1426065c38344159426093438c4137826e2e2c5ca8b91049a284c38c841512ca1ed220ac6f301ca08f4446413797160934509871917162e445c38a21069a29dc127824d06ba284c5c9828f173204dc0648b890e6e1cd43228733061e10525ccc85b03a22102497c92f07492e261d5834d16f203f41e98b88922f22fc46c815502ae225c48b891f0fd52e4e0dc828e97172e445c38a21069a09341ae8a1317320a3c5ce88fb04062e2c5c988ac973b080442d4b99970e28842818a13020a2e74456820317312e76102820111512e6e222814a973323ec10288a8972f04044544b898756149451284d7171215125cacb91049e093450986fb0e0e08a442d4a7586da103c53a83be972704c40644b9193221ab24ccc71113321c3a5c7c05116da015a5c5cb8b047e2e3611a871897171904114864497130d3419983ef144908761b3821c970f284c12684b110a12e161d5845909ae15125c1c3030779) (ReplayFast.packedGroup 6 0x2fca5fcc22f0ac52d2e0cf8b4a978f13d41308bc697ef00c40834bf5935214ac57543fd8a92145428b83fd14f502ce050823501652fce11689c8953717f454d4bf1874e17f458f4bef89a60f9428a4bed90ba2eec4294ae189f2158255acab5067627d41bc8ae096ff204442f81df10a52d961c183ca968300240028040882b2dfc20a82c4949b08b45a04a1f86e6287a517c03716c926c606c8a2e932f26c458c489592e6228c03f8293149a035a413c82703b6075c4744827905e074441346ef912a20d40eb88ec819b01e4066407192061bbc03843bb86da10341dd89970a192fae00a83eb01f52f5e192832101352d7e25681c8947b0eac5c28a3d0a8929160fa8b5e8fa3294c04687bd8ba2163406b43418fa21ef2158c341068a0ac2444c37d14890b762df89d305b9202e27d84f707ba26845eb47e789ce202c270411790f2222408b886c8fa31f9c0ad87d09587261c55349ed8a4a27b2223c4470295240e18283c085b70b2c17b806505b615b62b68a50913720ec48181db11352a5603c809493cb098c54a456384be27921a1c5050ac50b7616e82db06862b0a59fc4f915e1108e0d88a4f166d106e211841b13f10cae1b1832a96330d9459f444988922c62159c37305652e3e1908b8e959b0dd456644d7839e135a55bc365156d02c61b480b0855f0bc41574be786f62f9a5f4c4ad09cd2f9e266899e97cb12f43a94be3826606fa5f0c521044a272257fc17915fe05ca5efc4fb0a352f762ea83c097b7106c28d4bd9896a263a2f1c22b04f912fe2f184be889f113c29b41e989fa07e428a851707d60d3c1c2822103d228525ebc41f0a290d6e01f842b070e0d6c0634bd5814a1bca5e9c2450c8924ee49d853697a312dc2864bcf8a0a099c2b048d9881a2362534c40f14d12f36043831e979727d419d837912b522e645c855c97930f540e54bc793962f165df8278834f069c13d4bc3828607a409e4a7d881a29f254dc335153627d2582cb050b552f0622e8252977f16945dec58501a103c6078848e977709d442441ad881e06b42474bb988fa158a1f7c39b0ab90fb61f783ed06652ede0698a3b0a6d2e4625a833895e72bcc2ff45c9954a17242304af38bba177a530c27b14c2034a2fac26f10a9178e2f185f49333040c08088448c272db402c42e7886e11e418a839907360b9c1ac855a8b1316242c685bb0c26266256ac2f115e529361658ad505a125465c8895104f1252e1d2894b059918065268600976b09cc5d9c25510c125e619a897913e90b3e29b8391059d2e8e1498ba2976306b413f4ad795ae034a5b5c5770ba10d2e1c3803f01d20d2c45b81fd12a62daa5d7c2690ab92eb60528949807e25225d5c31514d92ea61bf831107692e9e22482cc8b8b0bdc2e2497386ee25ca5d2c37f05420c441624569860e06842b44ba380fe1daa5d0c37716da2c7a5cfc3ef07ca0b0a5cec5a704f92cee2058140886f11e418a8b3b086e0ed25ccc9e10ab52036238880c972b14142ad4b93806e1e222cbc0890b2d2e46277822f0a1d2e2e25b8534971314945ae4b0987a6116c515c15102ed006e00d83ce87ef0f4458442a582160a9420282ec8193261406442b986ce28aa012c02500cd0a5e0d9829080470aec15c814500460fda00bc299052e256c00b83e902892df614a864c96ef00dc3c74b65808e1e3a077c0ef052d2d864d6855096bf007c07d4b5b80fe2d4607481fc847b08f40fc404b8096019a5a3c07b039502de20680b6967323bc596c95b1145040e0818105005e261a58fc37712e62a6c3b5429b857617f414d445188a206a43e945f78bee274c3024b1980aa0542581c9d3156502de0d080b6952303a459c4a3585722a422bfc5ed0afd11861b38a34887b0fbc21e846095ff0fc407d4afd887e118257cc1b705212b961a6834f043d2b6e1e983db09c114be255852f07a62c0a549c2671525137e1e983db09bd029e10d8223014e072a013c13f004e0512107caad041d2ad61f683ef06752ab61ea83db08c10fe60328b64879f0fd407d420f87da137a0e1c20d041e070c1fc83ce953f14942a541bb82ea14a40dd4a75836e0a2a533c2670515297e20584eb0a19296e3f180e915ca010a519c4ef15fd278e1fa84e0804f009c08546f78dee1ac22b4c47113c615a42464a1d833e13b4384c46f04c61c224f1c47116c92756521827a9377000c002806693332bf429b4539889a14e23afc45108a61d7a2e1c0e90279159e1a68af8855b26ec15643cf8ace0f3a2abc5570b862d921d8c1fd03ee12b40e6438d8762274c1a4838d1565260e0508a3292c70dd452d495586ea2ad20bdc24b02f5181627a86048417077c10548d582aa2352496c6910a9e2d1a493c37514cd02d61ba80b4915f093445749138a4227421aec02f06b924461c08a1691eb0da456d476b86ee1daa466c383119923be0fa8b5091cf0ea45564455814a115246cc3bb0612176c2f684909187036430148b98a0613fc4fc89e10abd0cbe052803f065d22de0fe81f7095a137a457c4cf0a8d165e25e8596914b26fc4c748a386ee0e9c199489384960a42445c4f908f51f960dc842902851f7e28287e48f8f1f3c3ef81570f8d220e22e82510a8d185e1c48a72827304e430b480b86f60cd23f2c0a506bd1f8e07481b302891f7626787d98712285a3e1c1670a8d))) (q (q (ReplayFast.packedGroup 6 0x97446a8505144e0294292827304aa14b41cf83b70712029c4c980c7130e0f7410584d117c9082e105851894b714ac12e8505144e029425a8a5b07121464063820b8276082a52dc4b90a5609742828a270a4a0e6c4af8b22944f02945a3821e92bf0df44bc4887884a257a3e4c95f07ea1f9a28ec5250d5d0e8e1bd84f907460e6c1db84031859106e2928bb486ab14ac296839f076e02941c4899d08362fd42128b450a39072e19281ca86a70d4c1aa821e81530aec054448580121212191c323162d04fe09f81130dd91efe0968984858b0fa4162401980322f5a3dbc7b70f7e05543e447b782ae056c3db483392b615b41994141836a2ce40a04817950a09be1b28a26837b06f428d420b910e082c40b81dd1065019e005800d00cd06f627e84f904dd025e03d809682d305a40de48cf88fa2bb244fc363155502ce1ba80b290fb029460e486f86ee2fc2436c4f9189121ae1b48bcc80ab01545d341c3868a070a2b4c1b314b50e36276838c804701942b440178046005a307c3a916b90e461d38ba082530f441ec84fb083a22742734125860a01c2090c12107260e445db412185a62b5c2dd83950c1e14da08bc5ab0bba2cda03ec1e700fa2562089c1210226045c08a811b10f904860948121023a049444f412990da21ac094886e8227043c08988ce8f4b10fc02f46bb8f4e1eac0ea87a48d6f1aec35b84b70d71317e0d2827a92a703a44a943c787520f1c564838301b531761a68a02869313bc050834897bb0ccc0fa83349557021c55542dd85ba2f722d9c4290b65316e0438a4c86df09941b74c59845a097c4be4c5788d62f3a216c76b11de228a20bc385085903261c484fd13ba032420b899e8233049c08c88a098ab13e45d74c53897a2712628c38114c9165e1b48596987713545f54c1986da3062548c24b15212fae1be8c3a827704ec5f54c4f80fe2772626c39f073a0d7a625c3ab066531261c08512819712b45af80cb014d2f461b2840d17a130d648e817296d30efc19f8aa286df0dbc5b44a69823a22822fbc5f714d12cce09e8b33028910be085842e8b4f067c61a45638b4e158a623c38114e5010601485fd008124be042892e919f04444674c1b8992306a622c0db135d2d2e1868b4a897f120c47143e387c612fa621c2470f3131061c085f189fa17c25a5c263169515fe4b1857f035d30fe00280fc985f30bc4814c3d920624f649e80d69877024419c4c39870217c261bc27301b530d65168554986711bc560442798661452161c38114460c5c21389b5074e14541ac82c2941f0dcc5074b21853202a406143f396f22d3a164ca95000a0332161c2c305920fcc5904ac392d62b0a156c365052a0bc414f82ac94c708b45314b6b810e00dc58c8b6b00e930ce5368973114630c60108a34985f24f406946ff8442165609a86fe882f02944ba822081930294064435789f6105c28d41cd87560c8416a84cd141214544c483e900420d5c27d84f7152a0f7453d859481f304c40e681fd000e03e209cc13903f1210e3c687011085128626784a095a7004c5694b1b87560dec2668a008943128414848a784ce088a44ec37b0a35106e27c83850836146a090c8a702422272570c4f915c22c6c2ae4bf589f22fd423d4c2d8bde144a157c295055d30ae1db870302060e7c575429980420a622bac0750aea09da5cfc36f1305101e0828703080e1582281c1050e06140c501430180720c02252cb9f094930a606d8602934b0eac29289a4984f0c5c53642d9833a019414f82d8984b1344611c4c313c110de21b847907362baa50fc19d08e60b6a2cac5950a8928561be8332826704cc50a45e38f6a054c02d42b18356178a13ec037048a0c34206827d0b4e16d44ff82b1143d30861c284fd08592b5656a8b18983f093c5ae451d89fa0e244ce851d0a2d3076282822293ef13e44fb459d8b3a295260dc5271589306625b8aaa95ab171c2df8ad4950f2a1c29b4c1781a60e545aa4a9d8b960e5454e45878b0e035a008c011008630560048058955f0be45574a3b9476263a047c38307520ed426682d51412023c51a85149827030c2b382c108f52cf61b884b71679304627d84f712512fa626a8888949f177c1218a4e973b110c1664a4593fe2e722bac5750b550b261c282c88adb0fd452243ef89f20fbc4a642d9859615b416c4be589fa0e244ce851707ce2fa24cbc241010e00ec4cb45af8b5e0efa497c4bb047e0ae20a7c14f087e24ba0d7c40f035d25f64ec89ce809b013402c48b392fa22ca5dcc681052a1a120e5c32303952d864be868a916722cc346497d92fa2c8e5f286e692fb12e425d86d691ab097c34848bd93f22ee2459c4b70d091f7e1db87de912312dc25c868490f702941344431886610c427e897c90e721cc45e88d5116521ce43d889102ae21ca47bc52516c1221e414888711ed0c061808ab7852a2ada22cc4591645303e27e821e981b029410f4c0b84ca23ea604c9dd1262004c04d4c07813220d21fec3810752093445784cf17de0ff2602c015008111fe1fd847f07a610c2601c389014a13f41d98b2f01b211544d88b6508f624c44ba8397056e0f9c5a28221026a10ca600c09b018d22b61278a748f071e0c08188ac97ff23ec14088d297fb089413c4bfb89da2792558c36d15612c16582827a971309445c44bf38a42) (ReplayFast.packedGroup 6 0x1e8c0ab87a8801b2c4c0068bc883b320843d58157123e20da0a5c54d07aa2d1a0a4c14b02920f4c61f41a9903e20743d181d511c220820c5c24f02b7016c3d6414f849a19f2072c14f10ce086c25980e4829f13f428a851b09660d3c60740e589fa266c1114057849e093402b86fb01ca053c1438283049e09342b2891681cb0394127814f031606a42b288c502b621d20d4c15502ae22620c5c14f01ca015c0bf824f12f615042a1824d0eea1ddc4638733156a206c14e88c106521c8a0a7c0e5049e210c3e0897b02aa1f2a072c0e5049a0a0c143814f122d039607282870316051414381a90ef2093c3bd81d90fad062e14381a9029e21dc0e388b50316238a0ecc96d0bd5071e21c849312ed053e0d4853d0a860a1c127814e83530a1c0d487d682b31f4c3dc81590f8906a60d48287110222d40ac88108353093c2b241a3904e0e3c40c4057850e09340d181d703b6015c06b85850bae177c3568b1b14122f9c26686ab038e06a40ec4057834601fc0ed83b903ae0eac143824f049a03741be89f50a76150402b87811086213a02bc07f13ea00345c78b6d12b2015c0e8831d009e055c0ad877283b7076c35488cd0c51076e0d1824d015a0734356823f0f02075e12786748347093c33a81a3011a1a9a0d1c1a30d4e1f4435641a3850e039412681a3013202fc0a288cd08521a9c0eb86ab035222020ebc6a9137207743c041a3850e068a072c0e50cc1068e41181e1103215040ad883881cb093433e824f01ca068c33a40e5850e093c26b80e5110107461eb81d1103e075c46441d183b6074440e43d790f20f5c40a400d801a001c02b44d78dda220426b88d3109e25d444d414f8ef21dec0a747338a7a093c3994781850e093c3bf888d11a61e040aa88ff1176150c29e814e812b02fc00980949137077408e88e480fb072c03e41e1913607840ee81df1031078641781e111190fae1f5854c91ff23fc0ad888c91c30fd4589487d850e093c0cb84d690cf04bc505485f8712267a03ec07d0749213e41184d703b6077c44084b311c9210e3e0815b0fe920f61e88ab88bfb29b41d3837706420ecc2fe804317520aec3b580cb152a26f2408c867050e23821f8c8f104960a321f3c26710f90b1e62e8a7683a700d41188842818b031405183b0803f074c00f8a0512ea0b1a00fc01f03a7214c42781d103aa074c42f883d0ada2042163c853107a076c40840fb87ce0b1a00fc01f16fe256400383f0803f007c5a383d501f523d60d9866091e7012454948f189f201242ae48eb809226b2468c04918a9232e0e48b5f095e29ba04dc01f0c06026c0f7829085a70c1c22682d2877b0c141de808d127922ae1288b5a8fa71edc3e945bd8b1616f456380d2912f09ec2d185ab13a617745b4488f833a098c5168aa4910f2b0c11048858502017243fc099012e07e243bc28300b907660ec88771196074443f487783ba075443b47cd8f9a07543ea41d991a221e40ec88c8909b0e1427c8a8c9063228c49b89728ac708b452689ff0ac5201e4a08b188fcf0e2453843f183d60f3a1e4c4c1079105b61f8816d0a990b4e1c98395150e0b4a3e4c4dd13e91d4e426828311ad161e5ff889703a223c2162c2c5086914ae295852d13c22d0a2b8c8d7100e0604455451d80062b421c7c88d03a6221216bc56d0f91032e0028aba8173278c596404981720124350406f810a00dc2c3404981961aac02487e700920e6c16b82e714461bbc33e80850d221a8c35280a1141e00dc032857100dd0b5e28e86a8815f0dec47540498a3a19f43a986ad010a08fc35483750736288c17386a30d4a00dc1d782f9053e0124057838f072615e41a485bf0d22315c16b47538c520e6c447451d8a3a19f441888870ea51f9e29587e70c511d4e33e851d0ea61a9c04287bd11e91d4e28f8a3f0ea6227625e808d13711d4e29587530fce1932443c4f90a5626a444e40cb819619f22c0c0dd1025032e44386a911e616041cd89b1129a1bbc3148691010a089c065882985061c2a065c581019620a2479c0b90d4123ae19984d10a25221e28e851f061e221c1e0458181721a8433e851d073620c42c0888f93621aa22c0c51f0d5a12e429a86110c1a16042f28629010a2b32443c5d7137e221a418c51f1061221e2268536906328fc35647e79352222a3a8c36d09722bcc51946ef84ce1c2a244c23f011212ec416441b8912267a1f4c3ed09460cce1f483e70665045e08b89ea8417275429b40b98cfa149413982550416106c58b80b901b5156627c8381122212261f3851a884b23b447c83a383a620d2065c4f90a5614b41cf83b701320dec4c484d107ba146c3a88b44817313e41cf83b70712032c1d180b914de11ec5a283e713f10e8e295855906aa072427c852d0a4a0e6c3ec847b07ce1f9c44386ee81970e8c41880cb1216077c47940cb8a5614b41cf83b7071223cc0ed81d3111e23ac1fa81c9019602944c383dc87470e2427c852b0a5a14941cf83b7168e02fc05c8a2711d623cc626822503aa0744485888f0ada23bc1fa8425167e139c1ee89050e6e0e8c4c38909028612240b38906962f1ab42928ad784e6095411d88f8841709cc105852517652aae1bb8978841709cc10580da94b708e4414420b91aa141412e851d0a4a09cc12a852b0736289c52d820b12be138c48a420b8a56)) (q (ReplayFast.packedGroup 6 0x98c0a48bbf04f50bf6542831e84b709745514205811a0812106c36918b50536130814d0c7108161128bc6840311bc13185210b4d07b60cf82631609053604383690419052623782630b4d045e12f8116825b14942ad83a9173212542d8401980321ab207bc2950d8101ee50184571449006e11b82250cbd006600c807b0bd20124575847508f213e41db8327003626d423d8a6f0712029409683230639006e27c827300922bac23b847508f223c459f83b710f611ec24d8493083e26d45378389025a0c8c07b825506be006c24282a6822b002c0518aa6803705d400d817881ef096c07b8149022a05341a0414982ea21cc08a407b80320ebc0c9814900922bac235843705861894316807b0c5d05260c983270132021c139804915d610dc1c082c312222bbc25a840b0932239c0a4825514b5079632f89970d25064e1c08a8082ef038c42d4057864e015a03ec07d0c5221ac2098aa90d5105664e083be81b708ac31e407d86c60da4319401980321aaa03dc08d15a9006619380db00f60e2427c83b704e6056402488f10ab6079447383a9032609a443d899d10be23ac26089a1119e111421c8443153e094c03e822117c606f41928205026a04bc063801902ed07960d884f904e60564478832704aa09a443d899d17ca08845f188d6837b0adc561419384020ea4265854482b3244426284f90712146c2ac87dd04e6064c0ac86ae832713e42b08aeb06aa09a20acc4f902b20974220855c82b306c4235815880f71aac354836301b60e2413983bf0bb617b4070819303620c3c03d899115da11ac247840b037901ee193838d13ba302403d899304ba045a0c9c1b1071213e4139811704ba23544c980a513ba07b40f282230a322f8c42440ff84560894378407380ca0bf40c98073091e03fc0198b3a871b0d8c1df85e10b5a0a7c1c643df820229521c6c6990cf6227434e40db875e0e34328838d070209cc06d895707de253412e839b15d611ac0ce863902b3056413d438d84e60c9c04380db07190ebe31486a9010e09cc07183271026227c0af84b5142e0e1455e8b770d450be6043836905f2273a1c6c813013221840f98910871708ac5d8420b84be0a7c5df820a86930da4043856284ff08e413f42f98bb227fc5268690853f067c12f827a82b311342d285a9137e17b429c815909150836116857d1499082e0cf844d0415070e12f8696816701941d7837516ae0be414f85790b7e0e2c1a44081939e17644ff85e50baa274c2cc84ed06ea09940508235124a2e7c49380b3156608341c684a707be020429181c28a23036c1e245018af215ec4e9858501a22b2a26bc0d90519131e1c484cf148d12ce280821e88d303a45488b7b02e910b630f85dd12050fce2c480d487d7000c60a43d786220f2a1e7c1b711e6092c533431b89f2080418d43a3889a0c1c09041839562060c560438f937e161460b43798a5622e21b0c1f310bd077e46b8285121902de18680b6821f23e441a810f03be256448a433b814a0e2449884fd13ba11ec28b89750dfd0cd61c48519018e1654111429d84420a74005810686530694530431d97ca221a064c99d08520e241ab80c8861707b428c42b181c2313a156c04915d50aae11d827e853b0e241ab8af104090866080822b04320ac2114c199112d086e11284228433168c2d585990bba29541df42178db21a5c3428be10dad081e57d85aa840b041c4c28003180107860ce827e82670934267899b026507760698395089d0766130897c83ab1a5c4c18684826713f45398b25099e22bc28a828b04460e145f7813282b312d4205886c823b056408e41a982fa05cc1f68afc8317092c5b1416d842e0864561415992b62f72093cb7915b904765bc8833079e2f2a089c9a1140104260848112822b0424376410f874623b2084c115023a042409188d3021e22a2091c11114d104564468881024e04543c8810910e1047e08e888d1102049c3c8411d823e1e6408e8796823f048c08f415796fa19220a5c3ab0a4e131c2a441498e420ab438f412d87120d5c4d0880b14dd03d63db815880af02645ac400d849a003433e88cd00ae1a9c1de86a8801b0934006867c81cb00543828b4f0a2900360068057049a0264072864d011a062a072c227010a20ba02bc00d049e093402b8a1b10ee10b4072837d06f203d439586570eb604b43a740f5849a093c02b80e506f20df41b08a1b085a0b5400682830cfa03d43278147810a2e1c4c140f581ea194c3a6812d844e028418540f589ea07fc2348a1b0452177c47488fd11f6176410382050bca2cac454850f0a22192407a84b505561e72072c3ab14360fcc625400d849e093402b8a1b0506003407288ef029604b46258ae50e0d04b6127805701ca23bc1f58515029e00340a340e5849e0034383824f001a053c126805714360a0c072812d028f1c3c3e88714825b0eac096833509662b92096c3ab067503d600a812d01e900360a7800d049a093c02b82870292065c45a400d82da093402b800d0a82247c3fc81df0fc100360a38057050e093c126887d096600343e381df0faa055c3f9416d828e015c143824f03ba06a4477816d00b61f1c3e681570fb607543f941a980ae0a1c127824d0352055c0f0882b104a1ea40ea88e103b107862a0891f0d750776126824f00ae052c00687ac83b7) (ReplayFast.packedGroup 6 0x107c28942198d0e1a6436e8be10dbd082631d868f026a1a7a095c4d50255070634e81d90c71011631980450dbd006e0e0801b04f2168c2d585990bba0efc1b58209109a130c26883dc84131a4c1ef8664838319ec10c865c81ff0dec34c866901fe286408085a30b3208240e08c2513ed0b3e4fc8bae85631a2437286e317c21cda10bc27311a1082e36e86870c660214105412b933604aa073c6970d0a085c15688f108f2097407386c683871b4c0e1819f04f616ac2ee8b370da101061908040853b16144df89a301a509fe12e89c684df240c12b8c3d0bae0a4c03f89bf17b20ce2135c903187a30bc12b85d700fe0e5414989bf172214d212bc903185e175c1c985b9124104ae26a809118762b9c095851484931cdc1d1873a846f316408b8650845704ac28c422993b2240a106c37b120630f42eb807f0b0a16e44df80d307260e544908293067212d426a85350e5e021432d4207890601944064205978a272c13c8347067e295a073c0e717f906ee130822d17e627bc3b6414d86420fb44ae40e785e6081a068c3030782175c2c285b9137e14e425a844d0a6e0b3c06882930bf5038e11683ac81bf0dec2668a1681b713f44c5401980321ab203ec9d3154500ee22e860f036a06ea00cc0e300760ebc03e801901b6037c53c808d043e1a8a06fc0db064e037c073808d18a6087c16186c281cf023413f869c81b70c9c06d8a7911ce0ea43408bb905de0c541b28683161a12d457a40db864e1a3406d867b01bf31045f280e681b7271410684b51422197200cc07d075e00ec071801904e6036c42f84b501be0ac44dc40df81b6217c25a84fd136a09cc06f8661014a11140a641e58cfa078e44e86ae81bf13f41c4842917aa14642568b4701bd036e37b80db0d52276c11b822b0cf5053634386bd011a08dc1b281e281cf0e241ab80a509fa0a7206dc0db0cbe081432e40db84e62bc450884b501c2159c03f89b90d0e0c7434c82250be901f61d7803b01c6006403e80e707120d5c26780da81cf0b0c0738c4110be267425a840b029a19bc18086c2829b263c30885cf04de1a8a073c27304d61bdc07388fb04561a42073c0e70d5d044e61c8a1109d612d44db40e78d220be4330407d8076039c27e87e7075e01f4357826304521aa203ec0e30076039c139801900fa1982073c0190dee09cc13580e301ce1abc3488af70cc208ac47d40e780321bdc1d780e70cc206ac10688970d31039e1398531003209ac37b80e110ba095c0a9803b10aa0ebc0e780ad01c6121c086842901d2218c41f83e101ce163c2c8859f0b4209241e684f506ca250c35440df81c2277206dc3a9141a044a03ec0a509fa0e242148bd5061603844ef405781c22fb2022c6dd17e61a6201dc0e3007618a41398c4501be015c57b885b0482198201dc6290032038c06d86b109fa053401d838105862b3c0f2403b86d2021c03e8045096a2a3c3518661007609042d7414d810e038c06d84fd188201f425a8a8f0d520bfc35140db81c6006435786b1029a189c06d82f98b6627120a6c6af00321ac4071830d05f22fcc25a8735058628440a641e583ca18e440b862c83cb21ac2e5860d131e1b0c4cb866e808b09cc06f83270dba18cc3348087064a090440784b502be2a3c35e804500761e320a6c1e501b705344fd8bf301b507960f28626863b098434c40ff81fe1bd411b871a861b298c43585cb0c1a263c39d427f897a28ec06b421f900e035a106c521063904d611c8b3481c7006413983e301c60ecc1c0821f041a09b41a086e50e4e081409a8736841b0f8c10680e2843f0f8c071801904fe1ac41c6867c826b13f4052885f133a087c11184c103962d1c1aa8135018d09fe10681b10885083661b89ae83db11bc47140e383da00640718761124617842d6826313d507b63aa80e381c600640cf81ed04c611040a4808d0e4907b63ad89230bae1614395808d01ad038e35489230baa274c07183e303da279427587e683db1aa40cf80e306c60f8c1c48019160a248c2f0830f033e176c2f68577099e097c39e84fd0a32102c2478191125506fe27e8c0c834f13f4052833481c7006407181a7037e0d8c0f6863a837f06fc32c41a781c600641f7819f0dbe248c2f0868f0b5a09fa071c01901c6083432b40e3839e0f8c2988019010e1ac407189230baa274c131846f13ca155427984f10a460c8a071c0190d62069c0718734837f0e3432140e384e6038c10683e3033a0c340ce8273037e0e2c37c430d899e25c43a5830d16d5083632789230bc216b413189c2834f00640d383490cad069e0ff83e3003208340d3429f8c0a265414f420d833e0832222c1c10de50d0613984cf188e1cdc13586f70dca24341288675034a0d02221c273188e1f9c13586f709d61ac413d890d0b4609444e98553065111061b18b0486830ea41a0826104a209ec2a485a30a3e185221bc2950d450e2e1208846834f193c32289230bc216b42eb85850baa274c1c5865704c208144e881a70c8218fc31e80d1099e22aa0ecc22d03b10f8e35583e30d5d0fbe043814887c708041d7c0190d610ca61948674871b02340a4435586be261c5fb434184c219d413d83290b460e5430a420d84c208341168a44864b1ca454e886a8647248c2eb841306c626e41f1832c863f19bc115869c863b08ac4e44149833e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b241778a7905ce1a8c16c86a4816702cc06380df01fe0ea41398a3904ba18a428886ab03861a8a07fc0df0472067405f86a7018e14941d4827301fe12d44f6854502d2234a07fc0df06ce044c07f40b3818e038c13980b30a0a19f41e38c1b025902ce17380c714f214941d480e301be02cc5c48675034a081411c827704ba28842af834d1592127402d87ce847308bc5e94205817e1a9c2d185a50b7e161406b80d3010e0e4c324864b00ca2aba059c6410e321c7c05987208227044c06f411586ce12dc17e40c7818e1aba073c0df010e091410240c7818e039a039c47100e5039e07386ae8227021c122811281cf1ac40738115046f0e8c355418183621aaa08ac0df096e0b9c0ce829d0ade1a940328a5081ff1914277822f01fd044e4d98347057103fe300850e81cf02fc35340e381be02fc3e886a6817f039c05f80e309b619f2073c0df01ce13b411d80bf01fe08dc08940ff81be039c276823b046e037c073823b06ee0e9c3558bab076a1a9417786a306e2225425a8b110bf203fc2ff40e781be08ec1bb83a7022a02fc073811394f21aaa073c0e717561aaa073c0e3017e0ddc1d3827304720ed4177811301ce14940c0423986320f1a089c0df04760ddc1d388d5076a0bbc0ce8112846f067c384422d89da0b2c23682f50a022dd41a2893f15be2ef42e0422b95a621ba114c377074e2db402c80cb072100e601b80390c7908960be8b60843713f420d42198a0a229a10bca4f01bd083627b83c882c7058c3d2420b93ae037a00ec01d146908262ef80de8033142400c40f981f207220ecc7850f0507561548a2e838706c413e41c185e22cf20bec509116502fe05f860282eb1e7c3d7806d0f0d013e1d3837702fa05d40278612817f1abc06380bf0d6106f6028861283572de40b940c7911e037a05fc0bf018e29b41778c2705ce1b3416c86c28303309c1738377074e0ecc19087df172a11dc153800300122c7c066894a817f031c6138377074e037c05f80e31112024425a8a9b03022a0c12e86a30d220dc4117895083030ddc1d387c906f102fe0638c2714da037c071827306420ddc0c081bb05de0b9c1d38069017e19ec0ce825f022502fe0638c2714da037c071827306420ddc0c081bb0a1212e40d5807f017e2a843cc88050b4a01b415541ab874e1dac4b9895f12b612b40d1418180920b9c1d98505014a2e5412a8ac300d212742b840c78d560e8c0d58c37074602945368377018e06020ddc22f047619ea063c0910ed6031c15d886e8357037c1d383770d3a08bc08a418181be0ddc1d3868d047604520a4c8d504f104de50e80de8227044c13b413580ca1b2a08bc46b05d5045618389f1022716942d580ff8b0a16f456c80d681bf0064356408f85f611cc16e404585962aba00dc505140611dc23a8525170a269454589e1147a2b145e040198032006c1d98381008a023c3538321074e29b40958a23062a109c06f84fd014a26740de822106ae04544ac40df81be109c26684b514da0bbc1d38a2301fe044c13089c5063e1b0c3378039035615d2089c6930d3a197c01c898f03562c0403a40ff884e133406f8a6d062a098c0898a1f0d99037e536831505de0e9c511812b0702037c073c6c505b21b3a06fc04915d6126457740d194f6183a047c38104e630a462280d1011e13f42f88517096a18c436b8667131e09045218a48811f03441398c29188a023a068c273070229941cd8c290c621b6427c82e715d61574363846b08ea11dc12e82cb142e279c3428239010a25942d280d104ee17c40cc866681a31a5c34282390b4a15ec2e0859b04ee075452a833d03020b7a047c6970c622fcc36b40458036037c022808e815f0b242f740458d56038c02280af10bd011627e80e3014a253c1c08045096a034403f876b018e0ad443740d1954216940a481370d6227cc478404592e6244402240af899a1aba047c01b01be03441d38be901ce02bc04782b0815f0e9c5f484f900922444057855b098611ac23e86c9033a0b6a073c0ff01ce023c34e40e781ce080434f40ff81ce0e8c047829f0dd5039e1d38be9042d038e1398c2881a3006c06f8273074e314200dc01b01a22c6c06fc0190d4d034600d80190d4e1aac50480df008b01fc0a486b08037006400d804504e603845da404581b61a9a00dc0190382034402280e301ce1a4400d80ff0d1a1bac1128261045103fe00d838901fe2f8435840ff84de1a3a00dcb3f055a23c423a847704ba006a071c6d104322cfc15688f104ba03fa068c1c1003201140e180e30712045c39b80d10d39045e0718117044a108c3554117822e1a22071c27301c21a1c34c822510b5011609a80e3008a0764105869d03761a7a0ecc20b041207643128be10c71082e1bd820a808b0dec022820b89f20ab450b82f3184504d634286310d2e04d436840e38416038c39b86270cf608e421140e381c618d410d862481c708b40718423010a1a22105c6db04161a620e0c27301c2006411b81c10456083436b86970da210b4489420d8bd21b620e0c20d0a9e01140e081bb83760dec2a7826f008906ee31881bb0d2d083612482cf131a0832167c4d506f609cc02284f905e6292c16742498c621a5c62c86d0846f09cc0708019046e070c115c38909aa024461d80c30ace08aa11bc6a9046e0922179c37b09a2) (ReplayFast.packedGroup 6 0x7ce228867483e3045435541218d4e048403941ef8ebe1eca0b1c86b010e1ef2059c4fd0a2e12d419280b282ab2c1c2b585148243135421341158586017e1dc807302aa015c02f8603001a230c1258763022a18dc090867882ab0ee4039805700be0226301824b074e056c143867500b61f843e087d703de0554421808902c61f2a0f7ca6d096a142c451897318621fc202fc05f0d5907b6177836715c60c541128169161a1b3202fc05700be0ee403981e181b2077e1258b808113016c3fc405f80ae017c126824f07520034274809900b61a9c1e282ef029e0224529821d0b9a0e4c2dd815705a102260a7823f01121e9a02fc057077201cc125805b0d4e017c02b83b900e6092c33a86550496016c04387ad0f6a07cc0f782870ff21f043f087d70a16055442187f10f960f9458e405f896e017c33a41cd80321ae20e1c5830b6e035c5d185c480bf114c3fc87f509be017a037c71d0e7e08fc037412188a62d54090861105de162c53680d7010e1a9a0dec6d70d861b341b382ae81570064359402b805602aa0ddc4b7064906d600c8766801300245984043882e010a03dc45f00f506c625489e2835b10042a8402f88021bf4018802f08610476223855e81830ddc08e40bd818202f41af405589862622029c05500a506ae1db813d16660d744b5412982521452007c00f044106961bf83d6833f019435a419d88ae268207bc0f70da9066621b86a6830310fc224805380a605420bbc1950922103c47a41698d860a5436b403980721a8a0b2c44912dd056e0f881ef1795035623085d10b96163430680d5072a2e2a06fc44d01bd051e0ef886080e71aa40398153028e05940ad814f13d1056e46681690d4e0264046815a82d3054c301805b001a1fa20adc15302b505960a9805b04b21fa20a3c07302a6016c12987e88227054c129409d83562bfa042c321037901ce039809d00ae19f433a824f015a02140898675049e1ab411f88f8826f06840f64113839a301a04ec07300ae027435440e181c21d5a04ec09d02261a340a382c3015a1a0401b81370d4e0526043821e8227027408986eb010a0e040b286e302920c1c06b858302d21b3418882a1127210543f741698b7e0c1c23683f8829302140a44165810a0b0c0a4c0ad0d86087c01b81370d4d044e04e86b1046e14842cb86a7074e02b4511822b0452044c5c98676822702b429085970d4e0e9c5118229045602143d681b70a42165c35383a71446044c5978c410ada047c33041138d46044c348412d88de11cc396409d825a1a2c346868f029202743534149874e05245118146829302b40a48680828f0e8c344412d810a051c37386eb047e04b4353893302ca288c3718ba9045a1b320b2c0ad0d8600dc1158798828f021405681470132138c112883a828f0e9c07081651446051a0b2c0ad0d82052601b8136828f0e8c3704137845608a43c4412d89da24ba08ac5210ec9044e1b9814681ff00643a040e18972021455085f90af62b32039c07301c21aa2073c47305ee01942ab40e18c52233402b407380e61c4403980190e1a188c06c8b8081bf0c1c16983f2816700643a3407380e61aa405986288193006438e40b380ae1ac435780c70d5a115403f81150165031e06c80c9180501ce35480570c52036413886b1125a01cc063869b0cf6232c147828d032a05942c340c78d6201cc49682710cfa036435780c7036e0a3a039c92d01be01cc34640df9452230c448407380e61aba063c0c715d21a9c30c84bd1149031e4e6875d034211bc302861d0bda1eea059c8c30d4d01ce25c8a2880af0064350403f8e86006601f8273003202b406f824502ed006e23583428033136407382090bb617b42f085ad0baa274c06f8629007e0064139801b0d562fec0cf8bf90d621a44052850500ae09742b0822308d629f4351838700e603844a24073880a11ac355866106aa2614121840f035a0d44063877c80af006c07382090bc216b44e186aa8037006c07382090bc216b406f803f04e601cc07f854f04da02cc1318675156206d4357825100ad03fe35880ff0a0a044c12e8a2100e61ac407f811304ba006c314899301ce08242f085ad0bae26fc2c280df007e1abc0968c170ce904b613981b503c2038413a8a3717761a9c0f384b71095044e07382090bc216b44f540ff8226037a039c0e700e6198200dc67d01be039c10485e10b5a0aac0c0813701ce08242eb841301be294c07f82730d4e006c096413795ae037a096c0e70962082a07fc0e7041217842d680df03760522073c03f0d51038e41e8026818f0bbc1628966817f148422740b384c6317a039c199042d00fe07180b3018e02fc35380df01fe08bc33e82430cc2039c1b384ed03621a4413189e5169604b430c861d0d4603a420985730b2617b401f8bad00e601fc352832d05262e9207fc0c7026e02ca063c6ab018e29e435180e70706031c5648315017e1a9c07f82ef02d202cc131812c82d3031c44184b501be0dc414a8b0d0d49039e05980bf0d4e18a413180e6825b19d406f832918be0e5458185a281ff038c33e40b38d62038c33e80c701660e0c56482ef0a4a0ea406f819d01fe1aac0898a39014a2e5412e846b025a17cc2d6827a825b06b4247848d0cc2103422586a30a8a152c0f98948822709cc134869111aa08bc47d40ff818e)) (q (ReplayFast.packedGroup 6 0x53e22d8b628293091c0cd88d2828b015c146407180ca0bec0cb807080eb0c1403a40d781d2034c06b839500fe26ac25a811282531074094414180ae08f209fc057076102a614d80a881830e9c060413b80ae2d4209cc01109ad04d602b8a668257004457c405589ee0152090c05708b10476008860e822b015c0fd411380ae07f2087c05703f103fe02b81f681f7015c12c40f78a4e083207ac01113d9037e0a0814281ab015c23440d183fe074a064c1cf021d03164d380c48187015c4a940bf80ae04e201bc037052100fe01f834a808b0044068403b808a00ea05dc4fb14b902ce05681d48137015c0f44095807e22da040c24d098d01f612684a0803f073c00f406f874e2aaa02bc019007e0934350403f8d5e025403786b10032015c01f852101121ab409586a706c6056425a885f00bf2a24348403f803200fc02bc1130d4100fe02f8628806f004401b8759006e00441d18754806f1abc01b809b010200fc03e8057036a2ac4131874280fb00fc01b809b0a420204125807d0e261d74044c453011101f605980ba807f00dc01f803704961944389805f80be273a02bc85f096a079c304825d037d00de04d85210102015c01b885f096a079c4c7807d02b102ce141885f03ce06fa01bc0570102026c05f801901b6191c3a089cf0166227c2ec8385096a16d44ff873f0a2a0c242058037056502fe12580d480fb06fc303833f04ba01f205dc36113b9015e04d82010136148405d824b0186015c38a40bb8e8a026c29080c28137026c037876081370064037809b04961d22040c01900de020405d824b01921aac12580d502561a9c1b18675017e18442ee8b8281ab19d405f86110bba273c31440bb80de02043a480bb0e6204ac3a08363151102ee398836f0c8d020605d808081931d8404dc0570e2d020603780810e921484323874506da056425a809b0d6d0206398806f019206d4040876881931d2429087450187113404440bb849619d405cc6ab00ae1aba055c4d315c1028e1188b9680df006403786a081372fac1498256812b004435440899276177a037c24b00b61ed414382830fae1fac08e817f0f95017e1c785d680af2cdc2eb8585137e0772008c05f00ae01bc1c08011001a255a008c05700be01bc27c8381008a0ecc044804911e22a4c57582830502180c4a68a991222146c2ac86a7072e0bbc25a8b5f081626b427383db09020c44171896906be004404a80c3006604ec55b86bf0d0206840e8409581462a4c05d809b03550046037838100ae017c04488f1050625341cb84f91532012457580450a3626b430189110ab2139c1ed8481062225a417282811526096418d8011035605ac0ba40118012004409d8a2a8113045403780571052017a037c05700de00342f181d680df1ab402b806f1186022427186a7012a011435786ab096e11343fc81711235025612c808980ae0784037c05f00ae01141d9806f064229b43018377074e0a0c04480490aba157c1ac84ff1556032c04a82e1019a0e9204ac0cb06420c645ce83a500f22dbc04a833101f61382044c05700de180c143804504960224102875c811301bc044805680df017c02b80450d4e01bc0248a930132138c11280ab0c4a18e431a808d01bd02ae05586e70d162c9c34d406f80ae092c5c0804500ae1aac125805b08ca0a1c0f9404580be0b9c07a8149008a075c07f806f118603643538ae3017201a42718225019203dc09a8299101102e6022806f11861a9c02f82e7029203645718b6505de0d9c07a81d702fa02e404680ff01aa07b205cc68317722c32037c0ff00be05240248045152603d40eb83b300de052404c80450d4e02e407f805f01ea075c17380c98d16023406440ff808a052402f838109f223c40aa82ac819301a42718225026a1fea05cc05f029201240228a9301ea075c1d9850900de012454982e70d4e01a428484e3013205f405589470c4a02343fd40ab8a12021c0908b8d105901be3018377074e309c042822b050e0a0c1bc83d107aa0ccc55580b9028a032c0828b09027d011602f814900de011417380190d721ad41568b3f08d6198c0cd82da808b017c06480ff184e0b9c00c86b50156070c2df819f008903260a487d1019101be0378149039a0e0453283a904a901be00c8149029e1a9c6138647003201ba0a7c149003219fc31584bb02c5052607a80570227092c33a40f581ea054c12c805f01ea044c0a988cd001a13a40a788850c060b1c24a805b0d4e02645cd808d03b61e82090c0ad064e138c04c84888227044c07ac1930d5a015c07a824d00be0484353814902a60b9c0ad838301b20f2c590805b05de05a422984b7057a1a8a0b4c1690f61056e3178639038218b207ac057049a03d402f414985ce0c9c056850903760522090c12115c503d60a98a6d0c060ddc1d3815b00b60a1c14180f48327064c02f415585062a6424c851a829318e436186e7006e06f208ecb9b023903d60a4855f023a0fa4296846701e9052624a8b9b01e90486511839b00be0c5c1bf8287050615741bc83590842129208ac1df00ad017e0f781150772048430186a7052a01cc02f80570496055402d87ec8243015c06c862903de017c1dc8149024107be3518115877201cc02b805f03e226bc08a824b00b611940f7867483e307c41d18057001a1aba102c05b08ca) (ReplayFast.packedGroup 6 0x23600182670c9e022e008828c803f0274008808d013a019400f808b006a02ac42d8097848e1ce2045c08b003f0194322801f013a04ac03280a5076625341c08096815b08cc32940ab87662a641c0885b0ee21e3c0818047108a0b0408d8864814308cc05040a58c6a18dc119863b0143040430282650bee167430d40898ba62b0200fc09d00ca180c353801f010e00d4409878f02be296200fc6450022007c42d82330c82194c1c08911185603f40f58088813b198404e80030e690276001806510b608c4327408b82020342032c06511ea023c0308065813a026c063809b002202741468271129a0e5c1d9838902062a641cd812b0ab2285c4458aeb135a10cc51881a5182615b4352806501150276356809d01360284353813904ce097422a807f0d5e172435840a18c06026a04ec09b0022023435681590d21026e00186a8812f0e5c4cc408f80220a42046c8f50521022e402880102221ffa044c8451082044442d407787a603b40a7402d821a189c080802c80e7000c039405f80be1d62030c0030df10086190837b0756133416a8a09029615242a38b6f004224a41ce8b0f00ee0182040ca7908ba0304027407d9752011a03ac525076e093c19083ab06fa021454f8181013901a624f804e80bf193c0708724805b066c45089610e0600b445a88e3031a200a026c6a701322c2a01bc2650c4d00a60148c048067184c0d4401b809a053200bc43902f1000e35780170d5a000c33e8a410ea21ac447986908007005c35680010bbe175c1c786750006006c314837d04d5006e34885df0bb227fc2f280a1124e02d420580330fc6006a001c0170d5a177c2eb838f0cea17842bb85d513a6000400181b7026a1ac401b837d01222a0c019818300e900de02b85df0bae0e3c33a81b7026a1ac4558825d05120ee406e4003802e1ab42ef85d513a600043558037000630cc35840378772005c35685df0bb617b42eb838f0cea1aac181844d01ba05dc01b400381220df454180a506420edc282826707ce00a40a98987020e1efc197811309ba000a00dc9630cc1005e357800106f609aa001c3b704ce14143ef83e7150600a420488bd054d000603e808100061a9c1b183bf0bb2179400d8001002e220c26484b5036e117409088ad04e227845018a5f0945005e353801b0002000c04080570772016c3da80dd0fc20c142f387ef00fe01a4189805f046619840dc801706b501a602d86a701de243c14a86770d26065c03487d703721992040c0810036020e50986b08103000c276801b0002015c3538363011e0c14352808100b60fac02588ad02d209743518117057d02063f7831301de0664487407d80fa1a9a001c0030d590006353800100fb000c1b183bf0bae104c3568a530cf901a611987e080031a9c02b801b0bce1a9c03480ad00ae022c04180030d5a1aac3538363077e176c2f685e10aee006c0d080010d62284c348807d03420c3c1df85db0bda04340d7840f0a0623dc458818f024900061878a07081e1034000407d89de05ac00040698d4e015c00d8629010e179a001c08107121a9c044808d003601a400181631371000e034801b01020e241ab83b900fa0034127833b0006232c08280fd0d2102063538089011a0202044c3b9003601a403e867c81030ee4034801b00fa05c2038ca6f1822151a034c6a7077a006c35383b900d201c4056808702aa05c2038c01b00d22bb423586a706c60ee4038888b0fba102c344830f034203c41df407182aa1892034c0690036020413886a7077226e425a8089015a29bc03884f70cfa04c428a805702820a2c59480e5017d022606e814502e10206034801b0d4e01fc043807184e218a433e838900ae133c53588af14e2044c08a828b165213dc0b380f880d3006c3538069015a021c1dc80dd14261a9c4dc881302e212d404d809714d622bc09982111376071c42287fd031e21a2034c6290c2e19f200dc6a703c6006a02fc67300e21a5201fc069040e1b3a00dc01b03ca1a9a00dc6af0d4e0d8c1df85d90bca175c2c2805f00361ab460c84b700fe00fc33a81b701021a442778a7f0a1a1984205813b01d2038a040c6a70d5a0d8c1df85d7026a0204358403f81a60e54044401b80be1a9c1b183bf0bb217940be80b90d5a1aac33a8c19096e01fc00d869109de29fc5e88661007e1a8a00dc6a700be02e435686ab0cea02ac3588267061e1a9c1b183bf0bb617b42eb89bf0b0a035c5c586610a3e006c0d740ab86c60efc2ec85e50bae26fc2ea89d30d5a14cc355405f82fa056c02f87d9111617a405586ab050a06843a9405f82fa05fc35886a706c6017a0bfc6a706c60efc2eb841309fa05fc4da885f096a0664195417f8d621aac29086a706c60efc2ea89d304fe1a9c1b183bf0bae26fc61e807f17b2069a0bec67d00ae0ee406e886082eb099c1f8417181321602040c9bf096e263a03ec08101ba01f20aac4f900ae2bb453584cf14e20fec5948155070a10cc06e829682d70eec54b88d882d30a5412b408f80ca023a0b1c4b5148d056e02b886082b308cc42d40fd90b62144101884481cb015c0fa87c280c70f6441e814080c313ec151403d869a13fc4bc4003942210a40dc802707ea03f4072800302161f92000c1a1024a01d40318061000200f20aacaed12fe14520a9c1c5096503ce02b83d301e6))) (q (q (ReplayFast.packedGroup 6 0x460088a79010203bc31e819b02ae236a008c6210336234c00888df081e1942008c779076615440d684350a0e048c08c837f110200a43cb400f94f62dc2005c6ad0d5200240018a130002177c1d585d513a6002c4568c1f04ba147c55986b08017000c50986b10d56177c2eb85850baa274c2378abf072a034a004c6910022002400280030016003c00b86370dd21b84009822704621a2c336827102f5005e00183a9001e005c11a801b04ca09c447d401b8dca00fc4c08ba90d89005e00183a9001e18ec31a8037034211bc05080b70c4218b40d98015975212fa009cb15050a302a008c009000a000c127805d0a4a0a1400583a901ea047454f84b500221ab411a895511a601b43f0880507d6012a008c44b0a4a0edc31a802d034201ec18380230c421de446e87d70c5e28c41f5805102de0b841528b670279002e00280dd0013002400188cd0d510026001800b0002003c004869080170014001824f076e017429282850015003e13888ac8017000419083ab09b60df40a5806b0a9601d422b8a2507ba01ec4d6801e80131aac3568b370bb217942eb830f09b60eac1b6867d146612d419b8a1500fe0a4c06740058006093c146825d052206540a340038d5e000c0d9809b002200241bb83a7000a03a44618a6d003a009c027849f024d001600181b30136002c00483771186004c5978c4109fa146c00a80cb12ea0014075812f001d0056009809b0012002c0018c21188206cc02a876a8027026c0048a6d1186000c0d98011001623cc1d383210766004c5118077062a00f441880cb15b614bc06689bc80270ddc1d3832100220ecc00280eb0026032c54a8014802703ac0098a6c802b24740a6817902ca0542009c03306222c7a004c00b0136004400181b3002a03a4004812b14ea310406c801309be03cc04a818702a230d2004c0030366026c005801501d20044449828b01b2004c00b83810082279c00480ff030e006c21f8c348037000c48e8a908013000c0d9809b0022002c00a80e9112603641458013002e0e0402089e7184208442e1800900362d9c548401b887e00c200bc003036603a426f820f0315004e089810f10fe0854109821100262f0a00ac00b0136004400181b30522036404c804d165e0e0410d84e7095a0162005c09b000606cc00b80e900160054536801b01260014013ca6d074e03a400881b31446013c24f8568803b03a4002401b874e0ddc074813f0ed61f240038a3501521f8a00ac3770022036400a400b8006005c074809b002206cc449828b01b2006c005815f04e206cc27c8b33082e2af2005c1b311260364008828b01d204fc1388007001606cc27c80431665006e04d8017000603a403181b31126036401380c302be2ccc55e80130856000c07481b301aa2ab41078140802f026c008800303660a2c00d806104e2000c0d98011052203641d3812907020ecc02484f912222bac61c84170a36104400b80af0ed5005e5368011003a005c02b40618036026c1c08053000606cc008829101b2026402cc4250cf9014e0e48b5f095e145a01ec01100de1dac1ea895b00d2118a00dc09b000606cc008828b04e2026c00181b30092014c1d38a6d003600f4037876b0ab60f541ec83db00ae309c24c846280af29b4240831100ab256c002401b874e0c840248011000606cc14880d90766032c28e8b53019a0e9400d807705ce309c4188adb0599006e53683210766006c1fb8adb021617f409e842f028606c415b401b874e0ddc1908011076625cc4518b7300f20e94224843d0035014e04d8011000606cc14880d9009b013433e4033874e0ddc1908011076601bc4b983db09562ab4029801b810a05e2002c3a706ee004400d80050065010620e8bde80370e9c00883b3009e006c0d4403196ce05ca00fc405080602f40a1401581220312001c661000600541418057003e23c403940158006026c00a8059006a007c59784b500621a9c043886b0162171c1a389d30dde1abc02086b104b629d2020c6b10c161aaa018c381043613f428d8b2f01b20ecc19083a701b6015402082d7023e06dc142802f014d007e35780030136005402c80310d5a007c0cd8247036e234a00fc6ad0d56007c3584031879e2a4c5e78031073611ac1a7809f076a0bbc356857f0d550166001809b01b218a200ac0030136036400a81b7011201841c0805880c3022400a828501b201840328701006a1e643cd82471691022600a8285080e1c2c030c69101b2028c0448644802b036400a80d900c219140cd80ad11a501663148059036e1cdc01a828501b20ecc34f846f011602343b7879b011e040c3c9408f822206143c8815d0f2902360238b41004a24e45b384830fed022e06c87991202011c5a080251272120a02cc3b304621dfc0818b96802b0e040cd83b311a61de4081810902321e5c5a0801500b21f5a044c0ad172d01860cd8061012e234a032c0a50c4d018611888d280bf13ec1c28bda80632a4c29683a1073e2f3c28283b70432125c29f840506aa00c424083c305d1000e00188f5011e0182001c09b0256000c03286b10d5618a401a846f00be2534059878f10d20e643518b41004a24d4241405f8d5a091c207885908fe215a00fc4ed048e0dd4207846f0111000e032801f04ce022c0ba8003011a027402b805e813b000c3ab824710a5) (ReplayFast.packedGroup 4 0x1c59784c117ce233462380990702086c1d483b300b2084c0e580bb001d001e000800300120ff40048001000a00540db8003050a01740d983a90702233412780210132014c07b80170996001c00784fb00be146c4b483ff0022006c2a581610d1e24b400981d880370e8462682ed00ce00aa008c68f125a0042003c0c90346001c21d4017800600241c0824f0a2a151c28b8b2908ae27f200ac38100060ea4127828b04e22bb407a8a9f15de0fec0ce40139232062445f4001800a000c00480dd0026133400086a88027000c004824f00e10046096891880170a2c05381b3005e072c1a940098d5a000c004800b000a0ea44668a13002206dc0d982850c52004c00a88fb048e19ac5a680b709062ea433240158cc200d400a824701162d0401281911009004e3728671002a01f401f40118006093c004800b119a284c14580110026005c35583a9049e0a2c12e801b016e1a8a00dc4ed1752120c09b80e70d91005e00180830011004e1d9845d023a29e401d80770a8e0e7c29380eb01d213941bb8bab02da011458f822b0832037a008c003049e002400588cd0022004c22e811d14f202042a38529008e1a9c5b1856d010e00e43c54015806a310a009c003049e0024509800b119a0044145825d075205243358671016e11bc0d080150cc9)) (q (ReplayFast.packedGroup 1 0x407d40058002016a001cb810003000c0048005049e00041d98381000e13f46238b2f0436146c260800f036e0a14005400f80060024127828b0002) (ReplayFast.packedGroup 0 0x643508003000200143f44001801a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16602 : (runProg 6 (evenMask 217) (s16602,get4 s16602 0) p16602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h29 h30 h64 h72 h78 h79 h87 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4209 u15 15) u29 29) u79 79) u93 93)
  have u81 := (R (R (R (R Z4210 u15 15) u29 29) u79 79) u93 93)
  have u33 := (R (R (R (R Z4211 u15 15) u29 29) u79 79) u93 93)
  have u97 := (R (R (R (R Z4212 u15 15) u29 29) u79 79) u93 93)
  have u14 := (R (R (R (R (R Z5062 u15 15) u29 29) u78 78) u79 79) u93 93)
  have u38 := (R (R (R (R (R Z5260 u15 15) u29 29) u79 79) u93 93) u102 102)
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s16602 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7094 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1361,(R u113 Z2605 113),Z3864⟩,⟨⟨(R u14 Z460 14),(R (R Z7433 u64 64) u128 128),(R u14 Z460 14),(R u14 Z460 14)⟩,Z1653,(R Z2836 u87 87),(R (R Z5238 u15 15) u79 79)⟩,⟨⟨(R u23 Z941 23),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u38 (R u8 Z2062 8) 38),(R u107 Z3041 107),Z5437⟩,⟨(R u23 Z1154 23),(R u107 Z2274 107),Z3437,(R (R (R Z6568 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7236,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1410 u92 92),Z2666,(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u43 Z522 43),(R (R Z7511 u64 64) u128 128),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1815 107),Z2879,(R (R (R (R Z5258 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1002,(R u109 (R u107 Z2129 107) 109),(R u45 Z3108 45),(R (R Z5601 u29 29) u93 93)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R u109 Z2325 109),Z3613,(R Z6904 u6 6)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1430,(R u113 Z2718 113),(R (R Z4980 u29 29) u93 93)⟩,⟨⟨Z609,(R (R Z7617 u64 64) u128 128),Z609,Z609⟩,Z1882,Z2973,(R (R Z5282 u15 15) u79 79)⟩,⟨(R Z1039 u92 92),(R u43 Z2214 43),Z3202,(R (R Z5711 u29 29) u93 93)⟩,⟨Z1254,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3682,(R (R (R Z6945 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u23 (R u8 Z303 8) 23),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,Z1579,(R Z2781 u102 102),(R (R (R (R Z5197 u15 15) u29 29) u79 79) u93 93)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),(R (R Z7684 u64 64) u128 128),(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,Z2025,Z2994,(R (R Z5307 u15 15) u79 79)⟩,⟨Z1125,Z2242,(R Z3262 u128 128),(R (R Z5749 u29 29) u93 93)⟩,⟨Z1327,(R u49 Z2526 49),Z3764,(R (R (R (R Z7000 u6 6) u64 64) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7156,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1381,(R u113 Z2617 113),Z3874⟩,⟨⟨Z475,(R Z7448 u92 92),Z475,Z475⟩,(R Z1672 u92 92),Z2841,(R (R Z5243 u15 15) u79 79)⟩,⟨⟨(R Z986 u81 81),(R Z7773 u30 30),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2066,Z3052,Z5448⟩,⟨(R u23 Z1161 23),(R u107 Z2278 107),Z3455,(R (R (R Z6730 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7248 u30 30) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1417,Z2672,(R (R (R (R Z4926 u15 15) u29 29) u79 79) u93 93)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1837,(R u113 Z2921 113),(R (R (R (R Z5263 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1007,Z2175,(R u109 Z3139 109),(R (R Z5605 u29 29) u93 93)⟩,⟨(R u8 Z1217 8),(R u109 Z2358 109),Z3617,(R Z6913 u6 6)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7334 u16 16) u30 30),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1437,(R u113 Z2726 113),(R (R Z5003 u29 29) u93 93)⟩,⟨⟨(R Z616 u92 92),(R Z7633 u92 92),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1888,Z2979,(R (R Z5294 u15 15) u79 79)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R u43 Z2225 43),(R Z3207 u128 128),(R (R Z5716 u29 29) u93 93)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z2485 u128 128),Z3708,(R Z6967 u6 6)⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z2786 u102 102),(R (R Z5203 u15 15) u79 79)⟩,⟨⟨Z920,(R (R (R Z7696 u64 64) u92 92) u128 128),Z920,Z920⟩,Z2044,Z2998,(R (R Z5311 u15 15) u79 79)⟩,⟨Z1136,(R u43 Z2246 43),Z3337,Z5785⟩,⟨Z1341,(R u113 Z2551 113),Z3823,(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7179 u16 16) u30 30),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1397,Z2648,Z3878⟩,⟨⟨Z501,(R Z7457 u30 30),Z501,Z501⟩,(R (R Z1677 u92 92) u128 128),(R Z2866 u64 64),(R (R (R (R Z5247 u15 15) u29 29) u79 79) u93 93)⟩,⟨⟨Z991,(R (R (R Z7786 u30 30) u64 64) u128 128),Z991,Z991⟩,Z2080,(R Z3077 u64 64),(R (R Z5459 u29 29) u93 93)⟩,⟨(R u23 Z1168 23),(R u45 Z2309 45),Z3496,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7257 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1421,Z2676,(R (R Z4931 u15 15) u79 79)⟩,⟨⟨(R Z587 u16 16),(R (R Z7560 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1862,(R u113 Z2937 113),(R (R (R (R Z5267 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1021,Z2201,Z3158,(R (R Z5653 u29 29) u93 93)⟩,⟨(R u8 Z1221 8),(R u45 (R u43 Z2394 43) 45),Z3652,(R (R Z6925 u6 6) u16 16)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1563,(R u38 Z2750 38),(R (R Z5008 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R Z7650 u92 92),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2986,(R (R Z5298 u15 15) u79 79)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u107 Z2232 107),(R Z3232 u64 64),(R (R Z5739 u29 29) u93 93)⟩,⟨Z1309,(R u113 Z2506 113),Z3715,(R (R Z6973 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z7410 u64 64) u128 128),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,(R (R (R Z1624 u79 79) u87 87) u93 93),(R u23 Z2797 23),(R (R Z5207 u15 15) u79 79)⟩,⟨⟨Z926,(R (R Z7711 u64 64) u128 128),Z926,Z926⟩,(R u38 Z2050 38),(R u43 Z3011 43),Z5347⟩,⟨Z1141,(R u43 Z2250 43),Z3394,(R (R (R Z6290 u16 16) u64 64) u128 128)⟩,⟨Z1351,(R u113 Z2555 113),Z3831,(R (R (R Z7030 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7201 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1404,Z2661,Z3882⟩,⟨⟨(R Z508 u78 78),(R (R Z7485 u64 64) u128 128),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R Z1779 u97 97) u102 102),Z2872,(R (R Z5253 u15 15) u79 79)⟩,⟨⟨Z997,(R (R Z7816 u64 64) u128 128),Z997,Z997⟩,(R (R Z2098 u72 72) u102 102),(R Z3102 u92 92),(R (R Z5587 u29 29) u93 93)⟩,⟨(R u23 Z1206 23),(R u109 Z2315 109),Z3572,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z7289 u64 64) u128 128),(R u8 Z160 8),(R u8 Z160 8)⟩,Z1425,(R u113 Z2708 113),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z592,Z7582,Z592,Z592⟩,Z1875,Z2959,(R (R Z5274 u15 15) u79 79)⟩,⟨Z1028,Z2205,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z5660 u29 29) u93 93)⟩,⟨Z1245,Z2435,Z3672,(R Z6934 u6 6)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z7359 u16 16) u92 92),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R (R Z1570 u78 78) u93 93),Z2771,Z5050⟩,⟨⟨Z822,(R (R Z7666 u64 64) u128 128),Z822,Z822⟩,Z2018,Z2990,(R (R Z5302 u15 15) u79 79)⟩,⟨Z1102,(R u107 Z2238 107),Z3252,(R (R Z5745 u29 29) u93 93)⟩,⟨Z1316,(R u113 Z2512 113),Z3760,(R Z6986 u6 6)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7424 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2821,(R (R Z5219 u15 15) u79 79)⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u8 Z2056 8),(R u107 Z3031 107),(R (R Z5368 u29 29) u93 93)⟩,⟨Z1145,(R u107 Z2270 107),Z3432,(R (R Z6490 u64 64) u128 128)⟩,⟨(R Z1355 u92 92),(R u49 Z2591 49),Z3859,(R (R (R Z7036 u6 6) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7117 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1362,(R u113 Z2613 113),Z3866⟩,⟨⟨(R u14 Z466 14),Z7440,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1654,(R Z2837 u87 87),(R (R Z5240 u15 15) u79 79)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u38 Z2063 38),(R u107 Z3042 107),Z5438⟩,⟨(R u23 Z1157 23),(R u107 Z2275 107),Z3451,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7237 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1411 u92 92),Z2668,(R (R Z4922 u15 15) u79 79)⟩,⟨⟨(R u107 Z542 107),(R Z7513 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1818 107),(R Z2888 u128 128),(R (R (R (R Z5259 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1003,(R u109 (R u107 Z2140 107) 109),(R u45 Z3119 45),(R (R Z5602 u29 29) u93 93)⟩,⟨(R u8 Z1213 8),(R u109 Z2327 109),Z3614,(R Z6905 u6 6)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7310 u16 16) u92 92),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1431,(R u113 Z2719 113),Z4986⟩,⟨⟨(R Z612 u92 92),(R (R Z7622 u64 64) u128 128),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1884,Z2975,(R (R Z5283 u15 15) u79 79)⟩,⟨(R Z1040 u92 92),(R u43 Z2222 43),Z3204,(R (R Z5713 u29 29) u93 93)⟩,⟨(R (R Z1279 u17 17) u29 29),Z2479,Z3684,(R (R Z6950 u6 6) u30 30)⟩⟩,⟨⟨⟨(R u23 (R u8 Z306 8) 23),(R Z7372 u16 16),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,(R u23 Z1581 23),(R Z2783 u102 102),(R (R Z5198 u15 15) u79 79)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z7686 u64 64) u128 128),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z2028,Z2995,(R (R Z5308 u15 15) u79 79)⟩,⟨Z1130,(R u43 Z2243 43),Z3263,(R (R Z5750 u29 29) u93 93)⟩,⟨(R Z1330 u30 30),(R u49 Z2530 49),Z3765,(R (R Z7001 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7162 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1382,Z2628,Z3875⟩,⟨⟨(R u14 Z477 14),(R Z7449 u92 92),(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1673 u92 92) u128 128),(R Z2862 u64 64),(R (R Z5244 u15 15) u79 79)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z7774 u30 30),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u8 Z2067 8),Z3067,Z5449⟩,⟨(R u23 Z1163 23),(R u45 Z2306 45),Z3456,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7253 u92 92),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1418,Z2673,(R (R Z4927 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1853,(R u113 Z2924 113),(R (R (R (R Z5264 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1016,(R Z2176 u46 46),(R u109 Z3143 109),(R (R Z5607 u29 29) u93 93)⟩,⟨(R u8 Z1218 8),(R u109 Z2361 109),Z3618,(R Z6915 u6 6)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7341 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1556,Z2734,(R (R Z5005 u29 29) u93 93)⟩,⟨⟨(R Z617 u92 92),Z7641,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u45 (R u38 Z1892 38) 45),Z2983,(R (R Z5295 u15 15) u79 79)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R u107 Z2228 107),(R Z3208 u128 128),(R (R Z5720 u29 29) u93 93)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z2486 u128 128),Z3710,(R (R (R Z6970 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z7399,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R (R Z1621 u79 79) u93 93),Z2787,(R (R Z5204 u15 15) u79 79)⟩,⟨⟨Z921,(R Z7697 u30 30),Z921,Z921⟩,Z2047,Z2999,(R (R Z5312 u15 15) u79 79)⟩,⟨Z1138,(R u43 Z2247 43),Z3352,Z5798⟩,⟨Z1342,(R u113 Z2552 113),Z3826,(R (R (R Z7015 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1398,Z2653,Z3879⟩,⟨⟨Z505,(R Z7459 u30 30),Z505,Z505⟩,Z1731,Z2867,(R (R Z5249 u15 15) u79 79)⟩,⟨⟨Z993,(R (R (R Z7790 u30 30) u64 64) u128 128),Z993,Z993⟩,Z2081,(R Z3099 u128 128),(R (R Z5460 u29 29) u93 93)⟩,⟨(R u23 Z1173 23),(R u45 Z2310 45),Z3540,(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨Z141,(R Z7263 u30 30),Z141,Z141⟩,Z1422,Z2677,(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R Z588 u16 16),(R Z7569 u30 30),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1863,Z2942,(R (R Z5268 u15 15) u79 79)⟩,⟨Z1022,Z2202,(R (R Z3179 u46 46) u64 64),(R (R Z5657 u29 29) u93 93)⟩,⟨Z1238,(R u109 (R u107 Z2409 107) 109),Z3653,(R (R Z6928 u6 6) u16 16)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1566 u78 78) u93 93),(R u38 Z2754 38),(R (R Z5009 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R Z7651 u64 64) u92 92) u128 128),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46)⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2987,(R (R Z5299 u15 15) u79 79)⟩,⟨Z1095,(R u107 Z2233 107),(R Z3234 u64 64),(R (R Z5740 u29 29) u93 93)⟩,⟨Z1310,(R u113 Z2507 113),Z3716,(R Z6978 u6 6)⟩⟩,⟨⟨⟨(R (R u8 Z378 8) u16 16),(R Z7414 u30 30),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1625,(R u23 Z2807 23),(R (R Z5210 u15 15) u79 79)⟩,⟨⟨Z927,(R (R Z7733 u30 30) u92 92),Z927,Z927⟩,(R u38 Z2051 38),(R u43 Z3016 43),(R (R Z5352 u29 29) u93 93)⟩,⟨Z1142,(R u43 Z2251 43),Z3395,Z6300⟩,⟨Z1352,(R u113 Z2556 113),Z3832,(R Z7032 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7226 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1407 u92 92),Z2662,Z3883⟩,⟨⟨(R Z510 u78 78),(R (R Z7488 u64 64) u128 128),(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1780 u97 97) u102 102),Z2873,(R (R Z5255 u15 15) u79 79)⟩,⟨⟨Z998,(R (R Z7851 u64 64) u128 128),Z998,Z998⟩,(R (R Z2099 u72 72) u102 102),(R (R Z3103 u92 92) u128 128),Z5593⟩,⟨(R u23 (R u8 Z1207 8) 23),(R u109 Z2316 109),Z3574,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨Z161,(R (R Z7292 u64 64) u128 128),Z161,Z161⟩,Z1426,(R u113 Z2712 113),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z593,(R (R (R Z7596 u64 64) u92 92) u128 128),Z593,Z593⟩,Z1876,Z2962,(R (R Z5275 u15 15) u79 79)⟩,⟨Z1031,Z2206,Z3191,(R (R Z5661 u29 29) u93 93)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z2456 u46 46) u64 64),Z3675,(R (R Z6936 u6 6) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R Z1571 u78 78),Z2773,Z5056⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u79 79),(R (R Z7672 u64 64) u128 128),(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z824 u72 72) u78 78) u79 79)⟩,Z2020,Z2991,(R (R Z5303 u15 15) u79 79)⟩,⟨Z1108,(R u107 Z2239 107),(R Z3258 u128 128),(R (R Z5746 u29 29) u93 93)⟩,⟨Z1321,(R u113 Z2515 113),Z3761,(R Z6988 u6 6)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z7425 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2827,(R (R Z5235 u15 15) u79 79)⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u8 Z2058 8),(R u107 Z3033 107),(R (R Z5432 u29 29) u93 93)⟩,⟨Z1146,(R u107 Z2271 107),Z3433,(R (R Z6492 u64 64) u128 128)⟩,⟨(R Z1356 u92 92),(R u113 Z2602 113),Z3860,Z7051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1371,(R u113 Z2614 113),Z3868⟩,⟨⟨(R u14 Z471 14),(R (R Z7443 u64 64) u128 128),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1659,(R Z2838 u87 87),(R (R Z5241 u15 15) u79 79)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z7771 u30 30),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u38 (R u8 Z2064 8) 38),(R u107 Z3044 107),Z5440⟩,⟨(R u23 Z1159 23),(R u107 Z2276 107),Z3452,(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7244,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1414,Z2669,(R (R Z4924 u15 15) u79 79)⟩,⟨⟨(R u107 Z548 107),Z7516,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u107 Z1827 107),(R Z2892 u128 128),(R (R (R (R Z5261 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1004,(R u109 (R u107 Z2141 107) 109),(R u109 Z3134 109),(R (R Z5603 u29 29) u93 93)⟩,⟨(R u8 Z1215 8),(R u109 Z2328 109),Z3615,(R Z6906 u6 6)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7319 u16 16) u64 64) u128 128),Z191,Z191⟩,Z1432,(R u113 Z2720 113),(R (R Z4991 u29 29) u93 93)⟩,⟨⟨(R Z614 u92 92),(R (R Z7629 u64 64) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1885,Z2976,(R (R Z5284 u15 15) u79 79)⟩,⟨(R Z1041 u92 92),(R u43 Z2223 43),(R Z3205 u128 128),(R (R Z5714 u29 29) u93 93)⟩,⟨Z1284,(R Z2482 u128 128),Z3686,(R Z6959 u6 6)⟩⟩,⟨⟨⟨(R u23 (R u8 Z310 8) 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,(R u23 Z1590 23),(R Z2784 u102 102),(R (R Z5199 u15 15) u79 79)⟩,⟨⟨Z894,(R (R Z7687 u64 64) u128 128),Z894,Z894⟩,Z2032,Z2996,(R (R Z5309 u15 15) u79 79)⟩,⟨Z1132,(R u43 Z2244 43),Z3319,(R (R Z5751 u29 29) u93 93)⟩,⟨Z1339,(R u113 Z2549 113),Z3771,(R (R Z7003 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7171 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1383,Z2645,Z3876⟩,⟨⟨(R u14 Z478 14),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1674 u92 92) u128 128),(R Z2864 u64 64),(R (R Z5245 u15 15) u79 79)⟩,⟨⟨Z989,(R (R (R Z7775 u30 30) u64 64) u128 128),Z989,Z989⟩,(R u8 Z2068 8),(R Z3073 u64 64),(R (R Z5454 u29 29) u93 93)⟩,⟨(R u23 Z1164 23),(R u45 Z2307 45),Z3458,(R (R Z6769 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7255 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1419,Z2674,(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z565,(R (R Z7545 u64 64) u128 128),Z565,Z565⟩,Z1858,(R u113 Z2928 113),(R (R (R (R Z5265 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1018,(R Z2177 u46 46),(R u109 Z3145 109),Z5634⟩,⟨Z1219,(R u45 (R u43 Z2383 43) 45),Z3619,(R (R (R Z6916 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1558,(R u38 Z2748 38),(R (R Z5006 u29 29) u93 93)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z7642 u64 64) u128 128),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,(R (R Z1939 u97 97) u102 102),Z2984,(R (R Z5296 u15 15) u79 79)⟩,⟨(R (R Z1091 u81 81) u87 87),(R u107 Z2229 107),(R Z3210 u128 128),(R (R Z5722 u29 29) u93 93)⟩,⟨(R (R Z1306 u81 81) u93 93),(R u49 Z2490 49),Z3712,(R Z6971 u6 6)⟩⟩,⟨⟨⟨(R u8 Z359 8),(R Z7401 u92 92),(R u8 Z359 8),(R u8 Z359 8)⟩,(R (R (R Z1622 u79 79) u87 87) u93 93),Z2795,(R (R Z5205 u15 15) u79 79)⟩,⟨⟨Z922,(R (R (R Z7704 u30 30) u64 64) u128 128),Z922,Z922⟩,Z2048,(R u43 Z3005 43),(R (R Z5316 u29 29) u93 93)⟩,⟨Z1139,(R u43 Z2248 43),Z3392,Z5855⟩,⟨Z1343,(R u113 Z2553 113),Z3829,(R (R (R Z7021 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7190,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1399,Z2654,Z3880⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u38 Z1742 38),Z2869,(R (R Z5251 u15 15) u79 79)⟩,⟨⟨Z994,(R (R (R Z7796 u30 30) u64 64) u128 128),Z994,Z994⟩,Z2083,(R (R Z3100 u92 92) u128 128),(R (R Z5461 u29 29) u93 93)⟩,⟨Z1201,(R u45 Z2311 45),Z3559,(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1423,Z2679,(R (R Z4933 u15 15) u79 79)⟩,⟨⟨(R Z590 u16 16),(R (R Z7577 u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1867,Z2946,(R (R Z5270 u15 15) u79 79)⟩,⟨Z1025,Z2203,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5658 u29 29) u93 93)⟩,⟨Z1240,(R u109 (R u107 Z2419 107) 109),Z3654,(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7354 u16 16) u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1568 u78 78) u93 93),Z2762,(R (R Z5010 u29 29) u93 93)⟩,⟨⟨(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46),(R Z7656 u30 30),(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46)⟩,(R (R u38 (R Z1969 u6 6) 38) u46 46),Z2988,(R (R Z5300 u15 15) u79 79)⟩,⟨Z1096,(R u107 Z2234 107),(R Z3235 u64 64),(R (R Z5743 u29 29) u93 93)⟩,⟨Z1311,(R u113 Z2508 113),Z3758,(R Z6980 u6 6)⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z7422 u64 64) u128 128),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z1630,Z2815,(R (R (R (R Z5211 u15 15) u29 29) u79 79) u93 93)⟩,⟨⟨(R Z930 u81 81),(R (R Z7736 u30 30) u92 92),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u38 Z2052 38),(R u43 Z3018 43),Z5358⟩,⟨Z1143,(R u43 Z2252 43),Z3397,(R (R Z6446 u64 64) u128 128)⟩,⟨Z1353,(R u113 Z2557 113),Z3842,(R (R (R Z7033 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7227,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1408 u92 92),Z2663,Z3884⟩,⟨⟨(R Z511 u78 78),(R Z7502 u92 92),(R Z511 u78 78),(R Z511 u78 78)⟩,(R (R Z1782 u97 97) u102 102),Z2876,(R (R Z5256 u15 15) u79 79)⟩,⟨Z1000,(R Z2100 u72 72),(R (R Z3104 u92 92) u128 128),(R (R Z5598 u29 29) u93 93)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R u109 Z2320 109),Z3575,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨Z165,(R (R Z7298 u16 16) u30 30),Z165,Z165⟩,Z1428,(R u113 Z2713 113),(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z596,(R Z7601 u30 30),Z596,Z596⟩,Z1879,Z2965,(R (R Z5280 u15 15) u79 79)⟩,⟨(R Z1036 u92 92),(R u43 Z2212 43),Z3193,(R (R Z5662 u29 29) u93 93)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z2457 u16 16) u46 46),Z3677,(R (R Z6937 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z7362 u16 16) u30 30),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1572,Z2775,(R (R Z5195 u15 15) u79 79)⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),(R (R Z7677 u64 64) u128 128),(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,Z2021,Z2992,(R (R Z5305 u15 15) u79 79)⟩,⟨Z1122,(R u107 Z2240 107),(R Z3260 u128 128),(R (R Z5747 u29 29) u93 93)⟩,⟨Z1322,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3762,(R (R (R Z6991 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z7429,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1650 u16 16) u64 64),Z2830,(R (R (R (R Z5236 u15 15) u29 29) u79 79) u93 93)⟩,⟨⟨(R Z934 u81 81),(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u8 Z2059 8),(R u107 Z3035 107),Z5434⟩,⟨Z1147,(R u107 Z2272 107),Z3434,(R Z6550 u92 92)⟩,⟨(R Z1359 u92 92),(R u113 Z2603 113),Z3861,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1372,(R u113 Z2616 113),Z3873⟩,⟨⟨(R u14 Z472 14),(R (R Z7444 u30 30) u92 92),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1665,Z2840,(R (R Z5242 u15 15) u79 79)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z7772 u30 30),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u38 (R u8 Z2065 8) 38),(R u107 Z3045 107),(R (R Z5443 u29 29) u93 93)⟩,⟨(R u23 Z1160 23),(R u107 Z2277 107),Z3454,(R (R Z6715 u6 6) u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7247 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1416,Z2671,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u107 Z554 107),(R Z7526 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1833 u97 97),(R u49 Z2902 49),(R (R (R (R Z5262 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1006,Z2155,(R u109 Z3137 109),(R (R Z5604 u29 29) u93 93)⟩,⟨Z1216,(R u109 Z2356 109),Z3616,(R (R Z6907 u6 6) u92 92)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7333 u16 16) u92 92),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1433,(R u113 Z2725 113),(R (R Z5002 u29 29) u93 93)⟩,⟨⟨(R Z615 u92 92),(R (R Z7632 u64 64) u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1887,Z2978,(R (R Z5292 u15 15) u79 79)⟩,⟨Z1042,(R u43 Z2224 43),(R Z3206 u128 128),(R (R Z5715 u29 29) u93 93)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z2484 u128 128),Z3707,(R (R Z6961 u6 6) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1605,(R Z2785 u102 102),(R (R Z5202 u15 15) u79 79)⟩,⟨⟨(R Z905 u17 17),(R Z7693 u92 92),(R Z905 u17 17),(R Z905 u17 17)⟩,Z2043,Z2997,(R (R Z5310 u15 15) u79 79)⟩,⟨Z1134,(R u43 Z2245 43),Z3324,Z5783⟩,⟨Z1340,(R u113 Z2550 113),Z3800,(R (R Z7005 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7178 u16 16) u92 92),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1385,Z2646,Z3877⟩,⟨⟨Z500,(R Z7453 u30 30),Z500,Z500⟩,(R (R Z1676 u92 92) u128 128),(R Z2865 u64 64),(R (R Z5246 u15 15) u79 79)⟩,⟨⟨Z990,(R (R (R Z7781 u30 30) u64 64) u128 128),Z990,Z990⟩,(R u8 Z2069 8),(R Z3075 u64 64),(R (R Z5458 u29 29) u93 93)⟩,⟨(R u23 Z1167 23),(R u45 Z2308 45),Z3493,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1420,Z2675,(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R Z586 u16 16),(R (R Z7556 u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1859,(R u113 Z2934 113),(R (R (R (R Z5266 u15 15) u29 29) u79 79) u93 93)⟩,⟨Z1019,(R Z2178 u46 46),(R Z3153 u93 93),Z5652⟩,⟨(R u8 Z1220 8),(R u45 (R u43 Z2393 43) 45),Z3620,(R (R Z6920 u6 6) u16 16)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7344 u16 16) u30 30),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1560,Z2749,(R (R Z5007 u29 29) u93 93)⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R Z7647 u92 92),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,(R (R u38 Z1964 38) u46 46),Z2985,(R (R Z5297 u15 15) u79 79)⟩,⟨(R (R Z1093 u81 81) u93 93),(R u107 Z2230 107),Z3211,(R (R Z5724 u29 29) u93 93)⟩,⟨Z1307,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3713,(R (R Z6972 u6 6) u92 92)⟩⟩,⟨⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z7406,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,(R (R Z1623 u79 79) u87 87),(R u23 Z2796 23),(R (R Z5206 u15 15) u79 79)⟩,⟨⟨Z924,Z7706,Z924,Z924⟩,Z2049,(R u43 Z3009 43),(R (R Z5341 u29 29) u93 93)⟩,⟨Z1140,(R u43 Z2249 43),Z3393,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1350,(R u113 Z2554 113),Z3830,(R (R (R Z7026 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7193 u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1403,Z2659,Z3881⟩,⟨⟨(R Z507 u78 78),(R (R Z7467 u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1778 u97 97) u102 102),Z2870,(R (R Z5252 u15 15) u79 79)⟩,⟨⟨Z996,(R (R Z7814 u64 64) u128 128),Z996,Z996⟩,Z2092,(R (R Z3101 u92 92) u128 128),(R (R Z5463 u29 29) u93 93)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R u109 Z2314 109),Z3569,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z7288,(R u8 Z159 8),(R u8 Z159 8)⟩,Z1424,Z2680,(R (R Z4934 u15 15) u79 79)⟩,⟨⟨(R Z591 u16 16),(R Z7579 u30 30),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1869,Z2958,(R (R Z5271 u15 15) u79 79)⟩,⟨Z1027,Z2204,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5659 u29 29) u93 93)⟩,⟨Z1242,(R u109 (R u107 Z2420 107) 109),Z3671,(R Z6933 u6 6)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z7357 u16 16) u92 92),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R Z1569 u78 78) u93 93),Z2769,(R (R Z5011 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46)⟩,Z2017,Z2989,(R (R Z5301 u15 15) u79 79)⟩,⟨Z1099,(R u107 Z2236 107),(R Z3236 u64 64),(R (R Z5744 u29 29) u93 93)⟩,⟨Z1315,(R u113 Z2511 113),Z3759,(R (R (R Z6981 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7423,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1646 u16 16) u30 30),Z2818,(R (R Z5213 u15 15) u79 79)⟩,⟨⟨(R Z931 u81 81),(R (R Z7739 u30 30) u92 92),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u38 (R u8 Z2053 8) 38),(R u107 Z3028 107),(R (R Z5367 u29 29) u93 93)⟩,⟨Z1144,(R u107 Z2269 107),Z3399,(R (R Z6448 u64 64) u128 128)⟩,⟨(R Z1354 u92 92),(R u113 Z2558 113),Z3858,(R (R (R Z7035 u6 6) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7228 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1409 u92 92),Z2665,Z3885⟩,⟨⟨Z512,Z7507,Z512,Z512⟩,(R u43 Z1789 43),Z2878,(R (R Z5257 u15 15) u79 79)⟩,⟨Z1001,(R u45 (R u43 Z2103 43) 45),Z3105,(R (R Z5599 u29 29) u93 93)⟩,⟨(R u23 Z1210 23),(R u109 Z2323 109),Z3585,(R (R Z6885 u6 6) u16 16)⟩⟩,⟨⟨⟨Z187,(R Z7299 u16 16),Z187,Z187⟩,Z1429,(R u113 Z2714 113),(R (R Z4955 u29 29) u93 93)⟩,⟨⟨Z602,(R (R Z7611 u64 64) u128 128),Z602,Z602⟩,Z1880,Z2968,(R (R Z5281 u15 15) u79 79)⟩,⟨(R Z1037 u92 92),(R u43 Z2213 43),Z3201,(R (R Z5708 u29 29) u93 93)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z2458 u16 16) u46 46) u64 64),Z3680,(R Z6942 u6 6)⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z7368 u16 16) u30 30),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R u23 Z1577 23),Z2778,(R (R Z5196 u15 15) u79 79)⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R Z7681 u64 64) u128 128),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,Z2022,Z2993,(R (R Z5306 u15 15) u79 79)⟩,⟨Z1124,(R u107 Z2241 107),(R Z3261 u128 128),(R (R Z5748 u29 29) u93 93)⟩,⟨Z1323,(R u49 Z2524 49),Z3763,(R (R Z6997 u6 6) u92 92)⟩⟩,⟨⟨⟨Z459,Z7432,Z459,Z459⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z2835 u87 87),(R (R Z5237 u15 15) u79 79)⟩,⟨⟨Z936,(R (R (R Z7765 u64 64) u92 92) u128 128),Z936,Z936⟩,(R u38 Z2060 38),(R u107 Z3037 107),Z5436⟩,⟨(R u23 Z1150 23),(R u107 Z2273 107),Z3436,(R (R (R Z6566 u64 64) u92 92) u128 128)⟩,⟨Z1360,(R u113 Z2604 113),Z3863,(R (R Z7081 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16602 ok16602)
