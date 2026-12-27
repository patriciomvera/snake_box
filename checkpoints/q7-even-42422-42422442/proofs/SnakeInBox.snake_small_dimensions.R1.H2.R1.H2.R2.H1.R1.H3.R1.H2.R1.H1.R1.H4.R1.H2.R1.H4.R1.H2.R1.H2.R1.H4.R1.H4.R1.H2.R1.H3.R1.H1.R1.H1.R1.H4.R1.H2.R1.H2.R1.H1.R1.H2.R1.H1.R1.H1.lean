import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37480 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 104465013653546) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 35738222026805) (lf 8264916051025648255006) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 1004392886789505044) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454789) (lf 3408249) (lf 828755800930730020) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 7600896307069098344464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115624272048) (lf 819747495990444072) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047274537) (lf 15973638204) (lf 7047274537) (lf 7047274537))) (node (node (lf 1187857) (lf 112163272884252) (lf 7231916403891613597738) (lf 1187857)) (node (lf 3288702993) (lf 6715425574329711493144) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 8265069181109560524844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 107761535320076) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 837768491234181172) (lf 1044939579503476798) (lf 10671562903)) (node (lf 134702591025317) (lf 837764092583575580) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 8265060181606887161914) (lf 1777875) (lf 1777875)) (node (lf 3326211) (lf 97866467393556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3457357) (lf 11945869362) (lf 1089541)) (node (lf 6641602578041397330052) (lf 79170474573840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33538661785629) (lf 8264961087021922041886) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 14161576004) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3408255) (lf 7010564478907416199204) (lf 13624254603)) (node (lf 26941055131661) (lf 8265060158517142978576) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 864783493069537320) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 90169080578056) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 864780749256523806) (lf 7231979454286396899370) (lf 114908697059469)) (node (lf 106114751766697) (lf 7084387477402337886232) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 7527136372163099492404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 25233883240) (lf 7010528436916257636364) (lf 25233883240) (lf 25233883240))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 1062963868517138492) (lf 84122774184073)) (node (lf 101717107957911) (lf 1135006070465789980) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 1008911876090396736) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 765693304540315668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 13959299132) (lf 11074117765)) (node (lf 1035927981061849222) (lf 6715371526736136437776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 532543) (lf 86867056328734) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 130856045019172) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 878307490117713936) (lf 8560226089090658467876) (lf 95117487743115)) (node (lf 59926403915789) (lf 83568521084952) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 7084360466799689891884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307900154029) (lf 1071946880394756104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 837761894164414504) (lf 1062950678941237296) (lf 10134659219)) (node (lf 100617462112403) (lf 8265060162915189489688) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 7084387493895012302902) (lf 44535388905489) (lf 44535388905489)) (node (lf 2072701) (lf 936825693676208140) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 927847081589604387) (lf 8707908152260916215888) (lf 10671579283)) (node (lf 101717107974313) (lf 927847081589604380) (lf 101717107974313) (lf 101717107974313)) (node (lf 614427) (lf 1135019264605585484) (lf 614427) (lf 614427)) (node (lf 3440927) (lf 1044916484390223892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 129756331606096) (lf 13356032135)) (node (lf 128104447402149) (lf 6715425569931664982032) (lf 128104447402149) (lf 128104447402149)) (node (lf 864796144299327646) (lf 774711499716657192) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9003074085041038983332) (lf 1044957720908464176) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080514063) (lf 107212584943640) (lf 9002812839971183280166) (lf 2080514063)) (node (lf 1062946280693858444) (lf 7084306412609045069848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344237589254090412032012) (lf 9297996777246626889772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315726417) (lf 8707745983091911983112) (lf 7315726417) (lf 7315726417))) (node (node (lf 83418980840616371454885892) (lf 837764099630121004) (lf 8707908134668730171440) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 86867055984668) (lf 64325524299827) (lf 64325524299827)) (node (lf 123159329734800) (lf 9298077847537477845046) (lf 123159329734800) (lf 123159329734800)) (node (lf 3129406) (lf 96766553096206) (lf 3129406) (lf 3129406))) (node (node (lf 1288046537603203086) (lf 1008918479804039244) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 33539064487979) (lf 6346436652957855711262) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 1004396184787566604) (lf 2056347) (lf 2056347)) (node (lf 3309875) (lf 127554355527716) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 129753781469226) (lf 1335429)) (node (lf 29140078370853) (lf 684626313834856464) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 7084360459103108497438) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401323098192) (lf 1062965520469164052) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 684626317392527492) (lf 3506553) (lf 8560054952304818077732) (lf 684626317392527492)) (node (lf 3959791659) (lf 864770298124697616) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 8264961092519480180776) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 1044951124778221630) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854089) (lf 123158389325852) (lf 9002803834970951778346) (lf 26939175854089)) (node (lf 401449) (lf 7600869289869380583448) (lf 401449) (lf 401449)) (node (lf 8707854109071898083468) (lf 9298167914032467279916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676543674628493180980) (lf 15973056524) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 927848737702264884) (lf 130857722904684) (lf 12282159251)) (node (lf 1098979476296319140) (lf 927836086473162780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777815) (lf 9298167921729048674362) (lf 1777815) (lf 1777815)) (node (lf 3211529) (lf 114359142055956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 15973367858) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95507501207548606221221916) (lf 7527109338470707314718) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892547) (lf 1949907) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3539327) (lf 1044936279626416164) (lf 11476885643)) (node (lf 59926403964965) (lf 1134986279256752144) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 1008898681950765096) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 9127297032) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 107212987596830) (lf 1071961176327831594) (lf 97316510998665)) (node (lf 864788446778294416) (lf 8264979098121896673304) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 9298023803242437673012) (lf 1712209) (lf 1712209)) (node (lf 206715971502168) (lf 8707628891700623392780) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 119309428007049) (lf 107214866546746) (lf 1099005860212703292) (lf 119309428007049)) (node (lf 135802102669479) (lf 100061195714588) (lf 135802102669479) (lf 135802102669479)) (node (lf 794713) (lf 112155823800392) (lf 794713) (lf 794713)) (node (lf 3424537) (lf 8707655917696434176020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 16375513148) (lf 13221798021)) (node (lf 57727112241189) (lf 756683907872915472) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341815) (lf 8265060166213724373022) (lf 4228341815) (lf 4228341815)) (node (lf 7852564517) (lf 122607895887910) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 1008885487810928656) (lf 1071986464692994084) (lf 112709673787525)) (node (lf 130304007577771) (lf 6346391613663047041048) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1071947979906400264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013756563) (lf 107213658587176) (lf 882802288551755824) (lf 12013756563)) (node (lf 133602810945683) (lf 1008889885857841176) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510223433) (lf 8264979114614571089974) (lf 6510223433) (lf 6510223433)) (node (lf 14020088513050675216444) (lf 1098955282677465100) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627467) (lf 107215269298240) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 112155286896668) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 1135030259721961556) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134925950983) (lf 3285391) (lf 15973810280) (lf 40134925950983)) (node (lf 101716705222821) (lf 7600869285471334072336) (lf 101716705222821) (lf 101716705222821)) (node (lf 105565935550622) (lf 8264916056523206393896) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040927463) (lf 950367285460631602) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 107212987154460) (lf 1098979475289178150) (lf 87420906365067)) (node (lf 4228259879) (lf 756688305919426584) (lf 4228259879) (lf 4228259879)) (node (lf 130305886871749) (lf 864785692092792876) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317388120144) (lf 78074720927756) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 83572884127876) (lf 94568939323436) (lf 130854233194546) (lf 83572884127876)) (node (lf 33538661720085) (lf 810740295393411100) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1135007169977679926) (lf 1728659) (lf 1728659)) (node (lf 2064576) (lf 114358739402766) (lf 2064576) (lf 2064576))) (node (node (lf 10551816850382935736334) (lf 1135020368882270286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178115550791936065562) (lf 7084306415907579953182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321741) (lf 116007872462860) (lf 6510321741) (lf 6510321741)) (node (lf 3408183) (lf 93469628776486) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 11811651632) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 756683904920027152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860077) (lf 8264952079822667284510) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556769360) (lf 14161330214) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 756688309946753156) (lf 3375485) (lf 828759099465662500) (lf 756688309946753156)) (node (lf 837764100167843978) (lf 8265006115321614434320) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 7527109343968265453608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542568) (lf 1062977069569114216) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398541) (lf 810734798842003486) (lf 1062950678538584106) (lf 44533509398541)) (node (lf 26941055115281) (lf 6863008534118911098904) (lf 26941055115281) (lf 26941055115281)) (node (lf 1504246261309063182) (lf 8264961099116549947444) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 1135041812513980596) (lf 738667308729532428) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 1135006073083625524) (lf 1044939574134423612) (lf 6715326495144419672198)) (node (lf 1499191) (lf 819754091852234780) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1008911876090298432) (lf 2023647) (lf 2023647)) (node (lf 3293453) (lf 134150351650836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 13154844740) (lf 2483200005)) (node (lf 100616656707719) (lf 7084261372214724771856) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244535) (lf 9297996769550045495326) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925283) (lf 1004399484933111844) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 774708755769425936) (lf 855774093315112996) (lf 24740957921293)) (node (lf 33538393350181) (lf 774702701744455704) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 9298077839840896450600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 774711505823563816) (lf 8707908131370195288106) (lf 792713258540826760)) (node (lf 105564995911824) (lf 7600923333064909127704) (lf 105564995911824) (lf 105564995911824)) (node (lf 44535523155985) (lf 918833285667848244) (lf 44535523155985) (lf 44535523155985)) (node (lf 1007731) (lf 7231916387398939181068) (lf 1007731) (lf 1007731))) (node (node (lf 7969822186296669536392) (lf 102260219076666) (lf 1071971073274806334) (lf 7969822186296669536392)) (node (lf 135802505322663) (lf 102259413696540) (lf 135802505322663) (lf 135802505322663)) (node (lf 729113) (lf 1008919572671742024) (lf 729113) (lf 729113)) (node (lf 3375389) (lf 9002812830075578630164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 15973466174) (lf 9597689991)) (node (lf 26940786647049) (lf 6715389541134645952528) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309023) (lf 9298086841542593069086) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 116010826203184) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 1135014318145765392) (lf 8560054953404329705510) (lf 918813498284261508)) (node (lf 97318390243469) (lf 7084261376612771282968) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 7527091331768779194412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930401964) (lf 828759097586614280) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190509587) (lf 1008898681950502947) (lf 130853695356976) (lf 46731190509587)) (node (lf 6863008549520194945170) (lf 774706000279355420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573325) (lf 7600923349557583544374) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599021) (lf 7674728317161321299980) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537050976269) (lf 112161125400648) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288604825) (lf 138546787188764) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 116007604027400) (lf 1827019) (lf 1827019)) (node (lf 3326245) (lf 93469494558756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 16376512628) (lf 40134926016521)) (node (lf 128105521160357) (lf 6863008529720864587792) (lf 128105521160357) (lf 128105521160357)) (node (lf 175926223028284) (lf 7084360464600666636328) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 127558315606120) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124972175) (lf 107214463729692) (lf 1071961176059396134) (lf 113810124972175)) (node (lf 4228210703) (lf 6715389545532692463640) (lf 4228210703) (lf 4228210703)) (node (lf 114912724033677) (lf 927836086473392172) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 666609714691473420) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 98966248267908) (lf 1008913530458210348) (lf 1098976173398392882) (lf 98966248267908)) (node (lf 11363716799950764785684) (lf 92363808899100) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 7600923351756606799930) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 792711603769704462) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 1135030264486920288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138001528610987) (lf 8264898036627138740254) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 1062965519932293132) (lf 8389369941) (lf 8389369941)) (node (lf 3522871) (lf 104464745218086) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 129754184122416) (lf 1597579)) (node (lf 99517145063557) (lf 837748699420655632) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311925) (lf 819741998432305182) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 14966718512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3506557) (lf 8707655926492527198244) (lf 5033287691)) (node (lf 1053944578863022218) (lf 79170474934288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1026932878448541828) (lf 9297996775047603634216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 7010393326728413020168) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 837756396002107422) (lf 1044928579018129450) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 7600878297068635340824) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 837768492375031860) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 8707601870102859120652) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056275853262868) (lf 918841538581725238) (lf 936856480001851452) (lf 1261056275853262868)) (node (lf 1396146124410372118) (lf 918833285130780700) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 2023575) (lf 8265060184905422045248) (lf 2023575) (lf 2023575)) (node (lf 3457297) (lf 738671706776043540) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 1949880) (lf 10000343173)) (node (lf 819747502366670982) (lf 8264852992934283558928) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592311) (lf 864777995511398430) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1044951123033391140) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 819744752043212816) (lf 1062939679261163556) (lf 80999653353768227677749252)) (node (lf 59927477755949) (lf 864774695634042904) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874249) (lf 1134999473396285480) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 828752500516749320) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845489248256136) (lf 819747502097350696) (lf 101166881407024) (lf 936845489248256136)) (node (lf 63225878470707) (lf 918817891968155672) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223439) (lf 9298086853637220974644) (lf 6510223439) (lf 6510223439)) (node (lf 16980599019) (lf 9002803818478277361676) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612379) (lf 105564055601216) (lf 1099009163713740862) (lf 2080612379)) (node (lf 9076626847213796245654) (lf 1008908577555300380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 927853679062138956) (lf 1007709) (lf 1007709)) (node (lf 3490077) (lf 1098979474081218580) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 129755526299716) (lf 10134610055)) (node (lf 10920940892388331929608) (lf 7600833256674315042832) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115691405495) (lf 6641602578033813061672) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676901) (lf 1004407182319927344) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401540) (lf 878304192119652376) (lf 8560081975002093977638) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 6346436649659320827928) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 7084387488397454164012) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935654) (lf 1062950676256882696) (lf 16040935654) (lf 16040935654))) (node (node (lf 46731190509573) (lf 1134999476013858856) (lf 8560172052492199690288) (lf 46731190509573)) (node (lf 8929061901273685835922) (lf 864777994168942620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159329751244) (lf 1008906378532159542) (lf 123159329751244) (lf 123159329751244)) (node (lf 1139548161054703836) (lf 8707908114877520871436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164998020038606860) (lf 138551552344136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845361676440) (lf 113255335444508) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056403) (lf 14161117196) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 11006345252) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 747687702123823140) (lf 84122371432583)) (node (lf 128104984289417) (lf 8264961079325340647440) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691389105) (lf 8264952085320225423400) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 127557509644348) (lf 15503777959) (lf 15503777959))) (node (node (lf 927820697673220230) (lf 105564055535644) (lf 1071984265803923494) (lf 927820697673220230)) (node (lf 1360121175547887630) (lf 7600833261072361553944) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 130306960629957) (lf 918828887621337132) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056519836713138) (lf 96766418878476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 819754092724666420) (lf 127555697705020) (lf 1677910023)) (node (lf 99517816152213) (lf 1008898681950502940) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 102260219117626) (lf 680007) (lf 680007)) (node (lf 3252619) (lf 90169885884436) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 6346364587667236257808) (lf 319523) (lf 319523)) (node (lf 1126004372998078634) (lf 6862963501421172195358) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369885) (lf 14161133582) (lf 8389369885) (lf 8389369885)) (node (lf 3244349) (lf 96768432144426) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 107763548586026) (lf 1106053)) (node (lf 1400995) (lf 684626313029550096) (lf 1400995) (lf 1400995)) (node (lf 35738222026797) (lf 9297933719155262193694) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 950356288330924052) (lf 1827023) (lf 1827023))) (node (node (lf 92919001325701) (lf 3424633) (lf 765702100633337892) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 837748701165731856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 7527091329569755938856) (lf 565315) (lf 565315)) (node (lf 860261) (lf 15973736508) (lf 860261) (lf 860261))) (node (node (lf 9346855575561) (lf 113262784528412) (lf 7674638261661448142890) (lf 9346855575561)) (node (lf 401453) (lf 6862999526919656341528) (lf 401453) (lf 401453)) (node (lf 8707800064226900869260) (lf 9298086849239174463532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 114358605185036) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893319) (lf 864790095440904244) (lf 130854635896894) (lf 10268893319)) (node (lf 134702591025301) (lf 864785690750451740) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 927843783457488954) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 12349243412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3490125) (lf 104465550524466) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1008885487810871312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723570810925) (lf 9297978755151535980574) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 14161674320) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3441023) (lf 9002812838871671652388) (lf 10403045515)) (node (lf 59926672416811) (lf 927820693713305616) (lf 59926672416811) (lf 59926672416811)) (node (lf 6912811079) (lf 8265006128515753967656) (lf 6912811079) (lf 6912811079)) (node (lf 15906726059) (lf 93467615510536) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 878307491057238046) (lf 7674701312056231444522) (lf 97316511015049)) (node (lf 97318390276241) (lf 837753098406936600) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125297806) (lf 7600923348458071916596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 25233883224) (lf 7231889365801174908940) (lf 25233883224) (lf 25233883224))) (node (node (lf 101715094462601) (lf 1135014320695902262) (lf 130855843004476) (lf 101715094462601)) (node (lf 135802102669491) (lf 837769590141796380) (lf 135802102669491) (lf 135802102669491)) (node (lf 729173) (lf 1135012667535818816) (lf 729173) (lf 729173)) (node (lf 3293461) (lf 828759098391920660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 15570108476) (lf 13221601413)) (node (lf 1384489) (lf 6862945479326081286160) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 1008893184392626206) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 130856850325540) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 927848735286345744) (lf 8707800041680603316260) (lf 112709673787531)) (node (lf 59927477723149) (lf 1008889885857382424) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 6494001586253917896712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 878304193193394216) (lf 130854233178160) (lf 10403094675)) (node (lf 133602945179827) (lf 9298077831044803428376) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510223437) (lf 837769591081353270) (lf 6510223437) (lf 6510223437)) (node (lf 68727329366077) (lf 1044912086343712780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671579275) (lf 927847087293972544) (lf 1071984268622495824) (lf 10671579275)) (node (lf 101717107974297) (lf 105558753935388) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007643) (lf 9298167931624653324364) (lf 1007643) (lf 1007643)) (node (lf 3473695) (lf 1062930883168141332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 15973613648) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 6862999522521609830416) (lf 101716705222823) (lf 101716705222823)) (node (lf 105565935583414) (lf 7527046293573482151976) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892455) (lf 1062972119417978928) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 1008895936929988632) (lf 101166210318374) (lf 43432789811215)) (node (lf 3288686631) (lf 756688305114120216) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114947084) (lf 864785691287486508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726385) (lf 8560226073697495678984) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 9003056039848619868208) (lf 99516071190675)) (node (lf 29140480991253) (lf 1008893184392282140) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 927841584434233398) (lf 696403) (lf 696403)) (node (lf 25636585534) (lf 12349194254) (lf 25636585534) (lf 25636585534))) (node (node (lf 1288063580369010710) (lf 1135019269370642508) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638576115755) (lf 6641584558137745408030) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956932425629850) (lf 950356287794053132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506485) (lf 129753378816036) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 15973302314) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 8264825971336519286800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 810734799177547806) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401323098192) (lf 1098994317488193556) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756683911430455428) (lf 3539321) (lf 8707628904894762926116) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 7527136352371890192400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 9297978760649094119464) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 130856045232190) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398543) (lf 138551552344092) (lf 8707664936990316838954) (lf 44533509398543)) (node (lf 4362477585) (lf 810731501447970840) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 6863008549512073887796) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 134149814779916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 107214463991860) (lf 1099008063799459948) (lf 10671546503)) (node (lf 1098979476296319124) (lf 94563637493788) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728711) (lf 918839882200711232) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 127553281785876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 134152364916786) (lf 1409392645)) (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 95509714830349899919687724) (lf 7600896314765679738910) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892515) (lf 1949919) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 89619861569552) (lf 1062950678135930916) (lf 13624500363)) (node (lf 33538124898317) (lf 9298167898639304491024) (lf 33538124898317) (lf 33538124898317)) (node (lf 1035941177349128326) (lf 1134999473396187176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 104462731952136) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 1008895937332641822) (lf 7674728333653995716650) (lf 114908697043081)) (node (lf 105564995944616) (lf 9297996766251510611992) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523156041) (lf 98961684234292) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056315) (lf 1071950179198124044) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 927848738104918074) (lf 130857722282044) (lf 828746454143238280)) (node (lf 105015642841255) (lf 1008906378532012060) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 1008918473160097864) (lf 6510288921) (lf 6510288921)) (node (lf 3473689) (lf 828760197903564820) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 114361960628286) (lf 1006706695)) (node (lf 26940786663433) (lf 8264898028930557345808) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228341791) (lf 9298077834343338311710) (lf 4228341791) (lf 4228341791)) (node (lf 6778560549) (lf 1044957720237375526) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 1008895936393117712) (lf 6494019617145101828134) (lf 112711552868493)) (node (lf 95119232770189) (lf 6641539518842936737816) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 6863008545114027376684) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 765686707470549000) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 918826693899681832) (lf 936845484885508144) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 1134990677303263256) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 9297996782744185028662) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020088513050138345532) (lf 7231979437793722482700) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 837756402512576650) (lf 1008913531800387648) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288703145) (lf 113254932742172) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 950340894362599432) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 8707800032884510294036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 134155988795496) (lf 13745036271621)) (node (lf 97318121808009) (lf 810727103401459728) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015844192414) (lf 9297933724652820332584) (lf 105015844192414) (lf 105015844192414)) (node (lf 16577798375) (lf 1062965522482430002) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 92369915805724) (lf 855775192826740774) (lf 113809185431691)) (node (lf 3288653839) (lf 8264898033328603856920) (lf 3288653839) (lf 3288653839)) (node (lf 112713566560397) (lf 8265006130714777223212) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317388120112) (lf 81373255860236) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 98966248267922) (lf 107213927022636) (lf 1098979476094484530) (lf 98966248267922)) (node (lf 64325524299813) (lf 819747494782369820) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 9298167919530025418806) (lf 64327135043605) (lf 64327135043605)) (node (lf 16913268928) (lf 15973072910) (lf 16913268928) (lf 16913268928))) (node (node (lf 105014032031887) (lf 123158389325908) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124557991190806554) (lf 756691603649003550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 122604942229516) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 96768163708966) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 104465416306736) (lf 1597575)) (node (lf 99517413531813) (lf 774698303697944592) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 9297969747952281223198) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305041) (lf 14161362986) (lf 15101305041) (lf 15101305041))) (node (node (lf 1006739467) (lf 3391869) (lf 792723698397610020) (lf 1006739467)) (node (lf 1053944578930204834) (lf 9298023783451228373008) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 7600896320263237877800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638249640) (lf 1099008065611399276) (lf 15638249640) (lf 15638249640))) (node (node (lf 44533509398537) (lf 819741997224189982) (lf 855777391849996330) (lf 44533509398537)) (node (lf 3288703017) (lf 7084369463003828371480) (lf 3288703017) (lf 3288703017)) (node (lf 1504246261309030414) (lf 9297978767246163886132) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 138554908754100) (lf 7010501415318493364236) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1253401) (lf 1135014320561684532) (lf 1062953972912341052) (lf 1253401)) (node (lf 34638307680295) (lf 837768490630152220) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 1135012667535720512) (lf 1826967) (lf 1826967)) (node (lf 3326221) (lf 6493992585651732906004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 13960151120) (lf 4630683653)) (node (lf 127005875314855) (lf 711647910793822224) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592315) (lf 864777994706092062) (lf 4362592315) (lf 4362592315)) (node (lf 1990851) (lf 122607895871524) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 878296495001272336) (lf 882795691481989156) (lf 42333143965709)) (node (lf 26941055082509) (lf 810731499300290584) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 8265069178910537269288) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501005) (lf 15973023752) (lf 8389501005) (lf 8389501005))) (node (node (lf 936828446616682632) (lf 878296496611885096) (lf 1071984266072358954) (lf 936828446616682632)) (node (lf 864788446778294416) (lf 864774696976515096) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750412361) (lf 8265060178308352278580) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007723) (lf 7674638245168773726220) (lf 1007723) (lf 1007723))) (node (node (lf 972878684850667656) (lf 107214866645050) (lf 8707908142365311565886) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 918836583665713180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1135020364117164104) (lf 15101272217) (lf 15101272217)) (node (lf 3391773) (lf 101165002358804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 134153170223166) (lf 10134560903)) (node (lf 57727649128485) (lf 6862963493724590800912) (lf 57727649128485) (lf 57727649128485)) (node (lf 516151) (lf 1008893184392724510) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 116010288382000) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 107212584484888) (lf 828759099599880230) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 711652309645639704) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 819749695819005996) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 8560081958509419560968) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 1008898686447255592) (lf 1098975073886765104) (lf 29139004497941)) (node (lf 8929061901273753084066) (lf 810734797835190300) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858316945) (lf 864791189650931766) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549869) (lf 8707745985290935238668) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478020865789331144716) (lf 112163272884296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 112155823800348) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 122604673794056) (lf 2056415) (lf 2056415)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 6272640672762163413028) (lf 40134926082057)) (node (lf 128104447385737) (lf 7084369458605781860368) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047702576) (lf 810740296735686696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 116011630624828) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 107214597963804) (lf 9002866883166711824422) (lf 113810124955787)) (node (lf 4228177935) (lf 6862963498122637312024) (lf 4228177935) (lf 4228177935)) (node (lf 130306960662733) (lf 94563637723180) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 8560145031993947045938) (lf 1237015)) (node (lf 101716973740197) (lf 918826688060915740) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 864793388674187322) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 855761998687207438) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552427150) (lf 684626310076760080) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 102816351084699) (lf 9297915704756752678942) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 130856044822540) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 114360350015526) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 15973351472) (lf 1335443)) (node (lf 125906229469349) (lf 864770297587531792) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221912093) (lf 7527091324072197799966) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 1728696) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3539325) (lf 9002803831672416895012) (lf 9597722763)) (node (lf 1417261) (lf 1008885487811231760) (lf 1417261) (lf 1417261)) (node (lf 125357547602052) (lf 864783492264230952) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 7674476113383164837896) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090457605734408) (lf 837759151492251678) (lf 1062942977796046890) (lf 10035389090457605734408)) (node (lf 4362477609) (lf 819738700702728216) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 8264979113515059462196) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781943) (lf 1071946880663191564) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 927848737836482614) (lf 1044942872669356092) (lf 10330573011789929414664)) (node (lf 1396149973036613654) (lf 927840484519739420) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 9076798002143725928598) (lf 9298077853035035983936) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3490065) (lf 7010501419716539875348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 16376070260) (lf 11074084997)) (node (lf 1035927981128999074) (lf 9297870661063897497616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356211743) (lf 9298023791147809767454) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 130852890050596) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 83567715778584) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 9298167911833444024360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016824868412175078228012) (lf 738665109706276872) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 936845489248239752) (lf 819747495654899752) (lf 882806693846089776) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 83568521445400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465169) (lf 1008905279020630068) (lf 5436465169) (lf 5436465169)) (node (lf 16980598971) (lf 1044936278015803404) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 107215269199936) (lf 8560226106682844512324) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 1135009369000722460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 8265069198701746569292) (lf 761883) (lf 761883)) (node (lf 3522845) (lf 855765297222090772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 15973515332) (lf 11208351879)) (node (lf 97318121824421) (lf 774698306382430224) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691405471) (lf 6715389554328785485864) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443547845) (lf 950367285326413872) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 878307490654584856) (lf 828760199111524390) (lf 1171471)) (node (lf 1062946280693907620) (lf 6641584554839210524696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 837764093523214380) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877774) (lf 882780298319200264) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801187861) (lf 810742494416699427) (lf 8707746005082144538672) (lf 46732801187861)) (node (lf 1482805) (lf 86866250678300) (lf 1482805) (lf 1482805)) (node (lf 114912791199888) (lf 1135007169977581622) (lf 114912791199888) (lf 114912791199888)) (node (lf 3129466) (lf 1071986463082381324) (lf 3129466) (lf 3129466))) (node (node (lf 85837127663780156267462668) (lf 927853686511222860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 123151745450012) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 14966423564) (lf 1728667) (lf 1728667)) (node (lf 3457327) (lf 104464611000356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 8560036937906308562980) (lf 92918464454791)) (node (lf 128105521160329) (lf 9297978747454954586128) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575609) (lf 9297969753449839362088) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266164902) (lf 127558314950716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764490) (lf 107215269134364) (lf 9003056034351061729318) (lf 927828394321764490)) (node (lf 1450033) (lf 774702704428941336) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8265060173910305767468) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 12349177868) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 878301994975412276) (lf 129754720993340) (lf 3691192343)) (node (lf 134702322573477) (lf 1134999473395925020) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 1008908577555415098) (lf 679959) (lf 679959)) (node (lf 3285391) (lf 91269397528596) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 6641512492847125954576) (lf 352291) (lf 352291)) (node (lf 1126004372998078618) (lf 7084324430306089467934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 116008006680590) (lf 15101305037) (lf 15101305037)) (node (lf 3277117) (lf 97867943788586) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 1138821) (lf 3506497) (lf 114360618450986) (lf 1138821)) (node (lf 1466531) (lf 7526956208386795044880) (lf 1466531) (lf 1466531)) (node (lf 35738222026781) (lf 6715425577628246376478) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826975) (lf 116008409333780) (lf 1826975) (lf 1826975))) (node (node (lf 92919001391241) (lf 3449251) (lf 7010528450110397169700) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 8264979093723850162192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1614019) (lf 7600878305864728363048) (lf 1614019) (lf 1614019)) (node (lf 860233) (lf 134154579509308) (lf 860233) (lf 860233))) (node (node (lf 26939175854093) (lf 10939432988) (lf 8560081977201117233194) (lf 26939175854093)) (node (lf 4362477609) (lf 7084360455804573614104) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132620) (lf 1008900880974118956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 127552744914956) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282175639) (lf 878307492533633076) (lf 1062977067757174888) (lf 12282175639)) (node (lf 134702322458773) (lf 94562832187420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 1008908577555513402) (lf 1777863) (lf 1777863)) (node (lf 3514795) (lf 9932603412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 114361155321906) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 1134986279256293392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 7084387480700872769566) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 15570985064) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3473791) (lf 101166076100644) (lf 11476787339)) (node (lf 33538124898341) (lf 9298086833846011674640) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 918826688061177896) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 96766150443016) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 107212987498526) (lf 8560145027595900534826) (lf 114908697059465)) (node (lf 106114751766673) (lf 7600896311467144855576) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 864790090139303988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 206715971502168) (lf 7674611223571009454092) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 101715094446217) (lf 864793393975787578) (lf 1062977062656868412) (lf 101715094446217)) (node (lf 135802505339063) (lf 864791188308672540) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 9298167925027583557696) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 792714902304587796) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 15838576700) (lf 11074183301)) (node (lf 26940786663461) (lf 7084306408210998558736) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341815) (lf 1134993975838048286) (lf 4228341815) (lf 4228341815)) (node (lf 7315693605) (lf 1099000915631702052) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 89619862028304) (lf 8707908128071660404772) (lf 112711552835723)) (node (lf 97318390292645) (lf 1134990677302804504) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 810742496564248620) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 828753600028393480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 864783498371137576) (lf 1098979475960266800) (lf 12013707411)) (node (lf 102816485367955) (lf 927825091759816728) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 7600896327959819272246) (lf 53331750395921) (lf 53331750395921)) (node (lf 14020088513050675347548) (lf 1062926485121630220) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550660251) (lf 927847081589628992) (lf 9003074071839315427408) (lf 12550660251)) (node (lf 106115288719529) (lf 1008911876090232860) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765696388744587329562) (lf 1008919572671791182) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3490079) (lf 130851816308756) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3309933) (lf 134154378182736) (lf 1122313)) (node (lf 97318121824393) (lf 7084360451406527102992) (lf 97318121824393) (lf 97318121824393)) (node (lf 864796144299327646) (lf 7600833269868454576168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047274567) (lf 1098994319367241776) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 1008913529116033048) (lf 855785095410728998) (lf 5301739535)) (node (lf 4228259883) (lf 7527028270378879615000) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323595) (lf 7527136367765052981292) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315529777) (lf 8707908112678497615880) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516071190661) (lf 864785697394393132) (lf 9003074054247129382960) (lf 99516071190661)) (node (lf 64324987412517) (lf 1134993975837704220) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 9298086854736732602422) (lf 1728707) (lf 1728707)) (node (lf 16980385985) (lf 9529950222) (lf 16980385985) (lf 16980385985))) (node (node (lf 1288063580369010702) (lf 113262784577614) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 94905178124558541550665754) (lf 6715371534432717832222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1004399483322499084) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 15973253156) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 134151828045866) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 9297843639466133225488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570860085) (lf 7527082316872943042590) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556802136) (lf 14161313828) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 756688309476966532) (lf 3187075) (lf 1071950180808736804) (lf 756688309476966532)) (node (lf 102815948431499) (lf 7600923328666862616592) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 7084387486198430908456) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249700) (lf 1062965523690389572) (lf 15638249700) (lf 15638249700))) (node (node (lf 26939175837705) (lf 756694358199435294) (lf 101166478753834) (lf 26939175837705)) (node (lf 532529) (lf 8264952076524132401176) (lf 532529) (lf 532529)) (node (lf 1504246261309063238) (lf 7084369478396991160372) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 139104664461493) (lf 6272631652368769122316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282224791) (lf 1008905283517022260) (lf 882809985133166652) (lf 12282224791)) (node (lf 1098977826827436180) (lf 1008900880973791260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 927847081589669952) (lf 2023635) (lf 2023635)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1507388) (lf 2483134469)) (node (lf 3691323431) (lf 6715326490739862650896) (lf 3691323431) (lf 3691323431)) (node (lf 95509714830349899516968988) (lf 837756397747126302) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990891) (lf 1004393987374891044) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 107212047613968) (lf 130854233079844) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 711652306021744664) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 918826688598081576) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 114358336749576) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559501) (lf 1008913529518686238) (lf 8560226092389193351210) (lf 114910844559501)) (node (lf 97318323159184) (lf 864774696171208728) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 1008905279020531764) (lf 53331750412365) (lf 53331750412365)) (node (lf 1024123) (lf 9002776796880513089548) (lf 1024123) (lf 1024123))) (node (node (lf 972861642219094152) (lf 102260219002915) (lf 1099008059235991612) (lf 972861642219094152)) (node (lf 105015642841239) (lf 1135007169977434140) (lf 105015642841239) (lf 105015642841239)) (node (lf 729161) (lf 1135019264605519944) (lf 729161) (lf 729161)) (node (lf 3490073) (lf 801722101559345172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 127556100358206) (lf 2617319431)) (node (lf 57727649128487) (lf 9297915697060171284496) (lf 57727649128487) (lf 57727649128487)) (node (lf 516155) (lf 927828390294700062) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1004399485335765034) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 1008885487811190800) (lf 765703200144965670) (lf 112711552835717)) (node (lf 130303739125925) (lf 6715326495137909162008) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 7084369473998944649260) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598572) (lf 7010528434717234380808) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 927833893154439208) (lf 1044931877553012784) (lf 1220629)) (node (lf 133603213631667) (lf 9298167903037351002136) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 864791188845625398) (lf 5436416017) (lf 5436416017)) (node (lf 14020088509751603462204) (lf 8560145011103226118156) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15944730714125) (lf 1135012670153392192) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288703129) (lf 5637734428) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 14161084424) (lf 2056413) (lf 2056413)) (node (lf 3260709) (lf 1071986463619252244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 15973843052) (lf 22541666230281)) (node (lf 128104984289445) (lf 8264952072126085890064) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581121) (lf 6715425583125804515368) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1098994319501459506) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 94568939094044) (lf 130853024268326) (lf 87420906365063)) (node (lf 4228210727) (lf 9297915701458217795608) (lf 4228210727) (lf 4228210727)) (node (lf 130305886871693) (lf 9298023798844391161900) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317387923504) (lf 6272559594774731063308) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 810731505810817156) (lf 918841537910636588) (lf 855781789896507442) (lf 810731505810817156)) (node (lf 64325524299797) (lf 837761893560287260) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 864793387868880954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1835200) (lf 747675607495917582) (lf 1835200) (lf 1835200))) (node (node (lf 999886538786652302) (lf 138549404860500) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911276715) (lf 7527028273677414498334) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 950367282910494732) (lf 6510321693) (lf 6510321693)) (node (lf 3473719) (lf 12349390886) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 114361021104176) (lf 1204363)) (node (lf 95119098552453) (lf 810727101253779472) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221977645) (lf 6863008537417445982238) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272273) (lf 14966669354) (lf 15101272273) (lf 15101272273))) (node (node (lf 2885787659) (lf 3416479) (lf 7674638258362913259556) (lf 2885787659)) (node (lf 1053936882281627786) (lf 918813493921644560) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125358017388738) (lf 837761895305265192) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638233256) (lf 76974940848136) (lf 15638233256) (lf 15638233256))) (node (node (lf 10035389073414974177288) (lf 819744752982736926) (lf 882798990016872490) (lf 10035389073414974177288)) (node (lf 35737416605713) (lf 819738699897421848) (lf 35737416605713) (lf 35737416605713)) (node (lf 1504245711217672206) (lf 7084387492795500675124) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 134706416615604) (lf 7674584201973245181964) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261021641035644936) (lf 837769597188259894) (lf 130854634897468) (lf 1261021641035644936)) (node (lf 1396149973036711974) (lf 864790088797028380) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 2023623) (lf 7600977398250670227520) (lf 2023623) (lf 2023623)) (node (lf 3375377) (lf 6567779561946705330196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 15570763880) (lf 4630814725)) (node (lf 127004935774343) (lf 7600770206279531741200) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356244511) (lf 7527136360068471586846) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 116009483075620) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 810737552788455440) (lf 936838887815741476) (lf 42334217707533)) (node (lf 59926672416805) (lf 819738698689249304) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 9298086847040151207976) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389500973) (lf 6125057697579801018376) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638247921714299016) (lf 810740302842593320) (lf 1071986465095647274) (lf 7674638247921714299016)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 9298077846437966217268) (lf 5436465225) (lf 5436465225)) (node (lf 1007675) (lf 8560081960708442816524) (lf 1007675) (lf 1007675))) (node (node (lf 972878684850651272) (lf 1008913531397734458) (lf 1071984267414536254) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 927843783054671900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034163352) (lf 123151745450056) (lf 15034163352) (lf 15034163352)) (node (lf 3440925) (lf 936849887495585812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 114362363281476) (lf 11208302727)) (node (lf 57727112224777) (lf 7084324422609508073488) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228309023) (lf 1134993975838146590) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 122607358148656) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401546) (lf 878288798956634136) (lf 792724797909237798) (lf 918828891648401546)) (node (lf 130304007577741) (lf 8264852997332330070040) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162635) (lf 8264961094718503436332) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413527748780) (lf 855785093397463048) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46731190542357) (lf 1008898681950724136) (lf 8560145030894435418160) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 819741997224149020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573265) (lf 8265006136212335362102) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549853) (lf 8560226075896518934540) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164980977407000588) (lf 113262784528456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 833265998702641304) (lf 1008918473160097820) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826971) (lf 1044951121154342920) (lf 1826971) (lf 1826971)) (node (lf 3457321) (lf 97867541135396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 6494001601647080685604) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 7527091316375616405520) (lf 101716705222793) (lf 101716705222793)) (node (lf 175926223028272) (lf 7527082322370501181480) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 122608700391484) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 102265520603164) (lf 8560226090190170095654) (lf 113810124955783)) (node (lf 11142112670088564097038) (lf 7084324427007554584600) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 121510062301325) (lf 1008900880974020652) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662515) (lf 91268860657676) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 1135014320024813612) (lf 8707718984583891894322) (lf 1677910035)) (node (lf 101716973740181) (lf 927833887449874460) (lf 101716973740181) (lf 101716973740181)) (node (lf 729159) (lf 8265006138411358617658) (lf 729159) (lf 729159)) (node (lf 3195139) (lf 130851413655566) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 5829855753602429288464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 6641602572536254922782) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 130856850128908) (lf 8389369933) (lf 8389369933)) (node (lf 3391803) (lf 129753513033766) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 134152230699056) (lf 1597587)) (node (lf 99517413499013) (lf 79169669267472) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723839311917) (lf 7600878300367170224158) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 1728572) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3359103) (lf 828760198977306660) (lf 10403029131)) (node (lf 26941055131685) (lf 1134986279256653840) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878448541828) (lf 7527136365566029725736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 837756396606275614) (lf 130853292703786) (lf 79724190736521)) (node (lf 3288670225) (lf 8264961083723387158552) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 9297996781644673400884) (lf 131405532717199) (lf 131405532717199)) (node (lf 135805928259766) (lf 6494019602851450667020) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261056275853262856) (lf 107214598209590) (lf 1062957271447273532) (lf 1261056275853262856)) (node (lf 105015777091763) (lf 98961684070428) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 927847081992372288) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 9002749779680795328532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 12751192124) (lf 13221568645)) (node (lf 1035920284480454790) (lf 6346436645261274316816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592311) (lf 918821190503039006) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1062965521542905892) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136196747268) (lf 878304191582781456) (lf 1098968476816998436) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 918817891967795224) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 6715425585324827770924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127639757) (lf 7231862342004387381256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422724115) (lf 837761893560287267) (lf 936849889374634032) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 1134990677303164952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 1135006070466052148) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315707) (lf 855760899175579660) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 918839888039215168) (lf 8707800059272789360708) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 105557948629020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 9298086866831360507980) (lf 1007699) (lf 1007699)) (node (lf 3359007) (lf 882786895388966932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 134153572876356) (lf 13355835527)) (node (lf 101716168335525) (lf 8264916043329066860560) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691372703) (lf 6862963506918730334248) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547813) (lf 950373882396278832) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973579) (lf 927848735823216664) (lf 7010564480006927826982) (lf 1140973579)) (node (lf 1062946280693907596) (lf 6715371531134182948888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928551661581) (lf 837764094328520748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935630) (lf 936823494652952584) (lf 16040935630) (lf 16040935630))) (node (node (lf 83418980732527781374738436) (lf 810742501865848876) (lf 8560226095687728234544) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 918821190502694940) (lf 33538661834789) (lf 33538661834789)) (node (lf 1008921229322190992) (lf 918834385179476022) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25636585534) (lf 9003074034455920082956) (lf 25636585534) (lf 25636585534))) (node (node (lf 10478164998020038557708) (lf 112161125466188) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638710399027) (lf 138546787287068) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 950349690724188172) (lf 2056395) (lf 2056395)) (node (lf 3162419) (lf 107763145932836) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 1071947981785448484) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 7084387473004291375120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953575601) (lf 6863008542915004121128) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 129756532932668) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321764486) (lf 10939334684) (lf 828759099868315690) (lf 927828394321764486)) (node (lf 3288703017) (lf 8264916047727113371672) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 9298077842039919706156) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679253) (lf 9395732492) (lf 7852679253) (lf 7852679253))) (node (node (lf 3691241495) (lf 837768490630152227) (lf 15973417020) (lf 3691241495)) (node (lf 134702322573461) (lf 810742494416699420) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 1135009369000837178) (lf 581655) (lf 581655)) (node (lf 3293443) (lf 93468420816916) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 6715299469142098378768) (lf 417827) (lf 417827)) (node (lf 1126004372998013082) (lf 774706002158518302) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980386013) (lf 14161182740) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 12349423658) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 127554758180906) (lf 1204357)) (node (lf 1351717) (lf 7600743184681767469072) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 6862999530218191224862) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 122605479100436) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 7674611236765148987428) (lf 6198790635083801870468)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 819747496795750440) (lf 1630403) (lf 1630403)) (node (lf 860201) (lf 134155384815676) (lf 860201) (lf 860201))) (node (node (lf 44531361898509) (lf 13086916636) (lf 8707655929791062081578) (lf 44531361898509)) (node (lf 3288670225) (lf 810731500642664472) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 1135001672419541036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 129751768203276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 918841538447507508) (lf 1099005864776204392) (lf 10671546515)) (node (lf 828761849185206420) (lf 918828887084204060) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023641) (lf 1135009369000935482) (lf 2023641) (lf 2023641)) (node (lf 3547567) (lf 104463537258516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 129754318340146) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 6198817656675055681552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570745373) (lf 837756396941819934) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 15839420524) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3506559) (lf 855785095276511268) (lf 13624270987)) (node (lf 24741897609229) (lf 1008885487811330064) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 92364614467624) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 12349145096) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 927848736225869854) (lf 8707718980185845383210) (lf 114910844559503)) (node (lf 106114751733905) (lf 837753099212242968) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 8265006135112823734324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 25233784920) (lf 8560054939110678544396) (lf 25233784920) (lf 25233784920))) (node (node (lf 119307280490633) (lf 878307492936286266) (lf 130857453813820) (lf 119307280490633)) (node (lf 101717107859607) (lf 100060390408220) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 927853678659469384) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 8560081965106489327636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1949756) (lf 13221666949)) (node (lf 22542605918217) (lf 756683907067609104) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 918821191039942686) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564549) (lf 1004399485067329574) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 107212048072720) (lf 1071984265669705764) (lf 95117487743109)) (node (lf 97318390292621) (lf 6198817661073102192664) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 8264952087519248678956) (lf 13893214411) (lf 13893214411)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 92369916067880) (lf 855780690384879664) (lf 12013723795)) (node (lf 133603213615283) (lf 9298086838244058185752) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448785) (lf 837769591886659638) (lf 5436448785) (lf 5436448785)) (node (lf 14020088513050675347516) (lf 130851279437836) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 1071986469256396904) (lf 12550627475)) (node (lf 106115288719513) (lf 1135012667535654940) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 1135020364117213262) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 1098959680723976212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 129757942218856) (lf 13745036271623)) (node (lf 128104984289447) (lf 7527082309176361648144) (lf 128104984289447) (lf 128104984289447)) (node (lf 105565935583390) (lf 774711500521963560) (lf 105565935583390) (lf 105565935583390)) (node (lf 7047274535) (lf 116010422599730) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301854223) (lf 1135014318682636312) (lf 1044936279760633894) (lf 5301854223)) (node (lf 3288686607) (lf 7600815246673852039192) (lf 3288686607) (lf 3288686607)) (node (lf 114912724082829) (lf 7600923344060025405484) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 1071984263790657544) (lf 7047094321) (lf 7047094321))) (node (node (lf 810731505810817156) (lf 878307491996762156) (lf 101167015624754) (lf 810731505810817156)) (node (lf 64324987412501) (lf 774711497837576220) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1008906378532257846) (lf 1990867) (lf 1990867)) (node (lf 2064608) (lf 104463134605326) (lf 2064608) (lf 2064608))) (node (node (lf 1288063580368977934) (lf 1008919579315667022) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 94905178124558541550600218) (lf 6862945487022662680606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 950357387305697292) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 134151425392676) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 12349472816) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 711647907975233552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064438813) (lf 810734799982854174) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556802128) (lf 14966620196) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 756688309946753158) (lf 3219847) (lf 6567833613938326896676) (lf 756688309946753158)) (node (lf 129205167038635) (lf 864770298930003984) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 837761894499958824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 1098994320709419076) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361882121) (lf 810734797835231262) (lf 1044936280029069354) (lf 44531361882121)) (node (lf 401425) (lf 9297969744653746339864) (lf 401425) (lf 401425)) (node (lf 12322785372643846045710) (lf 819754093865517108) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 138554908754148) (lf 6493992581253686394892) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 936853181466918972) (lf 12282159239)) (node (lf 1098979476296204436) (lf 1135001672419213340) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728663) (lf 105558754000960) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 15973122068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 12752191550) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 6862900443329807499280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 8264979101420431556638) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 950356289404665892) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 878294295977984016) (lf 1098979475154960420) (lf 1155085)) (node (lf 59926403964941) (lf 756688302966538264) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 8265060171711282511912) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 1135014319085289502) (lf 8707800044979138199594) (lf 114910844559497)) (node (lf 105564995944592) (lf 7527136356769936703512) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465229) (lf 1135006070465953844) (lf 5436465229) (lf 5436465229)) (node (lf 8389615675) (lf 792710504258076684) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878684850667668) (lf 102265520816186) (lf 8707746012778725933118) (lf 972878684850667668)) (node (lf 135802505322675) (lf 864793387331960860) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 113255335444552) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 7010564470111323176980) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 129755123646526) (lf 4764852231)) (node (lf 57727112241161) (lf 6641602564839673528336) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228341791) (lf 8265069173412979130398) (lf 4228341791) (lf 4228341791)) (node (lf 16443580645) (lf 122606955495466) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 1008913528579162128) (lf 7010528451209908797478) (lf 774698310208405636)) (node (lf 130303739125901) (lf 6862900447727854010392) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 819749695013699628) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 7674611221371986198536) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 927848736896958504) (lf 1062946276330930224) (lf 15944596496403)) (node (lf 133603213598867) (lf 756691601501437980) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223377) (lf 7527136373262611120182) (lf 6510223377) (lf 6510223377)) (node (lf 16980599029) (lf 8707718963693170966540) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537051025429) (lf 1135014321366990912) (lf 33537051025429) (lf 33537051025429)) (node (lf 101716973658265) (lf 123151745351708) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810587) (lf 950349690455752712) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 134156257230956) (lf 40133852274697)) (node (lf 101716168319113) (lf 9297969740255699828752) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187619047702576) (lf 6862999535715749363752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 116011228921918) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 107213926793244) (lf 8560145025396877279270) (lf 113809185431687)) (node (lf 2886000655) (lf 6641602569237720039448) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323589) (lf 918828887084433452) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317119488048) (lf 6493920523659648335884) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 98966046916740) (lf 1008900885470511148) (lf 1062947375842558002) (lf 98966046916740)) (node (lf 64324987297813) (lf 864783491727163420) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 7527136375461634375738) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16913268928) (lf 765690006005432334) (lf 16913268928) (lf 16913268928))) (node (node (lf 999903581552459926) (lf 138551552344148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911211163) (lf 756691604454309918) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 1044951121422778380) (lf 6241820749) (lf 6241820749)) (node (lf 3506487) (lf 11140562982) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 127555160834096) (lf 1335435)) (node (lf 125905692598437) (lf 819734300642738192) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977629) (lf 7084369466302363254814) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764496) (lf 14161412144) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3441021) (lf 8560081973902582349860) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 927820693310603280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112163408068740) (lf 8264979106917989695528) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315742795) (lf 630578718649188360) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750796) (lf 878301993499017246) (lf 936842186350624810) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 7527091320773662916632) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 837768491569725492) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554908639412) (lf 8560027917512914272268) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 1098982770468175932) (lf 10330573011789929414664)) (node (lf 1396149973036711958) (lf 98960878764060) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1630359) (lf 918839882737614912) (lf 1630359) (lf 1630359)) (node (lf 3408145) (lf 828752501322055700) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 15839199340) (lf 9463472261)) (node (lf 127005875298439) (lf 711647911599128592) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592315) (lf 7600923336363444011038) (lf 4362592315) (lf 4362592315)) (node (lf 8929278100447367282850) (lf 122606552842276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 878300893047848976) (lf 1044925280483246116) (lf 42334217805837)) (node (lf 33538393350157) (lf 837753097467166744) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 1008898681950863400) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 6493992579054663139336) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 819747494782369827) (lf 9003074050948594499626) (lf 936845489248256140)) (node (lf 32439284441139) (lf 9298023787849274884120) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 8265069185507607035956) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 8707655913298387664908) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 9003056047545201262654) (lf 1269787)) (node (lf 9076653869361651925142) (lf 102260219002908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 138546787287112) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 130854232948756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 127556503011396) (lf 13355786375)) (node (lf 57727649128457) (lf 774698305577123856) (lf 57727649128457) (lf 57727649128457)) (node (lf 516127) (lf 9298167906335885885470) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 950363986791481392) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 774708756306296856) (lf 7010555472807673069606) (lf 918828891447050372)) (node (lf 130303739076749) (lf 9297870665461944008728) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9297978762848117375020) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 1044936277747367944) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 1071961176730484784) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 837756396002066460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 100061195862070) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484317) (lf 8707800028486463782924) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164998020038606868) (lf 123158389325896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495894168) (lf 1135019264605519900) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728715) (lf 950340894631034892) (lf 1728715) (lf 1728715)) (node (lf 3162411) (lf 12349374500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 828753601907441700) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 819734302656217104) (lf 128105521225897) (lf 128105521225897)) (node (lf 175926223011888) (lf 810740297540993064) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577781927) (lf 116012436029500) (lf 16577781927) (lf 16577781927))) (node (node (lf 711647915559436422) (lf 107214866432028) (lf 8707908129171172032550) (lf 711647915559436422)) (node (lf 1360121175547920398) (lf 774702703623634968) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 130306155323533) (lf 1135001672419442732) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315699) (lf 93467883945996) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 819754091852234787) (lf 104465953177660) (lf 2080579607)) (node (lf 134702591025331) (lf 92364614205468) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 9298023806540972556346) (lf 729111) (lf 729111)) (node (lf 3227907) (lf 1071961174448783374) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 855786745484361882) (lf 6715389548831227346974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 1098994316951322636) (lf 6241755165) (lf 6241755165)) (node (lf 3522875) (lf 15973269542) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 12349489202) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 927820693310242832) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311901) (lf 819741999237611550) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1826876) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3383707) (lf 801730897652367396) (lf 11476770955)) (node (lf 33538393350187) (lf 918813494458548240) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 7600923341861002149928) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 666607515668217864) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 878304192522305566) (lf 1098971775351881770) (lf 97316511015053)) (node (lf 4362477585) (lf 9297978751853001097240) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297862) (lf 864790089333997620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206715971502168) (lf 765688906493804556) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1261056275853246472) (lf 1008906383028650038) (lf 1044949469739221052) (lf 1261056275853246472)) (node (lf 101717107957927) (lf 1008905279020367900) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 8265069192104676802624) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 6494019607249497178132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 13153894460) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 6641584550441164013584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 927828389891997726) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1062972118612672548) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136398098436) (lf 864780748316999696) (lf 1071961175925178404) (lf 81000834017453136398098436)) (node (lf 59927477723173) (lf 927825091356753944) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 6862999537914772619308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639725) (lf 8560027915313891016712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422773267) (lf 837761900606865448) (lf 1044936280431722544) (lf 3422773267)) (node (lf 102816619602099) (lf 918817892505059352) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 9298167918430513791028) (lf 5436448841) (lf 5436448841)) (node (lf 16846250171) (lf 882782497342455820) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959676955) (lf 918841539252813888) (lf 8707908145663846449220) (lf 3959676955)) (node (lf 106115288719541) (lf 918839882200645660) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007691) (lf 1008918473160163404) (lf 1007691) (lf 1007691)) (node (lf 3408159) (lf 936830091722719252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 127557308317776) (lf 11208417415)) (node (lf 92919941079177) (lf 9297933711458680799248) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 7084324435803647606824) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369543845) (lf 1044951123838697520) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973575) (lf 89620398899224) (lf 8560090982201348735014) (lf 1140973575)) (node (lf 1062944631225090188) (lf 6862945483724127797272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 8264979109117012951084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040902862) (lf 1044909887320457224) (lf 16040902862) (lf 16040902862))) (node (node (lf 83418980840614172431630340) (lf 878300894926897196) (lf 8707800048277673082928) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 927828389891653660) (lf 33538661834773) (lf 33538661834773)) (node (lf 123159329751184) (lf 8265060179407863906358) (lf 123159329751184) (lf 123159329751184)) (node (lf 25636585534) (lf 81373390077966) (lf 25636585534) (lf 25636585534))) (node (node (lf 1302559) (lf 112163272949836) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 1135030259721961500) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 1004392886252634124) (lf 1663131) (lf 1663131)) (node (lf 3277107) (lf 114360215797796) (lf 3277107) (lf 3277107)))) (node (node (node (lf 84122371432581) (lf 3375481) (lf 6494019616045590200356) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 837748700360425488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953526449) (lf 7084369471799921393704) (lf 12953526449) (lf 12953526449)) (node (lf 860263) (lf 129757338239036) (lf 860263) (lf 860263))) (node (node (lf 927828394254614662) (lf 13086818332) (lf 792726996932493354) (lf 927828394254614662)) (node (lf 4362477613) (lf 9297933715856727310360) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 927836086876094508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566549) (lf 104463000387596) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 837768497676632116) (lf 134152767569980) (lf 10268893331)) (node (lf 101716973625493) (lf 819749693805658140) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540279456575832086) (lf 918836584202731578) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3318163) (lf 96766955749396) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 6862873421732043227152) (lf 1351843) (lf 1351843)) (node (lf 1126002723126591642) (lf 774706002963824670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 950349691261059092) (lf 16980353229) (lf 16980353229)) (node (lf 3375425) (lf 11408998442) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8630281c503da036c0788c650ec22274452889f10e6224441493570bca17f46338c6b0dfe4b829abc6170a520244630535588ae1d7a304c5a70a9218229a9d1cf003d38ae36e8e2aa6a31cb496c534f82aa319a9a6c153084a075a9a5c65304454d0e3029342a693181422e934900a207ca9a4c60508ba4bec94b81c1003d4d1e3969321a642475a9a2c5a70a96182a2c8c5910b324d0e22d91e0a683212499fc89f113a1d8299ec5ed25a14cee39a9334a60b1ffc402889f10a61ef4428930503c54ce662f832b061a403a99bc163003d4cd621b92f4a6674b440bb885503c61f1e40487c6a66317ec2ab8616a65f117c8f0532d88a61d72995c397265322143f553278bda16ac9688199264b2134991c8850f514c868f792d8a63f1cd420292cca63b1ffc402889f10a61ef442881e3263716ec30652df8942131441552cd887a4b3496f52a1a542227297ed2fd0f794c6600a80d6a62f154c2638500a62b193436653138986141a988c32b201d4c3e4298850a61b05141a8530b837a10140eb5309a5521e9a94ec1b902ee4a740f151f5a3ea0662048c4a10a25023e047800301214c1e07081e6a60b15dc306530382aa1ed62b187b4a6030cfc1fb52ff867e0fea97ec89f10914bee302845d25f306340f752f78c1a4bd642492f3913e22743ae52f1838603a40f652b38b4a158c95947f190121fc2977c85110a62012976d2b5105d4bae0bf8183003d4ba642492e7913e2272972c33f076d4b8e08181d4a5c3107c94f52df887a1d7296ec1c50c0a47841fd8187031a0d5296dc84923b14b6622a875ca5af115c0f152d588be06348f052d3888211c2968c5ab0c194b3e3ae92cd913a227c3ff8470a5970c3423952c9912a224a963c897106215c2962c84b23b14b0e05986b31e0d4b0626092bf905e205e44a88169063221441852bd8ac6167c2b8920d23b14aee396929f25731d7495bc893256b225445052b38ae20664958c82f112a1e9a3dac571106222143da81d6a55f1d243069201a402224a956c185035d1f1642987c4a557480c0eb52a9912a1eca953c723254b21444298888a5471ef4950c89f0ffd4a7e3968748a53b075c94dc7bd113e1ec294cc18123c1133e0e484cf0bc54a5e0e181ee841f00d41075295813e1b52949c6790cee166a948c6a90db1495e100867924ad4a3e01f80d6a51b2224945c8530f594a26326868ea50f193c34752858c9a1b3a941c11f019d4946351809f059e0a5a923c66f24a1036633a86d881ab035400280d88f97491c3e552818d460a4a93fc64d24fb19bc133868ea4eb081493a527b8d3a0b7a93cc66f04ce48f202cc0f700b2166a93bc7cd08561fee43487faa4eb05141be922ca4e7029414a5271840a0ddc37a83549023211c408526f8c9a48e2936c7d30f9149ae30f862d0d9d49a606b926789da13f42f15265828a00fc0b352638d321aea930c4790661497e241856b0921497610286250c5a09040078358a4b7081400680150482189c1ac5259808e05ba92bc061047d495634e86cca4a707240e3801ea4a3016c120478d911e1e32927c89f10fd493631686d88ee31dc4000524b838e0fea3bac7750001492632c86cca48f21f43fc486390fa218a24ec48509f612723eec88d0fb91ebe0ce87878f0e1eba922c5dd0a0921ee38481610eff1dfc43d52438c3221844468856a483121424e523f80c2166a43cc86910f148f602d823c90cf08e411d800d0c4a0a623c1c78310cd1f4e44687d2a47707fc024865f044d48e6334868e90bf18643c1885e8d3f1a7c35085e2a46f18dc00f82370c6e007c38d9235831e0eea917c25b03fe48cc112861b0c3a48ba919c003000a08f431282948fbf1a8c14a477b8ef61f7a3c5c7d70f15126624280490cbe1262918c4850092197c24d47a382be1dfe3bf87a28faf22343eb522f847a003414a45098b120eea281c5090b96140a3c8c8470f211dce01581d1090a02540fd83e105161f5c3b9878b017a134c24e522d8dea0d5a915c1ff0092197c112522990c6489e43e87ca80631914018821090b31ab405582968ef31de442c86188dab1aa414a46d18da2187436a52258f2a03f644f87bc81f703ec00680fca4471bd41bd8714a4430a0c13e86530d19487e37a864f0e1d487605286a30531486e393847511062214401481b8d0a1a1c5f5469590e6206a349c6950c361a4a75fc24d048a3afa90cc6010aa2131c2905217813e0b1c06752158d560a52909c6a70dad48461ff873d8e7e1cf431b51eda3da07d4907c1c3003d1a9e35386a50bc54836425920b912a20ba904c5f30ade0754903c831110a1ed2902c5ed03aa182c901c7b32403225442551ff898a13828fec1ff04020a02415c8a70a1a1e163c2882aa3f719a436c51f98e761d6236fc6a905311b7636f86250db947de0ce91f58f7a227c3d251f3837e1cd40f291f18eba47be3e28853114d0fe60de840b07c906d60da858903550fde1fc85e107ed47b60c381c103e947ae327868ca3d3100423851e78d7a1b0c31b51e5a3ca2ee42018b8ca3cb101420d8cdea3b706e48ed51e38d7e1b1431b51e1838a07ba8efc337072d47762d88722a3b710ec8eb51d98b3e179c30651d782fa078a8eac54f0b5618428e9c5e90a8a47462d58608a39f027405085e2a39b05141aa51cb83ee083a8e4c03f01a1) (ReplayFast.packedGroup 6 0x4bbc9b153a58ffe4e8e1828474a74322943edc8730fb51ea639d8ceb17f616a40e293a315ea4cf44248851109a4e8444f8853110a0fec3f388890f520cd439393a5126633329d2c17b0732093c0ce53a38c0a17b42d4860d25324e86424889f113a4e7e2178760a73b1cbc9cc489382aa075a1dac3b511254d362fc8153269a4c240cc539b8e6a4e662278c5c98d716c46355397a71a1c8a9c7c89f113a4e3a5f0c56302aa2f829cac605031a07140fa5393884a1c04957538f889a1d729c3c1bd0816054c0eb537f8b2e16541db53618166075299dc0e326731d6c2df8510a65f131c2f153038b52476438292a6a5f317ac39692f6a5ab1ef444e81e3251b170c3ae4c6b83324a343914c678f62076262dc749112622549bf4b6782b617cc38287b495b3104c226903c835706ac5b343b5912a22020d5c1ab18cd0ece1d98599076906ae0d58ad925aa31ac51ec5f902aa4be20d5d2d518d617e462d81ab147a06142d983c7035e053497c8c668f731ee44298898a5f31cb42b185a30dfe4e3a96ac1ab0eca28f2967c5f302aa05dc9594c698e5e1c04206874898bb47c40f14a3d96ce31a451e8c5d254716a42f692a18c1a476e4248c65913e2274631c7350eb531862e685cf07f5317e2b18be18dfe15c251ecc5b12662f8422b936118d124ce30292d488e3101c23849318bf216c437f9302886b10dc96741ab98be24cc56c8b6703562f8421a8c668f67078c9518474886b05dc0dc85b102aa06643d2889f0f7a24c20d5c1ab0c02316c0c6932f18ba317c4998ad916ce319c2f98155261610d43d94933a3b62f840d58601126616cc30b8c5f0886318451e8333063e28f45f080e11ec2406c28d80fa98c314a42ab855518c2318c63284a1098a20ac3b051db835618042d98c5b030a2d9c62f932f18ba10148ed92a1147910d644a880108694a8621b8735063e1d74239d2a108e5476e0d589330c02185c2aa8c610d261a1462cc6dd20d106ae5b38c5f18d24d8c4248851113e214c3de880503562b6421a8be1037205dc498c43f03c510d662d8605031a4cbc62e840525f106ae5b38c6918be4d8c4288853100a212c44a87b31092227c3de85ed1266316c498818526722f840dc9393270e28f499d91db03564e5462c939703b24e4462e843503ca0414239539798b624c42028c5d27234e4419f803b070d4e5620b902ca3b74d8c4288853100a316c1e18c59082e476a99dd3631096225441787b30bda16a462d8931029a4c2c0eb81d518ba105c059873b18b2318c1e18165067e319c2b1933b0ae14e4e5b38c5f18d6107c634933917c24e4c9b153878372317c9c39394a7230cfc1c59391070d4e569b1939318b606144988405082e317462c83c3067e06ac1c5838700fe4e463868224a70f317c9b1884b112a20bc3d985ed0b5224cc62d8931029a4c2c0eb8c5d082e1cec62c83c302ca0cfc6338563272215c4631933b8df61d641c486c304494ce65b38c5f0c0a316c0c2932f18ba10149b1885110a620143028c5b030a4cbc62e92f9886611c2499c5e518be316c5b38933270e17f45f08c6718d606e42d186ff083e1ed4981814d02b62b6462c81850b660f0c0d7493396ce317c63485a926c6213444287a925f224cc5b38c6918be4d8c42588950f66316c0c2933b17c206e49ca8a3d16ce179462d85ff18c602cc0ec81d5080a105c3aa814d18ba316419f83c3071524ce5b38c6918be4d8c42688850f5216a449992f995b24e5c99c45c78b9e171c97c539782e605dc99d8be092672d9c6348933272b2d9c62f8c6b083e31a49b18c5b030a4cec5f0939390a2214c402843f08e124ce62d85e5126617fc6318c67272205340ad8c59078606d403f8c61092e123481853918ac64d8c4258895105e16a42b7848d18c14cee2e38c5b265e4cec62e538f8ae220bc44a88a10eb54e369058880a71701fc03c801ea7131c14391538798b6063430285cf0bca17f497d81ef18ce31ac62f842f083e1bfc95d52af8b5217ac95753858fd24e0e44a87f4a703227c3f3537f91021c8a9bed2e710fd4dee2508839913e20e42bf52efa5de11d29bcc5c325b14dde1ae8fd6900f20244035375914a20a64398828a6e7055437f92b2a5c301bc0ce51db863e11da62dcc5b25c2476c5f0537182aa06628edcb670372476c62f937118d21d94635934788aa4d1a9b8cb6726df06e42d485ed0c1a4db6424936b913e1ef49b4c45123ad4d9e0598f06a6b71c0439151dba3b61ef444f887f26b54d8e2d4931f8bda1832970cb6718b64b842ce931f18d216cc6308ad918ce05ec2b185f302aa06643d38895105e15bc62d8ad902f606643d6885311121e9444f88390afe12b4393531f98b616742c485ed263e4d0c62e935f8e6a112497b531f98b64d8c62f52e196ce316c970931f26be31a29a7c89f113a4cb299cd34f03314c7e2d485ed0c1a212444f87e7113a114c3ae872b0e6a31740e2934308b605cc1fd8335072d4b8662d8c5f087a4c7c62e936318d24ce49708a3d06164d9623a933f0ffd4ce60c083d726714d8e21e93618b5217b49a0860ca6bf1d9463585f90e5a4d8462e844908261d7444e889f11224d7c3a453618eca31ac396934303022b64229875d113a227c43f91dd26bf1bfc63343f9866e0fe29aec6850d6646929adcc6126b316b49abc6850e4d)) (q (ReplayFast.packedGroup 6 0x541ab5421830207ba998c60126614a5e3029296a61b081498652478402491a939c20324e548f6100923ca52b080c94a521d84064872911c65d244548b6102922ca42b080c90a46df84061b7a114c1ff0451089e0ff8226892b121424a449b890a126a37cc5670df1052e2b4814a844707fc111422583fe0892110c1ff044108fe100823e84830804120429184060a4230bc6010c2d08f6100823c8477080411d4239840208e2268c48909a1125e24284968a43180c29044ab890e12aa14cc20305310a4e1018292852f080c14b429584060a52291c6030a45147e301851e8a4b180c29245278c06149a1abc20506ad0d66102835886ab08141aa4351840a0d421a9c20506a5473610291cc83e718140f941ed8c0a07b28f0c60523c107be30281ee83e318140f8539588be4e52928c20324a149e6100927890b3080c42c522f858a48ba0fac60503e9507e1a18636a83b16ac0ce932523a11ebe2d587af23b1506e26385048f5f1ebc42a5419a5e2007aa0bd37d0e45505601b8086a827193c38786270d1d50460bd839aa81f114c97c540d86de4292978c60525e1502e22f818d076d39962b58e64a3ff1c1c8ff4863863a1bba406c863101950262fc81bd0826075a963c0af0a014afe0dc93469047214c41151ff8ac617e421292be902f20d444c44bd894247fc25e8817103d4afe3a4815b258d12ee95f84baa71b4e34392540781d203b400f4be18b6217e45f054058d161c9aa01c1b926d15006209872f255d4e760bb939ca7ff115c62e53fd8b6201cc34593f78f5a0672182c3050ed14fbe26393cb8bf6154427f52998c024a6262dc72d0bf210943808c5aa697220438f52df82ee078a927c5f302aa4c2a90dc5490ddd0cce0ff934a860b4b7c18281ab066610d4579831b0d0e4f2a199d2df060a06ac9fb83330b664fba199d2df086a4fdc96f830519be17f430081ab0d0e0c6c66d86930b5a486c217844317f2060430b901703e6049c1994825a49e20929fdc7390e6e18da9fcc55309fd4fde9d981aaa7eb173c2f087589033221440c53f3a64a06523ddc8090f754fbe9f78cf4886b1cd42028434a7df4fbc66f53f18e6a10d29f7c68b0b5a1cd421b93ed8e4e4bcc43f53358e6a4cd430653eba54a1c9a44ec7a5113e227495ac73508921d723fac3f918c64ad43fa52f78bda1cd40de844f25ee15dc62e43f98e6a11241fc53e981663c0a96fc30519b206ac96f8af527cf16c49f2c687271d4f3e184913ea71f1cd4393938f10fd4b7e1828cd9037a06ac96f8bfb0d0e1cd4227875d113a227c43f8c5d0aee1c9a989c6e90a1a1ac498953c18b521cd422792f6a5bf18141828cd903564f042fe86870b66185c29492df14aa0c74631889d113e21ac37752df8c0a16cc30b85290e6a11342aa855719c61d7467392df19c94f069518ceaa75f032400f456f8ac615ba9d6c0b303b14e462f992d582aa4aca417c88511061c9a182c305105e06ac221831b272215dc96a889f27594e460d5844306364f023f5c7c1110a1fac9d353619f4e3cd40e8914c905f0c140d5882f15ea1a1c2d893af0f5b1eb442988890e4d3b2625084be905f20bc2d68ce2905f06ac182876d0b661a1c4b285fd03721cec9f28ccd030a3b2466083c3067e4d8437d871f19d222042b185f3112a20bc2b8814d272206c29b0c75907120e2c02293ce9d9306ac3438ec90e4d4b5e2fb93609d93220444a882f1d9233a23dec89f0f7a4b5a764c5f31d914f9634393690f7a227c43f87268f6b17cc3da53e382b61ed29f0c04502d14f7e0ad81d6a7bb1524671484786ce0d840eb477d8002211c3be53db8bda06e499946d584061b529ecc17703314f5e0bb93d582a606629e9c1c90996178a668c06d0339294652880b319a14f4618486eea79f196411253cd8ac605342b853af82ee4eba764c56302b61c142b847a98b2e06b2182c7a9060a2fec0d5831b0d0e3b2456493cb8b62110490d53b783a23c12764c7a9060a06ac3438bfb063617f42d986010c2e2ff429485ad0e4e4edc443483590a620d23cec8090f393b067738ec104923b223f3c89f10491f7e33486d6860b1f7c18287e6a7931cec97f53c18d0e486a182c93307ae0c12988c037019d0c160d5830526211f7e3f385fd0c0206ac2d992990c2e10bc29483052781067e10187de832b067c2bb81948fcf1f9c0d553c788a64e9a3f3c7e7278e2bd42d886012762222442987ad275e05cc8f047e7a78e2bd42d8842f08be33340bd822d07361f9c44f87a5275d4f1e2fe86010b664a6430b842f278b14a49e1c30927831a1c9dfc6ef0ec24ef6973886aa777170c2dc81d6a77315dc1cd4ed58ac6168c0ad87050be615c2428d36310a2214c4028ed4a76f1bbc438c87310e14ed60bd9326a76716a49b1885110a622249d8c6870e4d4ebe0ce807319c54eb63ff8474a6e316949b850a7830218140f681b3035e03a485353ab88a608b49d2c30721ad429e0b1938a9dab0c1423b47a983561ea49d28ed5088230049b1885110a620149d14ed58e7607141fd8205066a24cc22081ab27520f5c76a8cd515fa16c40bd83970fce227c3ff887f0f4a11d4393825703393b562d4936310a2214c402888908ea1c9c12b824d04a63b5487290a700aa08fc01d861b04494ea63029298a74f08b41cd53a5885e06ac99f93a4a5df) (q (ReplayFast.packedGroup 6 0x53fc2e2816519c6125c6728ced091a1acc3689058a9ff33b467494ff19822e0c212815b1f09208e41188a6a9ff53d4a7d54fda71a15b2a7dcce519d217145c18305079e06d4042808314aa0354671849729f302cc2468f00a9ef1cbc40954f599d217143b685b30bf6185c67185290aa21684673896789421a144178827114652224b2c5c50eda16cc4b2896702c605945c1801f060a01f41e781b2a9e71c4ca78c70702b610947e347818f022222a77c5f3037215bc439882d020603f40f254ed8c9e47aca75c6270e211fde1f287f7113553a6901860ca9cf2224987860ca9cb060c04554e38136033aa70c83f0e45537e81d836b1fad53760c281b2a9b701f40c181ac8e531a1c39454d98b7e138aa6bc83f0e3d5356987860ea9a7010c24b54d18b3206baa67c5df0a09533602194cb8cb6126aa64c4a12691531e077801ea98b126c32b8504a987016c12054c1a9421d62a5fc0850369490e92186baa97b02140d954bb8a26042437754b9907e4f8a90fc387243e0e3aa5bc599036552be414884ea93706040d95453a71a15c2963c447037e475a66cd2e728f92bd634e86ce8f57015413f45c58b8a29543d5854d19c51eae3b48ce919c652bc5c18af502aa171452a806f0eda1a149608ce50be617f4a3d8ccd28a6065c3d287a70f5603f4954920b0d2a526c2b784bf19b2122c25081bd19ce07542a884c7258d514e57a85c514aa01bca57868528f633342be8177097e2fec40a893325ce514aa4dcaf50b8a29545c18933293552d618786eca9372fec0bb81b9293552ce0bd9370a96317743ac54af8b622bd2a56c829114a1d82960c48d0bde4b042b754ab81c6216aa54c0432481529e37b91cca94b14349ba875aa9474ac42b854a18bba141aa4fc03d011152760578506a93703840f05443837e510aa4cc8290f85525e9fd85e2a79b1bec9e65495807a00dc281549389fe010c24d5491a5ce2052a47c03f019d523676a8705272d522e38c83430df1522628694878b7e1d6aa42c0fd25ce4de69bc9368a9071c140ab8c6aa9032284964942aa8ff16c462d473f838a0cfc9ca83fb07ee1cfc939547d8e5a1d6a8f8c0e108ae47c40f3547b8f5a519aa3cc1c503e951de01c8088a8eb00540b354738f0e22a2a38c0370a0151be32791eb112b189c387418983122252a36c0a50da951ae39a875ea8d31a9c28e84d0a8cf05ec0ce54658942143aa31c03d092d4f8e37f93e2a8c319543664ceb8136035a2e2c5c519d6339429f8ce2911b063c4464ceb99d6171457a93310b0a338c29a8ce72432036c0788bfb02ee115c3b088a70f8a079aa2fc45727b551760bb81b903c14f76906856c99d733ac9ee85c4a8b717b430681b9109203f40f044df891a15bc26f9457904220caa1fc5e70e0a50fa919c51323a34dd43af4717a416212c30544bb8bde12ea2e2d1d10e2e155c6728ce30aaa339c57a85af0d0a48cca2b84c5033215ec0bd8177199a2fec4998cd9170617dc0de87270e6a171444444bb891a12ec2b752338942131491987a4a8b3143437487858f0a21d2a2bcb8302aa33a2a2ac14303d9514e6318cd8a8a3061c00f544f8e5a1d72a26c1f3289707b40e28462a88b1acc37654318d0a417a44ac34102951c5e44a8717286150ce263851e8e2f5114032889515ea33a42d29033170617cca198bfb19c61a1482f942f0e4e09dc41388810272482c06d80f10ade339c25785128e271c5c30f8712a8931bfc2f89447a72e15c2a22cce915ea05545c154438e6a111c62e5431a0663ab413d943120bd474657a8ceb23a22e0aa20c5e70dfe50fe305920d0ae150f60c3814aa87719d41205439a41615ba3bec77d108150de96f94358f8a229c3b0543399d22bd43dec17726e206e43de87a4a73b12c441c51d1a3a24e7442654318d0a338a9cec5b1273a338aa17c83f285b16c4393542b8bf21cbc2098748a5634ac40cb5235846248d2a14c09f01ad4ffe39693fe89831a14260479f8ee21e7aa13c6ff23b95096024865f045150369528610a7c71a14394539d907e4d5a9a4c4c50a194af61bc8261077147462f691d0a5030cfc1d952338fce14323bbc777017548262638520a3e7114c3b051ed89ca178a75fc72d26a9227e32884948eef1ddc3c747758eea1e2244ac3051705223e02b859a911b062400f48858be64f8a441c18d269121f630291ec90e7158c9044869837e4e72433c5e7257921762d4935e90b7113c8f9485786da5032107c64b041d214e1018866908b080c940480984963afa19dc203246500c60fb803083fb07f419d433d83fa0cf2145c1fb0515123e241848e8923120c24844938906124a2b9c5630ae508360fb820c842307dc10845718ac615c22b6c5630ad9082e0fb820a8fef20243fb47e590121f922e2c8530b891e0642987808f37214c3cd481d90a620723bbc87d0eed1dd64478774904321cc410479990e61e623eac8730fa920ee442883a907f2214441483d912a20f240fc895103d204e44f883e8fe7227c3f947d9913e1f623fec7fd10251e8643487a0908722344214771911a1dc230cc85b0c31210e42b86189083217430c45c5908a171241fc8410b8920f642185c48aff20fc2bf483b907615fa3c0c83d0afd00063c080008eef1ddc00053998e6a06fc9cc422f8cce07e60fc822ea8470fb4149862d0522) (ReplayFast.packedGroup 6 0x12b423d9447291a238446f8b1b09620dc4ae59343038a1cec0c5818703e24b741fd83fd0c4e18b437a80a5003e4a4414a8453042a46e41b790bea91b565458d544789625232993c153264e1c142f99446a64f054c3f29545264e05cc0bd8c1f2686351aaa2c1531ace05ec7c38f851efe066463587a506c24e0417483988fcb054c2058f8486e30dc4aea8b1a86e312c43828ed502b6573441b95450fca0dc23f1ced502b6102c19b87e2abab1fd459355d38382178aae8c03701a1573e2628510ab9b55a458e55cb98b62d2aae4c15308a2475aac6d58d2b264b1aae3c73b07f55716070830f022d570e0e38354a56717cc95955c18dee0d52a28c18b28a1532629f94c8ab6b1284286532d82aa16940dc91d6895b56d4256932d07a20f2cae087650e26551c5a5842520915706ada932d2b7f1c142f995bd82b656ee2d194469f5f0d747d755b98b4616b459d55b587a212b49968ac10e0a168c391887f25ce1d94a3e8ac4895b4cb41e295b5095956de0bd817716a912b63b295b70e0a055c2d89449175a05ec2568bd0ab6f16c45ee87012b4156d699695b508f61d941e281532b1e51fcaca8d688f031e0439355b5ab624cb2ad9c685183156c676a920b11021c148ee4371866e102c1b855af902a12faad6c30f202d56ae2d19452ab5317cc0bd92d4ab4f06e496f55998d661cbc3a5532d8796563c3b295991a7a0f1468783d1161616c499688a32b4b20fc39386851a5556663b283d107960f14acc8b91160228f468955998b461d9423d95992b471bfcad0c72d2b3f1c8cacec87f2b374b9c3ad559987960f445878ba12b2f0554acac4531f0d4e5e9cb856cab1b05f4ac655938f8a1fbaac8cf8506ba3de2ac7c3d1079605aa957c7010e5e1034957558d888e477a8fac7050959475e0be91f523ad1f8e3f18370ab17489c3c755898d721d2aac3c2d92b0b487417055838e021bfc69d557daafa5614ac190ff057a3c72ac2c29d05660ac478f5583854a0a9c797557daafa424c78782ab20fd55f6abe8f0d056e420aac0c29d056a0ac488d557f854a0aa48a7557d85420a7c788419182820642884d1531e720aac884557b808a55e632e8228aaef114c22b844d182955b634293be8e4b359c3828d10896316a4ab644ad8ac612b44168837241620e43c38881033612c43925545965255a4593541d82ee47d496f488b80de50722b9d37d0e4d12beaa28726895b158c2b984af03361e943c38839111612b2257c4af096e20e443f8724aaeb4ca445192b4aae716e430655718ec255be974860aaadb168c2d88b48aaa719b4335859aaaa3179c2b854578a7e4b023e5c5ef09c6515c2b8442d8f9610b2815d55120554bd697a860aaaa355441b09552aad7196416b8228aad3179ca23555582f60662815d0492aaa40aaab3cd6908aa3152ab2c47b2079558e38285ef288d5586246856eaabf205c94f51af8d7212348d7555d8e0a29baaadc701282f1cb4a0b875caab31c8c952860aa42b0fec90a83f6aaaf001414a555586ba3f9aaa9c36b1fa9554681083651fb1553e167819eaa9b16ec2dc8c5caa970c8417047f18fe222a2a24c5a328911f8e41a87e2aa9311248ef55478e0a1c045a55545a6fa4ad29c2c6ff1a254cae99588a287f305ec19b844907f24e141cb5543a82e4ad2aa0c1bd0bf2104c0ec4e9d9dd23a740868f60aa7f153c307553d8bda16a4a7452b98e5a113c95c942aaa77116419f8c60aa1705f4a85539b82ee06e49cd5539a7822bca962d20d1da90656036819482e34aa4962416b82e2001c0b555378a8a02cc902553582aa4c9aa99c6ff0e4554c63378240a7ff05dc0dc93fea86f115ca1b552f81c2216a971c177037216940aa85f3294615c4416883701fa1eec97181e0aa5b500c3e288a708aa1d8226fc5a109bd54ae0a99326aa5301040675527861e1bba42fc0a5003d019e22692f88003217c0338000aa4b19fc374473f88ba1cfaa91c72d23fd49263519248a407480c99e5521813e0a52a8fd485109154769c087a4aa3712242f155198cba1c3a256c4ad0e49509ea139517a54a4762a8ac79d02314c1e22b9306aa27179c30551f182ee1cb48f8551198c62fe2a87c30f01c20462996c72d26595436037868528f5542e2289306aa13111c0df884901fa475aa83c6ad05295416356950381560a52972c5890b0e11649725501837e53fe22581e4a9f71fbc99487c511464de2a7ac1c5279153be2298396a8870cfc9e4838b0712050c9f04ced8cb233a6020822899cf1a7431b484190822044247419d80da1ca4444928b0339339607181e099c71acc5c34ccd80da1eba3e8c7fd0fa1330632b924097f7007c5c1c1c301e607b22e2c6850b5a131425085c50a1929563689044906316b425080e30a2617164178826897b10bc0f941e38372078a25dc4ab0b350c16674876d29ea339441885fd0b462e0c6768cc1029a0c1467485a30b8a1db42d986170a5212f41e78bfb19c6123434284bb258212840328ce7036615540c28a55199a1154a774ced99d253d45c185a329f63306a468cc092cb05f4a2144bd860a17140c08ce90bde1db42d983cf12ca06cc97881c300ca29540f68ce30166150407985a1091a12f4673483199da53d46728ce929fe05345c195011982168c21287070bde15c441888970d661d32a80cce929ea)))) (q (q (ReplayFast.packedGroup 6 0x8dc1dc56a784ca5a9602a8675047938ae3018e2aad4701340fc56a1878606cab4fc6c10c6d1f7e35487dead3b029436f569b837217b40ea56998b521842a89c59f2a255a5e3a18a4cad2b180c36e56938cea48f2b48c02d04155a3e34393cead1b113422b8bf8832306840c8568b8d460b249395689805a472ab43c499248200f41424fabad0e3eac1b4909cad0f0d7c1ae8f96ad0b16cc99856838a721442b40c5b3035d59fe37a8354abe300dc08e95f09b4f150c6d3567d8a5e14d46d54da78a7215246d3567b8a3e149c0928560acf3123429f91bca92f17fca4b56778ca200f424d56758b4e14cc30556738286028c00f56718b4e1842b37c18d2cdb11740f9566b914a229c414930f0a1a15d430554ada95a5322b34c5a70a924bd2b33cf2f21260b048a7566585260a6404f82e0acc71a8c32c82cd0d9d598634386851951597e836901b0dc641a2b2ec2cb0082035ab2dc22d08a64392b2cc5b92b3d595e14c82d8acab42a476b824721cd56a64d088e5121256a44f556538b525784308565190e2213aaf0d5e1109d593e0d28166ac231a1c6534ec38d0e2dc275bc68518e53ad675b8253049a095c75a4eb79d6e09541248ec29d6f584475b5105a20a446485b829d22994416882829f05624222882d097054a441279acf35216e3d0c159914c9e6b593c79a82b11e2d593e15e82b7212d593634381aaac9700e40465649ac9242d41538f40ac930aac1528f149e4b445c79282bd210d591e1c79645828a0d62b0fd6452c3e3c7c1548f10ac3f0abcb0f56459e8a42e4153911aac87590c15582bd2115590e79482a51e315906002801502d158fe001800f02d158f62d485432ab158ee124824d212558e600c800b01ad58de11681aa9e9f58dcb1c912705563d3ab1cc2ad05863c82b1bd19322260abc79e563584361c341c456338d0a275ab18c03b2c5f1964112562d93ae14d44f34a5194a22dfab15d62b07c60f7488c562ba3220f8489256298f3a2152b13c68718d922162058884ac4b02cc08d56238cba088ab10cef7054a3bca53ac0b7016229d2b0fc2c1210558760208220ac370dc41ea5619a39e523ab0bd2a903a558563548292ac27020c03e801eac23093c83a53878b521a1c9f5860ca407480c9c3560f845a3fb2b06c26b0441582e18982091fa5582600a816eac0f168c5b356058d0e56aab01c6590445580601f816ea98717dc05b81da83bb19d4a6141d383a616ec0ee466b8cd61c72affc701165528162a78543140957f62d4860cabf714442db860aabf317a430555f78bd2150c30555f581ea03cc00f55f3808657c604d80d0abdf11fc80855ed813e0342992c5ab0a9601bc308932528cd57ae2099564abd318a431786daabcf4fac30555e58c3a1b6aaf1cc631a1555360be85a908aa5534a8fd51f0c1950362d48549281a4d5aaf0c8710dd9330eaf086b50d66330aaf0cd350d6e33224bfc20504060fdc4bf55df8b620662a86c5b12a19577641f9358904b53244129358abb74d6466c887ea69f1c9c9a7887e9047131427188230eb5576618784532025575e37a95d58caa1c42ae6c5cd0b9e0ff2ae5d293048157262538520ab4b133400f556b8a8e02cc799551785d63fdaa53c6250d1920ae2d893568ec71284262882b0ec54de6a239378a80f0ff4a5383f6a6f3501c96ad44703e607c40c5920e8e4b020403d801e895b0104ab5437186e212b41e593792a2e34ec1e28d110e4a34fc2f886ff02f64b545cf55978e5e1d22acac09b01f1509e18c90189117152c4455379a84e1c941b883cb2a2e4de41e29594a84f4de4a139516a6f3545c2d5872506e20f2c69e85eb0c1a0f2c1b895170b564de21a9c61f06a55656689817b2a6a2e82a8bc3cb0e4a0dc425683d1161a2c2c58784b10dfe545c391472587960f441b88725095a2c3458584b107960f448ec884d107e4d5c58355458e6a4bd2392c371095a0f2c3929545173d56462ee84feab1f116c0e283faaa9307140f8554587961c9425683711a760f14688958f08f6565aa41d1dd254a4cf2392c3cb0e4a0dc42d58b9d267a4de6ad2884c8e4b0dc41e583c50e4a2e449bc8c052a6a4cf40b9884926863194685537982ee54d2392c37107961c92077c4a701de1482392c17b2a6a179c42e91d9109203f49c092e726f22e4c5a9873b038a116c1fd833529dd0dc6392930306e1475e316871486e311ec1b84f819f0256441b1835f1fb13e067c0902106d23f521b8c3c529060f4425684b10e4a0dc45d48ac102f6475ca708bb70e7607141fd833529de1fbc994930f11461834a7dc5b90eb5538695a87f12a91475e1b883c507a212b4a418ba9158212c45b0958d176e1cec0bd845529f60e5c19a83fb036e4da48eb87c106ce5382a41c3d1095a12c439294830e0217aca46d2a70c19520e1b88bdca88f07040c381eea87b0d841cb536b838250f2993c45b03e14b760c39342a5671c8c1da874c8e4b0dc425683d115860dc425683c517b6520c0bd8baa86e34b741b884ad07a20f2c1e284b103721c949598b491daa4dac41652b383725722392cb1d1ace1c940bb815325654b7696e83710bda0f4425684b103720f143068849109603f49058ed526d22c6a96ec371237305dca9550bf8d92141a1b8c4ad2b1e0f441e284b108f611fc993944715a60f141e583d12b1e) (q (ReplayFast.packedGroup 6 0xa62bc2c5870b120eda635c17718d55e0e0288086adc71cb4b7157818c3a18b4387577f8cba0b44b684ed9a30a42ac12a8ed8aefb0b4c3685665acca0b6aba5c27f2e960a12b32c61d2cc95da6bbd9768adc75b8ca2745838b06178abbdc61f0c5a1b2abbcc30f201d59ae2d185ad1b6914b6262852d2cd61d82bafc28d2ebd5dde29695f8aeeb196411454c781d6531aba0c4572e815dce14683fcaee31ac416e576f88ae556abb6c65d044d5dae94593d8aed319543875767907e4ca48ee83972ecb1bec19a838aaec7129c29357618d1617bc2469728aebf08c400f575d88d612023d5c7ab05094f762d485e90e0a4f726a1cd4300de29c2badc6ff0e02343abacc44d25e914262c385088f571eac0445757889e51aabaac21304fd5d4e30d8240a91b16a4a4657518e5a4bd2ba7c03709020eec094826500aa022a9eec53d091a4f74305574d8ac2148aba5c0550481475e30e91d6ae9307fc1c357478e0a15c2ba2c37105055d0e14483e6ae833a1c3ae573f8bd24b42b9ec6b12e771bec3ac57398dfe5c62b9bc17727315cd63428687148d4d96186844126c947162a395cf0f0a1d3273fc003000a03da18dc31b1cfd3f2e8e28fcb0ad646f2a6cd4d90e9521b6435886d25ce207c3ae94d98b7253623a3c7010d661d1ab99c75f0b864b7a946c0fd25ce4a340f253f78b624fdab98d02f205a0f7c7fe54fd8b5a17bc246870529f95cbe1da8744a2eb13142509710a2df4264a339106a24f449c38086ff1a49449e69487051b45442e885912722ea0f848c9510ba2de446c1ee910aa2df0f8c1ef916eae5b121c2b2859aae571adc37640c78182031c00f57298b4653f2b93c34502955c962c0858f03593bbe79c856b1ddd052e0bf814aa9a3161ca6851978306018a8a4d14922a615ac7d2518d9f7646342b591968f5316143d457238ca24902b90c8a127060f92b8fc5630bde20f2b8ec905120e007a761c6851d851dee3c286ee8c331c0c37e833d0ef61862b50c1852d414b0629f868525815c6e3b093752b9d5c662f785a30d0a1234a7e54f7837e53dab8bc185010a0f240d95715879e52fab89c38f070e1bd41ac53978b5a17bc2468705272d5c4639a94a488df0c5c237570f8d661a1429f84c509425162b86c5b102ae558ab85c1f303e216242e78616ae13161430b57078aaa185c2c285890a42177c0f657058bde5582b81c6870d0a2b8ab54c2012d5156662fa9598a75b17dc9d653d582f64f52b3ec5b119a1515e2d094568e5316c439453578b4e4d5aa3dc5b128f550fe2d4943ea5831684960517d8d4645f28b4c3cb22d155fe29c967c8c9f193c91c4187830e07b2a33c29d2afd06462d8946680a7014c0c8565d813e5972b06c03b2c1956e62d895b8a9eb029414852e5877e4b92107c45f29e907de0fb820eae0306049a1557b870a55eab7fc735086e1d7a9b9c5f926e556d61e381852d0156962d195228a4b149429184a72b4951a63048549109e21c4378473d867e086c10c873c8a6714ccada40a78bc6029ca344e379c6e0e3ab7ec1c50c0a1cec2ff85e2adf707140f656f9830206cc978938aadef566c42456f58a4e1562b78c29507f9264e4b689750d6e278a4c5d6f113161bfc4c956f38c52188434756f18e0a1c044f7496d8d661ad44b656ef879a1202b71c8a125921d12411c52f10454f2e45092c9253d41f6242848927953b9e244862f090e18a42aa96e29d833b9c760824f04aa41f2b76c8170e8d5bae0d0859aadc71b6428f56498db2149a87cc26b04493b9e77390f9048e431ab1ec5e92c7941ee2a48ec786064efa75ac22710133ad4b71880920f609447634f25ac923c92103c2072c3e0afcb2143ef87de178ab74d66505b55b9e39d85e2adcb5b94296853d13a95b964ed853313a55b8e75a8ed3212e091c86c56e184da5b4a8bec2c90d9d45a61098321050942b68b490ad06ba45f239ec3b3046208cc929873d07f551161098388899b03ac26685208e9b151ca2246a58cd21a9431b47478e8e16e43a654418b525102b6fc44727b54ba697492b4a66729642998a569d0f16e42e19332895f16c425743998b6205ec393887f27020e62731c49b09fd38fe1c786551c6f0e1c37a870e9c6338dc71882b1057e398a718ce31057238fa24ec0430cae127270cc62f0529381e7038e870ad639d26edce191c3e0adc6ed56dd80ca046a721c003000a03fa6facdf5057a390ab6dc37907f538561488293000a3852b6cc29507fd553e04f954eadaf1abc31b432982520ca29e0c62505294c7698e84749cff0bfc0d54e718012035a71bce7f1caa0ad471b4e498bd24f02719ce491ce20924719562f808258ba70ac61d0449383e70a8e0eadab027c1484e159c320a7470a56d38ca65b460208224ad9f19bc11d56cb8de60cf26efd6cb1bca37ac1588ddead975b2c71882b71c6d5b360068294ad970acc15e8e54ad93194c13996c780760892b62c6250d9d5b0e3379288ad832ea42248bb6ad7f113c6a056bd80aa08fa9fbc17727ed5aee33a823aad73016c11c52ff8baa174c97f56b78072022a725c0550479391e02a82389c5b391cb5b8e2d04a6392ab5bc24d048a38ea723ce311cc2092472356b587961202b59d54d169d5ac622b845317c95abe2f593c0ad5b0f041db56ab888610f421b8c14ad5308f40098636846f) (ReplayFast.packedGroup 6 0x1b2418284572f89603eb9f936528b21db459093310b0a216c06d921901ce2cc2c03c1550ae15cee36480cb30c951669b287690eda17f4b9f8b2f165a14fc342945916621554c0754598b5a1a1429f84c509425324a2c94a5104e1ac4395883f2e761c7ab9fc7812e3f06e4a1b532d88aa4cb23d6c5b10d0e1eb49b845bd8b6216f2a6bc5bd193d47d68e780d689af135cb8f4781a6ca1da4c4e8ab902ee16c4b9f876d26622ef42c285870b121a145e1856330d62ebc3c08ba523ea535a3c0c5b102ee1154a16878127da21fc25085c301fa601aa6bcb950e7617fc47d88f9067e0f041dc845704661d84c4288a30df6535ac35c1bf089e1cd43af88a3114e20ec3e284a1300f07a4c358bc0ae7f4d9455c85b102ee2efcb9f8bbd0d0a14fc2de8bc10aaa601c5e145bd8a7e532426284a1104e52942de883aae7f5cfc55c58a38a92150c6c558a1a7060f9ac4fd7e723f947d60ab91f4b13b4d9455c8b6f02ee4ff45de573f978a5cfc42492e72e81626e1548ffeb1330514c4bc04502dd0836322820cb12b5eb49ac5893808e532ac48c23100c5623e9ac933f10fd62362a48610b117161429052bd85064af413e521b8d0a486a985c14d26156226303876ca9cf4fb439385b929cd611e2ff80cb0d92611ac43c04504416216a459883a3ce1d62c40d2e708861d82979c87f0b724bcab93c1632e4d61fe1028201077961f6b2886eeb0f706e40a9941caae705643be48058b521ffc40292e7261e55cac09d8130dd561e6102820307ed61bec379404a8a71a1ca29587780ca05340da58758b524db4c18587381de494ac38c45703c961be43f9381274d1d1ec05888125921d1ac36c0af03b54e9e0be8451274d1fae0be84510fd64da2c35c0db243161a601f8168b0cf195c366586584260c8c17058638d6a41123c0c5b10f0161362fc984cb0c3132c26380feb09b109c35c984d0f721d2a904c5532411617e1918130b0bb1894366585b82fa07a2c2bd85711116166a6b88a2a5db513c9768c5eb0af4c3cc2051f7a476141a0f0c17723ee0782bb0c4110e95558619384808c330c9424044a38bde168c2b1817d0d165d84a0297cd0f0221fc44084a327024b9c90583970ebe55843998618b0ab014400f55338b4654caa02c5ad280921ce059848d10e555ceab9875eae4f071cb9358538d0e322aa62d4c50a016146042832303660a1413e81832a61613e04187b382ca06d221dc43b02fa1ecac26c5f7016e0762912d22503c91e8e09e87a2b097188400f58498a96046ac23c4c70aa6141298ec63f04214ab62d4843b02fa4c723f0c3c325591e8e3d187e0b08b02c40ec54d980b603da44dc6b30bf202cc2a381d90f6f1edc3dd882111365362c21c68715bd4c6e424931b18b961062d4983098bf17c462f583f8196140ac1ec693232160ee343868519494c16065813aa5974c1496558398d264132b84c5fb0aa25c24a19531d861a4c72c1bc5510c2d60d62d98616b067026c09d58318bd61832aacc5a92ab160be20b8bba8f0b1bbc3c28512b05b10fc0f2534d837205dc2d8934cb05711b43b4582986d63f823dac5a30e0a06e40ad84170f69609e3828d38b04b17146ce56118d0a5842c11c6870d0a326a30cc13d0c3160863ce8836b03f1a1c64757d9905a20cc97388212fb21d72c0bd8172b0634fa946c0e108ae4a32c0ec6570929606e0c283c90361606603281b4b02f0d6cac187051b916056386870b0c6d604e37d86b123f160469d082f6ae7b5cf438f580fb00e2ccac06c6b71e0d227e2aa889eb0171a1c39044d18d5a1342c04c33f2889601e246889eb00b150408d58038bde5584905888126b148d61e092349d8f115c763580190fe4d62bffc5c30eb51e363428d1e8f131e343c457fd8d0a1bc2bfdc67d0501138e35b84e2a44b489408b489fa0aa227c82f45798af220f2bfcc64d0d195e8e1e0821306465e8abc9c6fb2f255fde262971eae6703f49739732afeb1a1429f86eeafe714bc07395ceafe30a1c16c54998a5e039c0f494992b9d204e26287e710264d262bc9348afdf04ec28d8130afdb0104bb654eb8c3653aabf5d17f06d242ba7d5cfab214a459c1b18fb2afd34a4c11f57898c365e22b96c6290c661c74b9657e78c4618ac34657e58c4218a434657e3aaa61a32bf0c27d248e0a12b24c629090e18bc2449648afbf188c315868eafbb060c12057db8c4618ac10081ff0d1a09fabecc5bf09c15f5e02880f6afab0eec1d9871906ad5f4e574807114115f4634297ccaf9f1a1cbe6c735089e4fb2be5c31320315f261bf97c7808a089a9fbc06d27ed5f161818761277a1baabe1c0452ee95f06109838eac8f591c1c457bf813603dabdec68720695eee0a28356af735cdc58657b78e361c648f157b5af621d7abd9c6230c621b3abd8c6870ae55ebe3429794a31708e411d805f2525461e8c591450dc6461abd6c87f2f574b9c8f957a981560a62bd3c6a3052d5e9639a85b12b3d5e8e03d823104f95e860ff820305b15e7e22784551a915e762c3858907715e6e142827d0cde47aabccc47d205d5e5e1f682daaf2b0c3c9df547b80da1a1ca3d537da6fa4d62bc9c33507115e46109954a9d6f1a1c75b576b8d0e1c9cbb58888833b16c40bb819c98bf168c62f578f8a2e178abc6c659044d5e2e326868d2f13189436557878d46))) (q (ReplayFast.packedGroup 6 0x1bcc0af877f0e11124e0af98a1092565261ce8350b28f006400580d2b28b0df48e65943801e005407c5937800a64daca0c52f2e3531de63d944918ed64fe6589449195964f60a181cab2775e2494459398bce17a42f68bd2b26f0294c6c5935a68257e2442c707110964ce3038766b26307fc10083d104f964be16d875923f21ce414c4747884a1d1ab4dc5ed2d364aa4425860e8e8f1c043a3592d907e4ec2af3c5a92bcd64ae2ba9929ac52045ac7ed8fd1fad649e18490d6a54b16a43428609254a1c7ac92d42b3247225cc90c83f2a6559ce0d981af00a200e4b39584b83fe612c113591f807664763298226b23715a40b759198e6a1134b3451b58db211348da59178c66002c1ab816f322b53441db5913a6ea144ac88c0c90275643e0df817d088e07a2c86c3852f8d642eac380452f1a089c16e861d014a0a62788ced502b620dc3dd81d29e1f3c4478744bf8aee15f425f590988924fb2c83c75b0d6664164528871316d640e22c873c8d571aac14b50afa2d645fc1ae90aea6731f9c9739338b20308b417c58ff87025db2b33c2532d11024e04980ba9e334244854824d20ed3c467888f1905620acc7a24f199e223cdc15e96669e230afc16082b51e5d3c3e78c8f111e1e0b0cb334f1185723c4278cd0991e320adc85c58fda01e094c81a4fe79fce3de42b58fdcb1f74a4c25d479f8d560a4a0aec79f02b915d62f485450c1d143643588750fce4c3c30786110b6e15d42864473adfe101423941678286059ac7cc4410ec163de0c0944b31e552662a59498ae0f03c4b8385cb0b9e14842cb81ec8a2b1d849ba8514b1eb2124973843d887a1d828e8c1e703ca15f42e085c323a21452c79c18103e543c6229822d21e107761d581dcb1e353548f958ef820262e42a68d909f2f3ecc7dc836b1f2d63b60ad84211de122160de888488e310c423850a7a14e0704b7c58eb8d4649cac74c1552839639e96392fd308163962f6885ca8031bfca005519aa320e2ac2fc1b309020154132823cae7b1a14b9e536781aa4d9aa34c1e703ca15dca3454578f86515c41485750a25586eb0d83d2af5314bcae755518b3e5542b82c59f30bd59ae2d4966aa4bb1684b8241878382061a356c6ad2f51496e1d583ed24b6497414c48318a6e20c2417c5ad105d638e2d49658a97714eca5d473d83fe1cf2a5cc5a129711dce15587728ec714ac3b154a38b4a528ac33d8670a011abe26486aeb1c34a3442458dfa5ce5d5ac6ec4572681636e33a9290a9b30294a6c56718a9659c2c6cc2dd2f1a0b62788c2bb1e213a0e424860e9beb37d474158d7949201bc65358d58ca6634e0228228b1a355ecbe18758b19f1cb43a558cd8ad2159c1aa54af8df6219a2ddc7a5264603f442685ba8a1f52bc28758cb894a1482bb1c4c72ec51e062a48780b193115c98d52dfa61e1f142ddd2d10b764b7a743c5ab02ee1154a8f8e870b763172c63c6b50e955356a6a88a6ae8f16a4ba3531b9d0e05dc2d497332635631632c82130d9d19c6338871c8983123426058c38b524f62c60c213070d62fe2f58c68b17b132c0565885b10a1c2c31b870d3109546e2b2951aaa3354641c35827b04e371ac5dc54f0c215b7605796dcb17315242a78a88b16f1a1437458b58a0e140c263855eb16746b488f82a322a562c631086330e29606e03e981aae930814ba458af898e148ac54c6c90eb15d1e2f39746abbf05dcaef5201a4021d2abadd75b1ad21c1468958a18f42203ac2fc5e70ad95d8639786b52ec14cbe301932e954b039c552584f88ae1d82c12c08f2fb31a4c40455fbaa9a27f2ab1c30f0e9953fe10a82e0a9d30c64b9554d780ca45a29b6c1bf26d952660378118a8d316ec30554578f8603f441488492bf54db607094fea1eb1c1476a920b11021c82771d36d0c1535d677190c1048e43d24e2c40f1ae92706342946892cf628445048138bda53a4b4d47818a7236322e2c3cf309d128e3c084a32d0a1db2251c78126ca1da4c4488130b5a128c6cc85fd0b66185c294855512ce3652251c8130f024d943b4876d0bfa16cc30b85290aaa52643c0876d0b66204c3b485fd0c2e14a42aa98a90bee06e49b294570b5a128ca6b80850b8a348c6ce8d512e2a12340be8455029a5c1441697d901fa02bc05b81e9060a036cc2f44a38b8a36744e08d51138a128aa2bc8130f024d943b4876d0bfa16cc30b85290aaa515ca4cd3973049515e34285c51a4636749e8d6a10fc201940a6945690271e049b287690eda17f42d986171b16363c2aa8d8d177a06e44098d4d02fa1154a4c53538b1e060c9a948138bde168cb8b8c9b0d0e204cab18d1e90275c5c64d85292d4201fc03c881310d64f42409c9b913764b9c40987610e6a10bc6b692532791535e2d68c7f02fa535ac56c45731570c249df58a9a6ca17145e058a7894a166ac52c42129856276aee884ca58b4b148ec452d8bd214b2ab1c15b2ac5514e2d485e70e0a514ac35cd23081635c2c32d4af0c15128e22a84a2b01f1a2cbe2c73527d952de2c394b6ae7f103c182545982fe058c0d64781a6ca1e04b9f9459271b2c1459695b916661a1476a870527195166c07876928b24d943c0973f16661db459685f30aae1a14be2952d16255f1639d85ff067e5f1437d87532e52122c27f85030bbe132c26480cb2db15f162ff91f90d62) (q (ReplayFast.packedGroup 6 0x5a22c09cc0b091a303abf5c1ad04ea06babc7c56706ad5dce0c283bb036606bc02a96b6aec306040f6478581ca1e12b44d68918255be6380870518a95a8e77c81031d495a2637f8c0e911f060c44756738c366172a30d78128c15576aae8066ab931bfc3808c0ea6a705fc9a9555d8dfe5572a33c1eb2f1d5156c09871ea7ef1a1c9fb50ff8b665c5a85cd1a3234e1b848d55083a1065604a3390fea107424c85c82a32105317e078966e902f1bfca15881718bd4f7e0c081b32df2048ca2a534f838607b2936d8592ead3e5e1f6884490af3e5c42b97eaa13b0dac84e51cd86c242ba554d0a506ca459a199c26d06652a9e0a291cd08b20d5a54fc01f24a65dca54cc079034612ea547c5f327bd29de2ff86c923f129ae01396a324da472a52dc64505825a22524c1812df528dec89947c944306141db4a098bf660da39ec5f9084e631a033d365151e2884553876515521cf453b806714125c0451b9351114620fc9ac8a9894434d94547806714125c0454f8a3694131cf453b8a0926ca2a3c5108a490eca65945534a4994122aa4ae4872d0e7a29dc2d8934e8e7b1cf453597611412296cbb08a0900ce4d9454798a1126628dc1b896731491628639e8a6b2ec22824510816b2f27054c7c157618e7a29acbb08aa914421c049b28a8f00ce5c0451b84252ed717e49e58ebeaec34d9454780672e0228dc3b28aa7153f16a4c2788a7261e4c7c510473da6ca2a3c0338459077e4b9419f92810e7a0614463c3b70e36617a39ec06726ca2a3c22c833f077e231c5048a9f07160e240a6873d149259cc51b9395031a6282b39c5b12ed52a7e504806726ca2a3c22c9673041e4f2454f8a36ace71bec0338aa92ce624cc51b56738b623afc451883f0e3e57263428a98953f06dca1b4a83af56183252dc1531441019e510806715061cd452d844d153e5722033c0670d0e2922ae4ca090b624fb2955cc63118b4adcacc406794424d9454788c514b62a0c39a95c914ee0c841b8848108ba28dc0338aa726aa22849c192a90eca2aa42178213255557264628a5b04264d94547837100ce2a9c54184490eca4ad455488a127064b2451099672f2650aa9c9c67d0f554aae0de84132a820f9c05797f098d310bc3af4a5b94b62aa40338aa726ca1d945474a5b94b628842fc8a830e5e5d84acd889087cb161cb39406780ce2aa4541844d18c60f944538c691411019e54185a900cd31a6987933d144123164628a3714d62a0c95597371412113cbab88a1259262fc63452ab94d62a9c9b28a8f0eca2aa438092b914412316ae49365151e231c462818d08ba4aac55393932e430f1ccaf5393944229ac9b28a8f141251fc3b28aa8a5572a0c5358a21081606f42f693931412054c955933ca7274e4c5548a83089a0f929c9ca8314d61cd49c98a20ab9329ac5418a770fea2882551c73508922a8a634c3e515512a8e19b972125692a7e54181bd07ca2aa420985f90e5e4d94547944f114222949549383259221c4cb383e718d250ac3a58335050e29ac37d86b1079a0e2c1c4814d02ca084c10f81db149202bc16e82fb0d0e56643778a9f0a52126c28143e5950665a439a875f11424e0c510974314b64d9454787350eca2a9c2d485ed25ea65ac54f85ff0a722a8c9b28a8f0e6a1d9455385a90bda4bd4cb58a9f0d9214a446388c5098e141427f80cd018a0f942058a6b079a65b40b1801f01ea57221f2c0af26ca2a3c39a875f11424aa49c18765154e16a42f692f532d62a7c29481bd114620fc1f281db029a65b41e6872306ce29aacb6c0cd030206bc2c2943332a6126aba1c1bd081e5d0acb5d365151e1d942a18aa6b2d34d945478765154e2a0c51b92f71441659e3978413037a0f92cb2d33d2f575eac42452f98b524be2cb1c41f0e5a4b32cb0c30d2ad9657e2d99959b2b263cacaed3bb0eb5656e030823cb2b359cc0f747f78e5e1fdc3a45957a672212299ac5a926694bce2d48685254a4bcc38f5955818a033400f48418906210290bd02d242e403c14f82b9056e655290bd2171fae0afc15282bd32ab40dc7fe954f1df5485e90b8efb05560b0c7fe90372d163d8ccaa9798a42f0104cab822504b60c9c7f694e3242e3d8c1778ffcb2af187432c9037055a0b0c7fe95211df55cfe202973eb2ab0bc41798ffd245e3fb2ca9c61b0c3a1b62b6bc5650ace175c2ec96d6b1af40b47c1836d20755f4ebe998d700e601b454c57d3afa62ceab21c29b0d9d0f76a8b903d07ba0f8c7ff432b85360caa018c2bf0061545e1ee83e12001512e04a8699051545c60dc87eaa147512c2344fb1a036545c7b54fad819e02740f64f79801a00140454ef59dea3dfc7bc82451ef53bd677a8fd903a23bca77acf9d03a23be41228ef49f3b40441228fee9f2b3e548b88fad06d60d747d84f959f2a3e7485e8367213d3e761af836d21453e567ca8f9906c23e727d6d1711f5a0d947e3517186de0da41b19170820f041c77c4087801a0014043561f880a107c6704f0dac3e590c16182ad1e194b86019849283fb1bcc0fe45af8b5e4b82ca8c4552959653e0a695b4b29b06040d996f9024b04940e081ecb29711740c69421078e0704b3997d50b0e48f41db862706ad62861df833f25020edc33b923cae0f1554b8354e5830603b40f65263835e53940da477f8552498a0afc13d0ad6) (ReplayFast.packedGroup 6 0xc144b58cc91a0e123429f8685079a5b2c2d9897512e6184c8dd88250d26340ca5e83270b8a02140bf94c70271231eb428cfd0b660c6c463861692d7333c2d98b8f19e2340c4b586170bf665124b5c31b0aa225ac67e4cf1999e297c18d86851062300cb808ce10e6a1d6c41788a2999f5a1467e831b12d74e5c68348c78aaa20946814851867e231c940477798063424c648afe8a2b14a4a8744338eee11b42198d092d0a0c6c2518cfd18065c1c52492991a06036c21784a1098a14523bbcce12c3e4fc2219d36310924b9c23684a3180610cc9cf93a8886717b4670961f10a206ac683846d12ea25cc8ec884b10aa4aa4403843323d233245c7973f0eee5c5460149698dda1cc4399924288e71cb429784c528fa11cca524579ae2211ce2bc88a0863725a41828b85313625ac66d87352e7e11cc966831f0636333c87f8a5692d725ac677896931365c842518bfd25322924b83842f01b66504678572199de664c5c2496b92d20c14c4d85b30bf65a1430b8a570aa20c7ccd24473886e11ca4b4d89b0eca33dc5c2896912d666b45fe81812e02336ccd7889125ce513c95a842f2e42333acd7d42b0dfe33cacd6cb850372626c3b28cf7268e333cada814d289233cacd5d33b01c64742cc9c4d3060a295c06a9992b353168c37f92b2b34b1b74197901ab137626ccd0d3650609664e059831f065e3be298cc03f263205a2ca2ccfd01aa297c2a393e8b1f70dc40d558bf877e62fac74c0fb1ed5626e57b8b850eca33dca3e88a124162f84679582181660354780574788a61d8ab65c77128c606d2ae9c68517f9564e10081ff04fd542e2f98892a47f48fcc7d536782aa01bc92e98212c4943a6080936690f306e40708878a1b715a4ae94365a1d241dc1b290daaa071bd4ca25377ad923ab2984c17b278d497e302845b038a178ca8183fca44b3a9c7238feca1bb407c9bb902ca19f189c38d8357076d1f8e38287e29dc717b40dc8ee299a34c249b84879861e02cc912480fa1ce094c86947a1845a111486783e121d50ca611683288ee3011c24b470983721694c74468182f63342333d3a72b26542a249c309202d10c611d96b9047218a400192d48653111486e416182ae5d1a04bc0970652668204bc32902c240c419486670546403c14d82af086240cc04b8efa88630a6c915826d0dc240d204bc12d012d0ca60b0866705460ab4c4d86b10536667c81f901104d248aa04bc4f101a9012e0fd809700961dc20afc56b0c8604f40af86b90925058633382a3055a626c358999f20220584134902c82c31ac4c4d999f3322010433382ad0546404434c81fb05360884b69977f06b6410c82499931f0a40b41b990210de604f481680330ad6190c241829b08fe0ca492f880b101e1f7442187a110f25b2c0fe868102c21c242188c9a865312dc1948ea8b3270ab414d804104420dfc816525f8066497a333d89b1fa266a4cc9989b1fa21ac414d8667200e5b4ccc84667b1363f4414d8667008a08841bf8ffc8ccf6694751989b1fa20a6c9159003096e00a4cd486b11efa66accc841f9809a199c12781f8b35748ac801864300825dfc110900d06b615ac92f880f10f23ffc3a187090de63ff41b98ffab34b6694cd4cff905723ffacd2d89b1fa20a6c01d86b104d6664409499a4b34f003406759a59ef2033acd1c12d065d5b2e09e96caa507026c94159a19fae0aa47fe5991b3223bf477b82ad1e0d667e7e88fe3055a3f62ccec56b20b1666eccd989b857e626accdd009054a411287cc03b21f1330601e8cc0b33366647e882bd1ffd666615582a71fb1665e80382ab208566561349036b32709a47fe5991b32240241559044b3230b0c1578ffeb313661ccc4998d056e663e1508ffeb31b3bf414f8ef6b3170a6c3685989b30e3fe477c82ab2021661e14d80d490f715ac019813d0de60d9c43d45af855e3fe223ac06f0a9a1a1423a880310324c8c25fc4bf0b5d5c560c092f10b8a5c540a6816303ae007c0db94e497f706042e283cf036606bc2ad807d02c62fea99dc7c711521f0c414933aa6ab5d0c8f793548fa3192c24887d103ed01ae2509232800301ac0005985a8a2166a24fd32910760e6c24f822b0cf5543e94687952a1d65ce1938085026114de25085370a2516fecab95128b6f16a42df85b725e920164028474aceb168ca0bc6ff282d522e39b948aab1317e4213958886030c04cb95487acea21243f392e708df521c299441b883611bacc1c1550add66068ed95fca7b7110c9ed597f8dfe55a2c03c5f3300d1f2e2e087cab2fb107c23b597b806e0224cbcc00d01a165de2f9815503a965d6236876cb0e3185c2fe87688363020c0d8574381c261c2965c73518c6113445093832e8504960c092f1024a4e2a3bbc1b90bda4b2a17fc2ff0eed65ce058811ab2e31104296584980de6122cb7c44d2ab553062ff86c9298165b627895f28a37146c36e596b889a115c5f3590d8302657a895c65d32193b3e1bc930c9003081410083b28fff2db422b8453169e24cc5b54471a25612dc76744318bf21cbc0de843108e21ffc40087f325520f9c15781d8b2d363342f1591388ae4d548f781e2a7e74fcc30658c78e0a56eac5fc33f08b24a041fb8389314348bc24048638d0e218ac2ec103032d10ee0dc843ab06f027406856f98022005c07c5689adf2))))) (q (q (q (ReplayFast.packedGroup 6 0x14564f2924f120510ee48185151336276c493816d138e128c21d831f118514560b689c713b6249c221885d13ce16cc25188c312061ed44c487e12d4227940a6806525da27a42fe85150c2d1ed60b689c713b6249c3da89e493b7240c42e89e70b66276c4cd89e502da271c49989ab2dfe228490592a90be63b544c4930b0fc1276e42e89e70c0216cc0c083912e5921760b689c712064d8c42492e710ba2756b7f89aa90bb240c9b1884d107e21744f4953313c921760b689c712064d8c424873b10ba253cc408926929f18140e2951a90bb240c9b1884d107e212c90585a913ca3b544c4885d0e461c9c2b589db079e253c34589d493b71214818485d92064d8c425920b13ca17fc4ed925d13a905b60b6898910ba27a43b289e712064b144f2416d93ca526446e816d133605ec42e89e90eca279ca9a890282db21744f4816d12060efc22c949911ba16c44f2944302aa1bec3b2956913cd52660b6885d13d218a4b808765079a249c4f3954d13361164972818530be4a0242ec85d13c94a762d4872290bb240c42e89e70b524c7cc90884ca1c316a4cbf485d9206217446e816d21c2266c49993ff124d438642e88dd02f64dcc4f2485d8e8205b431986212e02249c0dc870f10ba4d1c4cd485d80160074ada98bf02dd05b64d5885d13d2240ca4e89ab10ba27a448194991336438449385f90826111c94e88dd02da26241e6801d0c660d64a8c529da9024a72870c90310ba27a40b689891356438446e83cd030227942d186ff102e50ac0a68899112e5a049878835107e279ca8997050e3e12cc4ea50e190ba27a44818a3d13c921768709499133626ac42e85ed120552664d5949913ce4a8c4815499935652643b295b5120627a4a4ec14d102e2792a4cc8dd1356240c4f294990eca27a2a4cd481102d45ae632889082db05b44f250e18eca279a0b6c01d0c660d6c1ab89ab0c52004c38298b102da266c19b916b06e2253c11f822d21c105b600e863306b60d5c1ad98b100160074310949906e20f1c113816d1f2952661ad98b10e0a002c00e890302de056c7dc548b84e6647aa44d99b333d52060aa89e4a7c717642e9859aa56364a43055215881e6112877d6292931437e13798fea1b3665c78250d18b424f8a74ad4bb1d91336e2d092b124b925861bf91c905b120860828e9489c32084270495fa89e1bfca40495d8d164fb21a9c353044d0d4690a82950c5a0d52194c32903560e4411683510862114c7f847118d0e43621a8c1ab06a2116c3888af311af05ec9e387a1a652228c8f94711835608b421792b506cb228c99493b932590ca61a881ab11ae05ec1168329085e116c1cd957512c10ca60d5820304020814c3c832912c10d4666d874106a20f34349964d03560e4411690e70302391c38881b286a35c040d58391045a0d94009801d12c6257cbf2823906a21a1c19b90de86cb06acb808181045a4bc4148836512ba4342194c7a10651436629c95e6a1a31a4cb2690d108f611fc87782e521b125761b28391040211ec218436599b61d041b287118b661d9a1b2c1810d26336c3a0970103560e440d981af00fe391c98682212912188c31a895d0e2208b41b25489830206bc9ef98fc99b75c0457f81ab2c9a114c66d92b5114620fcb35872699b7337c66d854931554fc62d493d7af5a4ec29cfc27d2a620a1296dc6292487090491051e9864e5ad28efc5ff265d03a62199365060a03a4684c45316fe24cc2268b8081d334245c0873b038a4d0c22d95490b1e0ff406d80f101d2541c5c499412dfa2e1a684cc63114620fc9ac8b848b7f14e42df478788921e1c95a452d88a614b25c7c5b3171d341e34293ec90f3151c43c4d0390fe338697398f88d2b128429a9488897f01bc342854d26b2221c4448695251612fa66bc70b291533263429068980747bcba14b8f8c2e14a452f4b678a9a297a57fd36508661d941824a5f888265823bbc44d20a115fe2268f8688674d94182857f19ae2d9c66483bf08662bfc3bb8d091a063384b9b8c0308ba06340f9831b09021a1452f8587077649e4226904c94bf4d9418287771a1210cc57f8d0319c25cdc601857f19ae2d9c664845d077e120417d85c7031a07cc06d831b0c2e14a40938a5f00de0464632879496cf10cc57f8d0319c25cdc6019365060a15fc66b845d031a07bc0db8b8f0b62102c5b38d069a0715fc66b89331806115c2198aff1a0633242bf8cd71266300c2d897330f4a4f5c5c74d038afe335c9b283051266300c22c83bf067e4a041fb98db08ae414267bc5df09fd1dde2198cf70c0e1dda67bc57f19ae33dc4998ce099fb00141144cf7971e10cc57f8cf1a3b64cf22bfc43319e215fc3bb4cf18afe300c18d8ccfa90a60023c3c7f1199d15fe5c7843315fe05ec68385630afe54d4684457f971e1e1cb83831b1a0612842bf478788662bfc6788d0914be4c9467b457f88662bfc2d8817b0afe1e1c9b88d0699e310cc57f8a5f2a1a0c6a667c17b23bd10ce219876692eb1c641a683b692e71ac4a4e496b8e0a219a463c3c729b920c6c4092da886710cc3b48a5f0b6625d44b9831b12d616b466483cd0d0a15344638cfd0bf6185c2a88d03094220c4601818132be06cc2178065267e56ba463cb8f063625ac66484d31a0e12341e696cb3042297a219c8c706365a1467e8b8f0866) (ReplayFast.packedGroup 6 0x4922090c12132d9469e2d2980680630da40185175ac9205b2773cee702d9437e01d90dea2070b44b7050e785ae58ba268c0ab09a141f683e816ca13b48f43129272a0ef17fcc424f7782f65d9a78cc801246d3c361e092bc9daf5c5cc2844c18b461302731c5b1283933962d1980299c3000c3d54cc98a5e45d251bc0e5238917be2a394e889bf17bc26f45a78b4e62324f8c75b0a6f4dd429b49eba5364eb2432c6ef2ca2544a408c54532551ff63ca879901fa213ca3447d7806e538a145c699012a202c40887fd0fae21943c9828b0d76104c05e49e9808a0dfc11049e7a152093c83b480f88a66502125c24b1d8a434c12b90e68497203c125824d1dad203e768824f227d091640782451e31203e4079076848b0914124913e93af18142f1858f03dd274e5028a0b0a8e2d024d4c203000a006405292d49347088c110861d000a0a5a4ced06109ba41524ccc18d2fa9265e7fb82e3201525262fd8e629217116c078954891cf084c1e7827c91b3039cc164803879a18bc31980190c52188422c9281067e0fdc38796a9067e511414a47b58426487a36bc177322510e60718a37267615f4672416d8c5e18a436b843903be05b400c801301fe3dda21ec0b1022d10ee34383130ddd10e64cb87b50872236447b89b302aa002c00e816913cd10e621e899711ce239448584890aca2524b7e89e113d626644e58439041e5c344c74439921223944f58155001600740b485b1134256a40bd95550df61c143d29323131e4e04401843907360e5c20d822d066a10ea4ccc43d132e239c472890b129224244f58155126626840bd81c50e76116c1fd83350b6255543d28987a70253ba4a4c8e7087a24244cb88e513e228f44f548e7921624cc48581c50032004c473899d12160714786876891cf26640b6890b11ce16240e28f0d266257a44a489cf137e5c3c4dd4949838a18cc310845b0e1e25244c3907092935f948f4894920d1267607c93269333242c0e28f0d3055239e48581c51e1a1814b96859d11ce4d0c8f089cf139210bca0b48e792161814b96859d038a3c344cb816d23c210bc4738999282e26724ccc42f0016007400c8013282e658cb8e48e791ce27bc4d189d90ac605ec250883b11461d824cbc90b0c0a06044cb89990b6624ccb9649999216265cb808181087a18140b684890aca272c49993a92e5a10bc2ce98f913d6275c4529417105227c4a6489e8932f1ed431786290dae26a4bf28cc8904f209c45186948a270534a24443d9216144c21e498bb2ae182a289c7b50a2605b44d488f70bda521a289c45b2a92036cc9984890aca5bf4c9c8512930f18cc00e83552b8e262a308c611109a20fc94e476b82aa55a221ec90b087a1ed44d3898711ed10f6303843d0ed5261e9b1852d99c2212221ec5a902da12242b296fd087a26fc47d89c92eee212c9058ed5130a083c2968996887b12242b296fd13a624044ef93631092212c973920b1daa261c107843d1331274ecb8816c925f63d447945138b52144cb7298648a2705b4b7295cf0a2612844e9490b921623a2492c3d12979242e0b6890b125a14e42d485ed0c16212497387e708de2492485c90b26ca248a485c9290eca24bc319862112153dde0738f6a9e1b180424485650bfa5b9a74ac53b33553a0e04b9018832f51cc0cb49e9adfa27824f2d3391d0527563a98f0e92e7071499348dd88a63dda3dac16d0f6a14e4632889390925a6240ec5ed11251ed640e800b003a006400987b52e3a23743da89730eca27ba4b9c16d0f6a104c39781bd0bf251f423988a113be17ec4b947b58c6618843da890b8e8227523dac00b003a1ed40b488dd12162794473815513cf18bc31486d71f1d27963b288dc92171d9448547b591ba1d943da85f30be2242a3dac8dd0eca158c0b689e5121606f439a875b1142228c452883d103220a443884c513c65a144ec87b511a12796319862111ba1d944eac70f0dfe18bc31486d720e120764f5890913ca27c439789d511ba05b42d186ff102e47fca15814d131e22641e6881d2c6658b44eb98191d9127964f589090be6158c0de862f02da121431486d70e6a1d6c45088a5107a20a443884c513c217fcbf296332c5a275c8d391c30942103c2af9313019625c24eac8e50e6a1d6c4ea88a293b702bccbb49d5907e16c4b19872692e717e4242848925524b240ec89730e95252634286871291271e88b91030562421a4d5c2712f91266e37f885c93131bfc83548dd91ba18bc31486d72fca332447f8405208d255e37f9924929f1cd42d49758924f1bfc4e4490382aa205a46ec8dd0c5e18a4bf286db20d1237634289ba90bb1d24964934a8f6b14ec2d6868509423a5228ad03d2a2e408a103c2071e19110e857909d155110ee1c689710426255a0b6c43b11ba110c3d2816d124e577ca40890282db21744f487b50bfa230c4d584430f6210ec46e816d0a2a271a221c7b510ba27a42fe816d138e4b9c221892713aa230e39d894e888703f421d88dd02da271c0bb844303c6240a42ec9e5324605b44e3885d083e240a42ec9e50be21bfc94f47b582da271c3da89e9087623744f385ab30622124973872d08821d7a3dac43b11ba05b44e389e70b56240c99e93db1092213442a892725ce4c8c40387b5135627940aa95551336083c4c4841725a51ed60b696ff138d)) (q (ReplayFast.packedGroup 6 0x40b480f90dd06be0d847c1912b20750f7e23e83de9ebf635cbb68e269c5300e4028808a9073189c92643df88fe0c8441c83df1c522f8c4998c6d08a640ba714c32107be0c9451f8b6925a631ec3b28c7931c24d8a711c7010e5a1d6c2fc93ca987b0fdcae083fc87bf20e423f83df288e24cc61e82c507ee59fc7114c3d90720f7c4999879064210c40e2944707b611fc192902f1c4a389cb3f940718c20fec16482c70bba3bec92c87ff0a0e38a461e902d06ba407a714ca410166320a1efc32108fe0f7c81783251c520b1c77d8f5f08ae289c0598b4e9ebf40bc22b8bec9c5311fc190902f1ffa0bb481c8fed2d260bc47b14e27a05a3f5c1b48f829c47635cc4c8e2487bf20e423f832107be389416882d3058a48ec71195cd29420ff2712d4df205938862ff98a887bf11fc19083df205e20e41ed8e2092a32de4a068b7087bf254441c83df07e606dc1ed847f06421d943a98e23205e0b7c3ff89eb015e17b4a9e81d503b20da47eb4e238bbe173c16891f687bf20e4711847f205e0f6c19087ff07be32043aa8e1b265e1b7481c4e2388fe40bc41c83db06421d3c710c7ff07be320622b8bf293d7115c5f849558bbe071c92c850692a320e4190847f07ee0b14163902f2d620ecc85688c58cea1e0a28ac61f044d0f7e212902c87bb14541ee902107be3fea44cc73526a920e6190847f10721fdc41a996a907311fc81741e581c206fc0f292fd2d3120d6a23818d03e62664867923c8fef11342298c7c8fe7114c56e477d879a0dc4047469b9eca07447af466580fe06d22b6c6c90bfe62d2223d2b50826231219cc44d232902664f59402809f013c5f88be7169e50045f7404f9902013c64b8b6d037261d2027cc811c422de44a88955196e104c2fc8447037e1cbc0be85630b461bfc40b942b10ba1fdc0ac81511122226419c80fd0fe653dc41c8835321e0f9c34d8099009e19942b6863d0ef93886c738c809c2313345ba4c81991250346404e0db1be22426ffc00306e20c9c10c939e9bfb0c9c9cf4dd5898e4fe2308c5a90c21373e1e8961303693736a3e93bd0dd11306c3b84c09b974c8c7bb814d10f536ae342854d0ddd2036321848f101a1aea677c16b253a0e22673c2952a0a0a4c0e485e2994b06e4b034c3d9f9e3f6c1c98fd4970f16642c3812f03651e26b558789088a11446124789ad7e305a31cc6c30a0d06c61e781b089b70decbb6448f8c8600bc24740eb814a03e205fd0151d5a043478140758b3656bc075859b024e047c05f8075008e125a03ad2310b92047c09385d70a0a5a2c70984d30246040403a927909b637fc04a8e251c1a0a9ca8c863f04aa472a26dcdff012a373c6e58dd5054e02ec3c79227263a0da46e84075824637342e4811f024e175c28281011c52125c6ff968b1c260254269800919ce38440268e231c1a18e47128247097202ec3c48074817f03ac2cd8127017e388c26d981d1c4d27462a18ac2817f166c0758499017e18e670682a70582384cb458e26817f047c0938497008e008408086390f1e02fc6fe81d11c3918e64e8811f024e048c24b80210932489c6e684950c3618749398323247a384431c8e0c93a3049c08f89d08c73091c8e586390929274624c848b0b92185cc0e82df19f633e45c399390b3e183470e884b03a250e2418c003248103ae093859b01d6388a26cc61b2d8903ae2cd95af023e049c2eb85c90a02048c30b80eb1b9a388425a84d91b52362c6d58da701e220c461e40eb8b3656bc08f81270bae172428081230c2e0c9c1928dcd1c4212d426c89d1194a33bc6d58da701d6147c36a9693012e3844713824f19ce3892ad7c11f1bb156a62ff8504ab170d2437c556f8bfe14024cec99d1e05226e20981bd113555a6b5d9182aaab11fc816502187ba4082a9ad32310f554c60658504aa33562c05d481d84660eea0b8c1711039545e0ad8153166551d60029474a8335394a0c5127a24e1c4c824550f878a2aba900d2010c15541e0ab8bc29f73055c3828fb8a68b1a4c8bc4f7181ca0c3c7b852038bda480a877d0ef03f91e8e003808a83fb17b49a2402b827a00ac3d181fca9d3054c7c254e7b0ce1b42200c401305d52f620f8407172552ee2b4978ea92715442639493283552962c6858f2d593a4e2b38e92a93b0e3c3a98e3e9d271d4c3874e8d9c123a4c2b58e8ca93358c46e8548183a210a2a39c27f048a06aa6ffc02d005637faa0ec6490421505e2c7858103654f6e138991ca75b0e741fe4ce78cd2339a9bac5c90b0204b430b4ce78ace15943268ce6a69711f485144978bae1724a628496a20f00dc2b28569013661522c1c5810b053c7614f8f448b5f441c2d78f1d055a3cba883cf37220e0aac8a7533b85360cba993c53f2ad94c4e10f8388a61721e462a52d383724af63969354a4f7004c00c80f6a15f63848ec4aa99b2612346d1444388862aa485751cd801e005407b4443a39a110a3c1c6d9252249ea1f8cd3d091a34ba1f7c7830d75043e1f883ee80eb008c0878074a53b05140b44eef9dde3cc2552c0e115494a6e2f585a92ade51f2927c48d1ea510f618c843c892312dc248442d885a0842924c09b326d130629f84c0a46f16a4a734a37861e28da3b5c59f0ed521ee2d895548fa3191c43d4035806a1f4290fc5a533051dfe322877ea3ff0accb3351c5859a) (q (ReplayFast.packedGroup 6 0x277c4ee817d25b2115445088a3114e4b2441f87c50e7a07a467c80db1b5216b4a02935b195a34c4492808532e651640c180c6a60f05dc9668dc10e5a644c5e952cd8eca4d946cb441f883e370252fc9dd13be220c6cb85b3083e37042fe86170a52297c6d448838b66231c44180392b6900ae0de99670bf250aca049541108e00aa21ac5770f8a4c1a20fc72d17a6107c9668d5d126610d46bf5705879a429ab7fd6ff0d6e32c2b75d6eb2e0a42dc1618f16ae0b0afc1608f42adff1ae4c1d56eb9eb2431415e91a4adcf1a4c4a14ec584923b12417c6dd1f61043e268810e904f20bc4134835926620d2b72c72d02fa115496c88a111464b249948745287a1d2a919c0e7246515e663184c50af15b862d8938eada7577441345c7a5f6177c22e85c7031a5c1c0b693310aae161cc3f93790192140401e813b064e11fc41a56c5ac361c4c7dc56bf8b6606040d656b58bf64cbab56c4052d59545eabe82d9035552f6122824b00765e3220cc20503fe3e52200c41908011016a5e8ba1080a3472a83d5172a0e2ae2b56cd151a52104c5ca56abb2721832b54c0ef098e584ab52c5ab27e5546e0b686032a3543f6b289600a13756048a9829d223d42567c9836d213514f663c8c730a7a31d24e3c9c7212a0a9487e5095a12a42d254cc1a915315a4e1e894bead235ae47238130accf439c1e584ac847f08fcb09c003001a035aac0c2a505620da47cf524b8b0a161c33d516f8e760ffa88dc629048144262e585cf01591f460e887d0a12b271c14f9094a1fb445c14e914aa133426486ad0d521bf0a941588ff8a1ab3f4c14f8fd0a1333f64845cfff053a4042841c4870912147c0b6507fa106435483f829f0572422a83fd099055a41fa86ad0832b020afc8b7427184e25b4a865c3472c3542461a2924aa0eb41d42058409171941d666f842117711e7e39d879e852f027c14b5073aaae0892721d0df31fe390c0984f2d8b6261ea794cf29214a443414e91389e533ca487e82b121013ca6152829f21213c7e8399075053e41e278ecf1d219a0a7486a4f1d85620a948654e71981e63245854e55b1922b02727d2cf16193936004801b02d25d22668c1b902ee3344cbb4deb802e39c26f2c44d2c2537868848de11e920a8488f4de1856e0a7c79645af8b5e39546f282ab1c9916be2d78e4f056e37822d7c2a1053e37aa151c5af05463c7c1508f1c9e3f0a8c88d82b71e510a8e15c82bb05463c7ab28c015000e035ab24ccc716fa32fc97b8bf4ac63002400d816eac5f056c76a9207314958b60d3991b2dd5587e007800302dd584e22b8c2eac13025c81b55e982b6054c59355df9002317cae0c16d26f1402604b9008ab5f5b547874fad806e1f5c7d65555837a259aa9ec29129ea546605481ec92cf1cd4144844d12ce318a634c1b70b8631a4a104cfd85260a4430e8cfca9ef4d8c6a454dfa6362acaa50c1490395520634e91fa9a1711342298d0aa87305545815269800e0524934540781fa5d0a9c8c015000e033a98ed2f717c54966002960899d3197467443b78b1e16341db51f780760882895c371050943be83390590966418244ac61b112942b6219831914dd40d61ef8480a03f0e04b114fed8ca61a3a7f4c87110c538a6beb931c83cb153c22581e492873fb481a82491fad1fce03692248d7f0534bb243df86421afc0c990ad08fe0c941ef87f2918b3df41768f7a87bf4f2c22693cb06420f7c23e88c51c521d944a186bf032642b417d90ee9c531cec92c494392860c849e588c50d7e064c856810305e60bc47f4900b2d4a3a8a4a1c3212796231435f8193215a11f41ef847f064a250c4008e290fe6036c8ba82f305e23fa4805867532a64fec11e925900064b54cb54e2985f638a43f9876523ed38a62a7992923a9250e23e87f724b21cec3f948c5a796555422682c7058a0b249e586bf08fa0f7c1ad847f06420a6c23690371fae3becb4887cd0ff610ac21494810e863e0c81d837d12860ecc4629038928740ec1be901f04065ac43fb894326863fb40b983932722321a4a1c4312d611fce0c9912b0ecd1afe23e847f205e501c23e83df08fe0c843f994390d7e214697288508d7f06141ef847d08fe0b4c192832132d6511c94b8e2912861d9ca4e8cd70d7e1b140b28f18a80f0f7c23f832506424f2c3f994072871250e226894290a306144285439889a115c56f8933158d501e23e8801280e65ac2e3844d08fa65aca1085e10ffe250c6478c95321a1d9c2f98c970eb21bec9525407830a4b9494097730cee617a3f9c7f32d625c043fb50ef992e2b7c64790ef16d9500602880fb01f2070ca108086a7f3402c7fb82ef1ed54f2e23f9798a63b0bcc7b152fd8a9e594a92cc3f707fa0cfc0e296b0a49b07141fe51f793d611344998c96a257023c75385b12fa601bc3b295a3195542b6192832113ee0c84192912b215a292a8e5cdcb114542b68568765149944ae192832114220c94190912b0a92291a895c5ed0b560c94190860b109203f48958a2708ae569a895c5ab0bda182c42492e7064a0c84c788c63148224cc52150dd8d0a32aa714c5b329360604b40847d1c5263ca856ca11147a019a810d90d0b66004c005808b29353fee5f9944917dd2a9e1b08aa71ebe635c003967e954f0d8455395030c3e5f1c7124fd582d63dde38998d686c3) (ReplayFast.packedGroup 6 0x371429a84a124653dde187844d259a36d26bfcbdb169205ac38998171a76054c7e345c79eee134c03592010b8e0dc46bf873516365c0cadc99089aff1a4c90e9611095e410c3b284131ad1171e2e38f771afe05d490a521d97522f3434284ae9aff3ddc39a8d7f16362cecadc84491a0d35fe269806b0b8e3ddc90083db1afe032c19297070aae04dc36e901b20c61b94373906d20d2487492389969aff019c6bf842f061e318c4518dcb1aae4b362a6956ca42b2b4c4b28b1a82eb5cdc60f81750892472a900cb491ace12bc3428db49eef171c1df8f77064a134c035848108ba032c88485570eca04dc06d87e510b60d866318c55114217e41b0510996925cdc6294f778b8e3d7e39a8067077e35fc217845d0fca06f49aa8dbf9882365e2a697ae9aff1204190808f2fa6113475547e595825cdc5b045c78b8e1f94269806b1afe586c0b587651eed35fe5a487871acd1f9668792b5114620fc9ac8d2a8b8f134c035816b1afe36fc2e387650fc9171e0b58d7f1b7e0c9406583db0e26365c3b385fb0b8e155c09d813700a23d7c1b8808d00760b64b4e90469ebf215c91898610a0137065b08ad328fe31526dfc3db09a601ac69d8b0b0b8e5cdc6074d7f82d6134c03580671afe1f943b28dbe8fcb2d243f28bda9b7f05ac3898d9731ae0dc404797d31d5136e60df93549b2f102c2068bdc9aff2c2c25f8d2a8a5b17ac397840d240105d695a8c1e80d7107c0ba874900d50796a8498ba80d735fc296806b179a019c2a4844d2f5d01ae0f287352cde317c06d8bd9089a14e40358bcc9aff2ea495a88a3107e4d645e641e596c207940338bcd0a9235fc5e6844f28d62294414956d15b20c0c5ec9847171535feb578bdc9abb17b4a9f4d31829a373a1b0d38306c11d2695181748d7f103c4b343e99ad24b1c62a4361a5924aa4397841328121d2435f81bd08260d841f44805837a485223bc413081634f21b0c28708ed05d60ba8361176e2014296cbc3061a14b2402c80519b35c045b083c7179a152422c848108ae0becab64805975247cc451883f26ae2f32296c44110090d861b085ed19b235cc698852d0c1d336666c8c2d0bda16a4698860b1092213c3f392e710e247cc6a38d790d0a1a54a938d8318be019a698c5491af133662f689dc95b3039c04849dd88ae4cfc42486091af10d861b09888936354b46a9492986da1c8a1b0c41f02ea0d8449449ad8e5a5bdcc20495599b22242494d7010bda106e4ef8c4086c3106c1e3845910a2106cc9985ed06c22b640334361878e116424082fb06c234ac22b88078a9255b21b0c3c708b2120419383250e7617fc1b0834b100e634492c96011c4a1d4c8eb89552de1201e3328f5e88ef4aa496481d90e9602bcbb8441bae020bfc60f830baf564d8a0ddcc471a1d05e66238cd282eb06ec0ba8bb7126639545b04175883e24a46988d7326c6215440381751a3205e44ee8d8682f335cc220936310aa201c9d192ef08363254185817919b905d64948d311ae64d8c42a880710964aa423b89b1135a16ac2f681749a6306ec499892908ee4d942d58c3902ee516c25180e100cd2f4e29c9338925364cc23b81bb083e24a44998bd308ba4cf4427887110924b9c20f85ff0bda4e1c64a875b23d21cac033854f061e1bb435887590df618425e9d33d10964aa442492e7125224cc2f68d1902a6523437d85ff0eb61cac9dd875908421b2466e49299252262ea2f8c2c92534cf4426883f08b2262c1df94430df6517c22c93c90bbe0efc19f83b30bfe335cc3c89290e522fbcc81823304620e1c8f39253008e00fc283498b82d64cf4426883f28be303c0a9898b08423e124c5cbff23ba1bec53b447783762c9c499841795a60bfe22b933f10924c7c2bb943503c506ee0dd993283e3030c9d741d38b56503a0ddc1f1311105e6b9d806682eb105c0a9952b08ee4fcc0e981d702ea05e4011810d03760bfa0f8c1f11a8e2edccb28b2683e32f4c39d841f0bfe181c258898b08b607140f889d701b6130c2638d3117b214e4b4193391052212445294fb0c1534c606d933d10921f9ccb296831ac5262e22d873b038a17fc30384b1158217b44c54c478a9e63c24c5c1f113ae036c2638b450a72262a5e9cbd3188e659467cd45f183d32b69c38c8698b71cec22d81c507fa0fec96e81f1090259fcb458758988f2ea4aa68b6097a72c6caa68ad2967f476c8ea441f967e35fc20f8dbf3272660259fc41f1b7e16a4b55884925ce613c623893323e6357256cc54f31c2183a52fc457267d277e34285492bcd2776186997c883f107c6cb8c5b188e4b346e08bd313ba357422e893315b235fa4eec45313ba2cfc0bd841f1b2e4b346e0947f1a6216c4396875d27da2284451867d0d0e4b249948cad0e7a0e6c1e58cf904560f7cbaa49dda59a37042fc841f1b2e1cb462d8c4713be27742d98a5f03025c046ae8d7f037a104c95a84490fea228469892a927064b241e683e70e7a1d2cc8681af050e33e4358847d1b530534c3682dc883f316c62392cd083d316e62d8067259a37049698bd298b72f4c9b28d97260e2cfc2d992cd1b824b646ae88c72b6a5c5c6d485ad18b660ec69888271b72155430b814d00fe17e40dc872d13be2774a9d81631afe4e2ca63844f082651ac45092a92706076c1f380af050e442296cc1b90e5a)))) (q (q (ReplayFast.packedGroup 6 0x107c0de85f7088e11cc6b141d382f205d4015841f03a6361c1f4806701660fe47af816b1a7a11dca7443f98da20354c068afe87d35c1c6e38cc91b6d074e0ba92fb036e00ac20f872d309a074c66e947f0d66346441380671af2151c1b0c6851b99074e015841f0377104c955417582ea2b4c5938b4b082600ac20f8e0d2b3105d61fc81bb06c20fa40ba81d287d330b49a38d4682eb0fa4af5817487f306e40de8c2c86c300ac20f81bb06c2019c44d92d318590d8601581bb03a60efc39683f9064a0d8436b8c2c86c321a41b043f9883e1b4435990450826109c66e41d3998a21a49a68d188377361cb9b8c5482f305e41fc81d30e762b045ed85ab005606ec0e2845b07f60cd43ca8ba902f65aac4c3884883a705e45ee8ac117b61e540e98ba88f2b0fe449981bb82f22d8472a8bda82f30fe40bc8b490056107c2fb8543037624ccc788b1a882f02cc40841bb82f2105c5a4417987f21d9c59d802b083e1e5449987970056107c033933d10924b9c2d585f702f206ec0a985efaffe54da0bcc02b083e019c2a280b3267a213c43888550f3a17dcc788545061e549c656811b0bde19f4032916902f11e5e499933d10921f9c9c0845b0e7607141fd83352a924d0c48580db02e653bc4c5479587f21d9c59d845b0e7607141fd83350f2a359c0bd8453265647ca3cac02b083e0fe43b38b3b1716019c2a380b3272a083c06d8d3b02a60c3c08b87950f2e4b9c95497ff25ad2e2e22d95491266242c06d8d67101e371259dcdb9267a21249738b3b23e633e259dcdb907f21d9c59d8e7102a64cf44269323107e630c9ac8c4096771164015841f0bee0efca2186fb254a517c620498baf52358a340c5dd0bbe0fea2e3c6812a3a4c221fcc02b083e0fe42f485c7176e262c0b58d192bd24e1c64a83711f05262e2e383f9176e2c9c99e898b2f56351a4c5c5c707f22edc593933d109e21c442a879d0056107c2f48543270e32544c5845d23d2019c4f88cdd2a4e0c3c33e94d72c4927c620f85ef00cd262e2e383f9164e262c5db44e3816e138a2e3c3f9096200ac20f91db2bed0fe66c285c7221211341fc45c797b600ac20f85c72212480441380670a8e318c226830f114a4efc3cc867d0d0e5894a6b8cb6904f0c9467f47e598ca1ec229bd575261110e663180e50a6d0fe65a48bdb02d634ec1fc81531ace11747c3402b98b617ec01584390fca16ccb80861718821544342882718991f9662d87650fca2f74aed8bcc8fcb10e462d802b0bf6321c667845b268625cc2c480db2662185c033855117161cb44f88b3b1aae51eca3e8ca70fca0dc481a8cf293e327c45a2950d1ac5333e62095db18a9321e21c8c5b005617ec4998c4118aa331434292e52662185c03385292a4e4ef4a3e443998b61d9462d802b0bf6321cb4285b300ce185c294855108722f745e68bd90e5a038c4f8443980ce35fc0ef84392ace66ac6e3443983724afc21c8d62990f321c5608bdd1b822f32643d247242a491c643816b1a1e586cbc98d3c990f06e46438067257a2e2a643c17723224ff46438ccf1ad1321e0dc872d257e3174643842f23d1491e62d95b900565c7c5a58b3b0e5a1a1490e8b0b25ca4cc4919d2d300cd48762fc84250e02217290acb4b257e2c6a8c8cdb7257e355a687c1b9268e2c6c9a68d0e887314ec21c402b98b617ec01591910b66185c2a88d792da6360a8c8cc5b0eca00ac5938d871af2370634285b10ae651f262dcc5b09a601ac0158d852e02314c22b87611b7f228c41f93591b6935fe22b83c708b24f2c2404851879a11644284c0398061d8262dc4d300d600ac6c28dbf1b8224cc269806b1afe586c2ff8c5a9b8300ac269806b1b0a36fc9a1858f1266359c22d81c50ece17fc39d96fd265e0fec264925f0dba114c53b8377230536fe269806b16922f6c6dcd71f18a535fe6e48bdb1a7610946bf4da99b520e2a67fc45d077e1202662cdc1181d2e2e5a58db72a1a35a219cc535316d00ae0158db90bf60ce42d986170aa236fc9658b8a97ff0f1c22e880111052e2e18d96d319fd1f9645088a3259220fc39e93591b6d0ce63f2802b1b724b2c19c49679a0a40f219cc31b15f61a1419c84af19a50ce657f833910d22ffa19ccaff28fe33141df841306361174240896700ce5c1c36e833892cf01bc8218ea904f21a4a3f2cac1243a36e40158b8b23221f9497d81b712cd464620890218eca2f726dcc02b09a601ac2e34d0588fa404235fd5652059171e5ed81bd0d7e3412015c5c7242a17ecb4285b30eca185c2a88db91b7e00ac1b883cd08f61a4cb08871308ee46448d484492eb5307e342878589420c3c3c2402b80ce1d942d986170a5200ac1908481085e0c3c36e956d22a2104c6db402b80ce1d940c99611204200ac1f4c449089e307a015d46b1142228c45392a927064b2441f87c52466500c01583e8a4673104a028beea04316cc30b85290302526c0d796b70022408421797949b7f2f34b698bd89b7305b439a8067078e48cc19097db0902220c2178db91b7d48ce03385292c221134bca52158b8e134c0358bdb242a0f1c1e68d670fea34ea90ac4d300d62f6c90a8d67256a1fd445188a51a7620fc43887672466019cb9d8db5280a32da919cdb50d0a1534a93521589a601ac7bb8067064a36d4240842f08ba1d9c62998470e6a) (q (ReplayFast.packedGroup 6 0x45466c41cd822a2edc08a81210eca2f6c0158e49083d048608a8120823722944389562822b00d408d81152e020734015841f0bee106a0e6c11b0056107c2fb854331ba183a0bac22d21e5046e08d876502ea359c3b28dbf23e505d608a8459006a0f1cb80811b0eca314c015841f0902073417d83272c2205d422b93be839b111c03341bb8d665b9208dc1bb02360dc401a83cd006a0454b80802b083e0734ab38cb91b6e584429f98aa839b5c0420f961110da1d1c6078d2b0a7e62b208dc035022a5c040dd802b083e046c0e685bd00ce24a44418067006a0454b80802b083e120421786b30bee21e4b4496e28b7b00d408a97010b7a559cc478db68b7b00ac20f85bd064e0c9434986d1102116f601a85b30056107c2de97892ff21eccb08823b297a21b23d9c085124a5f7491045bd8056107c35980350f6616f4b08869310da0c248b045bd8b660214a5f8925027605fcb00411b806a0454b8081bb0056107c08d80670b7a220c494d5672615220e033802b083e1acc44183df11bf151c35986871b9916f60338115006a5c04015841f090210bc98586b31106237c2de92d317dd16f62a3831d0b79237e2e2821311be2386bc4978b2e95237e1099791113757b416d4883883e019c36890e8823706ec01a81152e0200ac20f811b08fa0c9c19286930da22044ab396112301204635996112309046e240842f0ece16cc20f811b1b6e14fc342956d31560c0c65c83f915fd046e3b38ee7023616ccb93881107f21a4c1fc841f0d6658448339789047621b4125824500f207fc10f90e72cc6494c908837906124d82436c6b3194e14fc6e64823830606ca408c41f0da21acc2d9860110221a4cb088e91234a462c21390f72c6e334a408c6b31dce16ccbed8085124a060c00f87b30f6f60cc09c47b38aaa1b748c445bd81661acc343886d0de1076e35b8432839b1c4c6e48d3b2b0610948bf41bb806a04541e38179830a116442887670c0216ccada88c7007205bcc8d834b07664a4cc2f411b82ca199208ac1790056107c2fb8035037607343b281db1b0a019c6ae884f10e221543ce884d107e212c954884925ce107c05985430bee16a4634953713e207640a6892919ba34641e681b50236019464a83df022a084c67f80db030e5c4a0edc0350eca3614015841f0a8606042d495f72ae2212421787e703b607ca0e6c02b083e06ec6c386b3136626bc0bc80350b7a220c6a3872d039a019c05987978a8e0c3c229886d0e9907364d989af006a220c015841f2e0e07322decd871b0a150c94d41db81b603c4bd48d82837716f403381bb0eca4a8c7bb41bb8b7a05e4015841f00ce00d43b380b30a8e076c0dd8d6908920c3cab68db683b756d45ff814d13de06f42fb84130d661edc0ed45bd806a16f40bc802b083e1d143b2818118c605d46da88a3114a20fc41488712992371407881ed0b9e1784b35973d316d16f601a81790056107c2de81bb13de27b46b48c630fea229c69e930f2e0a16742d995f71b911e5630f868c8e9701fc1e687b28b7b0f1c22e8c5f100205b4c8687668aeb63842ba411b863a046c0388d7882f305e43b2802b083e17dc2de8c2d13ba36122dec1790eca00ac20f85bd18a61d1663188a7261e1b5e2d495f68b7b05e43b292f71b6a59acbe841798056107c0bc8c2d1b0e1acc75f88a510e235e429f98b682f300ac20f85f70e6a05e462a84130d6645ac3a541798056107c227873502f211de34284738b5a4fb21fcc2131dad05e62fb8db708261cd46db86b31c1a1d2a0bac5430a7e36d201ac03502f2408401a817902ea00ac20f83f912e624cc06d8ba923e6114c452994110e22f64b83847287f300d4015841f176e318c452882910e20fe4239d56300cd0fe601a817902ea00ac20f970717b253245e6417582f21d9401a817516c10d862d897b482eb00d4090cbdd179a00ac20f86b30a7e641475f40c1800665e201ac02b083e0d8403380b302f205d406089330eca151c01a8b4b16361acc187845310da1bb201ac02b083e0d840338547016603040ba817908b647840c5859712e61d941fc8473006a172c30995cd27d2147c16392912a9e19a480a906101e71b8c82f403582ea05e4060897308b647840c583610056107c03380b30eca0fe423980f30b120a6c30b851b1e1265ec09080d100823acc82d8fe500da01bc01a44738dba565478443f980ce107c05986d101aa4b0c1fc436182ea05e4060897301b624cc015841f2e0e0d8458d880f16890d860bc802b02ea0304b83845b23c205cc4b980db0eca107c2398dc71b5e1acc29f836088e714bcae78829114a16f4a3e8db6818305e43b280c0888f115c43c40c182ea05e4015844716962b4c9198ad30372107c5a586b311c2237c2fb872d08ae3afc45088a3114a229c964932910521f14ac4874b0e8a5fcc57d84250df62d141928b0b317e155458d817d03d2036c09b813901824e9c5748371288a0d143924447888e5c7c62044478056107c29f971f18aa1cb4c83417582f21d940ba43e99142229441e88292691074e01d82d8839b351c6bc97471b0505d6015841f02ea2c9c0dd8b4a82eb05e40ba81d3039a361c6b484af0d0a36da0e6c02b083e0734033889b1a8e54346bc41cd8e5a00ac20f85f72e0e0fa46a38d830d661d6c239882311460734a9a43e98056) (ReplayFast.packedGroup 6 0x30ea577c9dd086634c45778c5717ea5a347244c57a6ca0c1418d843318ae00ac2d095231a16257c65f4aef95e639445774d31a6ca0c14698970106362fd42d6872d2ba64872698cac915de3924499845315e12cde9298c3c93bb277459b876698770f1c40081850056351c69889b0966f30ec59b8dc70ed256d462b814d180e304c6e6c8170055371e3b48c571c463b246184dc59476365c6224c57878e061422e8d4717fd2cde61d9365166e2c14581844d1b992cde61d8b371c463b245954b37a6ca2c847288b3698774d9462b89331876304c60485f92b6a05344d8802a987730ec22c83c709020c841ef8da58d0e4d1261dd3651266388c61d4c5798ae24cc5654c579266388c56b49dd9b8e315c4ee8d6b1a2239446a449dd93ba37142fc8d1b18c622849649583253d315e6d28dc71c1a5c046088c571b8a3082706cb1d169a37145864da59b8e4d946d28d5526ca37146934dc79b8e1da47068e712aee3ddc6118f5f18253ddeae48dc89ebf1fd47248c309daf257c0154ec998c6228474ed20b1d273b540154e71830216cc72a8d0b1ce200ac2d18dbf18f624945378e919b2e34ba738cdc91cdf1bfc0154e55ab7e00aa706cdc70ed238345888b01163e39462268e498e023722706ce0d1a1637366e6802a9c1b1fd4aff8b2b08a637226e6cb0312be2c3a6e4c5f92575371e3b487130056412438296890dfe5c045874dc58bf21c0422992ba903b1c6c40e4dc18df6520a6b4c2131ad12bee19f8afa826b51b409a4d798e1635e26dfd7b10ec10e56a22827f066a08ac1ca4db982da03c48ba4aa399aa331c5518cde9b6f058c1a0936a9b6b1bec7104daf8d0e43d20afc03302bd33b614d829d05423f646768efc9ac700146b14d878e5a1cf26c2c5ff13ad1fb63ed87ec9b0717cc2fb841e9aff654c5854d79868e511234ac5350d0a1a523b8d4630ee25afa6b4ccef2f8126c62d186ff1361321e64394209acf14d4bfe4d638996531260fc53b183d1a56377886b0fce4b9c34a4a6b8b72075231ec24714d514961e09902880b420c29244018802101231cc5ff0c71124631e8490891f137424747d7823a1f5a6abc6551d25354e2f9921e8c7f18fc8ff4bc380562f0a5fdcc5b17f5351e00e99169a7b5c04ca549498aae2522695c5f13351164e2c993529a33180ca3344758536485a218c20108610c7e18f84749a1f055cc634cf98d0e4372679c601141248fa410ce9d2d4604244104cf18bf24a7a66ec34526d51dee3bd94c899b3180c38d98a68a5713142954cd385c63fba667c7f518f133264b28d1a8a5714aca324cc587ee570c1fe4cb9a57e344265bc4a5243127764ee8d888d831b04b2b4cad8d3e1b32653c58903d92c6e36d861681d7060458d8181079e03aa64ac54126cd321e1e1846298d31b7480d4c5b879e0214a4d4c5587826022075c1b104262feca4d83e90d9201f4aca80eb05bd2ba65748388846f0a3c1468637003e1c6c11b4c538e1a4c4a626c165043a0e1a620c9f1077530b61608efc981f39448c590d2980739bc8c5965a97df170c96b4b9d93e20ee25c5c0cb29812d2ec34803f002a03425a4c081273d2d160c1807903652cee2ff9316964f604c6064b1b80fa4d3c00f4b0b8bf6524a57dc213288a2ba69e6838695b31544a194ad3a57e289a4f8c59b2526656a4f6d4911d9127763fa8d3e9383155cc1f49b3840207fc13e49b1aabe15c21fcc5b307f126be8c590d690e7168443943f9879e0fe2363c6c72d3d06c60b281b0931714d456c4987a4164972494c5fb0aa2506a483c0f12b812416404951691073e1481f856b209121e62c791ce90db3fac80b824f1d49204601b8f7901a11b7e36f969d2a3113d627384f50bc512ee007817f0975183e313860e8727459c871839322ed1dfe914877e8f67039429d82f902321bbc11580652ff51d1e0a694ae8e8b176c0f646db8b9e07b2316c12f0a05013e0278cba8c1f18b436d441b81e248221f4cb8301ea007a0e6c5812d690486262852f0bee06f4631873507d100d69b28034822b08b49dc93b080d703b40314035822a00ac01a806b0b6617f420d80670242107c2238c39039a10bc22692991ae516f60dc852d88ae300a20dc5b32d0a107c30b8d8f0aaa20946ce406b805604546d0806b0b5257dc42492e705fe30e463187611ae610bc9d441218bf6185c6c785290aa21a143c28d9c822b4d94090802b022a354c599852d1362106a296c0672a1a363a20dcc392e0e363cb698d9c824300ac59981151aa665946d04115822a00ac59989332e3e30e208ac02b1ae604540158d7316665cdc61c8121083e14b420d45798e6a15e2296d7071b3a33246c7412180562cccb9b8c390242106e033844d039b365c6c74121ae0e155c6ce86dd1b1e14d4831411580562ccc6788da0806b1da4015c115006a04845b09701176e00ac20f81cd17ba1d943a28bda839b045401a812116c25c045db802b083e17d439781cd08362f6c2d485432d824bd220dc115175200ac20f86b30bea00d40908b612e022edc48289070b665b04b7192b50e0222945ce88712e0a019c2a394b4839b0454015841f0d6617d401a812116c25c045db890717fe2f6c5e6966b0a86270429682fb19fe2e72090c11502421d945ed802b083e17a42d481cd2a3e2ea20e6c11502421d945ed81cd006a))) (q (ReplayFast.packedGroup 6 0x341616090ba998707640c9816b29d132961598fd8985b41146168fd88f5700dc3d54c6788fe3eca5ffc3031f492a3e54781d895df067cabe4a8f8ed2064c0b589dd8056263e0aa8f8492cf5c7c60447b9a8ea523a223d47f1475076604c81d9151e27743dc844703b22a3c58697011822259c22c83c7090234b4193845718f21a24c1e496783b22a3c2238b0d2e02304404c8d11131e259c63c498f83b22a3c3dc8447161a5c04577873b1822344422a81b9131a263c04c9693010a0c9c0a68761060622848a88e5325521b74a6197ef1a6600fc2ff87b092cf11541898966966711ec8a34aef951e07645998c1095470a14bfc907e94cf47dc1108045036926c638298b28f77117424047b99362111c0ec80990f761ee470689dc8f7726c40dc81d901321ee45368d1101621eeca4285b918cd1ee64d887b9088d26c64d8844703b202645338a8f9caa111a533cc112e022776aaa8d1a862308241888fd2936302640ec8a0b01622c342238f1100551ec62a984c730e64cba223c76d03b302640ec8765088e2bbc14d87b90f6200ac6c189dd0da2330c4d88d351a5e02dc1f8853f104a34e42aa8f5729a646f24eec29b01aa330c36889dd053603543898a672aba02dc7ae49558d6a02dc7a247b18f7216cc50487b11a5e5b4c69c485d8d6e3d12223c765088e217472a802b0e2625546098c0d2e72302a4aac29b0da2330cb8091ad0dfe555468e485d8b660a6cb428a0912aa00ac2f9815b2b4a2174b448d31188921760ad85b3141205b42f9970117fe351c42e49dd81623d124aac7b1215a34bc34a8d3890bb356c3fa8d7c8f631cb439ec9550e79147635a86b71685111e01585f3151e2c3c583872d0dfe168c342885c865f0634a7a81f283b3026419781b9006a17cc9b2851d088e02c43d881d893ab153468f47cb941232923b8c1452c010e6e35a86b71b350cbe04c9365154616cc68585fd0c2e00d4294839b065e302461a815b0b461c1405b962f0d6e1f2a197c09915460e6c2d98d0b0bfa185c197855513b90cbe01a829b01aa34149b287711e7e348cc7687051e920cbcabd89d49a4734842468d1e9a0b4d94682439b8b660a6c9b2968514120e6c0c08d2327223eb4b0096be9a475a142d98a0926ca3294058829b06320cbc7974d0ba6ca449a682c0b1016e2a2a65cd0bb1e8e0a9c88e4ca5951a5b4c544439b9a1630da04cc39b2e3e026261dc98b1a6e611c69984c18982497204cc09918760e6a62bc0af32e530ee22b86be966732e469f47f1878e0c9467840e3a3e61fc49d340998eda0e6c04c876501c51eee22a932081c7038c3dd444789462992071c5b326ca14742518a65088e34845048d230202077c0718c568f774d9458281b926ca581c599451d994a00d204cc39b0ed230ec1cd802b0b660264ada88c7029a019428e87bb2b7e29bcb428d35258234ba28ed5b5029a00ac2f98d04813316cc04c851d005639545378d132d0a115469a83f11a5e654429f9719304e15548c7919908f65b2a4d8c72d1362168c37f814d10ba5a4c75b451d80561c4c28e40998e2600ac28e8713005606e48248ca51a26115404c8e951a6a2824c13451d8372147495f938520912a76451883f26b22a72706c45908ae40f2682c1b90f62075a678c459090130ee3b48aef95de2c3c01586ff2ed52bbe3b48a8f80561c4c0b5815b2a8e3f1a3ddc5f313611ee60dc8aee8f634a343d8457f894629ca28ec707151e1ee4678439b8f7615fc28e87651ebe3044663839b187624cc68d85b106e24f9463c4c3b9c1a0e6e688817b0326586c61d8d1b037a1cd422492b522ee22844518d0527064ca41f382e3073514762bf87bb26ca3d7c693851d18111f9669196d31a3d14769b28d2502aa17cc0c9816b1fde147468a81bd0fca075a28ec5fd0c021cec0e293951c0a178c7e2851d0db93fbe0aa819307a63eca7afcf5f0f753dde037806d193515e629785789ebf56c401a4ec98fe24c2261dc45b187539464518e49a6524f1a5a4c003042a2d2261dc45322ed24c636596e88aff1eec3b4857f1262304c2fc8e50926356c4015457f987624c4724802b02aa064c0b589331a3a11742bf4e71889a365a498ce4925f606dc498802a9ca300ac0aa89b09c93064cb0d902c9c47116c30c4c3b98764bec0db8aee9a3329ec3fa8a869877064c015816b2d89277636e90468e331c641a6940a906f0c24c8047bb93ba1eec41b8c3b1a3230047248e51185e388c6314e51878e1164240832110364d12724cc2123e6388e451883f26b2310a706c45d09020c8441a4d19ae0200acadf8d1b18c6228c41f93591a5930ee4ee87bb0ed92cd629880e52e3520de4ee87bb106d2bbeb03802a906f4d9459a8e5516191eee577876526ca30ec604876526ca30e40ad8ed5105a20dc97387bb32b9342eb698c3298af03ec36e8f74987730ec01a876526ca346462b844d18c622849058ed51a465c1c6854dc782b6351e3828d318d0a56aa68cd36518ae113463181211142482c76a8d212d0a342e5328d971a3d315e9b295bf1a2930ee2d985fd0c2e1d94300873b25320714524851b006a036c217852926ca1d8474088a1114a178c68c920b1052130c76a85111a452bbe3b28aa3a6ca4e324eed36513ba0c1421985f915de2bf460097010302337c0de8aa308ba0f1c41a9447252e) (q (ReplayFast.packedGroup 6 0x116c8f48add15ce16a422985392ae12b9639a844d18c659a4453930f0b52253cafb853915c92bde19285ed15ee2be44858c6895ef1cd42268c632cd2229c98785a9129e57dc29c8dbf15cb2b94b9d8b3895cb2b94c238ae6904f27e43b38827077e083c95189ff0a9e357442a884f0f3a21c44318adf0642084c501c30f25b127e64fc82fb060636a467f8af693f31d9c4fc85ed15ee4b342f68dff08b6071439d83fd2a0a12c4501854f1aba497cc78884f01b621c4a3c972b0b1e5bf458b4a0393fa114cab8854914052c662f68b190a9e3574c78884f1fd22b7258cc9fd27ae27da57bc5ed16322be49658735089a59a457b4b199216116caa486dd23d2036cb5c802b163216fc8788ae695f32c442d484532ae2152459149f9841e17b457c8dff13f2484c5794dffa596491c6ae884f10e2486c5914af988ba0efc2f687bb2cde317c09386dd1bfe4b2c2268af90a7246c21a2d2bb07f60ff41a2828d253e00e400f805103e94a7e10983cb2f82527437d954b0e3e00dc9c94da9861e27e21f3c72d037a104ccb3929f319e0f9c19a86fb0d620a1c6d452bb88b6084c190939f2fc24aea96cc6ef0dda19f435882852dba0b82966c9f9188e2bc241bd3a1106d4b0eb5c82392577062ca3c52b78a9e152453f52b18ed600aa955d2b71b0d497e2f680b10a9e4ac2923d2cb13fd468e29c91a2963316fc58c5245812e413a90ecff9243a53d4b6a99731c2948fe224844f184148ceb9b8b62a4530604cac49cba6ca272a6ffcc5f164a521c5914081810237fa910c18502c60d04c8a521f82da03e402d83e4a43b0a6c7fc88452b5d485ec08875ea2cb0a6c8b243e590020f941dd5215b1ba4762909c54f129d4596a9e8096a2b74bc46dc938aa28b11741e1874b2bbd27464e88abc935f3ea48ad856b22c9221e72b89ae90cb080c42f887c8fab14e44324259a80a1a2c03888870faa09626b2c6ff228914ae6ad8d650a5635826e6c14d1b99434eb4796cf21a548263438ac6a403469c01551ff97322e84b9c8b9690671d945eb44e19066170427051e18e5a1cd45dd4fbfa6ca05547df51a580de60128d0c1bf175d0ed637f85f12a660ed4acb519ba93e51c28ccc057243117d62f885f4a3231cd41f3518f8b62343c3829658a0e71bfc83949bda6ca26f261cd365187145fe9b28a7ca2f74d94619516ba6ca2a228b3c5470a9a362a8a3c86b0dd5449e2d994dca23f06e461251198b66526a434c86916a5445e30e94a699b701cc66d4eff9d4a405c12a8fd2821b404c77f810d1d5544565d08fb91589444e38085b12b41442639a90f788925ed2839d6ed17c13e862ab99108beb17d420f4edb806a2f0a765c5a31309035627b80d49d2f3b6c76540d98d3a0362248c6a3059a196483942a7854e3a5a014c02909213b7688a8fa10ad6447a765d19f1dba12dc8cc4ebba7f61be48f14ce39b4e338a153cecb054e3aea879d119054e42da866c6a3219a211228bc51709a143a63519072a1c738d472982b31bd1433639d8ce69de33bc479f856b1e9142ee85b8f43054e446279ed0b122260a9c79e50b5b3323bf27cecf9d1fb1015602a81a3078e06a4bf44dc3ad725aec6e19150847b186c30e96cd047942b600199a6a14b0a6c14a5021813e0b2ca944dd59baa40427f7c03b2ed93f1e14d80ce8297052c9c54cf78b9e33da74ad5050dba4a44a368e949f8b088c110861d2aad3f062e692449f7f541c5824fbd8b9e533a7d9c55f2ec615827b9d10d22f60aa48524e958ce6148202cce9500b13b7e85d82a922393b6e76f919b09723b6a178c2f11ee53b7e25984b51dbd3d7e7af91a49edf04a40474f6d873a118a178c2f11eda0bb47b742f185e60bc48664f739ee643ac17791129e5f3cbc8d04f75847608e430d800304493d9611c823b001a4f027afd0b705524462160d1a1216a0b047a04f2fa22e0aa485a4f1196f608b45d64f01801a00140464e958c0a66120fad45103e919d613f86752e9537566ea8f648f571eac1424e0d9d0a39cc2b58e049bab04247544dc3a23a0b9c7ba4dbb856a46926d8cfd9056a411205ec095055e02f26c1c6a91a770b1ca904c67834a592a06ac12d05aa03523c5c54f0f152a5632c82d321f11e2e2a18549152902e63c580b89583319c5604d23806e5e0a5ffc44117fd338eabf8db10a7e36ea661d67516f5319eb3a8ac4943f03840738a1e96c32d745ad848d16c12ffe2268bae93bb0bec378868707bd266e4cd8aff0d6e2f5a4cdc6b519c5076e4cd81db1b85266e35a86b319f5263e7758f010ad63c2a4c2c72d13351ee60c6953c83b3128c61241358b6606040d74099951e07640c9809926ca330c3dc81351a4e34ec0b5815518ce2ffa09ac19302d64d943b289850ea234940aa8135093a3ef469193650aae3efc5ff81291d3e12d468f413582aa17f414d93651de202dc69085570d7a3efc4c78fa50dce0acc1508fc11f323e847e2948b0269263e0aa8e050536263c7d082a71f32580c1348fb2931f18046734985a6ca1d944c189850bfa180469285f302aa38147e186b71a42155c7df86e12b563f047e286fb0cd24fd43ac93fb242619446ea47b999862a3c0ec819301320a6c4c78a6d01623bf43dc936513ba349a6a3c1550055263e0c9816b26ca1d944c78d249a630a6c8fc87590d5641fa685c0972089) (ReplayFast.packedGroup 6 0x914a8b4171908e17b4000817104ca1174b8083c7288e26640c090cf0c0e1d9c3a081f301b64bec0db802b0b3e476442592a9241606bc0a681d50ade1204241923d064202c44ad8416835f060422e81f32e020f1ca239297100206bcbc283570c66373c69e4265829e5c040ebd98114c505c6303800103025c041e38767029e11740f992fb036e4a5ca2388010bda33fc0fe802b02e2075c8ec814d243e212c43383e925521bec314862f03aa4fd436c80b1210614a42b086c9129e258a0fec18108ba4a5c0f992fb19fe05940b841d7829e4bec2ef818108ba4a5c0f99447078e2004b80921f07d218a4243862f0db2147c294894f117905c62ef83c7035e53440da858507765d3c02896a704ca487c045832d2cf600f42b6414f88ba511c1e388012e0206048a2915b104e20d486781b3036a01141939785050a1e541ab40018c0e1db44d4814f0002116c0e2952b02e607ba0a7c9a9267a2134991814f296600aa0a7c00108b60714c99873b07fa07f414681d713524cf4427887110aa1e74c3c814f0e8205c44bd897712f2153ca93961b2c4e105c1908a0301b608540fa41fd83ae26a499e88550f3a07f43ba802a83fb05c40a7800108b632f42a783670879075e4d4933d10924b9c0a7835102e247cc5304001829e26a42d583510bda4cf442693230002054c90193d51a865a92000d9330bda05c44d485ab029e0d440008a6126be298a0b0ccbd26be32fa0a7c9a9029e4cf4425920b02c200aa0a7c93303ae26a4c99817100034cf4427887110964aa442492e70e82153c0fe800118c626044be8b00800307f42a7933d109e21c442492e70e82053c1878c632a4e26044be867f0d061d6c20b89690e661cc406e8001163107f699e884b255217b440280b1063207f468b4719a70e06aa0ebc9a932664cf442592a910924b9c0c6845d06a205c42f688b5116e4e1c51f8371103a2bdc0e2873b272a1c641fd83fd01b60d2c052929117a629a43ad80f50b8621946a381d703aa02bc527832123c653fa527ca4f033e0b0c0b58fcc96031d6c5f7896895f30a3461e4af798c6298a4d4caf7135205c42f68d5d0a9e212c9058e9331e22c0257bc35102e239544fd49a9926626a220bd363109e21c442a879d10924b9c2a7830f087a105c4b449e5a58630e24d4d2a3135125a6a93830f0d0619fc4b4875a935350345914847a58a00aa3bbc5ed0b3e4a8225ec40b1aed0d46c4481710eee26a41a8884701e24cf442492e71a4654ac3b081730979211e36e933d109a20fc42592a910924b9c2d585ed1a46054c7c7930d0e461d6c81485c3108d26a60b8877713ca0d460e2845b25ba30f44d483512c3618624f2c1710eee17b457c844d0e6a59a457b4777926659bc62f80db0eee1b7499e884925ce17b45e98c63270e40e41e28c928eef317c36e966f01b6317c49981710bda2c0c3bb840b13ca2c923bbcc5f2cde24cc22e8b091b0a1ddc5794d859266117419287bb232a45441e2844d06122b7a584c30325962c948a881272345279629c89e496072c0c5848539129d348e99e884925ce47ccaf14c8588a6460a583c45322ad0d461a88c3c95ef2c1c58a87f516451dd699e884d264652ca03bc30f082e2bdc06f80dd0eea01da0b8c1713111316e9b28427081e35da61ccaed141a4eac58f4b39845a114c86b4b19a3a658a457b41fd83fa58a4c244af78a8a5892573c8531b851d7e397875f11424aa49c192c907cd2b96a3b939e86cf036caa441718c0e05c202ac3d100a9057e1b3815e954f0f0c91047b992661ee253ac18f31212946b5490ac940f00ac61c49db823a348a075cc5b01d508de10182368fe70e443f9494186b62a9a49ec01524d11dee297877a897715a425d493b807258b2145c2af05151e162a68784926f3c7478f482788ba577a406c4dd10190d1637d92b08617627499e4301843a0e3c01f82d882e31d9c1858827267a213c43888550f3a213441f884925ce16ac63191f30eb61d842e1872b085e24f449b83cb02e20c841098a03117629c445c81c5068905c699e884b24164aa418081c507fa54140158d5332ee05c4245893b1b0a294249dc0af060629d4161956f0a52594a180d33d10aa1e745388ccb0a9e350c1804937a67a2124973875b0e621ccc2e185ed270e47cc42788711096482c9548a41127624dc503493da67a21249738761085e1d6c631884f10e221543ce884b2552083c66b83bf031a200449e881d12820c8410989db117a280e2a78a0293b7170c8f1802b13b65e424a0d33d10924b9c3ad87330b86318c4a08303061e294a4a0d33d109e21c4425920b25521d0490d89410a9e594c01581551aa665dc96b80b11019250699e884f10e2486c53f493da67a2124973875b0e621ccc2e185ed270e318c42788711096482c9548a43127a2504503c30f0a9e549c90d96530cfe1a0c421880b0056354c2479976940b0c2480d4827a67a21242f6882693f311fc80b4827a5ce318c8f98761270e10bc8f489f90fee242caa48827190927e6107966f18be036c5e98c92904f036c5e9430b8ece27e441385ed15ca4a8c2d48b190796084c502830f061627f2502c321140a182cab88855109e114c3ce887125b227f2502c6050a72153c5028a0713fa27fc2ff84c708a6116c0e2873b1cae178a572c5ed15ee0c245728af91216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4764427887110964aa43038767284206dc2f681b5029a219c0ea86fb01624fd435882fb0a9e1bc44ee964c83af0004b8081811aba153c18788552a2a036c7f58fb105de1b7c7fc412580025c042f68125007e39540eb41af83025084a2381f30862173c2ef80ed01e20994404403f80020604092993302e25c042f6803f07a224940428327297e1674015961f273e48c4022816f2486070430d862703da08a438a80db01e22e2c6d3860b10924b9c2df8c6323e6351201fc00102e200fc0d78351007e06bc0009933024a05c42f6860708f61a4c1928db92e020604a10944703e610c42e781b70bbe03b407882651012561c06580c7129624fc2bc894c84cb07fc91d80c7027642fc2ac41af80021a4cc99832503024bc409281712e0217b4132807900fe391c1a98245035e061c8ad8935127e1fd449c41af823a56140d74353864a48ec7f7835330962e2c0c3936b2be2642a132c6190d260c94b8081b5104e032cb00800f0472092c4a0853c807f00040b8803f04ca0d4623d886484cb00fc23f803f08f609921a4c5a927c909960008125326605c4a108431069200040b897010d2620243fb8264869317842e796232c061d6201fc001030200fc1a4812308fa07ca1a4c001024a06d4c43803f0d2605c4b8085ed069210bc1a8826584ca06aa1a8c38502de003c1a8438580060d4611c8942869306040da96312e021a4c6dc9421288e07cc21893790b9e177cb0080f1024e011c28086dd1b4e321476088b6807f0004349812502e25c0401f8e4723ee0914a3987f704cb0c0c9658807191d00fe00086932e020604a9e812502e206d4c43803f02de003c11c8f2928e500fe001803f04722412092c1250bda00040b8993300560d24132859f03020f341a885c50642084c240842f2682182c30485290a721e2c54b85ff0d922e0c26384db325d0d461a89701079a11f40c081f300a25adc1c24351879a1204217859f2ae215246df8a4684cb00041e68125087a11f4000818103e6157c1a48001079a0494b80843d04d605c4a23971304ca0d4221ec0012e02120421785ed0c72294c21e8a568c734b2c1818a7f256e55b22afc125000206041a48fad0056167cc9981712e0217b4a9e832d0abe1be4b808181065a0f34240842f03da061c2e785df0c720594ab88529298a1e2a31cc3852e26000c91882252ae218e43c546f98692049400083cd02e25c0402883510709157e0ff957d11610e16045800700765c4a1a4c00106920e1423e83cd036a157c0ff818103e60c841a8c001024a5c041a888bd259622ca2afc00103020d241c2847d03e60c841e681b50abe0a048fe87168abf00040c08349070a11f40f98321079a06d4bf297e706a10e1600083cd0abe0a0c0c08125036a058c0b2817132660d9c1098379070a64c4a5b86070e2e45d40f685e103864fd437c801f01b208d47d991e70f16418a38bc17100b6446c1a8455f800206040b89933079a06d40b1816506ce084cc9881b30b0a5f941308351030220721a8c00102ca058c092818100565c0406d83e906a216fc9658a5886cf4e7cbf082852f3609f411a81ed2ff24fd21a4c001079a04940da993306920e141b3847d065a508416993f486cf00041e681b5070a48c4349802b024a167cc9981712e0217b4240842f06ce55c4294878b0bfe3884364959086cf3dd41258a43259606aa1a4c001079a06d40b2816303020494015859f326605c4b80836708fa0cb4a1081f308620f7c1a4855f07d20996315863104ca22e22afc5df0b9e0cb434986070abe1c5ca62878b2e6a35d238bc5df0b9e0b54c1b93f509b7532c27f4349917622f4224834886cf00041e681810d2606d40b28125326605c4b8085ed090210bc1b384db1012290c21e8a4689b75ae442981ed05b20b6c364983686cf00041e6848103021a4c0da816502c60494015859f02e25c04a9e8367101251cc9658a4286cf10bc30382012d7608e4b5c8fb3215a1014abe836714a50d266df88ae824b00043a58db903024bc4015859f326605c42f6879500f2021411c86930e2e07fc9189705271604949bc85850b0e069c0c3936b085e11f406d80f1023a136c1a486dd0cf622d48f194c105ba369c143905f0c163f2c42487d90dc60bda45bc94f18f922d634980012e020604a9e82250cb2140c1518da72c9a417a38bc3cd010a1a4c03c82391b725c0438b842f08fa091445a81a7116e5c1245ad49d2e26061c08e81af05c253d23cac3cd0e9636e40c092f10056167c0da814d02c622d419389b30f2a007ca7280ed046a65cc09c85290c16212c90595510df64fd4bfc84f722d2035a45ac3cd036a058c3a58db903024bc434988b503fe0e149bc8795003e11f4b4894e521ce4fd245ac3cd036a058c3a58db92e021c5c217847d116a1e5440488b7927e10f44a348b58b3e5ae411d81390c4e14a41ac860b241a2ba238bc3cd0e96167c0c0942103e612049bc85cf0bbe03c4093811f040a53145748da70e2d1d1630296b90e8a462a432c07f1b720604302942103e64de42ed80f10c5618d438e8a988a7b181c637853d129d209ec858130903b07b48cb920e8f2b429c2c2818125e206d403593368d07081431181ff0c6a1c3c1c4456d8c4e2254b23443d8e6a59a21b3c5ed0e6a4b2c99992f486a316fc54042658db232120d7c123023a) (ReplayFast.packedGroup 6 0x2b54610817b08a614968f988a3107e4ca4a1e91dc8a1b3e4482481d11e1510f62d492a7263d10ee93d9174882f08b422893a4868b61e454f430b89fe553c2804159a74e32d20a8c68b303d037e1df838a81bb0aec8a5407784ca00ac2cf85ed0c1a64cc3a0807701ba06e428640dd8b3e17b4306884b24163b542a7884f10e24aa442492e7048224444878417061e549c06f80dd0eb6486c33f85c30e661cc41a240778056167c2f682650c1a638401585ed0b3e099403b860d1096482c21d859f0bda18344278871188e153c12095b32a4d01de132802b0b3e17b4306884900ee06e4a034077887a0a6c2f6802b0b3e0994306884b241664cc3a0824100ee15bc24191db1232153c2f6860d109e21c442492e70bde25a203bd933087a0a6c2f6802b0b3e0c2c132860d109e21c442a879d10924b9c0c98741048205640a88525123a24642a789692a4e1a1c34280768a4b1ddc015443d84ca00ac2cf85ed0c1a212c954884f10e2212497382410bda5444402854f2a4e1a14613430b84ca64cc015859f0bda183442592a9241610f40aa8dc10616354c24585250c720f2cbe08d69288a0c8410980390602120492d827c8c7309042f68639037a0754a9b80af29824e1c5f645258056167c2f682650c1a212c21e830b255218ec1e585248c7709042f68639100a1c6231cd38717cd1496015859f0bda183442492e7048211d4a88443d8056167c13285ed0c1a212497382410a4a10f22aec00f0f4514960dc85ed0c1a1436a038848887b318c56743458dda1bbc31d8843087a202c2b7848f03a90c2e426932310964aa442480fd037205540bb945d30ba65da132c02b068a099490a830a88df17fcc41430b84824b1451542658056485401595bf00560d14132830b0b3e09042f6846f17c60f441938481085e55c42a4863888df090440e8c04876f109c35a8d2a86174b141208acb0eea3012132c34508de00ac12085ed08b20c2c3f883c709020bec1938693103609940ad91790842514c0d54265981609945f1430b805611bc1a2816b076e211c39d83db048217b4565938717c60dc419385ed2bfa212c9058d53109e21c4954884925ce1dac38186fd0df60c2c0aa8241121e24443a093650eb6170c39993bb32ee14345fa842b101a38843fc8c0d0ef2150ca92450d856e3e8a1dbc34502d600ac12087132d121dac56594f115ad0d161a2846f005648541db443b867e11641df92810dbe4c021dbc59f048217b437883b7150628b21dbc3cd0b3e181c19f845925ca4a0497f9301030a4dfc34083b729b2636c94985270c1a28d4424884b109a14e428692e7241620fc3ad929b0a4a2ba43958a3b144e3fb4343843b23861c7c5148db50ab91bc612089f502aa1dac99e86fb109a62fc991887b145914961df833f15d211649808afb0a4a006470c46dfb1422ba21a2c6df08de1f6401582410bda0d14b9386f1103a209c4868085064e64c2413c74b079a167c4138085064e47a421788372ae214a429c85490272531c61f483780264b6a413d6b12ae215245f5481d8b3e4f5a378c74b0b3e245448b86f117ca021419391e9085e55c429485390272531c60e46f18612099460c434588de1f64015834507961bc412085ed02aa4ed49c38be48de309042f69387158d0d16015859f0bda11bc3ec860d109a4c8c42492e704822074a59802b0482167c2f6860d10924b9c40e876b1096482c6a98647068a055442788712552244c378830b0dfa0c0c3ad85c30e664eeccbb802f016e0b0c420867f0dd520768f98acc900f15a43d847d98056214490a86070ece0efc22c802b048217b4a2186fb068a23541df833f0b3e1834433884d029a20fc1c3871f0a4a48223cad5bf18251e2e2c281630fc11c5e144830324391be65f08af28de309045fb93b317ca02046b446dfa42a00aa237c02b242a4a8c0158241145e11bcadf8c0688df090401585ed0dbe1d2c1e6891f1236309c30492a50d0a1524424884b109a1bfc3f392e724162064618846f098230ac61498470bfe154c2638bf901de53140f881632d2606d45f3869302520c4c8ae46df84822b3c1858c268c7356fc605460b8d0e124a2afc2e7224514f6314862f0db2420a26dc83723e511e60c09418887b0544ab94385a462624c1c44351840a07fc1c4428191360b82132c6090a921a24c3e4241800262220b0c03b02c1075e0c081f30e96241a0b8c3072f32403a0b0c1f307d25002092d2ed1a950006092847d0002075c1e8843c824b00040c0812503e6036c13282fb02c201941a88799109e4d8a0b0c00103ae0f440c081b3005606d40a6859d2e020994190953d284217840db85cf03e604940b885ed0c0e1834433884910961bec97392a90ece07543ac80b102c20a041ee930d1d9e0902140d1f31995090614096470c4e5fe20b0c25b00b6090471286272c8e0582132c00103ae0f4424041d782e2099426d806503ae11e41c241d784ca11fc000826509b61814a1085db00aa01940eb44db84ca11ec132847f024a00040c081f302e25c0426d87f71d56404c089904b0a36414226dc12509b61a4c183886c89b705c4218443daef204921c2ce4703af075c092426584ca049423e977886a7265c80d4265800206040f980db024a120401582fb23b221543ce826500ca0d462a7811884cb000424081250056)) (q (ReplayFast.packedGroup 6 0x5c041ea81bb05d636e4063933126f20874170993b2ed2202401c838d1dea0cd45d68f11158a3b0c1cc42eb83760054b80893306e2116c9a18173005627942d293d70f5a2eb20ddc02b027f1bfc2d195a0802b1d9c1b883db002a04fa0cacb4f16f62da45b581bb16e504fe01580e3027e1a2c5f98c810e1104fe015813f15da0f34adf8c7a827f04fc1df83c70cfe2b6a09fc02b0c0e5ac411783cd0f4612ea071c7ff1985005600a802b01c60efc09f81550be656ecb8f9688827f04fc8c78ba0827f17c40ca8d0f16a5038e015801506e2038c51e87bd11ae308a071c0e316ca2eb478884550f425042071c55d101900563b3801500560bac2f9860701c60efc1e38a8f0a2a157458795472b79038e1b8802b01c604fc1e687132d12206c349906a81c70dc43b3801505d600ac2ae869b079a038c58f469b87aa5a14adf8d131a5e34d42288309264d15760ca802a85d70bac1e38aad08ae2b02175c02b05d60f34b4291ff0aba065442a8b548abb20cc9cb8bd0832b115cb3a401586e200541df83c7032a078421a84470aba2f8ca3f8bf28abb4b4c63d8c811e59111e51f947f149910d65088b4f23e22dea0f0caaf13ee2b1c9698aec832b00541df84350aba111c0f0869b1826054c0ca8e9d0f4d1a6e21a855d0d1728f401541e1837201b407085b103c1111e2ae8435002a0efc345844714551a2e1df81b927fe29bc0a984571cc5157621a8015077e15749fb8b6522262d4a2aeca15141e1de4512443588fe1d9c00a8459077e0f1c2ae84348cff00ac0b594f289cf139c04c455d8c0e2a3c27383070a2a115c80945159596109456b44e793f610945064435956627cc5628aad1d7e115c45384352ab5105e0aa85a50e124f643d280fd2806214a1f9c9f3156a105c556433d945a201451d413f903a04fa175cac1156a1144556422facea2bb20e7c8471421068e5078a17143e237200ac47b002904feb3a8ad6821b28944028a16809b03dc8e48820804f03ec4174025acea2e8200ac47f002a0f341ad837107b60a6c236802506ea0dfc1c1877d0d26043440496b11d56408c7ed9053207a3fc4013820b0de61f243e687d30fba1fec19e842b027e0132086d63f0471009600a835b06e20f6c14d846d034606b4b588eab1f0e40f401281cf04163f6c1c0837320a60fdc16682cb209e0434b4b41cfad621f243e687d30ff610a421581cf009a3fc40e9d6bb20a10136755804d20a2654c91c904d045e4d1c40d41ad86e21a2a0d1c77d002905d6b588ff120260bac7b3401588fe00543b383710c0e074c01581ad0346587c11c87a923922084273955d0e26211c33f8a8f084a1e540ba8a7a83470dc43b3802b0c0e068cb5884e72cea1bc20d6c3710ece0f540e981a50346181c27396b1002a5744beb802b0e2612ec1f9923b0076089c8c6861f32a606b42ae808b06aa015c340852687e71c4c2ae869a835b14545bd8b75146e2dca00ac1c90029068e1b883d50ece16cc0d181ad03061ea430097252316223c41083f2911f0f542d981ad02fe060c3009725231610ecc3c869310120b2c0208b368f53492407b467f8e265574515817514c1068e1b883d50346391c0e987670b66180401587131ef2204433f855d0d3600ec113984b0c36187c02b871d06aa223c9f185db07f51a6e1708f952ef60d5228ac42502b61e54552869b1dd50fce389889a802b005457c41d38ece0dc41ea85b30c0e282407d83f32d62139c0e981a51baa1bc428a8b6925a62f8a378c69321ba56b228ac425289e4df45b841d386e21d9c30383d507e6139cb5885b30bf6185c50480fb087661e430081d32e4a1ea40d6810d2316465c0bf995489cf284452687a3147d074e3b385fb06e21804273871303a612ea273c5fb0c02033427384f70116003c389851509772da46368be3257e31ea1f9c76706e21a4c1ea85b3141218041f981a509762024b0f823889770f54c4b97c90c36187c38e84ba87e71bc43b3837107aa16cc50480fb0c0200ac38983f32e4a20848c5889baaba1434423c847142d0fce389876706e20f542d985fb0c2e1804723867f03a70fcc0e998d887e70fcc3408f9524760b3428343f387ea0fccc6685e309ca0b8401d808b044e003c3f6c61f06a91bc63b3837107aa16cc21d9879019a031401586f125d606b2378c76706e20f542d985fb0c2e1c4c27b84e7019a1804723808b001e19fc28ac6f107ee0b6c28a83548de30b2c7ca83f507e665a233fc7130d263adc378906b0cfe4e12378c7130d265a2437842f5963a2bac5058ad5045a11449d3830701c21fb417a4887947230842e38307045a114c2ce8e59110d21ee11d82390c4e003c1aa485588a659d20bac45102e9214e22b8a2c908f0c2459c4841a7e22ad241bc72d0dfe5cbca99417d82fa39449a8482781c62eaa40ec453159920365aa8805a612114c99488a3289d1f665578b4f1d0e2daa3d1c425151d1de62d8976e868b5acc5b5400d8032003400280150689094e7f382519dfe094c1288eae8eef14a49828ce28eeb2eac561947b14451dae5d593a716c5199e9818b9116a6199c50a473398f256fc5bc46f18d0e1bc2398c5e7270d1a2e349868a8de30c248b146df88fe19fa345c687061227e233fc451045a649a1b1d0b106c645b231dc5a90e46222498798e30c1918e69ac8bce8bdf) (q (ReplayFast.packedGroup 6 0xb8406580a6801b11ec01380150eca0f1c1e69701009a1bec192873b06e2003411397ed31fe00ec0158003026204ec0dd80ff0a52154c10599392ab1089e0268015004e0c943a987652e021bec1b882e101960f1c1e6802b0376082c7618721327221fcb9492e7309e2d82026c47b0099082e4138b6283474f5c58e40a7814e00aa0cec1a3158503de2908523094a4a42026c01506e21d940268933077e0f1c0ce804d078e00543b2873b06e203dc1d3839f07520fec2ed85d50b6a27c20e9cb97281a2e7a07bc04d078e0efc0138933002a0c943b28371005605ac07b8077035205540e787091ef60ba47bf41cfa31e30420d4cdaf161903de258873b1c42062cc9c81a301ee062a0d1cab3157a1c14b1e418b973e463c56140f7a5a2213441f8ec30e4d0136013832530f2005439d8e21009a424407b81c5121655246dc83fd07f61344076837313ae031c3ab82e081ef005439d804d21220f3401383250eca38841b8805901ee31841fb91f9059e0b34b48838d02d200e4bec40f7879a0164015837306ea038c11d8e472d9e08e430d825281c712c401580e300ee3bd405780f719a2044e9eb8c2081ef2c7436f8ad481c7062c9d8404d802a009c19287650e7638841b883d52e020134b5d8e472d72495c43d81390d025bd2026c02b009a029e05380770e65029e5b48b7916e64f745b8404d80561a4c0dd804d1d861c148db90fb05d2458a026cb910dbe2d4a013c47f002a1d9407183bf079a005439d8371004e01341bb958f00b30e84089404d88f6005439d8e21004e038c1df8e2b06b60dc402681c525860fec1ba834706e600ac39d81c507fa0a3cc3c8e210e820f6c23695490b224d0c2c7859700b21d5c36282cf2a36178c05386370a2e19ec0e9867d0ffe48dc5bc405985360b8414095f300423f9c4419277041501361e68398804f11ec071802706ee005437d83bf079a1cec1b883f707f60a1c0e28753009a5aecb67965e809b00ac113807705ea05546358886804f11ec07180150e76009c0e283fb06e60dd41df837125860f34015873b038a0ff400698791c4238ac1ad874107b60a6c23695490b224d0c2c481730b1e165c07b8757059e230c4eb8ef500b2145c42380211f3a013466080bf13a601b43d78774809b3f9c2168649009903de1ad829b08da0b84140804300423e747f3842b0ff2489c10886450c9241ba013c02b01c6005439d8e2106b61d041ed829b08da009c8fc8c6106ea0dcc1708281008600844418fe708561fe491382110e060136325905c804f005407183cd0e76003471083bf06e21b1402683f707fa25841b985df068a030411c80f703465d34013404d802a1b1407183cd0e7642440068e21077e0dc416682cf068a05a4b1f80390472013440481cf247201dc0d4434580560d1472396cf0472094e4188252868b00ac77a8227839e0fcc3ba95b71999038e23f80e282eb2d3ca1b8aae81c7038c1e3801506e21d9449981750339087663c8adb16d2517c5f1419d80560e841134175843a005407189330eca0f1c37d819d005605ac0ba80770aba056c1848f7e833b08741b880150ea6038c3aa8765078e24cc37d8459005605ac0ce8077068a15767278c10833b05ac49986fb033a0d162ae839f068915763408f8124765fb4283419d96a628540ce8ab2868b488cc12422796d24c0c5bc421d802a1cec71080e3078e0dc43b289330732038c49983451cfe0dc400a873b1c421ea402d876506e2005439d80e308b2003406898d9078e0874166822727b612eeca9965e868b038c49980150eca1cec71083c706e20d141ccc399074300ac03b8bf115d627ac3844399969e28445b9857516f10d1600a80e3078e11641b8839918c20fdc8fc8345059a5b0c815808f1d6e09447f04399802a1d9407183c708b20dc41d0839f068a1724ae68fb10dba4a442da8cd8868b1cec71091f90d8a0d147d8926f0346089c01d830910d90d161669824843b05ac77a8175805605d45618bd52e1a2e7a0bac7310055038e23f80e282270d145bc40e386e205d492480e307aa5c04b5897d708f6404c75590510a36654c825923902265cd4826417592e605d20e9c241149632bc187956a82eb038c1b8847b2d62074c0ba40e386e2038cb8083d481c70dc407192492d72005473f97d708f61d941cc869332a63ad2071c97301c506a68788a7881c711ec07141a385b20b6c0609481282a2022071c0150e760dc43b280e307ee331443d88390731038e00a837107aa1d9407196952d761b7441c99530ce24a4491c867303461a0429087150e7638842b041a3b19a0d54003817f044e166c0d4880881c700ac25d8681002a0dc43b2873b0376087411d8e470472495c30d86270006149c07181a3059e208225dc37110f600543b28399805606ec10ec66721e22eaa0ddc5a300ee56fc9eb8d10831721fc4449381261e47643b540e38e2a089c7108280802b00543b39343031616244b980db25ba116cc3c970112660dc41ed81bb07be0f541cc97071b72031c99893790056087407182e10be61ac425d8155327e28f4645880f196912ee41b8aec8733005422d81bb07be5c04499837107b60e6401580e309762934aec8c8a897700ac9a1817326e50e665768add08a60baeb3a802a837711fc00a87672686062c2c492dd08b661e41b889332586) (ReplayFast.packedGroup 6 0x9c026805903160a3c1df86872dc21cd458e8449256a4fb445185771c910a3e1a28098831703f400a803f009a01640068b290d0e16c4393887f25ce062c1df91f31a91062e19283d518be1b745024059879a0f1c6dc8058809b00fc013800d009a062c0cc83bf051e308429b8ad4851f00340c58199077e5e7cbab98df2e6e228c43f8b1d04af4ca408a419981320bd420597b8831730bc594868702ee16c43938889051e4a2c1df819902a6346a026c03f004e0f341e38099009a102c39a923f08ee34b2026c03f078e00340c58d48807f03f40138101007e0134006825726c6212497383370ac210b41df92f7256a2f9219bd40d191d095e1e383cd032617b42d4825725ee2f8c3fa8be484af1344a8f8be6809b4ecc013c00d004e0f1c0f2804d04ae2ee20f2cb6d155e1cd42d8844d07f506be5579737169d013607e8015004e0f1c0068349009906b62d497ce809b2adc2d886870e4e21fc44492e7261e57dc5d99847176a53ec3884027809a0f34006802716d62e8c9f38ab4804f01341e6800d004e15745b6402781fa01341e68325001a009c29b8398809b00340268bb9175611240068bb90e6a2f3cb308472809b00340268b6d16d62da439a8449066e1d744519329072e15dc0d6404d809a00345d18735089a16a40d6cec327d9013600680fd064a01341ea80fd1b72005402cc47b0d260c9443281ae804f11ec013404d88d6114c02640278612016200ac0fd064a00340139933002a325c65d81bd082606b41e683bf15d632243fb92b51142228c9c19329232250441718b32835b32ec2098a8e802b00340139933035a362400a83cd077e2d3429b8d6a802b003400a41ad801a009cc9980fd064a06b41e683bf03ca104c9f38b1d089a2b9c116847b21d5079659488051a9106b60068027002b64cc00a418b9af661bc6174027835a062c1e683bf089a009c0f28ac516f62eb4764946a804f009c5bc41e5801a06b40c583bf06c2079428b8b6a874f150c5b94361835a1cbc0c583bf089a0f341d3836115690e9e0c583bf0b5206b41e6844d045a0e9c1cc404d845a0c2402643a7a8224e0443f93b0831706b40c583a717be2e7c8898ac2874f16a41d38575a7ca2dea1d3c5a9255e4f945b4418b835a00341e3818b17562e449578bac831711341d3857517be062c5cf45758b5215d4c078bd08aeb16a439792af12ba2e5a0d6c00d16da06b41e683bf035106b60068bb9001a2eec5c98b6d0e02615cc0540fd86e203f43b285910aea06b4006863b0c220efc64584130fee1afa308c1ad01fa15d42c8800d0c2218ea324c611079a0efc56e463b993231f426883bf28fe31ba2c8c37101fa1d942ba80fd035a164430883cd005608bc0bd889d26e108be224822e8c23181c04c8413081631ea306c4490fc6257c63d45918aea03f430381ad001a32642c8817b26e600aa2c8cc9915be0f343d18c6e8aeb0dc407e81ad001a2db42ba83f316d61d942d883bf16d265bc5bd4575835a03f40068b6d08da157655785179d8612ba236c3cd0eca2da40c58b7a87e70e845b543a98aea0f141e88b1c83cb0ea41e583cd155d03f61b881e5035a003407e83f3085a0efc03b8c88885b0034216855d192d10b6120842d24064c72216cc6f23722f9a1f9ca1116da2cfc5bc40fd83ca06b4006842d08da0fcc0bd82410bda16ac445860d109203f464792c717d511b65218a4b04825b7c513442d83ca06b40068a1116da2de497491d483cb06b4006842d08da0f2c1e683bf13ee2bac56f8add135216a40f28ac688db0dc400681ad085a11b428b857595d60f1c644451789a2090428b83c70ac34bdc5634517a5ee2f92268cc7d078e2b7a236c00d035a10b40d6800d08da134428b855d84a231e228bd8e509a3325c12085a90a9e3b8c5f3446d9486292c51f82412b1a289a216c3a1085a0f445618ab7156a16a422487351a0e2aea216c3a116da2de45b585a908921cd41fdcd0716e10fcea868ca887530e9c5628ac315664abc55b43a787a22db45bd8b69255e2de21d0c3c72a1d0e6639a8ac3156a16a487b4151848605421a3cbb904a628621a2c40b27ce2c3217ac09908163042174c099081629b2147c87f1112521498794f684af4f9c56142538b521a1c9f598ba82b717cc68e870502b65812128c40b0131089e53d8a0d0a6e2a1a10ecd1914dd082e39686870b62567439341cf93fe201453841bbacea3c420d4cab7177620145d1419d889e11245aa418b889253842bb955a80b3090c02c8ba281c72eb45d08787158901661168453009b435cb5d9156804f2f7c5d588051585005604c80151b12102c69f4015884a104c68d400d86e201641df8933002a1d94013800d009a1bec10e80e3087a27ac5758f2d17e1038e31d8b78804f013437d800d00b224cc1df802701c503fe4e8861081c700ac071818b033a4764433884902ae4b9cba08b5281c701dc0d492cf039d009e013805912660134192801506e21b24c2380cb1c860b8202cc0e3001a013400a873b06e20f541bb958f0eca0162071c00d06e20f540268377002a0e041c18027064a1cec23d876507f607140718e472d9e029e77f82511d42095c7f0400d809a00541b8800d01fe0f1cc7f800724e20f34bf6923b0eca11ec3aa87530d02141c05340ff801a005401383710eca0f3402683250ea6)))) (q (q (ReplayFast.packedGroup 6 0x82e0be8b1e83c305f458e41798056504c6b2408b94be153c435886280db0034036830707be33c40458481085e1174105993303c205e409295a70f8e22a4969946b1931082e21a8aae839f4b4c28a415b950a282cb9b8a38821b11349e1408794324f9c4f9406d8116003403683df090210bc043810d02b605e4006818b87be5de20bcc447149a062c521415b80da0f7c0068481010e116c0ad8be519164b4c520415baef22b4c526410d885e00345768add0bf2513c45088a725524e0c96487c528062b1c22d8adf0fea0f9c56d4087801a01b41ef8481085e05e2036c087021a0034045820b02b60c240e7806d201e4894175847d1ec60bcc81741cf94f629c420997352689056e1058087021a0034045815b044e073c34384132689082e043808b02fa27f4588844d1b2e2c52043c10d001a1d9c045822d04ae082c036808712e60bae8168ea72f06276c01c8efb03a23e0a043c06d0612403c9128ea708fa021c714902e8417082c53d422d801a022c3b3810d04ae056c006808b0ece043412b822d067a105c015425782fa27f458f831d25a62b349a1858928fa229443888630e9a14a458b85fb0c2d08b622d92c32c1d05f611691f308a60d92086c08b021a095c0be8ba31d865b820bec08b021a095c006830902fa114c11682eb08fa434a12bcab7156a112495a88a3107e095a086c00d01160d14086820b175904361a2815b021905f60ad8a0f02fa28921a2c9f3156a058406d80e112e62ab20b0c45309b5056e11687f281170c1c1ef808b02b60034240842f08ba058430395b5024a05e40dc8345149a226464c43459b9a4b4c5214161801a0cdcc9981611976292c09281bd25790cde5bc92f916f50c1e006819c851f365c6be41bb829a4bb20cec6932f7905866c48a8525a630ba045c161001a022c1ef8481085e181c147815b024a04d40bc819d1b9a29346cb8caa833b00340ad808b07be12042178a431b2e323a092cbe717e62d3c2fc84130ebe2a3a045c19d02c216cc006860102b606ec09a8181029a5cb4045842f0e8a583c0928dcd14f6365c6ad4125824a00aa045c00d026a446401c990d0022022a0ddc15b051e0674235800d0376305461184130d0e55dcc1e41bb88a655a4b2d419d82c200340ad819d026a05340dd8ba3175a113412cd2ed005506ee0c085b30c025cb40dd8309045a0cda0ddd90d11ea5f7c2248687230106760068161051e056c5ab819d08fa5d720cecb550b661804006819d180505860ad816104b264cc64b8cbb082617e41ef800d060e10bc0dd4307adde1ccc015425996f22dec5088b6d0bd6253c2a58b7082c30a3c0ad800d04b264cc1838d6b184235240b0842f1dad05860c0899f13423524a2392290b3a00ac40b8885029a34440da81612e250c1e1a2802a84b3056c12c8ba317562eb42f59213142d096612c93f117bd09660ad825885d710c4872425984b21114175425994320c1c116825917610cde23e8c0e851f056c00681df051e0f7cbae404fb266013a147c15b03be11ac34386932aee41320ddc75f0131062e2fc875e82f328446cb8b7082b700340bc815b031600acb8085a303760f7c12582c70d26206c14742c7a7ae308a147c5f30b461bfc4c293b72b5506ee0ad818b001a120421797010ece06ec5138d9717d506ee2d9802b0b4606ec2f983370b66181c0158a09051e1a4c07d88211c8e091401d82c68743168c22b836127ae2eb21b0c5a306c10e665bd8b730bea1bfc35996e28377180418481ba86c31a1c0cd41bb8376303a0adc02b001a056c1ef847d0d261a1c22b904c82b7168c2408767085e0d840ad92ed03360534761822f02e65a021b0c6932d1d0cde19b83451846237c60d43458b464f5a19bd3d714590b1e2d181130b66206c5049263029a56ac37f8c450f0a3142147c5a3147628b434384530335092e9eb8b548317062c147824b08fa61e2147c18b05a2030411c83df001a5b9a125c18b05a20b1c16a83df001a03343b3907d0b6611f4349926307ee0514caa81830366391c4a1418b831600ac00680c1047212042178811036a053497686930496056a117c1b90e5a31720d1c5850b2e06ca0cdc6ff30b2513a0c5c00d090210bc01587670b660334931814d031617ec9e2861683174bb40adc6f1149903f6bcb8388804f068c575400d86e2003200ac6e72085003600a876501fa0054013800d03160c940ad802b033606a60aa81bd0be6240cc9f939b0af23fecb838cb4833705542ab80cb0d2604dc09d890300a243746338f8a83171d94015844d1985056e3b2815b0056192430683cd045d056e1d08b6b08da2aba006c02701fa0054015800d16da056c56f8765147a32620adc7652d0a323c64c9739192105462b1817b02a2336c62287352e0e36cc98497f70fd105466d68c4b00e65c1c0cd8dbd26f61e9201fc5a312ae442458f4027804e00ac2d193e4804f0054015800d004e0f341df803f0eca0efc1e6800d027f054409f8b2a82a3054451e8d4a82a305ec3d6403f8eca06a2013c015005600fc013404dabd250e201fc00d0eca1a4c389815b02a22622013c015005600345c98027156e055ca2487651775009e00680fd00565a140a88bb129fa2eca00ac03f001a005464b8027009a2bac21683bf00b33224b3084ae809b064c1e68ccf0751005601f80fd002a) (q (ReplayFast.packedGroup 6 0x56e2d495e70b724fb208ac18d08ba4a5c0f9944725f6487c0fe83e881bf021c2a796991092213c97388710ec2218c180408780ae1d94043815b067a022c06f800d00ae233c542844d05d251ac45188a5107e1f6c438811508ba063497d8cff00da07cc17d868701b61bac17c86b104564fd41f286fb0e52282a08ac08702b62a14226946b11464ca441f833d05d2003453c811507be292c1098a9b2cd6020c34286270e3e1becb23415b8116021c06f805712665c0422d876514f2282c46b806c81bf015c3b28a38810f181c045800d00ae056c06f822f0002063422e92fb115622b4a23848100da07cc94b8321010e487cafa81fd1a7908be50785ed045d037e0ad808b01be000412b8a1928d6228c41f93591439056e045815b08b224cc03693b3141d056e04580df0002116c50b93f100d9037e50782f30b5217b4ab885491465022e02b876501160a3c2de84571b2e2f3a045c057001a022c147831d14be20b440a833d0372077c21d84570ec21d9445088a711962a140ad87c505d21cd4a80939919ae036c2bb857b005617cc41e80df00da0f7c525821315362ba434284c1075649b4550827f1f621bec71099530d49037e26188cb119a232422b8761114a21c4450920b00ae1d0414d83090d0e4f0c375926d0a52135435886970df6190437e8aa10d7617fc71084ff10c21ce424588430ade198c0a680de867b015c3b28a22863b015c3b28a2308ae1d84b8f88a11416482c4288e9314d90a3e14785a914be212498f85a714390c06217806c8117015c3b2808a851f297c2a788928117022c1ef828f001a5de2045c28f001a16f4180808b17550c062298170851f015c3b2828f2a9a54b4511428f942e0bfc53c411b8236318a06fc00d071e037c10f941e845f6604517421d8d661e5a0e7c453166901b6006903480af0c7410e800d00da0c8424081cf00ae084c1b24057801a01b41908767063a1eec10e82131c56015cada81850b660a3c0b281632dde01f4341842f067a10ec13f801f28de08bc062838914125e44ac383430d8e554c6e28aa51bf109661098258851f0034b938459067e4c04401880125023134baf42818c0e2a3a10ec281039e0c04303805700da0c840068481085e2a3c10e87bb051e102c537952f18250a3e1478a86843b181c5478481085e0874748842f08160a3a140c057001a01b41908280839f01b419081cf063b0034036832100ae5de453d8a9d23e50c0602b806d06420034c99977915550a06bbc8a2481c7038c5dd4057863a015a0d9c213064200341c7822d2c8233bcc3483012f0e5e4202bc06d0366084c140805706420034240836586ca5e04b748e3f2c7e51dcbcd4365871e0e2467783af075a0eac01c8f0c867b003424081850b660ec41d583892f025ba4bb48d5719e50c763b3806d06420034240842f063a015a0d9c7670e260a0401580570c0e01b4190800d090210bc22e831d036605acc6b8b9310d22aca18ec02b037656d2140c05700da0c840e7c00d19e106ce51e8a8f039e139a02bc06d0366084c02b8321001a09662b68082842b3e64859856b217906ce3b380570c0e01b4190800d03661204217802b1faa013404c8024809b0094209804d25d906ce3b3805700da0c84006975d0902096409a4083ae961a34bfc966480af020c02b806d04260c8400681b322d233843d594771c7e5e420d9c2130f6a58fc57241098c3622546778e3681832e4422a8b5280af020c006876700da0c84240842f08b606cc18e8217042a00ac389816b05020cf402b80c100c31bfc286405780ae0a0c02d806124321b74084405784be015a19ec089067a0a0c312943b0cf2042456c86cb2cbd042638980fb1d663dac838901b0212557219ec08924850a06389816b05010c760368321001a120421786072e9619d41428ce129d600ac0b588570f56527c1a28a8f131e07447c74281b1ae0d120d9c0830cfa01b4190800d090210bc0d9802a80af014402b9219105d08bebc58280836756e40cd4083801a1d9c03683210b665c0421d807d07521c4c036800d06421d9c0d995930b6601f4b80843b0752020c10a9253042e0d943038a8f084a1204217831d2d0205cc0bf802b0936007c14683fb05ba655411786ff164e417218ec00d0902096621782588107003419095930b6601f4300939f04fe5d2c04186770cf224ecb40817f003e0a3416d82d932aa5e220d9c00d00da0c84b80843b0b6601f41d481b3001a01b430083210b660c74b80843b00fa0ea49cf833d02fe014cbed8dcf051a0b6c16c99552f150ea610997270b8a5f6c00f828d05b60b64caa88e086cb1c4c1b2407d80fa208a1b2c06d0ece0034190970108760ea4ac98481085e0d9410b821507aa060c0bf801f051a494c2d9802b07ce0fee14682d707f65decbc4835524210fee2fd8a091ac6139407d80ac87cf0b74caa91ff0e0e461a1eac321001a1204217968104b3053412c43658c0209fcba582850cee19e449d8364875301b4a76800d2e0216cc1d481b3842a09cc0da81b302fe05ba1d4c00d0c0216cc18e8321090210bc19e8183273e014c1b2c857068b28546cb8b96867b00342d9860106425a040d9803900fa24ec33684ab2ff22824140431d8b321634335861f2fc50bce229885285d756fc6084257889a2862116c38f028a0e22113cdcb0f81) (ReplayFast.packedGroup 6 0x1dc01f411d8a925512071d23102e500fe0128057064a003430c842f007e1b24c2386dd0b521d84451883f0e4e450c3719188807f00fc07140ff8b52181c55e89d13269038e303802b32721c1468780fe807f015c012800d007e0c94240842f01c65a4c042814d0056181c382943f25e61ddc2a198471791038e2d48ec32f8a0132030c549278501367618bb10a92056a01fc03f004a015cb49814d001a0c946788b49010a0d6c015961f02de4e7c0e3814522de0b2c09d8529287d00fe02b800d064a33c44a08480804b015c3b3802b01c600fc0aa85a5001a0c94030861908ba116c0128159009a09640ef811d037a06a49c7815130a5047602b800d00c2186422e83250ece116c6dc802503d20474026825902b2038c015813f193100fe0068057064a018430c876708b636e401281e9023a1174026825901c60564015803f15d9013602b87670056038c0268155001a0c94030861908b636e401281e9023a05acb8386dd1f6d01360ac800d00ae0c94030861908b636e43b3802503d2047402640e382b2003402b832500c2186422d8db90ece00940f4811d08ba055c0714159801a015c19280610c32116c6dc8767004a07a408e802b085e117412b825902b2055e0068057064a018430c845b08ba09642178300823b04d488c81810b66429cca6808516360474c85402580ae1d9c015800d064a018430c842f08ba116cb4280cb0bf64cc42ab8d630b3a04dc09d817301da019401d808d04b20094071815702aa08dc0cb8735037e347211bc025001a015c19280610c321d9cb42845b08ba032c2ab813701da04ec2fd8d6302e600ec0468259037e344a0cbc17b032e1d720abc025001a015c19280610c321d9cb42845b08ba032c2ab813701da04ec2fd8d6302e600ec0468259009b06fc5874025801a015c19280610c321d9cb42845b08ba032c2ab813701da04ec2fd8d6302e600ec04682590056181c217802505021e8c026402580ae1d9c006832500c21864b42845b08ba032c2ab813701da04ec2fd8d6302e600ec0468259005610bc976823702ae009211bc00d00ae0c9403086190ece5a1422d845d0196155c09b80ed027617ec6b181730076023412c81bf156507a631181ff0c6224c20ddc54916e1066e34489ed28d505e690592a932ee135c6a941738d820b82092c1b930b50426c6e92d080c305e411b8057064a00343b38607090200ac217806108b204940b98159021217cc2b1819b037a1cd4a3588a11146229441e883f10e201b426193c306121a1c29486eb0d6213545a180cb0bf614120cdcb2b0e1230c20b9c057064a003419e41598b46257c0cd92ed02aa610a092c057064a00343b3848100c200ac217968521fe56d434996cb0376182c063410999320494b9b8aec807f00fc595406180c2015c01585a3064a0034240842f02f208dc084815903d205ccb8f8aec82e71c24105415980560d84976815515ba54b4563410980ae0c94006821301020424ba5946f19de1ed2030c0570ece00ac192800d090208dc0bc806108d5031e349968521ba32ac65888250a7e123465a85552375018602b800d0b662d143418ee707f21d2cb4285a30ac60c94240842f2e4e494c00f80c7051a0b6416e821f2ed25e2436592110d420de4056968101b6531c0b9806102b207a61638bf282b306e40f487c10f864ca441d88290a5605649d384a1195505e611b8057064a00343b38481085e092c18e832102f20cf610981b32f025ba471f97692c82032cb2b41798056168c0bc8575177505e60ba8057064a0034184868702f244fa190c05700560034b4295b5224e053403292ed17a24b045eb431d8496015c192800d2eb90c0601585a31d8647849f6424b80ae0c940068767090210bc015823708b2092c661821307f20204084974b23d65fe407e424b8b460e84125422788a2089c9b442f9866a0d041f580c72fe10bce9528bb085d32d4ca6f8b9e846f08dc02b8325001a1d9c240842f0056009412b8c1305d25c7c58742e980ae0a3eb428d2f1a6a2094342853f07e2227c69c425780ae00ac192800d090210bc11b86ff004a17cc2d1871303365b8c371901c846f1d9c0dfc02b2b7e015c01585a3064a0034240842f0e2606fc0b5955b222906fe02b802b0e0a0c940068481085e5a140df8bd12e3220ca0dfc0570b464bb40a696931d86066a0bac175169e06fc5b6422f95862ca41288b0c83fb318c5c9419d8be6346c6e38d7a831721fc44092e7255229ac3ad4171830a25d419f93012e4e314c626823681bf0944688408b8df64802043c213256a228c99487350892550c9f686fb0cfa0e52036c5b12761015e045800d00ae11740ce848080af015c3b2800d010e037c045806d03161a1c0f085b10e4e222494581710d0e05f49c78d4882e34d0c0b9967c80db015c04580df001a1d94b80817108ba2004240806d06421a1c41a81150c5218bc4da96f3236905c604580570eca037c04381fd00da10bc6cb8d590116015c006808701be1d940fe806d085e365c1ef9701045e2f3c6bd87f51a5a084c0b8422f80ae1d9465441fdae0205f46a4844d1b2e35620b8c0830c4a189cb7487532c8d022e02b87650116037c0b8822f03fa021a117c00d08b233c40cec06d064206720fecde51b2e310a0b8c0570eca037c043808b001a308422981710315))) (q (ReplayFast.packedGroup 6 0x37e7e982b91fc5030606086931d6e410c3498eb713f20ac47f040c1884257bc7ec82b326c610f4425836f2c2d015e01580771266476442480571c4e1d1c7124087884208247ec402788b2009c1df833f26024a04c5f84810df648bc1c3814d010d009e22c8027078a030406f80fd01c6096c1d9816b2446635a07ec0c100ee03fc4998b5281c7009c06083c502d6389a06fc027078a33c2060d701004e0f1403b8459001a120406f80c12c1a096c28488c681bf2d4c22b834481830f147138e250117053437d808790ce00aa013c02700ee0034499808714262d4455893f70355021e006832d00ee009c49980c1001a022ca1296230442580cc4380410056220c043898f0586509a060ca1516d22d4c9fb8ab28117022c1888aaf097e2dc2045d60b1421021e9818a148107025c87740599df23bf41588ef2804f0f1c22c80270901015e52f8b5280a736c4af7403fab5e41fa013c00d06590096ccc96212169003606f805900ae0094192800d00a61eec01380c10eca00fc6f2808300ae0094192800d0f76021c3b2803f15aa24ac617892d037a1cd4a3588a12706482c071808b2889020e06f8057004a0c9400680530f76009c3b2803f1bca0304109973b00b2021c0dc80832e6e1cd463198df11c623945a088a1105a17dc9c180e3288a0e1c37d814d096215c401540e384265e8c17c40df807e00943b2802700ae0c9400680530f7601641838aeb192e5cdc5f84083ae3e2ca202cc057004a0c9400680530f76009c0608765007e1204015842f00b2084c04288e72f360eaca2240598d2601646218bf106124f0c34a853f189e611c6244059acc259ac2498c97195251ac93688a111461bec905881900b21304657405981961b24a60923105c1014e06f802700a60304109802500ae0c9400681b30ea65ba4312808280a700fc012876501be009c02b800d00a618642178761114620fc0368059192d037e0068057064a00940608481004e11ac07e818125e21d94b35803f085e00acb3087611142228c905883f10321c7c37d80df0196038ca6040fd8302084c0428366804f015c192800d19e2009a029c1e115d5009e04380fd004a1d942588159007e009c006802500ae0c9424080c102b238ac3b28213169235a4386875305b60fb4c60979b02d258fc02985b50ad2572cbf1827e804f044cb8f80268227044c5f840fd818203f40128057064a0034240842f00561d9401f966b023903f602b800d064a03f208ed6610ec22284451920b107e206438f86fb14ee037e06f8caf098232a206fc17d2786356429f8d5e8183037c02b8025064a003406087bb010e1d9401f8199023a08bc6178d1b1bca3cb208ec057064a003467880c081bf015c0128325001a03043dd80870eca00fc3f88481085e00ac04c819d08160bd4a358d2d1142228c452920b103220a461d40c1823a030404380250eca00fc117809901be16c40928d1b0e6a11246838d2c824b05ec02b800d0c3210bc292411d810e00fc012876501320564060811d0bde304208ec0c1007e00943b280872a5a5c7c58e40c1807e009402b800d0eca021c08e80df064a1204217802b2cd656fc0928d2d1a363044342946b0302228445180c1241620fc40c80850e3e13041b386fb1a6648c45c540df81be3522092d5bf19910476043802b004a05643b2803f05d6021c015803f004a015c0068765064a120421780c12d2602145a4814d2c3e05bc9cf9243038e051410b862722de1c541658a7732e6036c08e8d111abe4e5c6ac411dab7e04946968d33130e1efa060c6930e6659849e74087804a1d9401f811d1772015c192800d010e2eac3dd8b6301825cdc5614087804a1d9401f811d1772054402b8325001a030456185b10a6e021c5bc4151818204740128765007e015c192800d173e2ee4561878717561eec919411d80ae0c940068cf1007e00943b28bab23e6228c41f8638818300fc0128057064a00343b28481179e10bc2d6868501825f145dc40c1807e00943b280570fe22eac2b991f2807f01dc0b9803f023a015c0128325001a05443dd85a90182065c5ab8aad28d6228c453883f261e01b4afb81af2e762d720cbc173023a015c01285a901824c6c55b975731be229442488292bee2af4c238abf0a7216dc2998aba82e7015c192800d02a21eec060813f88ae11345ab411d80ae0094192800d02a21eec0608481085e00fc01585e70b5204fc5ab811d16b504fe2d481972e76032c364804d1d860b8493692310df62e2a01fc057064a0034240842f007e04fc0abc5e7005505460ab85a9004a015c192800d090200ac03b842f0bce05449a0817282a35cec0a841978bce16a40b9884910962134973920b10325d5c5d884c1176505ce30495f71791055e01280c1007e015c192800d090210bc0ab824108d5055e5c98b970e6a59a4b6985e91736611c5cc40c180ee015c192800d19e2030207fd8c915650306012802b0bce05640ab803f0c0e015c00680c101fe2d545568109a3e6114c8e540ff8212115c07f88412e761f62060c0c105d1056602b800d1c45055e03b802b0bce015c0068325090210bc3f8803f027e054407ec213010a03f4009939e81fb015c012800d064a12046bc8213010a5f6cbcd912b04fa03f433791e282a316a434995710a925a3c5b8413f8b522e5c2a49570807f) (q (ReplayFast.packedGroup 6 0x49320d7d36511b506b681d856b206106ae9b288c081c7038c68541a980ee02620cec2a305ba03a20ccc00d060603a20cbc37f22710646167942882ef025c8228fff19da40420adc2df040e03a20acc45708823092084c5a92a8903a60ac80e90212056c21987a3032e331a0acc15b021203a43a08aff198e56fc0ac415b81d209042f6815b13be2ff20adc2ff01d104260cb815b01d24d9418281770322335457e819902b6065c0c88cd502ee2bf42d8819d14ba04242e381aa82134d9418283cb021106769b283050b620ca48f4845308b6337c39a8d0719e9066660081b9044e1facc7d419182ee03a40c89363109a20fc120936f1592574ca16419181d205dc120936310924b9c0ad8af12e822fda0bbc19702b603a49b2830502ee01dc66a4177832e05dc0c88199256a112445092a901d24d94182807712e225bc67a81590be606f40ce8d9714b906762e283cd297e05340b181d502e6315a0ccc19702ee03a49b2830500ee2594600419182b206ac2d1910882ef065c0749365060a01dc66f9365060a01dcb80952d1801056e074815b032205dc9b2831b060a0efc57f874102b21a0c0cc845d033a258cc868a3d15e5067657f81590dfe50aca5c88968333056457f9365060a2fe44818817329e2b220bbc0e903222bfc0ad9365060a0c6c0ac819902ee144cada41778dfe158c2d685f915e61be40bb8155294620b49ce95aa83332bfc0ac86ff257106460c89365060a00040cc966f180106669b283050002066457e815b2e6e337a0ccc185032203a40ad9365060a000466f81bd12de25c41df81590ac617ccb368c01033210bc39a975731be216c4af80e701c2228440a882d0866340452e883d0e96130c67a84c119f617fc2a994c50a4203bc3c581f0833303a49b28305000206440c2966d1802056c66f9365060a06f4227852d14ba47a4b30983883234d941828001077e056c66f81910332300422e97308333036c42d4191a6ca0c140ad819108ba0cba0c8c15b10b20a1c0749365060a000466f81bd077e30040cc81911a02113c39a946b2e6e228457e9383030a0fac19a83b90b2a53d4b0a852683234d9418280011802337c227946b114a20a40c8419990b2337ca7a9615089e51acb9b88a5114e2bf441487c5030a064468086030a4e16142ca858b13e25c5c9b68a5c8323262c67a415b81d24d941828001077e1164940833f2602056c57f874110a21204c5f922f070e5e04b20829482b74d94182873f18025c7c4288afc81d303a40ad8d0916a1056e22b80e9835a03a40d586870352056a074c1af01d22ac42d481992d2605340c88b7d12d605620c8c199010a06bcb49832711de23b43a5816302b2179cab885290a7204e4a638b8881d306bc0008b7f0b5206640c88b51035206640ce80e8832316a496f85bb032222243f793b1285a504403281ab0cfa08ac1939744835f62240d6cb8d02b259d457f41a98a922e120cec5eb2ea106660cc819732e906665c28197171a0c140008b7f14264c94558954d16a25c045c084491b2d065e57f872d02b20c6cace90d082eb47bc8e8417388f207ac9bc4159805666820abc6b702a34d946cc4125874a0e8c1fb411da6ca251208ac3fd073a45ba089c421081210545d7410d8186132cad440ff8482026207ec45716b10306119979c8117022c15f82bd1e0d022e77982c31fc5018614f8eed0ad63c8a013c2b705563e7c2b59100800300041e383bf004e00343038061011609042f69649018246e49018bf8811726b400083c700c2009c0068b8115625cdc5a880e9001a018400083c50356094c5094061804e00041e383c500ee0794026807705fa0d2400083c5078e009c303834700c2036cb37404d804e00041df83c7078a01dc045817506260134af7840901fd01365ab8b5308120c4caf7400180ee0004026802701fa04340899717005616745d885e70a9204fcab8411381fa009c000808a821b009c00080fd16ae286494688492ce22ec207ec1573301015e1188f0c8003013422e818d0002009c00681f301b6043402b80fd17022ac459f8a1281fb0c0c07e8a1922ca4bf207ec30301f904360a78001021a153c2a48a1c821b00ac2f38001004e04344a788f6821b64cc015951310924b9c0a7845d288e063494b804d1002000401386071b9e04540a6943f03f9018662f8001004e044c0308abf156e14e4086411396da03f622687350512485a030cc5f0002009c036887f06922f4c5da404d809a11740c68001001a07cc41a80db19fe0cb462f802b0bce16fc9c38b74809b044c07e8027009a2dc4cb58ec320f5013607e802700c204fc026406181fa009c08e8b5b027e018208ec0fd1d8616a4be64113801a03f45a88027170206b40d540fd8bda003423a871881c73a0c14f9008818354e4564408b96ae632455b4057864e1eea029d1591f4e15ac8b14027804e116402983c52ac1014e22c9933001a014c02b83bf10a24c0494094430e1a0cec112405780a61164c99800d2c46580c8fc8fc52b99014e02983bf067e0e1c045838880a7003402981ab00ae4e1c2f68b7c80af014c02b847f001a030421e940d170903060d586fb20560e7c349964d30523e72029c0573266181c06081d30c0e11fc029875320560e7c349895104123f4c7f0824d1f9d014e23f805301bf037c15882bf2031) (ReplayFast.packedGroup 6 0x10840844087807e0f3400680e91e6a090c75b80870213090c76140d18016033c01f83cd002e0f1c0069251013e034403c807f2716494c2b4814b07ea0d3c0848e2d1279042624e81a5078e0f34121800d01d20424b5e861b2ce61c5401e802b0412381c722836d1c010346121800d1012427409c84f709b208fa067c243007e003407480cf078e0342084c00b079a005c1e38243001a01e402a96bd0ad207c426c40cf801a03a4121803f079a04243499105126e0934121803f079a003408480e9126e06fc8828809049258ec0d280cf1f26095c1af8655211e1bd438a403f807e090c0068a670e9608943298659097500fe2408243001a03a412c81bf1e1e027c14a861d0c4a1a3c122823b08b200fa12cc00d04b21b4413ed6850ecd09663a98481001a096401e83891f2e1204121800d01d21a4c12283ab01a3391c06842598ea6120400680e906b6110c42b94230ee255f20d4c00d01d2109c0d44257a12a424a0a5c00b034a052a01fc00d007e03a2009c35b0025094e1ad84210501092e9b28c3484730034a4480e8846f1e046c885351b3d08bec5c98ef1521089e72d8e651c05085e168825b2da1081e84682bd1e5507f600681e901d107ce86182bd1ead07a60458c2c83c341041618f0283bf06ac09841d58d6e1ad46b04097812e418200bc01726ca260c101820511f2075449080ff084a102c4e689a5038a45ba0eac01726ca23e425185bd117d074e10181ff2f4255f407441bf85b641fc0744017801a03a40df81d5040608140f483f703e618c40ff862303a6005c0ef81e1213e0aa4366910a802f002c101820507ee18d4318801b0012005c100862308fe3c641c9899483e7108c20489b683a7080c0ff800d01d241fc0ea81bf0c6a57540e941e983aa06fc00680e90c6a080c0ff820508fa41fc23d95d50885079600680e90c62080c0ff86230d9a41fa0eac1d5037e11f400680e9040607fc83f81ff040a11ec0f241d5840608141fb81bf001a03a40ea81e9084223d20f4c2030c6218ac36c911d0c62080431586d9232a0bb487641d5837e0034074820303fe081420481d503be078484f82a9221611fc0f2c753088507860ef81bf001a03a420483e308fe45da0efc1bf001a03a4204820308fe44320eac203001a03a40ff907f037e1d4c0e9d631083106fe00680e9037e25fc31882030c561b64144844d225106fe00680e9040607fc23e847b1e5106e653b80e88367186caf241af8b9a56420d5c00b0406217a0b6c4a318110426b01822100820672068c2392d223dd402d961320fe13dc09c40cf810a47dc75b8693220900f601e8001016a01dc5c8817d16d102d600683d1064e5a4c042961f003a02d49cf40b1a4ea5eec37b8758807b02c49b28d27007a34b2023c3d11bf900f600580d10bfe02c44c6800d01d22e7c04c840f1a361cec0678d370aa6131c077803d03e20324403403d8aa62cec0848047007a199423f813a819f14d4067410980161cec2ff87b10aa6125c59d40d3857a4222068c0b11a662e7c29f80b1019f4d94693800d01d21a1404c840f1a365c047638c10816317f43b285b30c2e15549b287e4809b01349b28d28809b0a3c69f804d078e344c1e88c7b174209048b88c12809b02c40268d12816300040c280b11a7e34bcb4080652d0a053469a92c100550136005804d1742003453380e91322033c609970104820604a9e8d3f2d023ca42d993de819f013463d91711741013600683272d26021400e961f0162013405ad75331a502c600091271a7d013604283272d26587c9cf401d8506635413e401980565c0400085e70032007402680b113be2ec2058c00b0e6a1124b34810911fa153c2a18539143a2f245e5841b0b0a5c12026cb9117262e5c39a84492cd100762d485e70e0a4a941799543174d00660008ba332322e9a009c4210131002e9b2801d0026121431786210016273c4f7800d01d2006436989e313263b9c4689947016a3d4c24689d880330074009862f0c421b3483e400b801639bc493800b8032013400589be809b00740b6862f090e18a436c8ad88033134c026800b8c42004c31786cb003a18cc387800b00320034074896d052a46b489b82ab1eba3b9c069404d93925ce44dd401d8ece004e0099365019e02c400e89cb05fe248a00ec013019e02c400680e900ee10ec29e816d0c5e18a4310855313c21b3cb1c868d2c661adc05b8f588027033c058800b003a0064009971d11d22424068800d01d20134aa688f281a342bc25188ac819f3b9c21d80b1801612242b280190c521884068800d01d200ac0d58db9019e06bc12088cf016206ccb7e89b5081e58cc3468f428367003407480b1048218bc31089e1036626d420786cf10b906ce006862f003206ca0d7c00d00160064067862f1212000447988ad035e544c42492e7256a23dc0d9c73b036506be24284890a521514ab7890083571d94068c16d0372272c2fe9707118606ac06888fb11ee23fc21b831f171e234a068c1b9139605b4b8381ab0bfa230c005801d26ca27244d380d102d206bc0aa81bd26ca002c00989bb011221cc03789bf1d3e41f4364973e81a34d940b697070356121400580190b66282406889bf29f226ea0dcc00b003a006400982412e3a179c12085a911f6476499a884d11ee20fc9c488f1041e24ba0d9c29508b6))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c3b280852d26003400e80e90466116492c804f05222a8a027c00d2af60d6c67e97c301d2000401590751361013601f835b016900fe01f8193009e01541f991f300aa00fc02688a3107e4d5c5b8405580ee013601f805500d65a14015804d16f62dc4b9c8b72809b013c1e6805500d61c4c015800d2d0a1b44349803f01d201e40268c73034e31d203cc69308421c148d696ff235101ae02a804f079a00fc00680e916f231e465d86b508461c042fc92b30b5a32a202ac04f079a00fc00680e90eca00f40098b78809f00fc027876500aa0034074830300d632a403c8c89029e27acab640798016013c3b2803f00aa00ac03589530e6601e43a5842f08a24de45f840799952003407483032ad901ae01f8055009e1d945bc8529007e1d9465481a50a6a32cc26380ef001617fc01f876512a60034074807f002600f43a5972703e2531202ac077003200fc5a7800116d6115401585e70b3e06ecab8404f809e0034074806b090201e42d99685168a1b4412980550352013202ac74b0d06015203cc077007e00340748cbb12a6361c0d4807f112221440eb92e72d62513a035c03f16f601ac4d68b7880d7002c01f8b7b11d600ac027800d01d25a14c868b710da25b2c5b98b4f08ae46ba027c03f001a013cb80845900d616ccb428b450da202b44758b7b01a217d43a5819480d710bc01f800d01d20cdc03b8cbb2556513a027c03f001a01ac368968500f2013c03f801916f101fe00680e900ee01fa03cc03f001a03a4000808680d70034217803f01d201ac0008079010f2de403fd2cb192d01e6006803f01d216ccb429127168a00ac03f839901a2021c4ac406b80d65a14063406b8016003401f804f030254f411c81ff14ce3dd43a590a701a2161403c806a818f11f4063813e834f109c9ae40d180aa034413e813f890210bc01f83990055034601f800d01d2031c03b8cbb0d6a109c181914e818f1204056c42f007e003407496852d9600ac0638087884e1bfc6e44055801600fc00680e9064e021c02a8129036a068c0a68163003e027404f80ad08f2449c23e96b124890156005802b010e0c9c01f800d027e05340b1801f00aa068c0569685224e4464b6580d116e6076c4cd8b710a52155426f84c516e90346b428327007e003407481a7084e1ad47a280b719062fb422880d0834f32c465586b7016e493a068c00d01d2109c35a847d232502b6193803f001a03a4056807719761ad4213847d03ae464c5f8844b08a2325c4288c88815b00ac01f8b7b16f2510429485391c210156005813f029a0c9c01f800d01d2069c0978123214e0754b4284cb00aa03447de80ad2462126c1c2814b2dd61874149885107da07cc5b8854916f107ce00680e900ee2fc465d8c890dc2109c228919283ab04bc0158327007e0034074946303b60754104842712aa64fa0eac12f00ca0c9c01f800d01d2052c9bb81d52dfe07ca0edcb7b16e62dc43599678827f00ac193803f001a03a408081b5025e07f491882252d92015432e823f03b6099409f8ec303e63f2a0edc1a503b63f2a11fc02b064e0bec01f800d01d204d4ada847d2d6246341cc842721ba4efc104ccb10a7e32aa0d2cca90a7e32ba043c087025206d4104814d001a0c9c533803f00561dc43898443009a438463c413f84ca0e9a043c00d01d20c9c53381e8807f090c3498687034a0f343a58087007e090c00680e9027e5954112861d0cb246148bc82c3055a3cec69d910e827f00fc23e8087034a0f340da94b704860034074823f22f204fc7b296bb218e0a94887413f810e06941e6803f08fa460410081d7224e214409f4245848a43141529130848b0afc1569088847f0de45108f74834b069401f847f04863692104c00d2d0a43f20d2c23b0d0e00fc0d28087007e090c00680e908fe299c10482a5057e3b64aa7910e841300fc23f800d0486299c7f041a584860034074847f14ce3cec15e90a8810f00fc23f803f025204bc03f808704761a1c54a81a5041108ee1218692834b2a541218f3b128600340748e4b2ce617fc6b194c5033e17440d290f28413090c00686d109b21d5c9448e4b1c6645e479d81a5801a03a415582bd211238e48664087807e04a4121800d01d21a4c04396eb21f2654c8344087834a5a14a3182430d2600fc0978765025200340748109010e075682290ef1e0e109c05b8dac810f002c0d285b30eca00fc09780870d06090c23e81232e16206c30b85cf0b965a14094800d01d208247a780ad08a24e2c55381d484130694121803f08fa04bc091970b10361d940439685025200340748e950412214470a81e8841307542289050834b0034074803f025206940f4414b82960b020d2c00b048600fc00690f90cba48acb06812900aa11f403f81ff26f2048c03c812f034a385492987670486003470a9505005648ac074879f01ee5b6c67181e11f9507ce8cf82c31ea9069600680e91e9e1d9c09f95cd23f104fe6f28077027d052e0f982bf05863c52068d67700a9033e283812d09fd0156094862c807f090c34980cf007e0f34121800d1f8a0152043c243001a03a475b82530211015600580cf007e0f3400b8243001a03a4043809f01a238c4053938b0ad201540d28eb70412052cb1d9078834b069485b8dbb229906960d282b1057e45820d2d0c50572425a0a5c2431d6e) (ReplayFast.packedGroup 6 0x3a212cc2d701d1094e16980e884530a6c114424d859603a2124c2d101d108fe16a80e8847b0b3c07440cd819a03a211cc2cd01d1089616280e884470b24074422185364792062c0c501d1084e10980e8843f0a6c111420b85360892104c29b044107f614d832c83eb0a6c36940d78536035a0f9c2e101d107c636280e883cb087c07441df85b203a20edc29b0d99075e19180e883ab388407441bb8d9203a2065c0cb01d106a69a7801e834f384c0d3829f053a38d20d3ce53054a38ba0d1c5fd0eb105fe77c82b91e0d01860bf8753001a1974b68806101d240b477d8195858640da0bfc00d245605fc32c8225008a439c074802b036a00340bf865921d105fe03081ff001a4fd40ca96d10c36187430f81a308fa069c39d817f2cba0ff20d3c00d01d20a5cb0441a3801a03a40ca96d10c3a186c30f81a3052e038a0d1c1ff001a03a439d817f2cba038a0cac195033a003491581a3008a089430e823d052a0294ca98fb0832b4fd40ca800d245611f40d183792b8e00340748e153321068e00680e90056220c4c782c320de66747c64195801a03a4b01961d032a268ccc84195801a088400380050446187c30e960327ea1cec0ca835508b25bc20cac73b001a5b62030c00d245627a480f81952c0658740304195801a407c1b98195034e089432c847b0345069e00689e92456407c002804100c2067c0d44195801a27a4915901f01d20654002804100c25e9c0d341b59106263c15590031efa15ac8064027804e37820d4c00d13d248ac80f80e9034f11fc0d2cde10056009e013888280c30034074847f00c1065600689e92456407c07482250c3a196423f80e3052e01860158195131e0adc4d782c31ddd009e01380611ddd068e63091f8832f084c1e08386832b452477882bb1f8646742b591ac81bf037c8228fd9056a40420b8c6a9007d002e00581708307002ccaa417f801611ba0b9c00b2be9058e0058eba829f002c0fa40eb801603aa09fc00b03e1043e00587248213002c5fd40d180166432063c00b302902d60059450815b002c2c940a7801641da046c00b2f6d021e005888c8103002ca4b407f8016494a03cc00b26f101de00592d480d7002c9fd40578016429a02ac00b1e31013e005887c809b002c8f340478016478a01fc00b0c6d007e005801e807b1d9401e8047007e0c9c015800d01d2013402786b12ce64a2402a842720e5015636e8cf920d1013e01e80470dba00fc193800d01d21a4c02785570bf642e42138cf9238e0afc15690c7226648aca82830a809f00fc01e80470dba0bec00680e9009e41b435b8dad0d2a36f2027c42730c5013601e804705f600640268b470d2a2cf2026c03d008e1b7401f83270056006400680e9084e01342ab869321725184b8186ff2351013600680e90d6a00fc2138a54808f003401e85550eca011c36883270d265c1c01f802b003203a402a804d195628f4571404d8d0a01340278cb080ab1a1c0278055009a2d0cb8f8c4a80ab015459e404f8be6013a02aca3d2e3e3112027c4271d95013629f86b7238100fe01e8327001a00fc026804f0aaa5c1c3b286930212266c36891c108fa46cc22b8b5d0a7e2d6a027c765007a013401f8327001a266c36886dd0d2604248e3404d807e00f4193800d0eca1a4c0848c59008f5c24ca99255161500fe01e83270056006455785a50eca568c5bd403d807a00741b8803f00560034074876516f617c435a8836807f00f4084801d06e21a4c0239016807b1d9400e802b007a00fc1b8801915da055400680e908f6094c63b83bf19164cb45f997070dba0c0c583403f80320034074803f009a1b4428e97ca809b00ac2d28155007e00f400e8019001a03a412986d1008e013469a83bf27ae3582026c0b70d6e3ea498c8f36808f003417e80e8807f00f400e802b001a03a4129804702aa00fa023c019161e0efc105403f801611ec1b886930aae07940158019001a03a401f804d1e02013c046937900a2011c09b404f8aae003407480c9292a00ec577404d80161a4c2ab8fa102764de4023c0af19a2206c1898fa6807f0dc43498019001a27a4b1f964b014d00f6015800d076e03a200ec00d08ea03a200cc03f07a20c9c023848100320074042846b22321d9a00ec019009e00fa00cc03f064e00340748085060601ac00c800b007e0c9c042800d2d2664c41e894b7008e0074240803d0e96013409c816308d60604978836708f24a3cabd84f727e90066005803f064e0214006969332620f44a5b8047003a03a4240803d0e96013409c801900ee058c3b281a3030a29d4786801f03e208cc1d580a10ab258d4293868d01b20a140cb9141081e1adc6c0404d8016058c0428ceb02e607c4235818300ad006601f83d1064e003407480470eca120400c871717710066000801908d5011e005801d007e0f440429417064e64c4006804d007a1cec3a5804700f2584c2ff87b10dba003402a80e880f300fc1938085001a03a4035c13b0262146c02ac3032035011e005803f2d26007401e816310a21d2c04283273262011c929801f06f245bc04f81de809b002c01f83d1010a505c1939931001a03a43b386010b665a1487f848100fa249436880b5010205fc00f87b70aaa184c08780e2803b00fc00e804d009f43fc3b3401d86b6007405a803e803b00fc1e883270902)) (q (ReplayFast.packedGroup 6 0xf2e6f88e7d03a238221c5c38b09ba3a3c3a18e72871737a43a18df6864f17642e48759064e0f2c7068e8d07160b0c6fb43cb883e2f745e186b9083a39f2193c5d90b921d64152838b00560c9c20f438b9c1a3a341618dd70ad637b2193d365016e368c2138de88643197438a42a59c1637dc0e88e848543176c2ec85670ad20ff41ff845f06a90a760068330852b09ac0fe42099c2608246f4829f1bc5082615582a11ca5081e9b28b04834b081c84282bd0349018603090e2840f3cf415581a59e7a3c841528f1280c3378c1588ddc8033003400c96630412007402c4027840e32e200cc00d3316082400e81df0cb201843ab875300320a540d282290796009a0d2c1df001a012402281a4804f00340ef82290932009c0a4c14902860e2a013c00d005605a40134295801a08242d7829505260be40ef8659007e1a7c2b4802b09324f840134019801a007400c9988840f081c15582a51e350826006998700320c84006998b07f608248738753330e0c9cb2e802b093a06b2104d54f001a662ccc38019060e007470781a70ea60a74021820887f7553c23f96672132003213ec27d0a4506b60d68f851efa0a7c7bf43619c260a7c72e42b385660d8218dc2150d3e0c6cb21875124cd08260ef800d005661a410490df1fcd0a7610a998b0ea20c4210ac75709fa662a104c1df001a00ac24e91491dba0a7410a4177841205da1fcc4a50db10fd66bf970887e7511c0b9807687a31b841e843f1a05a3ff41558efa803b11fc00e43ed85863c221f5ce2b06510fa68029041054a3f7a1f3cfe11e0a0af482143e59fbe418415f904087c716142c4806287bf3cbc1ef82ad057e421a1efd12f054a430a1ebd9871f8e13f404e91cf078f1d4418d40d3a176034c15583c687ab44d48d582a521910f467ad91ab057a43221e6ce7d1be20af471e43c7854a3c5a122c2451ebd07d6351865903e90f169b28b94843f00ac69240d381a63c9a104c0e304120adc158829f1fa212b477b42099ff20aac1528ef9095a3f4a003c209043e001c3f643bf813e4292115c22b27f1002e1e1800a822b1cec08a40fd888203f2048c53501210ede00c84a282e3080c0b843b19c9a005a1d6d0a50019077eabe81de86a30d4400b43a9ae92005a075c5c501d50c7e18787b2858b0f0418f41f19a620b120b1c1f102c50e9e006876c85c315a417041f39e1e07ca1d2d299085e59d21d1d3651b190e860b4838c8113131c2fd808882eb115c0ba876086f30de4154411182d6215a085c683002d041e7b9810721020afc8884107854a0ab48554105820a041c77481111ec1041e085810687332d6450390f518110e561ec833f07ad01661ca8059056e32921cac05920220af47e943939eae0ae4799438984822dba1c2c07f07fd0dee72f8e610bc505c6334817086e30cfc0744113822607ac207840317290db66aa824117490d3e548824114350d268208f03057a3f7a044c349233602221a4c05123310d162268a7c853711340ac4281a6ca1d246d0423789e647b2082d0151e0604147b44221a6ca08da0f5d3651a29070e9b2842a831308844e28bc481df316c14d40c18cb20cf203dd16f07fa117cb3f403d80f6066401e855301e2131c20d80ef01ee061c0e183470b2e1b6a01ec07b007a03040308766818301ec1938c6880f71da42ff807b000600140228041009200ec59d876d0c0e155cb42833305023e841a4834f02661ac43a982fb0986036c36e832b043209b413480c126ca004c3c69068818306240f58535018107ae5e68abb231e2e5a0c4cbd9157e3ee45cd40c1a8ca1f9c4358d6680f71da4918876d0bfe07fc2ab86172d0a01e42c085850b124bc419982810cb21d4c3a8820b0182160c1a796fd03d601ec53a84628183196410582b30b124bc42c381ff00f2177c0f680ed003e0b041a2958b009a062494e916f0182118a0c4ccdd0312118a140c3330aae17fc30b858903fe140c27f81af0346177c179828106f607b49b580ed027d0cce0dd833286cf0f0423141c38186070cc5e43658cf600fa1b0c2cd09fd0a6e14d8baf08222f1a1a7c60521b60d1e0ff801f027e0d1a1a4c5dd0b9a01041a3c0490a010d161bf837326d50a6e20e840317750a5e2c782ec839b0734504419785360a5a074c19701d10d0e14d879e86830a6ccd1433d8536495219dc29b2c390cdea9880e88017002c0744333938203a2197d58701d1060e0c180e8801b0034074432d85364c420b1c16301d10ca614d90cc864b0a6cb63432385361ee2190c29b26310c7e57d80e881d703ac074431d98aa03a218dc29b19590c4ea2280e8833f0a6c0cf4311853647d2183c29b2ca10c1614d8dea86030a6c52842fd8536584a138c29b04e10be614d84d885eb0a6cb0c42f3853633a2176c29b19cd0bae14d87d685d3611c07442e1853624f216fc29b26290b7614d949885b71e0c07442d98536539a16bc29b13d10b5614d98ea85a70a6c94242d185364a0a167c29b15e90b3614d94248597530407442c985360cca163c29b0d550b16c9780e885830a6ca8242b5853655e2159c29b2ee90aa614d97c285470a6c4224295853649aa149c29b2f65023604680e885230a6cb64428f85365852146c29b0da90a2614d94e2850b0a6cb014281853655ea13fc29b24e509f614d929484cb0a6c9154047808e) (q (ReplayFast.packedGroup 6 0x5a406581bf001a06842cd80c70e390dd62d9800d019601f419840b1801a06ec0ad80cb066206fa02ac3a10e6e1ce40dd800d08ce056c06581bf0662056406680c50bfe0c4c2788389040a02c41ba92752c8a060c02a8661246a61a413c94b6871306ec0ad815907421ce41cf80cd071208cc0b74313b06a61a2119c1bb001a056c06581bf0662033406283c104660c4a1d0c1bb02b6032c0df8159073e00342338331018a64f430080cd0bfe07540b49275306a13d41c494a532350e7e0dd83f482b306ec1d383f502b10e2e0f583c526ca299404c834d295630221c4c00d0dba1e24232905082b306ec0ad80cb05a200340a1814522de1b7423383dd02b241421b7cf6720020bbc7f843658dba004431583b12df212ac38e85b3214663dc2cd83f70f123a2a0a0c14102d202b40d0989e8467031c0c283b1010d04f60ad813d0195031e198823307721c6c06383b3085e4d944dc8d9700a108ce1008233018d0d56010865907d6076a003c373000d06660cc91ac85eb383c0d382f4853b00543b74229823e04a41f141fd83fa0a72025d6ad0802012a0bbc041045218741df8176869b4d94c354345879a0afc1618ddc81b30d34865401d803a0caa03cc07901b1033e26480ce8617473407d81cb265d02e6b2a80b91d8a3ae205cc25513cd008e04a80230172512a04dc0b52df500be01b809b005d012e02584bd178d00ae015825283b71a8c0ed42bb85820c2a013c6dd004d0a0e2ab924084bb00d412e8a0717b64ab45e14199a2a60aec7a440ed81360a24076801e81b30a2403b4019808219641eb4015803a06641a28015013e0eb4354901a802b0d1400e800d01c6006427b80d92022422c7ec8fff21ce410466982610029036600e800d01c60d1486a966701b20a7c7fe40d9803a0034071834521ce036412f8feb05060bac7b04283803a0bbc7fc40d9801a00741a280e32cce439c06c826129020d4a06cc28301b2406a1a2c01d001a0d141a7c34f06aa0adc1558ff886ab663c808434fb31a3be21a2c00d003a0cec6ed817f00b24714006875706510cee6ec8e17056e38720bfc17f208a406415b8f0682ff0cec161817e8677404415d8efc844f384c706829f044d0c9e3a983772bad0c861b78fa485e723147c342dd8b16159c1b242d1801e56540c3408987924992037c0890a9a01bc75642c7858e06f488f42c7a3422d6212ec0351751001e1cf825d000d0a962268b20833b0bcc0ce4285810e0ef2132d3651945006e05985f710e6497424684e080130814004801b074107ee8d3920732ed069629a905e832f069479e4161a2423b3425b912481ff0c6418b8050812313dccc540678a7615346c640518eda00060338051000228c4b8f8a1a80cf286c0338a7300a20a12033c0670b66024454580ff14ca5a843f08065029a4b048b540ffab7e286a048c5b30f95014645f834f0122286c53e80ff032e01441c881fb148a63dc06d816083f70f3c23180d080a30d3c0cb85b31436024453e80ff117e29cc6db96a1068a01442fe98350a524b2c9e180eb148901460488050832f02440fd8a7c8123099450d8067069e0a94adf8a650bfa22fc0cb85b325322924c1a842f01b614a49e191f3148a22940848829151228240488a8c832f065c00042a59436019c1a78a93074a28f400041fb8002286c1ed876900ce07ec450834528d5014653e8a93143601441da8066850b54b45184265926629ca07fca65081603fa0fdd20b25521cd40de81792a1665dc8d38d531516103c05786fb09160b2a0cbca1b00ce52cc3d292e7256a45fc0cb88a3107e20ac8b54197926647cc539413d87aa04f415682bf2119057e39d82c682bb362c2988d8c827b3b7c1ea40ef84ca140a05ec389194502de096998680a34d94028406180c2438c15b82bd1c5d01ce354869d037d01468bf84131525012e2068425175d00ce42486d6800300cc0068001141a1cb439e89f28003012c4fa936514021d9450580012bf5012e4f99365048228043b28a0a80674d94500402f80a2007a015c26d065500860108e1a8053003434c8643005e137405e8bbf17661e4c20383ee80430084134824906760dcc020820b0c3a01cc87385d90b925dfc3ac82d724620b440148e7d1d1a00ac07740298042092413480410416187419d837300e6065c70982d72efe440c91882ad1c1a3a147338e051cf237ec09e8e7302be00a40c98f6f1ba100a624180330052012c40540738bb6176469d83fe804300842b480b7312e01ca05bc567064101ce2eb85c9246209a401080690a0e176c2ec85670ad20e2c19394bb06aa08949d64069850a094a010c2692462176c2ec835b06fe0dcc1c0838b04a6124470983ff00424d9415280691ce638346f48e671c0a0b74323802b194202dc09e8d8f00e64b82034d3650556103c6f68dd70ad600ac6b940218cb2082c01085db246217640fd828707fe0f2c7398e0d1bd2399c70282dd09062f345bb8095027a01a4039815c87970aac6f68dd71bee379c2b58414871717242ed92310bb2175c2838759064e00341128e1307fe10441e5838b07f63a141528e6d07c22eca1e5ce7d079639ac746841587c22eda208d23126ca366c6d18d77155238341f08e688807162c2c684028813007499d428b805e190c26e828b091d100e33d96d687f70e2c3a18e0d083d) (ReplayFast.packedGroup 6 0x3d7479c82b9033100460ff80c10dba20e465b804c801f003c00880dd1e8100461618392801f41148af82b71ead002600a800180021db2001c56903820c6a000c0270022030c064804f09da13dc00187510ea61b0c35e8001001e17fcb4280090c2e160c03b801f06260c04a4e838d007e072c7b68078807f03641ca803f046a1b74925402f9b2209045de4003809e5fe4007802f065619b4315804f005e49fc3a88753004e00042ff827704f208b41c78011027e000c08f814100c501de715814305c20e3202ad3650482103c0ec4027801e4cec84c4013898e632a000c0550002003c02e86072d0a004c01381070ea60442013c0552d0a003c3008001004e077c0df81a701921d4c3a8926702ce0c0c0434027801e005402a968507b21804000801704c6009c08f93310b0a08a40b59219027e1b7409e87530ea20b847ca402787a6056c01387532e0e05ac07e8f95073a065a02ac001002a003c2ff80770ea61d4402a807b01fe021e12b909b2b020c8203dc2f503bd01de02a81be80bb00543b64001802a1db400a800f0c0e00049b283c50132044c02e807700f6131c013407bad0a01ec60482a12df901ee1e2971f040d01de00b80c9023e030c04d816c80bb003c00a80010c0e0f1404c811326ca5a1410381df037e069c27696fd12cd0006007801500aa077c0df84f7138e4d944ea800080ab1024007404fa912003a017d099001d0046012800f816200360dd8011001e00bc00684d30e82013c14d805c809f06ec0ad802f001e004402781d50e6e03340628055071e0e341e0944706b101560dd93f5002e02d40f7404f805e06ec0ad80c501960034058804f00aa1db42d983f529b603e202ac05506b606ec05882430df6003c0ad80af001a01ec76d807717fe0a948d381fb105a170cacd4077802206ec269874100ed01ee02a835b037602c4121801109a61d042208077a0023f6c827877f0419015602781bb0e9e1bec008800f005e056c06280cb015e00342ff876d0c0e015403b844100f652ec916830b328607048ef407780ee2c841288ab880ef01dcbd28bae80ef054c2d8959f0e46170c0c5404f837606fc0588011001e00bc0ad80cd018a032c057800d015a02e403b804f1f5601560f5844d00a9013e00b826304ea1db41e982850c0e021c2ca8a752432013c7c0838a80ef02e40dd81bf01620044007802f02b6003407483870eda098c06380cd019606ec00683f500ee4d9402889a5137210e44e140c78f120dba05cc0ad03761bec008800f005e056c06680c5015e00342698741040a02e402ec05d207902e62208bff054a3b6c0fd81b7029e0b1a056c5ff0376056c066874f037e00bc0078011016202e410280ad001a1db42d997ea817302e41e783868173032c0dd800d31e61db406383c90f1202e403dc07b06c63eea05cc6070171031e3038fab01730e2ca6693ee814f4d94646407b80f63e6c1af90a080f70da47d7405da09e3e1c7ed805d2001017e00680cb06610046017805f037606fc0ad80cb001e01ec1d38e2b019a00341fa86dd05a2031c1d48387071e5c4c0c183ab075e1d3c38694cb0722004435780a7066209e4331906d20b63f947fb80b91d65031e0068367066102e6321863c80fb353434a8d5080f70034007846680bf003c02f800d08cd017e00b842f001e00bc0dd815b019602bc0df800d0eda0fd4168818300be015400681bb02b606fc065802f001e1db41fa82d1002e060c02f807b1f5648b4088407b801a032c0dd876d07ea0b44ca48f8080bf04d42d994db24c101561e281eb040e06f4a3588a1255265dc01a40118d5e0044053840324960152007c00f0372017c1bb916f038a0fdc01781bb02b6032c0df800d24c20dc4234405f837600bc26987411f0640dc7eb8ffd205a01763bf803080ab12a42cd805f0cf5003e39d81bb037e056c06680cb0bfe005c02a800f0ad2071c1c283fd265e0d2c0a382d12f7e4d2a02ac01703721bec01781bb02b6032c006818300aa01ec05c805d1c4e01f202ec00d0df6586c092807d07b2063c08a8f810462176c2ea86f5073a0bcc2cd8715094e017417881b304560da47e740b98376056c065800d0372015403d801703061bec01781bf0b0a01f47c08e270dea0f6438a82750cb659fc53a80fb022a33dc2a885b480fb0f14103936514ca00d49718c0880f706ec0ad8017030600bc06581bf001a01f403d85b30ed901f60dc80550376056c00b8183005e06fcb3f916f0372033406580af03760034a658cf70662536c30a8f81017101eec0d833080ab1cec0e2807a805f00bc0dd815b02b203340b7402f80aa05640dd815b019a00341d380c7005e0e0c0dc93f5190e05a2017c0cd02d206ec0068183029a17fc2d99119306a034403e83f500ca00bc294842f14925d849fa86fb26ca608c0708bc316de2ebc5e08bbd0b46066a070c0350be656aa063c1bb074e0154302815902b6033406581bf001a08143188635018e05a40c083f504660d92063c00d019a032c19883cf02d102e69b28a65045e349c6048d0d2b8a114407087fc80ab0e9c0ac81bb02b603342ff816900aa13c4c1a405583764fbc0ad80cd02b201540dc81690b6618040df800d2c020e0c1be916f0bb60dd40c182012fce031cc4f80b90239031e0dd815b02b2060c31584ab0c620df43858383019a)))) (q (q (ReplayFast.packedGroup 6 0x9bc87340e9a6ca03a2076c0ed097212cc75e82bf1dc103b607682bf218d03b677284b5237d031e18684288087010c0f280c7026e440c076413783ca031c8238d83026e342c326820281db06040d240c781da07541008043039e069471580c7039a662c3ab8e1d0651073e0ea820101da067c15186a300860b7c169875706862cec3ef8e811c3e4f4a0e6c04309e600bc0e781cd06520a720eacefd03aa6662101c2cf00120cf2100c1d503d104de0178043026d0756021816f026e00ba0b7c1e501a709b400e404381da034c0f2816f008604b402e923103aa1944b9181ef89d625220ead0452172360c1ef86e1048905be02e81ef01a605bc0d1873b03aa012432f82831f8249020eac15b051e07520b7c29d01a641140b785fb0aae1414160923102b507be0f781fb8092532a0f7c0d303d107568228d051e8d034e24e86572462126c24a800509de13e4274819f005e3c9400482a709720b6488b80d281db10240f240918bb2174c0ea4003842a000c076813909ee024417e80d70ea221e40c341ebaa9e00220f3d11721490796181901082df4d940b741d98d0e023a0eac5e1078d073e73d8e75096e374a0e6cdd11ce612dc73c41cb8eae0182063c5570c26662cb318751018d057e2ff815f0eb104de7549043096e40fa082c137020a0142098c131104201420e3c0b50311070605a8a068373064406b82153316069e70781a70ea2473a0dbd041207e12cc82141a9a06e0ae481641a59d2e00ba0c3c187035106861b5941c833700bc09481d704f21a141f340c7805e1a1405a860105f26074bfc80d31e6a0bec0cd83230d4609fc14b80c683370624503853f091a1dec8dd8555028d055625b802e80c3077c6ef8061065101469b28050828f4d940a34141a6ca050203ed7292b5612340a081550211005600a807c80ab005402a4027802a009a0ccc015069900ae00a802a832f00541404067802a019a0c9c0150549014600a8050831f00541b6418b802a0e62089c0150225062600a824a830700540c44181802a0d020a8c01502a103f600a80fc82af00540ab417d802a3efa0bdc015137905de00a81d882eb00545ff416f802a0e6a0b6c0150afd012e00a804a82d300544e14167802a36520b1c0151a41057600a8d4e82b300545e04153802a36720a7c0151661051e00a8c36828700546a84141802a2cba09ec0151625049600a8bae824300546a0411d802a35ba08dc0151641045600a8bc4822300545d24109802a2efa083c015157103fe00a8b0481f7005423340f9802a2d62074c015182d039e00a8c2481c3005460440dd802a2b4206cc01508d1006e2a0801a819b037c0bb817e818f0054a2640bd802a4d946b8406f8aa201bc01740b9887e039c29c945703ce2364a34857d0b82143a05ac015094502b600a869306624572053c109011d013e342802fa6ca0054017804f22d602e4b8380a7016a02b459696851b162ef4ca0812101b629246b640b9802a45ec02784a322d502d600a844d08a602d2056c0150ed20054027916b005e2ef42d8971f1866363c2f981551a1e347c0568d8b007a002405e848b0ade20b497391f30172353205ec5570bfa0aec19940ad802a2ef46c781550be6158c017804f22d65c7c61997070dba029c2d885fd137214bc09084c51ada24cc6a6845302f647ccca095bb1142228c06d86fb103e20fc99496fb23f2138c39383970b3219f419a849f02c5013e00a8bbd1b1e013cadf8d1e809f00540568c33005e2ef402780a701ca02f4033830f267221aca9387693046031c6a680b9041e22946b687db089a4b2c17b8213050e0022063c015061e039499c886b0dda1ac42fd810108a647cc45288290fb6144417b84c3050e009c91882130432141c99d82ad05123dc205ec015009e029c07280ad1866362c0ae81cf2b9e353441488a501730054a3e8d9318c6083c6b6404f802a02e40568c33005e1da4027873b038a0732027c015005e2ef46b692cb03762c2c494861d03ca031414c804e817302f400a8bbd1b1602cc8b38d8f015a30cc080802f0172364c2fe9835165a05549f48b4b1f1102f600a8d8f015a30cc0178bbd137218542a88d8b016602e46c980bd1ada083c6a691f302fa228c64d9323021252cc59640bd802a362c2948d8f015a30cc5de89b9037a1cd42268c632786228464d810902f22cb205cc0150236087405acd6d12663532056c0150b7a2ef2017c015015a2ef401782ff22f502c60738174815b00549b28d90814f00541d1408fa6ca005404780bd17d2099417f8b6e8037055400d408f802a02b40538193011e4d945228f7706620c3c75240a7802a4d9457085b330e200549b28ae1002a4d9464d80a7193a1544b698c9e814f00543098769002a4d943499823193616cc65094fd2e3231c437d93d118fe02c48fc81a3014e1cac224847681631234269981d20ad02b600a9365013617f40588c9d015a2b842d98617193615544128c9e815b00540569365016a5c7c5f440b5802a4d94b838c9f2da6326a058c01526ca155c0588be92e0e327c64d869330460692058c015015a4d94b42971f15c102b600a936516dd026e00a8768810f00dc01d81f2805f0054017407b802a2efc120815080f300549b298a280ef00541104001802a07fc101800080c738ec8608e39046d013600a8460807f) (q (ReplayFast.packedGroup 6 0xd3a01bc021001e05fc010800f05aa04c2010c003330e010c0018051001e0084715803709ee00641b0854d005d00de0018051063200840078e828043000c810401f8006661a002c29100c1000e007800301c6000c0108005001e01ea002c0030042003c061800501be007c0af83810352403a00fc0030027003c07140058042003c06480030186004c002815e80270084001800f000e06fc0ce82cd0eb247e40d781130256010a002c2b501bd000e01080130186067c00980210d86030c00180050012439c2568e2b026e043c2b4875302920c6a009c021000600dc06b819100261964873800f052204dcb438e2b003e0bf418382eb000a001c3a88753239e163cc348187044e0702009c00f000e069a001c021000a004c001400580020c12001c02f000a00243428021019213dc715800f095a1b0c24e87510ea6000c026837906fe04e40218053062e44f489d84b51da1014e05a80f9081e05dc1c2830100b61b741a9404d816a010c50381ad04e2014c14f9006800b0014010800f01ae010484c40058042003c00280c30372008406182f9001e0274050802f0086001c87384ad0cb238acc62806b0d3e384c14f8685222e0dea01fc2b11fb900ae7f082b1202d00967ef82b120290086007817f001e001c715834f06760ca200fc0850649007600780588027027c0cf400f8812004c031800f012e004c031812d3321004e204803f00c600740048025043209a412d802b005e38ac54a80430042000400982fb0ea21d4c0348379010201d427781270aae08dc01e814900ee007c03f80552f3a55dc026816105563d347a584b71d3101560c1964100aa5c5c05a868516be1f5412e407787c601da040ce2b0042499c0a4813f045201de5a2963e80d31d4c015802f001e50c4031801d0012134c009818109de155c01e81b5140e065c5ed8bc301722f6201fc02b005e018c00e8009011e439c34490d88057018c015801c804b018c00e8009095a0b34034826905524d943a9803e803b009400e800705260be432c806b059a2a54021811326ca0b2401080812c86018c009800f005e01dc2ac855b0c021a7c34281c5016a062a00ec0250106086400e4083804a1964105802504d2001c010829305f21964035808100c60fc2040c0411c560c42012c063001e009406a83e8804b0094031c00f0812018c096954f07ca018c69d861d2a9e1024160965d0082252402e4063800e02041aa80070686020404180430d46018c6fa82ed1be60af47204083803a1024135819a81030074204800f010204bc135814a8103018c021808b003a09a4021819500860fb47834063801e001c6c1828f0d525a5439d82ed08120084031814b068a04bc021406388125a54003828f0e761aa41768021051a02ac05480130c1e06cc0b880051b06003c8be802f298a04bc021868500c60af46f740138812004c2aa805c802710240098081003a003c04181232d16010c0a5923104da0754161906081070b0407b40818582047c096827c802700742048603001e001c041811f025a0c040488001098e0324004813f00260acc0108269043602040a48753012d02462048083025a0c0408f8603000e0c1c18280910042010400f84050622133439c83f88123020c204812d001e0fa2041c01d010609b40124083805e1a1486c4075801e013c03a4077808601d40ea82ab08e101d68cf8f55055644b201fd8d7036a087a007c409007e00bc29f8535001e0114b8381c6807f14a403a810d0122020c0af828d014600fc01785290252047c0648043315e03b403b865b03dd028e2948075021a020c0af800703f6140c0678d3a810702442948075005e00249188082812314a403a810d03ce0024136910301dd00ae015800880eb1b0c00380910ea6028c2948e2b016e01dc8ef84c70b02163c2c6858b00ea148205bc007014638ac29481511ac602dc069802123bd05469ba9266816f00bc29a86850d6214a417d80071ac6034c01e814714be451a051c0070bb617540518a9506520022051c0a3016e034e0cf8008816f028c2ef86c30a52001c05b81cd095a085c0a48347060208a49988076816f177c29492312add028e2ea85db000e14a405191cf026501e629d8547008b4d940b3403f87a25baa003c5ff000e17f4007c02f00f214fc0a84007807e02bc3ab81e90eaa00fc00780b701a6010c1618757000e194c13682c90416011481b85ff09321d041b98156800f003c05b8757007e034c02182c3332a023c81b81a5000e3ac4833824f1fe906962ff803f0eae02dc00780d300860b0ccca8499206e0b5c3a08157a0de41647c687d1204d034e0978294816f00fc05781e4801f1d5c01f80af001e052c05b826b003902de2ff803f015e052c24c80431d5a0b0c8de80b702aa470205bc03f015e052c069800e807f1d5c2ff803f039e1d5c2ff80b701c602dc03dd65d01bd00fe01f82fb26ca17f42ff807b1786042408a95130d6e578203dc1a50bfa17fc0ab86b7083e17fc2f2859f04061d5c3aa814d131e12640f4403fa6ca17f42ff875703e61d5424c803f04020c0c79b81570d6e01ec0c48109083e15acb4d42038482544c4099205109606242e0881f09c508067988f5305723cfa0f2c75702fd07567a88e9b02aa3d520e7c3e52cba025a0e6c26921cd06963ab8f0681b3036419f80fa826f) (ReplayFast.packedGroup 6 0x142015c0f100a100960918050804700ac8214021804a410200ec2af0045006e0fa8238802f00040ed401380020302008c0052b51003e00082de801b194c4d5400b8002662a002c0010375000e02e801700224d940058003013600140a3939b029d001600280330015001600082e9002e000c00581bd26ca001406e81890e6a318c4508179006900162aa800105d2005c001800b07b603ec22681bd0e6a318cc89885b31be5cdc450857b01b621ac0a085f7107a130c01780f70a7e157cbfa4003802e00440018037028d000e001800b004206f4027800d000a00d42ca85630be61cd463188a1114a20f443884c30a3e14a42aa952700a10036005840b002e4d9400d80e0800b00140c28601001a16cc017800b002e11341e1801d21fe003a006c00300160f6c00b80fb089a3a2a001c005030a002c1ed801701f61134ca98839009e000c2c685691d12004c334923904c2099c03986d880071b74027883932a6002c010809b0bfa103c2d98005030a005c2268cd90db218c400191d7107217f436e81850b663364ca986d90c62000c30086a725220f6c07d83c3001a023c00e928706121654b15915522e607f45c384cd2941003630085fd0dba06142d98cd90db21a9c94890ff0362084c006983705b500860058017089a0f6c07d903c8017002c010809b0016115c002803b0ec2229c3e288a510e2228c41f88a124165c7c01e85fd00024d9417483b7023605040f185f70aee00d4162808f06121a1ca2a403d8022002c9b280212e3e0edc0a7403b8036002a01bc3b70041006e00d80218b7a014200dd365006a297c1db882d2e3e3b5407f400b8136005c9b280e700160384adf8a068017005c008814726ca0084028800b01ba01bc01781890036281a005c0050002002c21780188043005c00881470bfa4d942aa8021306a0372010c017000200440a382e90312001439d8a070042068c18e86b1011e0764184942f10de1baa010c6fb2e3200ba00ecc4101b22e7200bc011000a008400b89330179005e00893650042005c0a781bd003a059c226873528d622840bc8152802f005c00283c300224d94010816900ba16cc02b8051003a01e4631809b114a17f4438983510c6029a00ec02100ba00449b28153006e00bc00e80bd089a318c96588a12552482c01d814f2d0a003a01dcd53091606f4cbb809b015e0b2a01bc6fb002200849b28153002e001401785a1006e20b49738c63017a083c04d40378be6008400b805d002200149b291a70ae2053c0a683c3026900ce0288027889a0062010c05d00425c1c0288017000a0c3c2a8970700a200bc2a68685015a026cb838001041e06ec1098b0b1252009c30e80c505310086002805d002e008401b80352e0e01449b2830f0136083c019802e806f5c1c0c685b3078636dc3f08b8329ba07b450481652ba203d40b981ab03fe042c1a8875302b5008602e970700a2005c00281c5005e00842d983c30fc25374504814d00ca4d9401a92c11ce20472010c09b005e0174b838051061e07142f0801726ca000401a8021037600ce6cb844d0326325408e40218be600bc342936503461bec3868b0b00f9005e02e801700425c1c028803502d605f401981fd00765c1c028802f26ca15343428ce5006e3ed201dd36504ee00bc2a6868519ca3f2401bd0f50aa2058a019c01700ba0084b838051061e00d40be816b1efd008600882410132066400ec9330009005e1208011000a24cc00b81990131005e02e80051266005c120970700a20264187804b022600bc00e842f1b2d007601786850b6617f430b970700a2063430280d131e650841f983c90a32176c04781fd0d26166c0388ed3011a021a009c3bb077a0f0c1ab401180ba0044412802e8023142c36e801d0022040407298e88023014404d80130aae142c36e8001066648c4008808f0d0e00bc349801f8a6a470a00ec0130bf6001400e80511266155c01e809b001200040dd86ad066d007660f802e8027004c058818880274d9404d85fd000205ec002801d041e0474226946b1146229441f87990fb621c400981410b6636dc1e19127306a14a407593c3011d004e002818d0bfa000428585b100da023c1e08213063e014497881d7005e1a14009871f0d621bec0f8401d8c0e00149b2809902c6102c499811c8033365c0174015805e114c6cb4005805e625400240138d0a1ba419c853f0089004600081bb03ae032c0f9400794be00ca002c00701d2001400380e908ae00bc007cd9700a1001e0179365031e001c028830f0a9a003c0088685277e10bc226929902410046028802f26ca04f40378dab02ba21d4059879b2349003e1878014800f4d940c7802f2e0e5b4c0a14005a6ca04040b64003800201ac02387588003003c000817f000a027c00e8003065900160098001803e0a8c002800f00020074003873b003219647158021002208249e984cf2c8500460e48e2b0cb200ec105825f03a61a8c05280ab0bc6163416e805d0cb200441674021833e007e0078001069d00660078001039500160078001003a001c0024001aa9e00740018051001e001c00f8001001213dc27d84ed1c560064148858b1c26441c290802f00420c5414f80671ced00862ed85d91cb63974259837a803b00740108003006e07accc340378042003c06f401d803a008601b800f0042))) (q (ReplayFast.packedGroup 5 0x254269800d07d2410402280bb0f1e418c91381a10c9e419200dc01700160fa402f815a8027002c00b8013001a1944a54815a8027003400b800b07d2004c11f90630cd20b6a009c00d0ca2005c00594a903bd0036027905e8017005c802904100160034000809705562a547819103001e13ecbbe400d80160034135801320be194c348866920c5004e005800d04d6023c129906104923c0c00b90052082004c82a86890515004e0099032801b40cc756800b04a641841248f03002e4014820826900264154281800f051600347c4808f03a201c401483db0039004e0058269002e401412990610d32092478190410092197c91d97c906e63e243b99024801f417c756815520a9002e80a800b0042004c12c906100a6005c802800f04c2006a007c00f2029008680a8053002e401412f801b85c63fca00bc0211e06410400d8fdf0692005c1119015020a004c1978053004a1f343fd903300620dac1ae9065064e4092018c3db2082000c06340258c7e417c13d9032802f006c7ef80211e0641840f980171d5a00947b4803114b6006c7ef802103e6005c7568f03004a3da401887c90f9a1f4c3fd809b007a5a74831403d8e820d247ef904107b6070c047836b06ba0da483290251f1240cca81826304ee0e447f981f920bd00e613b90328063091c12a8ff324f2417a012c0db020600f200bc01b004207cc8308f031fbe00b41a48041008a00947b480310f9e1e4400b80928063006c7ef864500423c0c016834920820844018835b06ba3e24812903300720142020c01b004207cc13a90328037008400d822504724054009906100a609cc007401b8042006a01fc003021100860109015001608f4830824d20c601cc8fd800e804741041ad836b06ba0da483290251f1240cc04495028043360c831401b800207848e29060802f134ca31899c802702fc021400f8dca03ca005c02f001e004c00580de8027003c0108053002e05fc06680130082086c9204017801e0084000801b0cb20d3c020924100460a7c00b4023a00612cc25a900705223a8a010c0012082008415c829f20c2006c802400f801e410415c829f056e4184802954f1e05003e007817f01c6027c14680548027004c15c801782de06da009d0ef20b20a4425a8eb0801f003c32c80170026411c14f900a801f426402c80df0d4613ec0078023036e12cc01f405380a6023a02bd00507c2409202ad06320361b9483640538476182a028c1452c9d013600180fc808f4d94023404b898e026c008c00100760042023c0030249011608081fc808704ec028403d8266014201dc0cb00a100de2ab8050806b1554028403383ae) (q (ReplayFast.packedGroup 4 0x57e442492e7001347cc6318025031d000e0048003004e00ac00885df006a622c00740038002002439a802100061d8c0174009801a009400e8009002200840008453295a00ba008c0350056329c0074009804a005400e4001a6ca000401f4005885e00440264001800200bc2a680050011000e1ed800280234a64023400d838a011a002c05d005e00042a88b67004500060098001000a026a000c04b005200bc0168001011e007c04d8011001a1bec681980a803f023c34480210dba007a016c0290d2600060008032805300b404d8005005100b601d80018002026a014c503246207ca012c933008d008e60f80208007000c0ba40218006056200ec0030221006e0018106802f000c07c4013806e0172007c6170b9600ac2908597163500362e594b08017000c08a40098012090c343869320bd0026006801700160fa48028013202a023c019906332a6006c7f982ef1ed2002400e800f0cfa19a437782db10ea02bc3cd8116803b0194af8811902b61e7435888770dd90026004809a80370034b53927d001d004e186800b002e0bec0ef80531fbe003482a83e903ee1f343fd90052082008c00182e705ca0b8c2148f692096418c7f981dd00ad00360058017002600340df84fb03bd0036006803900163f7c009801b09f63c0c0168017200a) (ReplayFast.packedGroup 2 0x9b2800110fe4d64017400198ca0004001800b000a001c00b40058002000c00585430bd253540044003813617f40028003003616cc01786172da600d401040058006006c00280188007000c02687611146577401740038002000c00585430b56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37480 : (runProg 6 (evenMask 217) (s37480,get4 s37480 0) p37480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h100 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s37480 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R Z7324 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1520,Z5217,Z1520,Z1520⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6176,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z179,Z3859,(R Z7413 u28 28),Z179⟩,⟨Z1039,Z4852,Z1039,Z1039⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5354 u100 100),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u60 Z2637 60),(R (R Z6590 u55 55) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z353,(R Z4160 u78 78),Z7571,Z353⟩,⟨(R u23 Z1204 23),Z4979,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1991,Z5489,Z1991,Z1991⟩,⟨(R u60 Z2959 60),(R (R Z6925 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4427,(R Z7743 u28 28),(R u107 Z545 107)⟩,⟨Z1348,(R Z5091 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2226 107),Z5727,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3327,(R (R Z7177 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R (R (R Z7344 u16 16) u80 80) u94 94),Z35⟩,⟨Z930,(R (R Z4762 u78 78) u106 106),Z930,Z930⟩,⟨Z1536,Z5253,Z1536,Z1536⟩,⟨(R u113 Z2509 113),(R (R Z6266 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7436,(R u65 Z227 65)⟩,⟨Z1098,Z4878,Z1098,Z1098⟩,⟨(R u43 Z1789 43),(R Z5376 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4214,Z7605,Z383⟩,⟨Z1238,Z5002,Z1238,Z1238⟩,⟨Z2044,Z5609,Z2044,Z2044⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z6963,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z593,Z4496,(R Z7783 u94 94),Z593⟩,⟨Z1389,(R Z5125 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2244 43),(R Z5774 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3417,(R Z7218 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),Z4787,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R (R Z5279 u100 100) u106 106),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u49 Z2527 49),(R Z6338 u55 55),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,Z4012,Z7474,Z276⟩,⟨Z1114,(R (R Z4915 u78 78) u106 106),Z1114,Z1114⟩,⟨Z1863,Z5433,Z1863,Z1863⟩,⟨Z2770,(R Z6790 u55 55),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4271,(R Z7648 u28 28),(R u65 Z434 65)⟩,⟨Z1283,Z5031,Z1283,Z1283⟩,⟨Z2062,Z5653,Z2062,Z2062⟩,⟨Z3158,(R Z7003 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),Z4561,Z7833,(R u109 Z657 109)⟩,⟨Z1441,(R Z5150 u78 78),Z1441,Z1441⟩,⟨(R u45 Z2310 45),(R Z5826 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3463,(R Z7260 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R (R Z7384 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1019,Z4826,Z1019,Z1019⟩,⟨(R Z1619 u87 87),(R Z5318 u100 100),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2574,Z6476,Z2574,Z2574⟩⟩,⟨⟨(R u23 Z308 23),(R Z4100 u106 106),Z7520,(R u23 Z308 23)⟩,⟨(R Z1147 u94 94),Z4942,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1965,Z5462,Z1965,Z1965⟩,⟨(R u56 Z2852 56),Z6865,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z484,Z4326,Z7678,Z484⟩,⟨Z1314,(R (R Z5067 u78 78) u106 106),Z1314,Z1314⟩,⟨(R (R Z2101 u100 100) u120 120),Z5685,(R (R Z2101 u100 100) u120 120),(R (R Z2101 u100 100) u120 120)⟩,⟨(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R Z7056 u16 16) u80 80),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4632,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1471,Z5193,Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z6052,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3560,(R (R Z7302 u16 16) u80 80),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7328 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z894,(R Z4745 u106 106),Z894,Z894⟩,⟨Z1524,Z5237,Z1524,Z1524⟩,⟨(R (R Z2456 u47 47) u64 64),Z6218,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),Z3863,Z7418,(R Z189 u100 100)⟩,⟨(R u23 Z1044 23),(R Z4859 u100 100),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5358,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2647 56),Z6610,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z359,(R Z4172 u78 78),Z7576,Z359⟩,⟨(R u56 (R u23 Z1208 23) 56),Z4984,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1995,Z5501,Z1995,Z1995⟩,⟨Z2971,(R (R (R Z6929 u16 16) u55 55) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z554 107),Z4444,(R (R Z7763 u28 28) u55 55),(R u107 Z554 107)⟩,⟨(R Z1355 u94 94),(R Z5095 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2230 107),Z5745,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,(R (R Z7182 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R (R (R Z7350 u16 16) u55 55) u80 80),(R u1 Z39 1)⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨Z1540,Z5260,Z1540,Z1540⟩,⟨(R u113 Z2513 113),(R (R (R Z6282 u16 16) u55 55) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z7448 u28 28),(R u65 Z237 65)⟩,⟨Z1102,(R Z4892 u106 106),Z1102,Z1102⟩,⟨(R u107 Z1830 107),(R Z5385 u100 100),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,(R Z4232 u106 106),(R Z7609 u55 55),Z391⟩,⟨(R Z1248 u87 87),Z5007,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2049,Z5615,Z2049,Z2049⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6967,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z611,(R Z4520 u100 100),(R Z7789 u94 94),Z611⟩,⟨Z1395,(R (R Z5132 u78 78) u106 106),Z1395,Z1395⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5790 u100 100) u106 106),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3434,Z7234,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z71 65)⟩,⟨Z993,(R Z4793 u106 106),Z993,Z993⟩,⟨(R u63 Z1585 63),Z5287,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2531 49),(R Z6364 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z4029,(R Z7483 u55 55),Z286⟩,⟨Z1125,Z4922,Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z5441,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2780,(R Z6803 u55 55),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z449 65),(R Z4280 u100 100),(R Z7653 u94 94),(R u65 Z449 65)⟩,⟨Z1290,(R Z5042 u106 106),Z1290,Z1290⟩,⟨(R u56 Z2066 56),Z5658,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z3181 u64 64),(R Z7007 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4568 u106 106),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1447,(R (R Z5157 u78 78) u100 100),Z1447,Z1447⟩,⟨(R u109 Z2314 109),(R Z5855 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,Z7278,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z151,Z3823,(R (R (R Z7389 u16 16) u55 55) u80 80),Z151⟩,⟨Z1026,Z4831,Z1026,Z1026⟩,⟨(R (R Z1623 u87 87) u127 127),Z5322,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2602 113),Z6506,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,(R Z4124 u78 78),(R Z7529 u28 28),Z328⟩,⟨(R u23 Z1153 23),(R Z4946 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1975,(R Z5467 u106 106),Z1975,Z1975⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R Z6885 u16 16) u80 80),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4334 u100 100),(R (R Z7694 u28 28) u55 55),(R (R Z507 u78 78) u106 106)⟩,⟨Z1324,(R Z5075 u78 78),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5696 u106 106),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R (R Z7062 u16 16) u80 80),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z750 u47 47),Z4668,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1491,Z5198,Z1491,Z1491⟩,⟨(R u45 Z2331 45),(R Z6066 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3574,(R (R Z7307 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R (R Z7334 u16 16) u80 80) u94 94),(R u65 Z26 65)⟩,⟨Z908,(R Z4752 u78 78),Z908,Z908⟩,⟨Z1528,Z5242,Z1528,Z1528⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6238 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z193 u100 100),Z3873,(R Z7424 u28 28),(R Z193 u100 100)⟩,⟨(R Z1089 u87 87),Z4863,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,Z5365,Z1755,Z1755⟩,⟨(R (R Z2677 u100 100) u120 120),Z6674,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z369,Z4203,(R Z7593 u28 28),Z369⟩,⟨Z1213,Z4991,Z1213,Z1213⟩,⟨(R (R Z2020 u47 47) u55 55),Z5593,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R Z2994 u124 124),(R Z6937 u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,Z4462,(R Z7771 u94 94),Z559⟩,⟨Z1360,(R Z5115 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z5756 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3378,(R (R Z7186 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R (R Z7355 u16 16) u28 28) u80 80),(R u1 Z43 1)⟩,⟨Z970,Z4774,Z970,Z970⟩,⟨Z1573,Z5266,Z1573,Z1573⟩,⟨(R u113 Z2517 113),Z6304,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3990,(R Z7453 u94 94),Z261⟩,⟨Z1106,(R Z4906 u78 78),Z1106,Z1106⟩,⟨Z1847,Z5395,Z1847,Z1847⟩,⟨Z2734,(R (R Z6775 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4254,Z7623,(R Z400 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5014,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2053,(R Z5626 u106 106),Z2053,Z2053⟩,⟨(R u63 (R u45 Z3117 45) 63),Z6975,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z615,(R Z4531 u106 106),(R Z7805 u55 55),Z615⟩,⟨Z1404,(R (R Z5139 u78 78) u100 100),Z1404,Z1404⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5797 u100 100),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3451,Z7246,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R (R Z7374 u16 16) u55 55) u80 80),(R u65 Z115 65)⟩,⟨Z1001,Z4801,Z1001,Z1001⟩,⟨(R u23 Z1589 23),Z5296,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2551 113),(R Z6454 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4044,Z7496,(R Z295 u78 78)⟩,⟨Z1133,Z4927,Z1133,Z1133⟩,⟨Z1939,Z5446,Z1939,Z1939⟩,⟨(R Z2784 u120 120),(R Z6819 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z466,Z4293,(R (R Z7657 u55 55) u94 94),Z466⟩,⟨Z1301,(R Z5058 u78 78),Z1301,Z1301⟩,⟨Z2077,Z5665,Z2077,Z2077⟩,⟨(R u128 Z3186 128),Z7016,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z688,(R Z4590 u100 100),Z688,Z688⟩,⟨Z1456,(R (R Z5163 u78 78) u100 100),Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R Z5994 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3496,(R (R Z7294 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R (R (R Z7395 u16 16) u55 55) u80 80),Z160⟩,⟨Z1030,Z4838,Z1030,Z1030⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5342,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6552 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z335,(R Z4140 u78 78),(R Z7543 u55 55),Z335⟩,⟨(R u23 Z1162 23),Z4954,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1982,(R Z5474 u100 100),Z1982,Z1982⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6908 u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4352,(R Z7703 u94 94),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1330 u28 28),(R (R Z5079 u78 78) u100 100),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2178,Z5710,Z2178,Z2178⟩,⟨Z3317,(R Z7109 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),Z4704,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1507,Z5203,Z1507,Z1507⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3579,(R (R Z7312 u16 16) u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R (R Z7339 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z923,(R Z4757 u78 78),Z923,Z923⟩,⟨Z1532,(R Z5249 u100 100),Z1532,Z1532⟩,⟨(R u49 Z2505 49),(R (R Z6248 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3878,Z7430,(R u1 Z207 1)⟩,⟨(R Z1094 u87 87),(R (R Z4870 u100 100) u106 106),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1780 u100 100),Z5371,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u49 Z2688 49),Z6723,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4209,(R Z7600 u94 94),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z4995,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2029,(R Z5602 u106 106),Z2029,Z2029⟩,⟨(R u107 Z3041 107),Z6942,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4484,(R Z7776 u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z5119 u78 78),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R u107 Z2240 107),Z5763,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3395,(R Z7193 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R (R (R Z7359 u16 16) u28 28) u55 55) u80 80),(R u65 Z63 65)⟩,⟨(R Z983 u87 87),Z4779,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u23 Z1577 23),(R Z5271 u106 106),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2522,Z6330,Z2522,Z2522⟩⟩,⟨⟨Z268,Z4002,(R Z7457 u94 94),Z268⟩,⟨Z1110,(R Z4911 u78 78),Z1110,Z1110⟩,⟨Z1856,(R Z5406 u106 106),Z1856,Z1856⟩,⟨Z2754,(R Z6783 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R Z404 u80 80),Z4266,(R (R Z7643 u28 28) u94 94),(R Z404 u80 80)⟩,⟨Z1267,(R Z5021 u100 100),Z1267,Z1267⟩,⟨(R u56 Z2057 56),Z5636,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u109 Z3139 109),Z6980,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4554 u100 100),(R Z7815 u55 55),(R u45 Z622 45)⟩,⟨Z1410,(R Z5143 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z5817 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3456,(R Z7255 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R (R Z7379 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1014 u28 28),Z4806,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1599,Z5314,Z1599,Z1599⟩,⟨(R u113 Z2555 113),Z6464,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4080,Z7507,(R Z299 u78 78)⟩,⟨(R Z1142 u94 94),Z4937,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1956,Z5454,Z1956,Z1956⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z6844 u28 28),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z477,Z4306,Z7668,Z477⟩,⟨Z1306,(R Z5063 u78 78),Z1306,Z1306⟩,⟨(R (R Z2096 u100 100) u120 120),(R Z5675 u100 100),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,⟨(R Z3209 u94 94),Z7027,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4616 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5172 u78 78) u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z6038 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z172,Z3847,(R Z7402 u94 94),Z172⟩,⟨Z1034,Z4844,Z1034,Z1034⟩,⟨Z1656,Z5347,Z1656,Z1656⟩,⟨(R u113 Z2617 113),(R Z6582 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4150 u78 78),(R Z7558 u55 55),(R Z349 u87 87)⟩,⟨(R (R u23 Z1173 23) u55 55),Z4959,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1986,(R Z5482 u106 106),Z1986,Z1986⟩,⟨Z2942,(R (R Z6920 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),Z4423,(R (R Z7736 u28 28) u94 94),(R u43 Z521 43)⟩,⟨Z1341,(R Z5083 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R (R Z5719 u100 100) u106 106),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3322,(R (R Z7173 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4736,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1514 u94 94),Z5211,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2339 45),(R (R Z6106 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3601,(R (R Z7320 u16 16) u80 80),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7325 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4742 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,Z5220,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6186,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z181,Z3860,(R Z7414 u94 94),Z181⟩,⟨Z1040,(R Z4853 u106 106),Z1040,Z1040⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5355,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6592 u55 55) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z354,(R Z4164 u78 78),Z7572,Z354⟩,⟨(R u56 (R u23 Z1205 23) 56),Z4980,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1992,Z5492,Z1992,Z1992⟩,⟨(R u60 Z2960 60),(R (R Z6926 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4430,(R (R Z7745 u28 28) u55 55),(R u107 Z547 107)⟩,⟨Z1349,(R Z5092 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2227 107),(R Z5732 u106 106),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3328,(R (R (R Z7178 u16 16) u28 28) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R (R Z7345 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z931,(R Z4763 u78 78),Z931,Z931⟩,⟨Z1537,Z5256,Z1537,Z1537⟩,⟨(R u113 Z2510 113),(R (R Z6270 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3883,Z7442,(R u65 Z231 65)⟩,⟨Z1099,(R Z4883 u106 106),Z1099,Z1099⟩,⟨(R u43 Z1792 43),Z5377,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2714 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,Z4216,Z7606,Z385⟩,⟨Z1239,(R Z5003 u100 100),Z1239,Z1239⟩,⟨Z2046,Z5610,Z2046,Z2046⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z6964,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z599,Z4508,(R (R Z7784 u55 55) u94 94),Z599⟩,⟨Z1390,(R Z5127 u78 78),Z1390,Z1390⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5777 u106 106),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3418,(R Z7228 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u65 Z68 65)⟩,⟨Z989,Z4788,Z989,Z989⟩,⟨(R u63 Z1582 63),(R Z5280 u100 100),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2528 49),(R Z6340 u55 55),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z4024,Z7475,Z277⟩,⟨Z1115,(R Z4916 u78 78),Z1115,Z1115⟩,⟨Z1890,Z5435,Z1890,Z1890⟩,⟨Z2777,Z6794,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z437 65),Z4272,(R (R Z7649 u28 28) u55 55),(R u65 Z437 65)⟩,⟨Z1284,Z5034,Z1284,Z1284⟩,⟨(R u56 Z2063 56),(R Z5654 u100 100),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3176,(R Z7004 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u109 Z659 109),Z4562,(R Z7834 u55 55),(R u109 Z659 109)⟩,⟨Z1442,(R (R Z5151 u78 78) u106 106),Z1442,Z1442⟩,⟨(R u45 Z2311 45),Z5830,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3464,(R Z7261 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R (R (R Z7385 u16 16) u55 55) u80 80),Z139⟩,⟨Z1020,Z4827,Z1020,Z1020⟩,⟨(R (R Z1620 u87 87) u127 127),Z5319,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2575,Z6480,Z2575,Z2575⟩⟩,⟨⟨Z309,Z4102,(R (R Z7522 u28 28) u94 94),Z309⟩,⟨(R u23 Z1149 23),(R Z4943 u100 100),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1967,(R Z5464 u100 100),Z1967,Z1967⟩,⟨(R u56 Z2853 56),Z6869,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z488,Z4328,Z7680,Z488⟩,⟨Z1315,(R Z5068 u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5687 u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4644,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1477,Z5195,Z1477,Z1477⟩,⟨(R u109 Z2328 109),Z6054,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3569,(R (R Z7303 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R (R Z7329 u16 16) u55 55) u80 80),(R u65 Z23 65)⟩,⟨Z904,Z4746,Z904,Z904⟩,⟨Z1525,(R Z5238 u100 100),Z1525,Z1525⟩,⟨(R (R Z2457 u16 16) u47 47),Z6226,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z190 u100 100),Z3864,Z7419,(R Z190 u100 100)⟩,⟨Z1067,Z4860,Z1067,Z1067⟩,⟨Z1731,Z5361,Z1731,Z1731⟩,⟨(R u60 Z2648 60),(R Z6618 u55 55),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z363,(R Z4184 u78 78),Z7584,Z363⟩,⟨(R u23 Z1209 23),(R Z4985 u106 106),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1996,Z5587,Z1996,Z1996⟩,⟨Z2979,(R (R Z6930 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z556 107),(R Z4448 u106 106),(R Z7764 u28 28),(R u107 Z556 107)⟩,⟨(R Z1356 u94 94),(R (R Z5096 u78 78) u106 106),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5753 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,(R (R Z7183 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R (R Z7351 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z936,Z4771,Z936,Z936⟩,⟨Z1541,Z5261,Z1541,Z1541⟩,⟨(R u113 Z2514 113),(R (R (R Z6284 u16 16) u55 55) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u78 78),(R Z7449 u28 28),(R u65 Z239 65)⟩,⟨Z1103,Z4896,Z1103,Z1103⟩,⟨(R Z1833 u100 100),(R Z5388 u100 100),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2725 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z4234,Z7612,Z392⟩,⟨(R (R Z1249 u87 87) u120 120),Z5010,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2050,(R (R Z5619 u100 100) u106 106),Z2050,Z2050⟩,⟨Z3105,(R Z6968 u55 55),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u80 80),Z4528,(R (R Z7791 u55 55) u94 94),(R Z612 u80 80)⟩,⟨Z1397,(R Z5133 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R Z5791 u100 100),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3436,(R Z7238 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7371 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z995,Z4794,Z995,Z995⟩,⟨(R u23 Z1586 23),Z5290,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,Z4030,Z7489,Z289⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨(R u109 Z1925 109),Z5443,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2781 u120 120),(R Z6809 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z455,Z4282,(R Z7654 u94 94),Z455⟩,⟨Z1292,(R Z5045 u106 106),Z1292,Z1292⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R Z3182 u64 64),Z7009,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4572,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1450,(R (R Z5158 u78 78) u100 100),Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,Z7279,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3826,(R (R Z7390 u16 16) u80 80),Z152⟩,⟨Z1027,(R Z4832 u106 106),Z1027,Z1027⟩,⟨(R (R Z1624 u87 87) u127 127),Z5325,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,(R Z4126 u78 78),(R Z7531 u94 94),Z330⟩,⟨(R u23 Z1154 23),Z4947,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1976,Z5468,Z1976,Z1976⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R Z6901 u16 16) u80 80),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4336 u100 100),(R Z7695 u28 28),(R (R Z508 u78 78) u106 106)⟩,⟨Z1325,(R Z5076 u78 78),Z1325,Z1325⟩,⟨Z2175,Z5700,Z2175,Z2175⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨Z764,(R Z4676 u106 106),Z764,Z764⟩,⟨Z1492,(R Z5199 u100 100),Z1492,Z1492⟩,⟨(R u45 Z2332 45),(R Z6068 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3575,(R (R Z7308 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7335 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z920,(R Z4753 u78 78),Z920,Z920⟩,⟨Z1529,Z5245,Z1529,Z1529⟩,⟨(R u128 Z2475 128),(R (R Z6242 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R Z7425 u94 94),(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),Z4866,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,Z5366,Z1756,Z1756⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6694,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z372,Z4205,(R Z7597 u94 94),Z372⟩,⟨(R u56 Z1214 56),Z4992,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2021 u47 47) u55 55),Z5596,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6938,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z565,Z4464,(R Z7772 u94 94),Z565⟩,⟨Z1371,(R Z5116 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R Z5759 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3380,Z7190,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R (R (R Z7356 u16 16) u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z971,(R Z4775 u100 100),Z971,Z971⟩,⟨(R u23 Z1574 23),(R Z5268 u100 100),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2518 113),(R Z6312 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3992,(R Z7454 u94 94),Z262⟩,⟨Z1107,(R Z4908 u78 78),Z1107,Z1107⟩,⟨Z1849,Z5398,Z1849,Z1849⟩,⟨(R u56 Z2748 56),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4256,(R Z7624 u55 55),(R Z401 u80 80)⟩,⟨(R Z1253 u120 120),(R Z5015 u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2054,Z5627,Z2054,Z2054⟩,⟨(R u63 (R u45 Z3119 45) 63),Z6976,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4532 u106 106),Z7808,(R Z616 u80 80)⟩,⟨Z1407,(R Z5140 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2275 107),(R Z5800 u100 100),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3452,(R (R Z7248 u28 28) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7375 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1002,Z4802,Z1002,Z1002⟩,⟨(R u63 (R u23 Z1590 23) 63),(R Z5298 u106 106),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2552 113),(R Z6458 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,(R Z4052 u78 78),(R Z7502 u28 28),Z296⟩,⟨Z1134,(R Z4931 u106 106),Z1134,Z1134⟩,⟨Z1943,(R Z5448 u106 106),Z1943,Z1943⟩,⟨Z2785,Z6824,Z2785,Z2785⟩⟩,⟨⟨Z471,Z4294,(R Z7658 u94 94),Z471⟩,⟨Z1302,(R Z5060 u78 78),Z1302,Z1302⟩,⟨Z2079,(R Z5666 u106 106),Z2079,Z2079⟩,⟨(R u128 Z3195 128),Z7018,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4592 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5166 u78 78) u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2320 109),(R Z5996 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3498,(R (R Z7295 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z7398,Z161⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5343 u100 100),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6574 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,(R Z4144 u78 78),Z7544,Z341⟩,⟨(R u23 Z1165 23),Z4955,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1983,(R (R Z5475 u100 100) u106 106),Z1983,Z1983⟩,⟨(R u49 Z2902 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,Z4362,Z7707,Z512⟩,⟨Z1335,(R Z5080 u78 78),Z1335,Z1335⟩,⟨Z2179,(R Z5711 u106 106),Z2179,Z2179⟩,⟨Z3318,(R Z7137 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z775 u80 80),(R Z4733 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1509,Z5206,Z1509,Z1509⟩,⟨(R u45 Z2336 45),(R Z6090 u55 55),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3589,(R (R Z7314 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R (R (R Z7340 u16 16) u55 55) u80 80),(R u65 Z31 65)⟩,⟨Z924,(R Z4758 u78 78),Z924,Z924⟩,⟨Z1533,Z5250,Z1533,Z1533⟩,⟨(R u113 Z2506 113),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7432,(R u65 Z221 65)⟩,⟨Z1095,(R Z4871 u100 100),Z1095,Z1095⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z5373 u100 100),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,⟨(R u49 Z2700 49),Z6725,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4210,(R Z7601 u94 94),(R Z379 u16 16)⟩,⟨(R u56 Z1219 56),(R Z4996 u106 106),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,⟨(R u107 Z3045 107),(R Z6943 u55 55),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z589 u28 28),Z4488,(R Z7777 u94 94),(R Z589 u28 28)⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z5120 u78 78),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R u107 Z2241 107),Z5766,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3397,Z7194,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R (R (R Z7360 u16 16) u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R Z984 u87 87),Z4782,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1578,Z5275,Z1578,Z1578⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z4004,(R (R Z7458 u55 55) u94 94),Z270⟩,⟨Z1111,(R (R Z4912 u78 78) u100 100),Z1111,Z1111⟩,⟨Z1858,Z5410,Z1858,Z1858⟩,⟨Z2759,(R Z6784 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R Z405 u80 80),Z4267,(R Z7645 u28 28),(R Z405 u80 80)⟩,⟨Z1278,(R (R Z5023 u100 100) u106 106),Z1278,Z1278⟩,⟨(R u56 Z2059 56),(R Z5638 u106 106),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3141 109),(R Z6996 u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4556 u100 100),Z7818,(R u45 Z627 45)⟩,⟨Z1411,(R Z5146 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z5818,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3458,(R Z7257 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R (R (R Z7380 u16 16) u55 55) u80 80),(R u65 Z126 65)⟩,⟨Z1016,(R Z4807 u106 106),Z1016,Z1016⟩,⟨Z1601,Z5315,Z1601,Z1601⟩,⟨(R u113 Z2556 113),Z6466,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4084,(R Z7512 u28 28),Z300⟩,⟨(R Z1143 u94 94),Z4939,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1959,(R Z5455 u100 100),Z1959,Z1959⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6849 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z478,Z4317,Z7669,Z478⟩,⟨Z1307,(R (R Z5064 u78 78) u100 100),Z1307,Z1307⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z5678 u100 100),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R Z7031 u55 55),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨Z696,Z4624,Z696,Z696⟩,⟨Z1466,(R (R Z5178 u78 78) u106 106),Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R (R Z6040 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3540,(R (R Z7299 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z173,Z3848,Z7406,Z173⟩,⟨Z1035,Z4847,Z1035,Z1035⟩,⟨(R u128 Z1658 128),Z5350,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2626,(R Z6584 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),(R Z4152 u78 78),Z7559,(R Z350 u87 87)⟩,⟨Z1201,(R Z4960 u106 106),Z1201,Z1201⟩,⟨Z1988,Z5483,Z1988,Z1988⟩,⟨Z2946,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4424,(R (R Z7737 u28 28) u94 94),(R u43 Z522 43)⟩,⟨Z1342,(R Z5086 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R Z5720 u100 100),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3324,(R (R Z7174 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4738,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1515 u94 94),Z5212,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2357 109),(R Z6134 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3602,(R (R Z7321 u16 16) u80 80),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7326 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4743,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1522,Z5235,Z1522,Z1522⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z184,Z3861,Z7415,Z184⟩,⟨Z1041,Z4854,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5356,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6594 u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z356,(R (R Z4166 u78 78) u106 106),Z7573,Z356⟩,⟨(R u23 Z1206 23),Z4981,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1993,(R Z5494 u106 106),Z1993,Z1993⟩,⟨(R u60 Z2962 60),(R (R Z6927 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4432,(R Z7759 u28 28),(R u107 Z548 107)⟩,⟨Z1353,(R (R Z5093 u78 78) u100 100),Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R Z5738 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,(R (R (R Z7179 u16 16) u80 80) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7347 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z932,(R Z4766 u78 78),Z932,Z932⟩,⟨Z1538,Z5258,Z1538,Z1538⟩,⟨(R u113 Z2511 113),(R (R Z6274 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R (R Z7444 u28 28) u94 94),(R u65 Z232 65)⟩,⟨Z1100,Z4887,Z1100,Z1100⟩,⟨(R u107 Z1827 107),(R Z5382 u100 100),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,(R Z4220 u100 100),Z7607,Z386⟩,⟨Z1241,Z5005,Z1241,Z1241⟩,⟨Z2047,(R Z5611 u106 106),Z2047,Z2047⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),Z6965,(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨Z605,Z4514,(R Z7787 u94 94),Z605⟩,⟨Z1393,(R Z5128 u78 78),Z1393,Z1393⟩,⟨(R u43 Z2246 43),Z5781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3432,(R Z7229 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z69 65)⟩,⟨Z990,Z4789,Z990,Z990⟩,⟨(R u23 Z1583 23),(R Z5283 u100 100),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2529 49),Z6344,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,(R Z4026 u106 106),Z7479,Z283⟩,⟨Z1122,(R Z4919 u78 78),Z1122,Z1122⟩,⟨(R u45 Z1892 45),(R Z5437 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2778,(R Z6796 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4274,(R Z7650 u28 28),(R u65 Z440 65)⟩,⟨Z1286,(R Z5036 u106 106),Z1286,Z1286⟩,⟨Z2064,Z5656,Z2064,Z2064⟩,⟨(R Z3179 u64 64),(R Z7005 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4563,Z7838,(R u109 Z660 109)⟩,⟨Z1444,(R Z5152 u78 78),Z1444,Z1444⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5838 u106 106),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3465,(R (R Z7262 u55 55) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7386 u16 16) u80 80),Z141⟩,⟨Z1021,Z4828,Z1021,Z1021⟩,⟨(R Z1621 u127 127),Z5320,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2578 49),Z6486,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4104,(R Z7523 u28 28),(R u23 Z310 23)⟩,⟨(R u23 Z1150 23),Z4944,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1972,Z5465,Z1972,Z1972⟩,⟨(R u56 Z2856 56),Z6874,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z499,Z4330,Z7683,Z499⟩,⟨Z1316,(R Z5071 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5691,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z3306 128),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4652 u106 106),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1489,Z5196,Z1489,Z1489⟩,⟨Z2329,Z6056,Z2329,Z2329⟩,⟨Z3570,(R (R (R Z7304 u16 16) u55 55) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7330 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z905,Z4749,Z905,Z905⟩,⟨Z1526,Z5239,Z1526,Z1526⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6234 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z191 u100 100),Z3866,(R Z7420 u55 55),(R Z191 u100 100)⟩,⟨Z1076,Z4861,Z1076,Z1076⟩,⟨Z1742,Z5363,Z1742,Z1742⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6638,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4190,(R (R Z7588 u28 28) u94 94),Z365⟩,⟨(R u56 (R u23 Z1210 23) 56),Z4986,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R (R Z2017 u47 47) u55 55),Z5588,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨Z2990,Z6933,Z2990,Z2990⟩⟩,⟨⟨(R u107 Z557 107),Z4450,(R Z7769 u94 94),(R u107 Z557 107)⟩,⟨(R Z1358 u94 94),(R Z5097 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5754 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R (R Z7184 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u1 Z41 1)⟩,⟨(R u23 Z941 23),Z4772,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1545,(R Z5262 u106 106),Z1545,Z1545⟩,⟨(R u113 Z2515 113),Z6296,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,(R Z3980 u78 78),(R (R Z7450 u28 28) u55 55),Z244⟩,⟨Z1104,(R Z4904 u78 78),Z1104,Z1104⟩,⟨Z1840,(R Z5391 u106 106),Z1840,Z1840⟩,⟨(R u113 Z2726 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z395,Z4236,Z7618,Z395⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5012 u100 100),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2051,(R Z5620 u100 100),Z2051,Z2051⟩,⟨(R u63 (R u45 Z3108 45) 63),Z6969,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4529 u106 106),(R Z7792 u94 94),(R Z613 u80 80)⟩,⟨Z1398,(R Z5136 u78 78),Z1398,Z1398⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5794 u100 100),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3437,(R Z7239 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R (R Z7372 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z996,Z4797,Z996,Z996⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z5292 u106 106),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2549 113),Z6404,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z4031,(R Z7492 u94 94),Z292⟩,⟨Z1128,Z4925,Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z5444,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u120 120),Z6810,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4286,(R Z7655 u94 94),Z459⟩,⟨Z1293,Z5049,Z1293,Z1293⟩,⟨(R u56 Z2068 56),(R Z5663 u100 100),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3184 u64 64),Z7011,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z676,Z4582,Z676,Z676⟩,⟨Z1451,(R (R (R Z5159 u78 78) u100 100) u106 106),Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R (R Z5966 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3493,(R Z7287 u55 55),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R (R (R Z7392 u16 16) u55 55) u80 80),Z158⟩,⟨Z1028,Z4833,Z1028,Z1028⟩,⟨Z1625,Z5340,Z1625,Z1625⟩,⟨(R u113 Z2604 113),Z6526,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,(R Z4130 u78 78),(R (R Z7536 u55 55) u94 94),Z331⟩,⟨(R u23 Z1159 23),Z4950,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1979,Z5471,Z1979,Z1979⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),Z6904,(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4340,(R Z7697 u94 94),(R Z509 u106 106)⟩,⟨Z1326,(R Z5077 u78 78),Z1326,Z1326⟩,⟨Z2176,(R Z5708 u100 100),Z2176,Z2176⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R Z7086 u94 94),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4686 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1503,Z5200,Z1503,Z1503⟩,⟨(R u45 Z2333 45),Z6074,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3577,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R (R Z7337 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z921,(R Z4755 u78 78),Z921,Z921⟩,⟨Z1530,Z5247,Z1530,Z1530⟩,⟨(R u128 Z2478 128),(R (R Z6244 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7428,(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),(R Z4868 u100 100),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1778 u100 100) u106 106),(R Z5367 u106 106),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z6715 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4206,(R Z7598 u94 94),(R Z375 u16 16)⟩,⟨Z1215,(R Z4993 u100 100),Z1215,Z1215⟩,⟨(R (R Z2022 u47 47) u55 55),Z5598,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6940,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4470,(R (R Z7773 u55 55) u94 94),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z5117 u78 78),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u107 Z2238 107),Z5761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3392,Z7191,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R (R (R Z7357 u16 16) u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z972,Z4777,Z972,Z972⟩,⟨Z1575,Z5269,Z1575,Z1575⟩,⟨(R u113 Z2519 113),(R Z6314 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3998,(R Z7455 u94 94),Z263⟩,⟨Z1108,(R Z4909 u78 78),Z1108,Z1108⟩,⟨Z1850,Z5401,Z1850,Z1850⟩,⟨(R u56 Z2749 56),Z6779,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z402,Z4262,(R Z7627 u55 55),Z402⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨(R u56 Z2055 56),Z5630,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z6977,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4536,(R Z7809 u55 55),(R Z617 u80 80)⟩,⟨Z1408,(R Z5141 u78 78),Z1408,Z1408⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R Z5802 u100 100) u106 106),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3454,(R Z7251 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R (R Z7377 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1005,Z4803,Z1005,Z1005⟩,⟨(R u63 Z1591 63),(R Z5301 u106 106),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2553 113),(R Z6460 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4056,(R Z7503 u94 94),(R Z297 u78 78)⟩,⟨Z1137,Z4932,Z1137,Z1137⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨(R Z2786 u120 120),(R Z6840 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z472,Z4295,Z7662,Z472⟩,⟨Z1304,(R Z5061 u78 78),Z1304,Z1304⟩,⟨Z2084,Z5667,Z2084,Z2084⟩,⟨(R u128 Z3196 128),Z7022,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4596 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5167 u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3512,(R (R Z7296 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z164,Z3831,Z7399,Z164⟩,⟨Z1032,Z4841,Z1032,Z1032⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5344,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R Z6576 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,(R Z4146 u78 78),Z7552,Z344⟩,⟨(R u23 Z1169 23),Z4956,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1984,(R Z5476 u100 100),Z1984,Z1984⟩,⟨(R u113 Z2928 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4364,Z7708,(R u43 Z516 43)⟩,⟨Z1336,(R Z5081 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2212 43),Z5712,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3319,(R (R Z7142 u55 55) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z776,Z4734,Z776,Z776⟩,⟨Z1510,Z5209,Z1510,Z1510⟩,⟨(R u45 Z2337 45),(R Z6092 u55 55),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3591,(R (R Z7316 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R (R Z7341 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z926,(R (R Z4759 u78 78) u100 100),Z926,Z926⟩,⟨Z1534,Z5251,Z1534,Z1534⟩,⟨(R u113 Z2507 113),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R Z7434 u28 28),(R u65 Z225 65)⟩,⟨Z1096,(R Z4874 u100 100),Z1096,Z1096⟩,⟨(R Z1782 u106 106),Z5374,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2708 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4211,(R (R Z7602 u55 55) u94 94),Z380⟩,⟨(R u56 Z1220 56),Z4997,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨(R (R Z3047 u124 124) u127 127),Z6959,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4492 u106 106),(R Z7778 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨Z1387,(R (R Z5121 u78 78) u106 106),Z1387,Z1387⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨Z3399,Z7200,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u65 Z65 65)⟩,⟨(R Z985 u87 87),Z4784,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 Z1579 63),(R Z5277 u100 100),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2525 49),Z6334,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z272,Z4008,(R Z7459 u94 94),Z272⟩,⟨Z1112,(R Z4913 u78 78),Z1112,Z1112⟩,⟨Z1859,Z5431,Z1859,Z1859⟩,⟨Z2768,Z6786,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z4269,(R Z7646 u28 28),(R u1 Z414 1)⟩,⟨Z1279,(R Z5027 u100 100),Z1279,Z1279⟩,⟨Z2060,(R Z5641 u106 106),Z2060,Z2060⟩,⟨(R u109 Z3150 109),(R Z7001 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4558,Z7819,(R u45 Z628 45)⟩,⟨Z1412,(R (R Z5148 u78 78) u100 100),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z5821,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3460,(R Z7258 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R (R Z7381 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1017,Z4808,Z1017,Z1017⟩,⟨Z1604,Z5316,Z1604,Z1604⟩,⟨(R u113 Z2557 113),Z6470,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z303 23),Z4096,Z7514,(R u23 Z303 23)⟩,⟨(R Z1145 u94 94),Z4940,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1962,(R Z5458 u106 106),Z1962,Z1962⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z6850 u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z481,Z4318,Z7673,Z481⟩,⟨Z1312,(R Z5065 u78 78),Z1312,Z1312⟩,⟨(R Z2099 u120 120),(R Z5681 u106 106),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z7032,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4626 u106 106),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1467,(R (R Z5181 u78 78) u106 106),Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z6042,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3553,(R (R Z7300 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z175,Z3854,(R Z7408 u55 55),Z175⟩,⟨Z1036,Z4849,Z1036,Z1036⟩,⟨(R u128 Z1660 128),Z5352,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2628,(R Z6586 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4154 u78 78) u100 100),(R Z7568 u28 28),(R Z351 u87 87)⟩,⟨(R u23 Z1202 23),Z4961,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1989,Z5486,Z1989,Z1989⟩,⟨(R u60 Z2949 60),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 Z531 43),Z4425,(R (R (R Z7738 u28 28) u55 55) u94 94),(R u43 Z531 43)⟩,⟨Z1343,(R Z5089 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2223 43),(R Z5723 u100 100),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3325,(R (R Z7175 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4739,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1516 u94 94),(R Z5213 u100 100),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2358 109),(R (R Z6170 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3613,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7327 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z883,Z4744,Z883,Z883⟩,⟨Z1523,Z5236,Z1523,Z1523⟩,⟨Z2435,(R Z6200 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z188,Z3862,Z7417,Z188⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5357 u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6596 u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z357,(R (R Z4168 u78 78) u106 106),Z7574,Z357⟩,⟨(R u23 Z1207 23),(R Z4982 u100 100),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1994,(R Z5497 u106 106),Z1994,Z1994⟩,⟨Z2965,(R (R Z6928 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z551 107),Z4440,(R Z7761 u28 28),(R u107 Z551 107)⟩,⟨(R Z1354 u94 94),(R Z5094 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5741 u106 106),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3339,(R (R Z7180 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R (R Z7349 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z933,Z4768,Z933,Z933⟩,⟨Z1539,(R Z5259 u100 100),Z1539,Z1539⟩,⟨(R u113 Z2512 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7445 u28 28),(R u65 Z233 65)⟩,⟨Z1101,(R Z4889 u106 106),Z1101,Z1101⟩,⟨(R u107 Z1828 107),(R (R Z5384 u100 100) u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4228,Z7608,Z389⟩,⟨Z1244,(R Z5006 u106 106),Z1244,Z1244⟩,⟨Z2048,Z5612,Z2048,Z2048⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z6966,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z606,Z4516,(R (R Z7788 u55 55) u94 94),Z606⟩,⟨Z1394,(R (R Z5129 u78 78) u100 100),Z1394,Z1394⟩,⟨(R u43 Z2247 43),(R Z5789 u100 100),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3433,Z7233,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R u65 Z70 65)⟩,⟨Z992,(R Z4790 u100 100),Z992,Z992⟩,⟨Z1584,(R Z5286 u106 106),Z1584,Z1584⟩,⟨(R u49 Z2530 49),Z6356,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,(R Z4028 u106 106),(R Z7480 u55 55),Z285⟩,⟨Z1124,Z4921,Z1124,Z1124⟩,⟨(R u109 Z1918 109),Z5438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R Z4278 u100 100),(R Z7652 u94 94),(R u65 Z446 65)⟩,⟨Z1287,Z5040,Z1287,Z1287⟩,⟨(R u56 Z2065 56),(R Z5657 u106 106),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3180 u64 64),(R (R Z7006 u55 55) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4564,(R Z7843 u55 55),(R u109 Z663 109)⟩,⟨Z1445,(R Z5155 u78 78),Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R Z5841 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R Z7263 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3817,(R (R Z7388 u16 16) u80 80),Z146⟩,⟨Z1022,Z4830,Z1022,Z1022⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5321 u106 106),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2579 49),(R Z6498 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z320 23),Z4116,(R Z7526 u28 28),(R u23 Z320 23)⟩,⟨(R u23 Z1151 23),Z4945,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1973,Z5466,Z1973,Z1973⟩,⟨(R u56 Z2859 56),(R Z6875 u55 55),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4332,(R (R Z7688 u28 28) u94 94),(R Z506 u78 78)⟩,⟨Z1317,(R Z5073 u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5693 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z7060 u16 16) u80 80),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4656,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1490,Z5197,Z1490,Z1490⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,(R (R Z7305 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R (R Z7333 u16 16) u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z906,(R Z4751 u78 78),Z906,Z906⟩,⟨Z1527,(R Z5241 u106 106),Z1527,Z1527⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6236 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z192 u100 100),Z3868,Z7423,(R Z192 u100 100)⟩,⟨Z1077,(R Z4862 u106 106),Z1077,Z1077⟩,⟨Z1754,(R Z5364 u100 100),Z1754,Z1754⟩,⟨(R (R Z2676 u120 120) u124 124),Z6646,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4201,(R Z7592 u28 28),Z366⟩,⟨(R u56 (R u23 Z1211 23) 56),Z4989,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R Z2018 u47 47),(R Z5592 u106 106),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6934,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4452,(R Z7770 u94 94),(R u107 Z558 107)⟩,⟨(R Z1359 u94 94),(R Z5100 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z5755 u100 100) u106 106),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3375,(R (R (R Z7185 u16 16) u55 55) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R (R (R Z7354 u16 16) u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z960,Z4773,Z960,Z960⟩,⟨Z1572,Z5263,Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z6302,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3988,(R Z7451 u28 28),Z247⟩,⟨Z1105,(R Z4905 u78 78),Z1105,Z1105⟩,⟨Z1841,Z5392,Z1841,Z1841⟩,⟨Z2731,(R (R Z6774 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z398,Z4248,Z7619,Z398⟩,⟨(R (R Z1251 u87 87) u120 120),Z5013,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R Z5623 u100 100),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u45 Z3115 45),(R Z6973 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4530 u106 106),Z7799,(R Z614 u80 80)⟩,⟨Z1399,(R Z5138 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R (R Z5796 u100 100) u106 106),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R (R Z7373 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z999,Z4800,Z999,Z999⟩,⟨(R u63 Z1588 63),Z5293,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2550 113),(R Z6416 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4032,Z7493,(R Z294 u78 78)⟩,⟨Z1131,Z4926,Z1131,Z1131⟩,⟨(R u109 Z1936 109),(R Z5445 u100 100),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2783 u120 120),Z6812,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,Z4288,(R Z7656 u94 94),Z460⟩,⟨Z1299,(R Z5057 u78 78),Z1299,Z1299⟩,⟨(R u56 Z2069 56),Z5664,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 Z3185 128),Z7012,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z677,Z4584,Z677,Z677⟩,⟨Z1453,(R (R Z5160 u78 78) u100 100),Z1453,Z1453⟩,⟨(R u109 Z2317 109),Z5970,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R (R Z7293 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R (R Z7393 u16 16) u80 80),Z159⟩,⟨Z1029,Z4836,Z1029,Z1029⟩,⟨(R (R Z1647 u28 28) u64 64),Z5341,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2605 113),(R Z6538 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,(R Z4132 u78 78),Z7541,Z333⟩,⟨(R u23 Z1160 23),Z4953,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1981,(R Z5473 u100 100),Z1981,Z1981⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),Z6905,(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4350,(R Z7701 u94 94),(R (R Z510 u78 78) u106 106)⟩,⟨Z1327,(R Z5078 u78 78),Z1327,Z1327⟩,⟨Z2177,Z5709,Z2177,Z2177⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z7098 u94 94),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4688 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1506,(R Z5202 u106 106),Z1506,Z1506⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3578,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,(R (R Z7338 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z922,(R Z4756 u78 78),Z922,Z922⟩,⟨Z1531,Z5248,Z1531,Z1531⟩,⟨(R Z2483 u80 80),(R (R Z6246 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,Z7429,(R u1 Z206 1)⟩,⟨Z1093,(R Z4869 u100 100),Z1093,Z1093⟩,⟨(R (R Z1779 u100 100) u106 106),Z5368,(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,⟨(R u49 Z2687 49),(R Z6722 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4208,(R Z7599 u94 94),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),Z4994,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,(R Z5599 u100 100),Z2026,Z2026⟩,⟨(R (R Z2998 u106 106) u124 124),Z6941,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z7774 u94 94),(R Z587 u16 16)⟩,⟨(R (R Z1383 u28 28) u59 59),(R (R Z5118 u78 78) u100 100),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u107 Z2239 107),(R Z5762 u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3393,(R Z7192 u28 28),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R (R (R Z7358 u16 16) u28 28) u80 80),(R u65 Z62 65)⟩,⟨Z982,(R Z4778 u106 106),Z982,Z982⟩,⟨(R u63 Z1576 63),Z5270,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2521 113),(R Z6316 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z4000,(R Z7456 u94 94),Z267⟩,⟨Z1109,(R Z4910 u78 78),Z1109,Z1109⟩,⟨Z1853,(R Z5403 u106 106),Z1853,Z1853⟩,⟨(R u56 Z2750 56),Z6781,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4265,Z7628,(R Z403 u80 80)⟩,⟨Z1255,Z5019,Z1255,Z1255⟩,⟨Z2056,Z5633,Z2056,Z2056⟩,⟨(R u109 Z3137 109),Z6978,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z618,Z4546,Z7810,Z618⟩,⟨Z1409,(R (R Z5142 u78 78) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z5805 u100 100) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R (R Z7254 u28 28) u55 55),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7378 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1008,(R Z4804 u100 100),Z1008,Z1008⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5305,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2554 113),Z6462,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4062,Z7504,(R Z298 u78 78)⟩,⟨Z1140,Z4935,Z1140,Z1140⟩,⟨Z1950,Z5452,Z1950,Z1950⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6843 u28 28),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z475,Z4296,(R Z7664 u55 55),Z475⟩,⟨Z1305,(R Z5062 u78 78),Z1305,Z1305⟩,⟨Z2090,(R (R Z5674 u100 100) u106 106),Z2090,Z2090⟩,⟨(R u128 Z3198 128),Z7023,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4604 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5170 u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2322 109),Z6034,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3517,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3832,(R Z7401 u28 28),Z165⟩,⟨Z1033,(R Z4843 u106 106),Z1033,Z1033⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5346 u106 106),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6578 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4148 u78 78),Z7557,(R Z347 u87 87)⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z4957 u100 100),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1985,(R Z5479 u100 100),Z1985,Z1985⟩,⟨(R u113 Z2937 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4421,(R (R Z7733 u28 28) u94 94),(R u43 Z519 43)⟩,⟨Z1337,(R (R Z5082 u78 78) u106 106),Z1337,Z1337⟩,⟨(R u43 Z2214 43),Z5715,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3321,(R Z7149 u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1513 u94 94),Z5210,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3596,(R (R (R Z7317 u16 16) u55 55) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3672,(R (R (R Z7343 u16 16) u28 28) u80 80),(R u65 Z34 65)⟩,⟨Z927,(R Z4761 u78 78),Z927,Z927⟩,⟨Z1535,(R Z5252 u106 106),Z1535,Z1535⟩,⟨(R u113 Z2508 113),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7435 u94 94),(R u65 Z226 65)⟩,⟨Z1097,(R Z4877 u106 106),Z1097,Z1097⟩,⟨Z1784,Z5375,Z1784,Z1784⟩,⟨(R u113 Z2712 113),(R Z6755 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,Z4212,(R Z7603 u94 94),Z382⟩,⟨(R u56 Z1221 56),Z5000,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2043,(R Z5608 u100 100),Z2043,Z2043⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z6962 u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4494,(R Z7782 u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨Z1388,(R Z5122 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z5769,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3412,Z7215,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u65 Z66 65)⟩,⟨Z986,Z4786,Z986,Z986⟩,⟨(R u23 Z1580 23),(R Z5278 u100 100),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2526 49),Z6336,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z273,Z4010,(R Z7465 u55 55),Z273⟩,⟨Z1113,(R Z4914 u78 78),Z1113,Z1113⟩,⟨Z1862,Z5432,Z1862,Z1862⟩,⟨Z2769,Z6788,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z423 1),Z4270,(R Z7647 u28 28),(R u1 Z423 1)⟩,⟨Z1281,(R Z5030 u106 106),Z1281,Z1281⟩,⟨(R u56 Z2061 56),Z5645,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3151 109),(R Z7002 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4560,Z7823,(R u45 Z634 45)⟩,⟨Z1440,(R Z5149 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2309 45),(R Z5823 u106 106),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3462,(R Z7259 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7383 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1018,Z4811,Z1018,Z1018⟩,⟨Z1610,Z5317,Z1610,Z1610⟩,⟨(R u113 Z2558 113),Z6474,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4098 u106 106),Z7517,(R u23 Z306 23)⟩,⟨(R Z1146 u94 94),Z4941,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1964,Z5459,Z1964,Z1964⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z6851 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z483,Z4320,Z7674,Z483⟩,⟨Z1313,(R Z5066 u78 78),Z1313,Z1313⟩,⟨(R (R Z2100 u100 100) u120 120),Z5682,(R (R Z2100 u100 100) u120 120),(R (R Z2100 u100 100) u120 120)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R Z7037 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4628 u106 106),Z724,Z724⟩,⟨Z1468,(R Z5185 u78 78),Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z6044,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3559,(R (R Z7301 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z178,Z3858,Z7411,Z178⟩,⟨Z1037,(R Z4850 u100 100),Z1037,Z1037⟩,⟨(R u128 Z1669 128),Z5353,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6588 u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4156 u78 78) u100 100),(R Z7569 u94 94),(R Z352 u87 87)⟩,⟨(R u23 Z1203 23),Z4964,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1990,(R Z5488 u106 106),Z1990,Z1990⟩,⟨(R u60 Z2958 60),(R (R Z6924 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4426,(R (R Z7739 u28 28) u94 94),(R u107 Z542 107)⟩,⟨Z1347,(R Z5090 u78 78),Z1347,Z1347⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z5726 u106 106),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨Z3326,(R (R Z7176 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4740,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1517 u94 94),(R Z5216 u106 106),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2363 109),Z6174,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3614,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37480 ok37480)
