import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s37029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 3691323431) (lf 6198817661073102192664) (lf 3691323431) (lf 3691323431)) (node (lf 112713432342661) (lf 9371783753541599313964) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8781713105571002810380) (lf 1876131) (lf 1876131))) (node (node (lf 4899151881) (lf 3449251) (lf 4899151881) (lf 4899151881)) (node (lf 130303739125901) (lf 9371900836136794882072) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 9371900852629469298742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1098981674178215972) (lf 7315742763) (lf 7315742763))) (node (node (lf 149538950201352) (lf 116561319460892) (lf 149538950201352) (lf 149538950201352)) (node (lf 103915996995749) (lf 927851479636181020) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573321) (lf 116011094556710) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706483601589) (lf 1044942878306795588) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080612379) (lf 954863182198366262) (lf 2080612379) (lf 2080612379)) (node (lf 106115557187757) (lf 9371900839435329765406) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272217) (lf 846766899026231304) (lf 15101272217) (lf 15101272217)) (lf 3318163))) (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 8264898033328603856920) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 7527091336166825705524) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 936845489046421518) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (node (lf 4228210727) (lf 819747494782369820) (lf 4228210727) (lf 4228210727)) (node (lf 130305886822541) (lf 7527172407557188288576) (lf 130305886822541) (lf 130305886822541)) (node (lf 892973) (lf 8781713119864653971494) (lf 892973) (lf 892973))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 116012436815952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 9003074071839315427408) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 1144021520219095098) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341815) (lf 8264952085320225423400) (lf 4228341815) (lf 4228341815)) (node (lf 1826971) (lf 1071953477465128968) (lf 1826971) (lf 1826971)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 7822230218754297856024) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 7527172400960118521908) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 8707908115977032499214) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167620109) (lf 864780748853870616) (lf 5167620109) (lf 5167620109)) (node (lf 12886352044) (lf 1008900880973791260) (lf 12886352044) (lf 12886352044)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 127555966730344) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813074) (lf 927848737165393964) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362526761) (lf 6715425577628246376478) (lf 4362526761) (lf 4362526761)) (node (lf 581655) (lf 134153036005471) (lf 581655) (lf 581655)) (lf 16846315707)) (node (node (lf 12886196376) (lf 954873085252239432) (lf 12886196376) (lf 12886196376)) (node (lf 140200686117023) (lf 7527136365566029725736) (lf 140200686117023) (lf 140200686117023)) (node (lf 761933) (lf 6272532573176966791180) (lf 761933) (lf 761933)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578863022218) (lf 8264979098121896673304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 7822257256844736544822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860263) (lf 1098981673104474132) (lf 860263) (lf 860263))) (node (node (lf 647183) (lf 107213926793244) (lf 647183) (lf 647183)) (node (lf 133603213631667) (lf 954863182198259740) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 116010289037324) (lf 5436465225) (lf 5436465225)) (node (lf 202317388120144) (lf 1099005864239333480) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12282224791) (lf 918841538447507508) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 7084387480700872769566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002143725928598) (lf 7674476113383164837896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816703)) (node (node (lf 88255274414891845003001860) (lf 1144030862041055299) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559217) (lf 7822230229749414133804) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 8560054939110678544396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408175)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 6862900447727854010392) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 7822284272944942678060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 8781388847497343172622) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511117) (lf 810734797835190300) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 7822284280641524072506) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 936845490657034278) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 878294296917508126) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 927853678659469340) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329751240) (lf 116011094589482) (lf 123159329751240) (lf 123159329751240)) (node (lf 134706416484532) (lf 1071971073140834384) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10671579275) (lf 1144021519950659638) (lf 10671579275) (lf 10671579275)) (node (lf 105565801365676) (lf 6862963506918730334248) (lf 105565801365676) (lf 105565801365676)) (node (lf 761883) (lf 792724803009429512) (lf 761883) (lf 761883)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 6862963498122637312024) (lf 7046766601) (lf 7046766601)) (node (lf 15503777927) (lf 7379535397975390371892) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 1098975075632054286) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 107212584484888) (lf 11476770955) (lf 11476770955)) (node (lf 7449600043) (lf 918826688060915740) (lf 7449600043) (lf 7449600043)) (node (lf 8707800064226900869260) (lf 9371846814931498893376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 846774597889441834) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 878307491728326696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 7822176178857304195102) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 134154580000884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974965)) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 2056395) (lf 936852085713534984) (lf 2056395) (lf 2056395)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 7822338320538517733428) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 6567779561946705330196) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 918817891968114712) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284441139) (lf 864790088797028380) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 8265096221399022469198) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654017663206) (lf 936853187909517374) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080579607) (lf 1144008874291871788) (lf 2080579607) (lf 2080579607)) (node (lf 450585) (lf 7527082316872943042590) (lf 450585) (lf 450585)) (node (lf 1827033) (lf 1044957721847988286) (lf 1827033) (lf 1827033)) (lf 208915397509228)) (node (node (lf 15033958552) (lf 954875282128011340) (lf 15033958552) (lf 15033958552)) (node (lf 140200551833759) (lf 9371810772940340330536) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 7674485122781442850828) (lf 15101305037) (lf 15101305037)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 7600923333064909127704) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 7527136373262611120182) (lf 13893214411) (lf 13893214411)) (node (lf 860201) (lf 846770199440212004) (lf 860201) (lf 860201))) (node (node (lf 86871016292486) (lf 107214597963804) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929061901273753084066) (lf 900822184887795740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 1062926485121818636) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 855787295239290930) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910037) (lf 954870335466537012) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 7822257243650597011486) (lf 103916399648939) (lf 103916399648939)) (node (lf 729173) (lf 6124958618387998687240) (lf 729173) (lf 729173)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 756688302966538264) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 936845488912203788) (lf 1843421) (lf 1843421)) (lf 3227955)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 8264852997332330070040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7822338331541218279556) (lf 7822338316140471222316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8707610878401625505806) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8265042167208377647162) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1098975077242667046) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 878301993499017246) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1008919572671741980) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 1044951123436044330) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 1099005865044639848) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 900827140340645946) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 7600833269868454576168) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 792727002032717832) (lf 1007643) (lf 1007643)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 7822194189957278826520) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 8264979113515059462196) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1062952875682791438) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 13624270987) (lf 13624270987)) (node (lf 7449403407) (lf 810742494416699420) (lf 7449403407) (lf 7449403407)) (node (lf 1695823) (lf 9371864829330008408128) (lf 1695823) (lf 1695823)) (node (lf 130307833036972) (lf 7674701312056231444522) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108257235091) (lf 954870334661230632) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 6715389548831227346974) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 127555966140499) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 10671546511) (lf 954868685058244672) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672799) (lf 9371765736944066543656) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 7674728314962298044424) (lf 1810525) (lf 1810525)) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 7822239225953552613400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 8265069185507607035956) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1044931880506163220) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 954870333587488792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319406406334308386) (lf 954862082686615580) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125265038) (lf 950352988990685192) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 1062957276011003972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 819754092724666420) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 9371756724247253647390) (lf 532521) (lf 532521)) (node (lf 1728711) (lf 1044951125986181200) (lf 1728711) (lf 1728711)) (lf 2089087)) (node (node (lf 417827) (lf 1144026463994478659) (lf 417827) (lf 417827)) (node (lf 1144019871287656606) (lf 8265096200508301541416) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 9002650696090946486284) (lf 778319) (lf 778319)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 9371810780636921724982) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 1071953479344177188) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113260302033030) (lf 105564055535644) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482805) (lf 1008908577555300380) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 950363984509779982) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 8560226096787239862322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 837769597188259894) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 7527136360068471586846) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 7010402333927667777544) (lf 6510288921) (lf 6510288921)) (lf 17047486656)) (node (node (lf 125906229502117) (lf 837753097467166744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 8264961094718503436332) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 936852085981970444) (lf 876645) (lf 876645)) (lf 3326265)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 6715371531134182948888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8781415869095107444750) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707655931444491223180) (lf 1008893184392282140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 7822347331036307374138) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1062952877293404198) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 900827138461597726) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 1144037459110920220) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 14161510576) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 8560226103384309628990) (lf 974903) (lf 974903))) (node (node (lf 1279072873654468620) (lf 954865386523361338) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362592311) (lf 6715425583125804515368) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 882802293115224072) (lf 2056413) (lf 2056413)) (lf 3440913))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 6862999526919656341528) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 7600923348458071916596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 8560226076996030562318) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 819744752580083736) (lf 1155085) (lf 1155085)) (node (lf 1360147564766478350) (lf 900814488306286620) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100949364644900102929465358) (lf 8265096213702441074752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909415) (lf 103366039830578) (lf 909415) (lf 909415))) (node (node (lf 117110136316053) (lf 810742501865848876) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 7527046288075924013086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 129757338894444) (lf 729111) (lf 729111)) (lf 8523833403)) (node (node (lf 12953313433) (lf 1008913531800387648) (lf 12953313433) (lf 12953313433)) (node (lf 106115691405471) (lf 7822257249148155150376) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321693) (lf 9002947931467330224136) (lf 6510321693) (lf 6510321693)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 7379535382582227583000) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7969930299079227113608) (lf 7084387493895012302902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 864791188308672540) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465229) (lf 950373879711924232) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 1071971072335528016) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282175639) (lf 864790095440904244) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 7527091324072197799966) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 6272523563778688778248) (lf 1826967) (lf 1826967)) (lf 14093884494345342271550)) (node (node (lf 1466531) (lf 1144027568137027662) (lf 1466531) (lf 1466531)) (node (lf 12953575613) (lf 6862999537914772619308) (lf 12953575613) (lf 12953575613)) (node (lf 1827023) (lf 8560036924712169029644) (lf 1827023) (lf 1827023)) (lf 3244331))) (node (node (node (lf 1677795335) (lf 3252619) (lf 1677795335) (lf 1677795335)) (node (lf 95119232770189) (lf 9371864807339775852568) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 7822338321638029361206) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541313192) (lf 855787294299766820) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5435940873) (lf 112161125400604) (lf 5435940873) (lf 5435940873)) (node (lf 64324987412501) (lf 927847081589604380) (lf 64324987412501) (lf 64324987412501)) (node (lf 663625) (lf 950367283447365652) (lf 663625) (lf 663625)) (node (lf 958549) (lf 1062953978281427006) (lf 958549) (lf 958549))) (node (node (lf 14563877013) (lf 900827140072210486) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 9371846796239801221150) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 8781289765007005958152) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 927825091356753944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 7527109346167288709164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8707800028486463782924) (lf 1892581) (lf 1892581)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 6346391613663047041048) (lf 6912663591) (lf 6912663591)) (node (lf 125908377215173) (lf 7379562415175108132908) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 792723703900438542) (lf 1925351) (lf 1925351))) (node (node (lf 4899282953) (lf 3473785) (lf 4899282953) (lf 4899282953)) (node (lf 103915728511141) (lf 9371954879332323426328) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 7379562422871689527354) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 7674701308757696561188) (lf 7181262891) (lf 7181262891))) (node (node (lf 149538950184968) (lf 123156241842204) (lf 149538950184968) (lf 149538950184968)) (node (lf 103915996995733) (lf 954873077803057180) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 96768432431146) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 1062957276816310340) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959660571) (lf 954870335600754742) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665325) (lf 9371954882630858309662) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564270233) (lf 7674584199774221926408) (lf 14564270233) (lf 14564270233)) (lf 3326211))) (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 9371702677753190219800) (lf 2751766537) (lf 2751766537)) (node (lf 13490512007) (lf 7822239241346715402292) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1044931880103510030) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 2886000655) (lf 837761893560287260) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629901) (lf 7600959383852160712768) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 103365905563690) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 1144021518340046878) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309043) (lf 7084306415907579953182) (lf 4228309043) (lf 4228309043)) (node (lf 134705007239381) (lf 127557510234216) (lf 134705007239381) (lf 134705007239381)) (lf 17114783927)) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 9371756729744811786280) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 1098975075229401096) (lf 1728715) (lf 1728715)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 8264952076524132401176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 7822320306140008218676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 8781695092272004923406) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 5167751181) (lf 5167751181)) (node (lf 12886352040) (lf 1144008871808172060) (lf 12886352040) (lf 12886352040)) (node (lf 131405532717255) (lf 9371900862525073948744) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 129754989985900) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087049461892) (lf 954870334929666092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532535) (lf 6862999530218191224862) (lf 532535) (lf 532535)) (node (lf 974871) (lf 936853181668393022) (lf 974871) (lf 974871)) (lf 16846250171)) (node (node (lf 15033680024) (lf 1008916280780783688) (lf 15033680024) (lf 15033680024)) (node (lf 105015911309471) (lf 7600923341861002149928) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 792711609138135052) (lf 6241755165) (lf 6241755165)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 9371783742546483036184) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8264979114614571089974) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 9002947938064399990804) (lf 860261) (lf 860261))) (node (node (lf 5301854223) (lf 98966985670684) (lf 5301854223) (lf 5301854223)) (node (lf 133602945163411) (lf 1008906378532012060) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223439) (lf 116011094343692) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 1071986465498316908) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 927848737702264884) (lf 12282159239) (lf 12282159239)) (node (lf 105016045559987) (lf 7379535385880762466334) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 8559919828922833928200) (lf 1777753) (lf 1777753)) (lf 17114783983)) (node (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 8264952087519248678956) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348696) (lf 8781415867995595816972) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457327)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 7084261376612771282968) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840311429) (lf 9371810775139363586092) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 792724803412082702) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812916909) (lf 819741997224149020) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 8265006138411358617658) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 1044931881714122790) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 810737553727979550) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 954875276826345500) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 950363986388828202) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 1098992670905106512) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12550660251) (lf 864793387331960867) (lf 12550660251) (lf 12550660251)) (node (lf 103916332548268) (lf 7084324435803647606824) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007699) (lf 846767998537875464) (lf 1007699) (lf 1007699)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 7084324427007554584600) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 7527109350565335220276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 855787292823371790) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 13624254603) (lf 13624254603)) (node (lf 7449436175) (lf 954855485616750620) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898132620) (lf 7600977398250670227520) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 855787294702420010) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 83418980840616371454885892) (lf 918841537642201128) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841239) (lf 8264898036627138740254) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 116011094655026) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 958569)) (node (node (lf 10671579287) (lf 927847087293972544) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 7527091329569755938856) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1044938476770623496) (lf 1663131) (lf 1663131)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 3959791659) (lf 7379517368183718068248) (lf 3959791659) (lf 3959791659)) (node (lf 128107132035269) (lf 8265060178308352278580) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 846766899831537684) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 918841536568459288) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284424723) (lf 900818886352863260) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297862) (lf 9371900865823608832078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407344877774) (lf 1098982774495150142) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691192343) (lf 1144021519279570988) (lf 3691192343) (lf 3691192343)) (node (lf 532533) (lf 7600869293167915466782) (lf 532533) (lf 532533)) (node (lf 1777863) (lf 1098994320306765886) (lf 1777863) (lf 1777863)) (lf 208915397509212)) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 8265042157312772997160) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 8559928838321111941132) (lf 14832804045) (lf 14832804045)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 7600923349557583544374) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 103365905514532) (lf 7047028777) (lf 7047028777))) (node (node (lf 927828394254614662) (lf 102265520603164) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929043885775664726162) (lf 918836583665713180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1062965519932293132) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 936852088532107314) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 1008905283517022260) (lf 1677910025) (lf 1677910025)) (node (lf 103916399648923) (lf 8264979101420431556638) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 6272532570977943535624) (lf 5973385241) (lf 5973385241)) (lf 17114603713)) (node (node (lf 99517145063557) (lf 774702701744455704) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 7379517379178834346028) (lf 614467) (lf 614467)) (node (lf 1843417) (lf 1044931879969292300) (lf 1843417) (lf 1843417)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 9371657641756916432920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 7674611224670521081870) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 918821190502694940) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 9371846811632964010042) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 846774597621006374) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 878304192522305566) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 1144027563506122780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 1062965521945559082) (lf 1728707) (lf 1728707)) (node (lf 974963) (lf 1071986466303623276) (lf 974963) (lf 974963))) (node (node (lf 1279038238836817932) (lf 918841538850160698) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592315) (lf 7822194198753371848744) (lf 4362592315) (lf 4362592315)) (node (lf 104576584825608356753915930) (lf 7674611221371986198536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 8264916047727113371672) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 9371783757939645825076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1071960074937548814) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 774702703288090648) (lf 11476885643) (lf 11476885643)) (node (lf 7449600015) (lf 819749693805658140) (lf 7449600015) (lf 7449600015)) (node (lf 61028331806795) (lf 7822347334334842257472) (lf 61028331806795) (lf 61028331806795)) (node (lf 1067481769849749676) (lf 8707908131370195288106) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 1008898681950502947) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 6862963501421172195358) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729171) (lf 127557510332520) (lf 729171) (lf 729171)) (lf 1007731)) (node (node (lf 12819095695) (lf 954868679756505152) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 7084387486198430908456) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 8264961083723387158552) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668971721) (lf 8265096207105371308084) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 1062946279015677972) (lf 16577847527) (lf 16577847527))) (node (node (lf 112161729912970) (lf 1008895936929988632) (lf 112161729912970) (lf 112161729912970)) (node (lf 92487031301390908245950482) (lf 1008905279020367900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 116011094310920) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976937) (lf 1071964475265761348) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268893331) (lf 878301994975412276) (lf 10268893331) (lf 10268893331)) (node (lf 532505) (lf 6863008537417445982238) (lf 532505) (lf 532505)) (node (lf 2023635) (lf 1062965524495695952) (lf 2023635) (lf 2023635)) (lf 14093884496544902529118)) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9371900844932887904296) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 792723703766220812) (lf 1040479) (lf 1040479)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511147) (lf 8265042148516679974936) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634004080183119200394) (lf 7527172402059630149686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 1098975077108449316) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 927828394254614662) (lf 105557613084700) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557187621) (lf 1144016568389681180) (lf 3557187621) (lf 3557187621)) (node (lf 663629) (lf 950352989795991572) (lf 663629) (lf 663629)) (node (lf 2007157) (lf 9002947954557074407474) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 878304194132918326) (lf 10268893333) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 7600923336363444011038) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729161) (lf 7674485120582419595272) (lf 729161) (lf 729161)) (lf 1835200)) (node (node (lf 125906229436549) (lf 864774695634042904) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1062952875548573708) (lf 942181) (lf 942181)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 6862945483724127797272) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 6863008549512073887796) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 103365905334286) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709976289488486540) (lf 1144001175226662940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 8265096210403906191418) (lf 130306155323533) (lf 130306155323533)) (node (lf 893035) (lf 7674701309857208188966) (lf 893035) (lf 893035))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 6346436652957855711262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 14966816944) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 8707908152260916215888) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164980977407000588) (lf 954865381221621818) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 6862999535715749363752) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 936845488643768328) (lf 1810587) (lf 1810587)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 7084360455804573614104) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 7822284277342989189172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 8707800029585975410702) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946263563) (lf 878301993096364056) (lf 1946263563) (lf 1946263563)) (node (lf 106114751766697) (lf 918828887084204060) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929432590) (lf 9371900858127027437632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 104466222547006) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 7822194193255813709854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 130856045215854) (lf 680007) (lf 680007)) (lf 17114816755)) (node (node (lf 15100797081) (lf 1144021520621748288) (lf 15100797081) (lf 15100797081)) (node (lf 140200686117051) (lf 8264979106917989695528) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 8781695088973470040072) (lf 6241820749) (lf 6241820749)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204834) (lf 7527109335172172431384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560226109437932765320) (lf 7379535399074901999670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 855787293226024980) (lf 15503777959) (lf 15503777959))) (node (node (lf 122887) (lf 107212987154460) (lf 122887) (lf 122887)) (node (lf 102816485367955) (lf 900819985864507420) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 936823495659749384) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 1098992670099800144) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 7600878300367170224158) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 792710509358055432) (lf 2023623) (lf 2023623)) (lf 115457101795695841518534718)) (node (node (lf 1351717) (lf 1008922875703066708) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 7084360466799689891884) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 8781397853597086302220) (lf 2089183) (lf 2089183)) (lf 3391789))) (node (node (node (lf 1677795333) (lf 3375481) (lf 1677795333) (lf 1677795333)) (node (lf 130303739125925) (lf 7822347312344609701912) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 936852087592583204) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5435924489) (lf 112163272884252) (lf 5435924489) (lf 5435924489)) (node (lf 3557072917) (lf 954868679756480540) (lf 3557072917) (lf 3557072917)) (node (lf 794705) (lf 1098994317488193556) (lf 794705) (lf 794705)) (node (lf 958517) (lf 1071961177536184382) (lf 958517) (lf 958517))) (node (node (lf 14563877001) (lf 918841538581725238) (lf 14563877001) (lf 14563877001)) (node (lf 9224218816401005428890) (lf 7822338308443889827870) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 9002650693891923230728) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 954846689523630104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 7600896322462261133356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8781587004781436207116) (lf 1925349) (lf 1925349)) (lf 3244351))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 6641539518842936737816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 7527136367765052981292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 6567779558648170446862) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 756691601501437980) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 7527136375461634375738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 792727004045983782) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 123158389325852) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 1008916274136809500) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229322191048) (lf 116010289283114) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134706416615636) (lf 1044949475376562256) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959676955) (lf 1008906383028650038) (lf 3959676955) (lf 3959676955)) (node (lf 106115557138605) (lf 6641602578033813061672) (lf 106115557138605) (lf 106115557138605)) (node (lf 761931) (lf 9002749773083725561864) (lf 761931) (lf 761931)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 6641602569237720039448) (lf 7046766629) (lf 7046766629)) (node (lf 15503843527) (lf 8264961099116549947444) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 1062946278613024782) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 7449436199) (lf 864783491727163420) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132676) (lf 7822320312737077985344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 1044931881982558250) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509573) (lf 774711505823563816) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405351) (lf 7379454321087469649950) (lf 3691405351) (lf 3691405351)) (node (lf 121510599237781) (lf 129756533489772) (lf 121510599237781) (lf 121510599237781)) (lf 16577781943)) (node (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 6863008542915004121128) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 7674647250169005228040) (lf 2056403) (lf 2056403)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 9371756720948718764056) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035271) (lf 8265042163909842763828) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 8781713106670514438158) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 900827138058944536) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944616) (lf 819754091852234780) (lf 105564995944616) (lf 105564995944616)) (node (lf 113813078204559) (lf 8265096220299510841420) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 130854501613678) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813060) (lf 1008900885470511148) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3691323417) (lf 7084360459103108497438) (lf 3691323417) (lf 3691323417)) (node (lf 103367511432038938879508502) (lf 950373883335802942) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1144052310303654074)) (node (node (lf 123158188507288) (lf 1144024269602144328) (lf 123158188507288) (lf 123158188507288)) (node (lf 140200551866551) (lf 7822284270745919422504) (lf 140200551866551) (lf 140200551866551)) (node (lf 761885) (lf 846754804666581004) (lf 761885) (lf 761885)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 9371783759039157452854) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 792724804888477732) (lf 7047258185) (lf 7047258185))) (node (node (lf 113810124955787) (lf 107214463729692) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213598867) (lf 1144014369366392860) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223439) (lf 950367282910494732) (lf 6510223439) (lf 6510223439)) (node (lf 111830139851395719213236274) (lf 1099008063262589036) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6715326495144419672198) (lf 954862082686615587) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105016045559979) (lf 7527109338470707314718) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288981) (lf 8707493781512778776584) (lf 6510288981) (lf 6510288981)) (lf 17114783935)) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581245) (lf 9371756731943835041836) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 103365905317900) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 7526983234382605828120) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377182341) (lf 7527172396562072010796) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 7674593210272011567118) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 837756396002066460) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 9371810782835944980538) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1062946280223637542) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1008918473160097820) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 950367284923760682) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 1062977068025610344) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 12550627475) (lf 12550627475)) (node (lf 105565801316524) (lf 7379472340983537303592) (lf 105565801316524) (lf 105565801316524)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 7600896326860307644468) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 936852086116188174) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 878294296514854936) (lf 10403045515) (lf 10403045515)) (node (lf 4228177935) (lf 1008898681950502940) (lf 4228177935) (lf 4228177935)) (node (lf 8707854107422429315212) (lf 7822338327135587500096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233580) (lf 936852087995236394) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 83418980840616371656237060) (lf 927848736896958504) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 9371702681051725103134) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 116011631607876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693418338862825560)) (node (node (lf 10671579279) (lf 927848738507571264) (lf 10671579279) (lf 10671579279)) (node (lf 4228309023) (lf 7822239234749645635624) (lf 4228309023) (lf 4228309023)) (node (lf 2056347) (lf 1062952875280138248) (lf 2056347) (lf 2056347)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 3959775243) (lf 7527091320773662916632) (lf 3959775243) (lf 3959775243)) (node (lf 114912455598217) (lf 9371864822732938641460) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 9002749779680795328532) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567463469188) (lf 927848735823216664) (lf 94567463469188) (lf 94567463469188)) (node (lf 63225878470707) (lf 918833285130780700) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191291231262545068174) (lf 9371954912317672259668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017663182) (lf 936856486444400708) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 2080563219) (lf 819754091852234787) (lf 2080563219) (lf 2080563219)) (node (lf 434217) (lf 7822230222052832739358) (lf 434217) (lf 434217)) (node (lf 2023641) (lf 950373883738456132) (lf 2023641) (lf 2023641)) (lf 208915397443676)) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 1144019871287689398) (lf 7822338313941447966760) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123160135106764) (lf 8707502790911056789516) (lf 123160135106764) (lf 123160135106764)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 1351139264859291660) (lf 8265006119719660945432) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 13758980235) (lf 7822284278442500816950) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 936845490522816548) (lf 7047028777) (lf 7047028777))) (node (node (lf 113259295359110) (lf 107214866432028) (lf 113259295359110) (lf 113259295359110)) (node (lf 8929061900174174208146) (lf 927843783054671900) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 950352989393338382) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1062952878098710578) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893641) (lf 1008913530995081268) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276715) (lf 9371783745845017919518) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 792711608869699592) (lf 6510288969) (lf 6510288969)) (lf 2080992)) (node (node (lf 125906229469349) (lf 810731499300290584) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 7527091331768779194412) (lf 1614019) (lf 1614019)) (node (lf 1843409) (lf 1062946278478807052) (lf 1843409) (lf 1843409)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8560054940210190172174) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6936768500368374268044) (lf 927828389891653660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 7822338323837052616762) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 855787294433984550) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 1008922871206674460) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990867) (lf 1071972721200316458) (lf 1990867) (lf 1990867)) (node (lf 1040503) (lf 1099008064067895404) (lf 1040503) (lf 1040503))) (node (node (lf 10478164980977407000588) (lf 927848738104918074) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 8264916056523206393896) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 8781415865796572561416) (lf 1810643) (lf 1810643)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 9371720692151699734552) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 7379562419573154644020) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1098981672701820942) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 810737553325326360) (lf 13624500363) (lf 13624500363)) (node (lf 1360147563424301070) (lf 837764092583575580) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 100949364644900102929465414) (lf 8265069192104676802624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307430383788) (lf 8781695107665167712298) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516071190661) (lf 1008898681950724136) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 7084324430306089467934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 129754989428819) (lf 729159) (lf 729159)) (lf 1007723)) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 96114251527134608856891422) (lf 7379535391378320605224) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6510321741) (lf 8707800026287440527368) (lf 6510321741) (lf 6510321741)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 9371765728147973521432) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 9371900851529957670964) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1098975076034707476) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619602099) (lf 1144013269854748700) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 950367282642059272) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 1044949474571255888) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671562903) (lf 837768490630152227) (lf 10671562903) (lf 10671562903)) (node (lf 335897) (lf 7084369466302363254814) (lf 335897) (lf 335897)) (node (lf 1728663) (lf 1098994321514725456) (lf 1728663) (lf 1728663)) (lf 14093884496544902398014)) (node (node (lf 1368227) (lf 954876383787122766) (lf 1368227) (lf 1368227)) (node (lf 21475369022) (lf 9371954888128416448552) (lf 21475369022) (lf 21475369022)) (node (lf 778271) (lf 846766899294666764) (lf 778271) (lf 778271)) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 7822320307239519846454) (lf 1679437) (lf 1679437)) (node (lf 128108541542568) (lf 846774597486788644) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1006739465) (lf 107215269134364) (lf 1006739465) (lf 1006739465)) (node (lf 3557187605) (lf 900825483422728220) (lf 3557187605) (lf 3557187605)) (node (lf 6510223433) (lf 116010289102868) (lf 6510223433) (lf 6510223433)) (node (lf 958579) (lf 936853188714823742) (lf 958579) (lf 958579))) (node (node (lf 10268893321) (lf 864791194952532022) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 7822284265248361283614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 900803493189877784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1098981672567603212) (lf 942183) (lf 942183)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 7084306412609045069848) (lf 2751782921) (lf 2751782921)) (node (lf 6912811079) (lf 7084369478396991160372) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 855780695753605134) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709974640019669132) (lf 774711497837576220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9371900854828492554298) (lf 130306960629957) (lf 130306960629957)) (node (lf 893029) (lf 8707908129171172032550) (lf 893029) (lf 893029))) (node (node (lf 15944596496389) (lf 927848736225869854) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857884217955877012) (lf 6641584558137745408030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 116011228856382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8781695128555888640080) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072873654419468) (lf 954870335869190202) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523358271) (lf 7084360464600666636328) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 1044931879700856840) (lf 1827019) (lf 1827019)) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 7379508360984463310872) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 8265006135112823734324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8781587005880947834894) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263557) (lf 837759151089598488) (lf 1946263557) (lf 1946263557)) (node (lf 105564995944616) (lf 927836086473162780) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644899552838074382) (lf 9371954901322555981888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1040495) (lf 107764757430340) (lf 1040495) (lf 1040495))) (node (node (lf 810731505810817156) (lf 878307491996762156) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421721) (lf 8264916051025648255006) (lf 3691421721) (lf 3691421721)) (node (lf 974943) (lf 134153036005459) (lf 974943) (lf 974943)) (lf 17114816747)) (node (node (lf 15101075615) (lf 918844288233209928) (lf 15101075615) (lf 15101075615)) (node (lf 106115691372703) (lf 9371783751342576058408) (lf 106115691372703) (lf 106115691372703)) (node (lf 761941) (lf 8781713103371979554824) (lf 761941) (lf 761941)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 1053936882281627786) (lf 7600896311467144855576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 7527109351664846848054) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 936852086518841364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253967) (lf 107213658325020) (lf 253967) (lf 253967)) (node (lf 133603213615283) (lf 918834384642424860) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317522370640) (lf 1062977067220303976) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12282159251) (lf 900818886352863267) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 7822239229252087496734) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1630359) (lf 846753704886501384) (lf 1630359) (lf 1630359)) (lf 17114816759)) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575601) (lf 7379508371979579588652) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 846770197829599244) (lf 1826975) (lf 1826975)) (lf 3457325))) (node (node (node (lf 4899020805) (lf 3408249) (lf 4899020805) (lf 4899020805)) (node (lf 103915460059277) (lf 9371873814539030609944) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 7822347328837284118582) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1044938478649671716) (lf 1925227) (lf 1925227))) (node (node (lf 1225023080049508360) (lf 113262784528412) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7852171301) (lf 1008911876090232860) (lf 7852171301) (lf 7852171301)) (node (lf 114912858317001) (lf 950352990869733412) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852433461) (lf 1098982775300456510) (lf 7852433461) (lf 7852433461))) (node (node (lf 972861642219094152) (lf 927848737836482614) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 7822347315643144585246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 7674512142180183867400) (lf 14564368537) (lf 14564368537)) (lf 3260675)) (node (node (lf 8412526040113556504708) (lf 1008889885857382424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 7822257251347178405932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 8707908114877520871436) (lf 1990885) (lf 1990885)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 6715326495137909162008) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 7600923344060025405484) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 7674584203072756809742) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577765) (lf 774706000279355420) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 7600923351756606799930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 103365905530918) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422740499) (lf 139651063988252) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 1144024264971190300) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329751244) (lf 950357389318963242) (lf 123159329751244) (lf 123159329751244)) (node (lf 134706416615604) (lf 1062963873886077008) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10671579283) (lf 1008913531129298998) (lf 10671579283) (lf 10671579283)) (node (lf 105565801365684) (lf 6715389554328785485864) (lf 105565801365684) (lf 105565801365684)) (node (lf 1007709) (lf 6272640657369000624136) (lf 1007709) (lf 1007709)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 6715389545532692463640) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 7084387492795500675124) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 1071953477867782158) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 89620398440472) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 900812289282998300) (lf 4228210703) (lf 4228210703)) (node (lf 8117504253868195217548) (lf 8265042170506912530496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1071953479746830378) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801187861) (lf 878301994170105896) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 7527028273677414498334) (lf 4228309031) (lf 4228309031)) (node (lf 134704470204565) (lf 130856045117550) (lf 134704470204565) (lf 134704470204565)) (lf 1144050111280365750)) (node (node (lf 10551960982613777367054) (lf 918839888039215168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 7084369471799921393704) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 882808890184990728) (lf 1728667) (lf 1728667)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915941000) (lf 6863008534118911098904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 9003083042754686468110) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136196747268) (lf 918817891967852568) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 837768490630152220) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 9371900864724097204300) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 134153036497012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 450601) (lf 7379508364282998194206) (lf 450601) (lf 450601)) (node (lf 1777875) (lf 1044951124778221630) (lf 1777875) (lf 1777875)) (lf 1711434936395595868)) (node (node (lf 15033958558) (lf 927853686511222860) (lf 15033958558) (lf 15033958558)) (node (lf 140200551866527) (lf 8265006128515753967656) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 7010402336126691033100) (lf 15101305045) (lf 15101305045)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 99740291179273090748661770) (lf 7379562420672666271798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860233) (lf 846768000416923684) (lf 860233) (lf 860233))) (node (node (lf 113810124955783) (lf 100066497314844) (lf 113810124955783) (lf 113810124955783)) (node (lf 6863008549520194945170) (lf 864793387331960860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 663631) (lf 950373879980359692) (lf 663631) (lf 663631)) (node (lf 16577896691) (lf 1099009162774216814) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 954862082686738484) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 7600896314765679738910) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385289) (lf 8781280757807751200776) (lf 5973385289) (lf 5973385289)) (lf 17114718399)) (node (node (lf 95119098552453) (lf 711652306021744664) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581233) (lf 6863008545114027376684) (lf 1581233) (lf 1581233)) (node (lf 1585320401457315920) (lf 882802293383659532) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 7822131139562495524888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 8560036925811680657422) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 864777994168942620) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7822320309438543102010) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1071953479478394918) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403111059) (lf 819744752982736926) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 954876376337989660) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 950373881993625642) (lf 696403) (lf 696403)) (node (lf 134705476960436) (lf 1071984267280367720) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 8781397851398063046664) (lf 614427) (lf 614427)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 7527046284777389129752) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 7822257255745224917044) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1044938477173276686) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 774702701744513048) (lf 11476787339) (lf 11476787339)) (node (lf 7449600039) (lf 1144006672784883740) (lf 7449600039) (lf 7449600039)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 1062952877561839658) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190675) (lf 954855485616971816) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 6641602572536254922782) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 116012436914256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 12819095707) (lf 954868679756480547) (lf 12819095707) (lf 12819095707)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 7674701293364533772296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 7181131819) (lf 7600878297068635340824) (lf 7181131819) (lf 7181131819)) (node (lf 128107668906181) (lf 7822347327737772490804) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 103365905383444) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159649513604) (lf 954852741401444376) (lf 112159649513604) (lf 112159649513604)) (node (lf 92484965266054652776169490) (lf 927840484519739420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297806) (lf 116009886015530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017630414) (lf 1044942877501489220) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 2080563207) (lf 819754099167117364) (lf 2080563207) (lf 2080563207)) (node (lf 434201) (lf 8264952079822667284510) (lf 434201) (lf 434201)) (node (lf 1777815) (lf 1062965523690389572) (lf 1777815) (lf 1777815)) (lf 208914994790492)) (node (node (lf 352291) (lf 1144026463994478627) (lf 352291) (lf 352291)) (node (lf 1144019871287689374) (lf 8265060171711282511912) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 794719) (lf 8781289767206029213708) (lf 794719) (lf 794719)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 1351139264859242508) (lf 9371810764144247308312) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 15772278987) (lf 8265006136212335362102) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 1044931881579905060) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113260302033034) (lf 105557411520540) (lf 113260302033034) (lf 113260302033034)) (node (lf 8929061901273685835922) (lf 954865381221548060) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223437) (lf 116010289053710) (lf 6510223437) (lf 6510223437)) (node (lf 16846315699) (lf 1098981675117740082) (lf 16846315699) (lf 16846315699))) (node (node (lf 5972893717) (lf 837769590141796387) (lf 5972893717) (lf 5972893717)) (node (lf 102816351084699) (lf 7379562407478526738462) (lf 102816351084699) (lf 102816351084699)) (node (lf 794713) (lf 846754804398145544) (lf 794713) (lf 794713)) (lf 2080960)) (node (node (lf 99517413499013) (lf 819738698689249304) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 7822239236948668891180) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1071953477733564428) (lf 843877) (lf 843877)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 6641584554839210524696) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 9371900847131911159852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8707628892800135020558) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 954849988058529820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 9371864826031473524794) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 936852087726800934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 1144030862041055260) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 1098994318964588586) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 1099009163579523182) (lf 974951) (lf 974951))) (node (node (lf 1279072873654468628) (lf 954865381221548067) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 69823350956091) (lf 9371720700947792756776) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 103365905285128) (lf 1810635) (lf 1810635)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 6715425574329711493144) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 7674701296663068655630) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 878300893584719896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1360147564766511118) (lf 864785690750451740) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 100948774286038799349235726) (lf 9371873836529263165504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 8781713122063677227050) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 1008913530189774888) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 7379472335485979164702) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 129756533588076) (lf 974937) (lf 974937)) (lf 1007675)) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405495) (lf 7527109343968265453608) (lf 106115691405495) (lf 106115691405495)) (node (lf 794717) (lf 8781587002582412951560) (lf 794717) (lf 794717)) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167022219) (lf 7084387477402337886232) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443769540) (lf 9371954894725486215220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 7010564470111323176980) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912964) (lf 1144003925751349272) (lf 112161729912964) (lf 112161729912964)) (node (lf 100617462112403) (lf 837769590141796380) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412365) (lf 936823494854443016) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 1062963873080770640) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893319) (lf 837768497676632116) (lf 10268893319) (lf 10268893319)) (node (lf 11511056562061215858712) (lf 7379517371482252951582) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1827015) (lf 6124949611188743929864) (lf 1827015) (lf 1827015)) (lf 14093884496544365527102)) (node (node (lf 1400995) (lf 1008919579315667022) (lf 1400995) (lf 1400995)) (node (lf 106115691421873) (lf 6715425585324827770924) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843423) (lf 792724803277864972) (lf 1843423) (lf 1843423)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 7822338305145354944536) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 8265042165009354391606) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 9002812838871671652388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940877) (lf 109964249595932) (lf 5435940877) (lf 5435940877)) (node (lf 7852171315) (lf 918839882200645660) (lf 7852171315) (lf 7852171315)) (node (lf 6510223433) (lf 116011094409236) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 1044939579771912254) (lf 958565) (lf 958565))) (node (node (lf 10268876937) (lf 878307492667850806) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 9371810767442782191646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729113) (lf 8707502788712033533960) (lf 729113) (lf 729113)) (lf 3187075)) (node (node (lf 8412526040113757855906) (lf 918817891967795224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 7379535393577343860780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 7674701295563557027852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 7822176175558769311768) (lf 7046766631) (lf 7046766631)) (node (lf 13893181639) (lf 7379517383576880857140) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 882802293517877262) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 810740295393411100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 9371954898024021098554) (lf 121509793800333) (lf 121509793800333)) (node (lf 893005) (lf 8781695105466144456742) (lf 893005) (lf 893005))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 6715371534432717832222) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762089264516544363790356) (lf 116011631509572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 9003056057440805912656) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 7379508369780556333096) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 1062946278210371592) (lf 2056415) (lf 2056415)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 792726454291169416) (lf 7527082313574408159256) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485861384) (lf 9371810779537410097204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 9002947934765865107470) (lf 1892455) (lf 1892455))) (node (node (lf 3020136461) (lf 878304192119652376) (lf 3020136461) (lf 3020136461)) (node (lf 11879678120) (lf 954857684640038940) (lf 11879678120) (lf 11879678120)) (node (lf 131405666967751) (lf 8265060189303468556360) (lf 131405666967751) (lf 131405666967751)) (node (lf 909391) (lf 114361827197008) (lf 909391) (lf 909391))) (node (node (lf 954846693886673028) (lf 918841537910636588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 450613) (lf 9371720695450234617886) (lf 450613) (lf 450613)) (node (lf 974919) (lf 134154580099188) (lf 974919) (lf 974919)) (lf 17114816699)) (node (node (lf 15101075609) (lf 927851487487967304) (lf 15101075609) (lf 15101075609)) (node (lf 140200686117047) (lf 7379562412976084877352) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 6124958620587021942796) (lf 6241820701) (lf 6241820701)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 8633913990596238000266) (lf 7822257240352062128152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 7600896327959819272246) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1062952876085444628) (lf 1908841) (lf 1908841))) (node (node (lf 5301854223) (lf 94568939094044) (lf 5301854223) (lf 5301854223)) (node (lf 102816619585683) (lf 927841584031383580) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 950352989259120652) (lf 5436465225) (lf 5436465225)) (node (lf 202317522337872) (lf 1071984266475061352) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10671546503) (lf 900818886352986164) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957843482) (lf 8264961087021922041886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023575) (lf 7010393326728413020168) (lf 2023575) (lf 2023575)) (lf 17114816751)) (node (node (lf 88255274378863047984037892) (lf 1144030862041055267) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 7527082324569524437036) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 7674611223571009454092) (lf 1843297) (lf 1843297)) (lf 3359023))) (node (node (node (lf 2751668233) (lf 3424633) (lf 2751668233) (lf 2751668233)) (node (lf 130304812884139) (lf 8265096191712208519192) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 8265096208204882935862) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255283307) (lf 1062952877159186468) (lf 8255283307) (lf 8255283307))) (node (node (lf 149538950201356) (lf 116559171977244) (lf 149538950201356) (lf 149538950201356)) (node (lf 7852171285) (lf 1144019866924613660) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573325) (lf 950352991003951142) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852433461) (lf 936856487249707076) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 954863182198259747) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 8265096195010743402526) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101272265) (lf 792723703497785352) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 1368103) (lf 1143997876691763224) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8264979109117012951084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8781695091172493295628) (lf 1876163) (lf 1876163)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p37029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c195844f1b6211fc1c38305060636e47eb8d7c889f18bc2274ffd83b20ca43288233041d3ee66d482731b2607646d78ffd1b1a0a9c800432f9b5209cc6c9867d03b215342af86ed02fa043418182ed1e4e0d8c1978fb88657055419583ca9f6707647d950019f3a35ca7d7c6390e0d3e9e39586de8cfb19f46d44f9d8ca208cc7e4467da002364c7ce8d8d1f4e01b433e81d919b233747d78daf055236dc32b82131f920cb419782bb0d9613242b085eb0ee53ebe1458db51f3a36347d3806d03b20ca410682130466195c6d986d31b6d3e9e7ce8d8d0cfa40046c98d73054e0aac6d78db70cae3eba7ced0011b263ff47ce83db1f4d1f2612187c8a00f02c42628ff381d23fae03585609f670434185838a8f930f74161467d8cfa35841448da88cfb19f46da828b1b5119f68008d93013e07cc6c18039017219f4301826303b2072c34c8623053a3ecc1ac836304a236bc3ec88790f92077c15382a1042a35cc7e48d8c9f67098c8008d9303e602e434c829d1fd6182c30181d905da0bbc18283851b723fcc6d782a7054235cc6c68fc904663eca7f9c3291b1a0a8c7d38d729fd707cc6c18623013e00e433e81cb021a35f417d81e30f8a0f8444387d704a20d641c382d71fd636341508ff2a00b06cc1e550038b8e14b2800c2731b51113e22786729fff02bc12e4ffd854236ba7fdc21505853fe62d78f29091e03527fbc84f1021124624884a30b5d3fd6025813c893f127c2d74ff39b5e0f3415287671b6d3fc6211802a9fdf027c0634fed8c0a17f433a43f987d2146c1fc4feb83b2180c305821300360bba7f4c57b0ac13f9e029852702853d9e0298f669fcb1a143564fe3831e06340154fe180da084a7efc60b0d911dd63ba800c83e707cc6cd4fdd831a0dda168c1cd064a0b427edc6370d593f6634985ae882f0fb425084169faf0fa4312851b07f53f5624e848d0b5d1f9e44387e69fa71d9c1e64fd18b5212aa7e7c5cb0a613f361f684169f9701cc2b04fc980da08427e3c4c90ac11f4644387d090cb074c02a863d03f51f5632586748ef71dec3ea47858bee1e144324fc587de01bc264865508553ebe3b386c89f5b1aac7cdc6870d1216ba6d2c6850d91082e30a802b0416185401587250eef058c19c44af83a618ec37581fd00260baa186c6eb0e0d07ce0e98faf061a35f425782f105ea0bfc0f98da51b5236e4115863b1b1a07f4009838b06c63e6a257cfaf03a61ddc11581f3095e07e400782110ca236cc6d4830f1f593ec611581d31f8a07e42fc85fb1f613f1600780110422180c12e41f39f5e3e8c6d881d303ee07cc0fa4fc38ca219d27e0c68b04b93e6e7cd8dae9f7f04141674f9b85423e6c6c947779f5e36343bb8fbf1b26074c6d78f9b855e0ab47cd4fbf8eee3ee66d782a11b191dde3bb8db91f7236a46da863b1f5e074c18781fd0022013402a8d611b6212a423f8bdf04d2364c1b282589f7336343bb8db90c763ebc7dc4fb587da015431e84128f4b0fb402a863d08291dde6c68fb50eee3eca3c0c1290f021e923bbcfaf0eee36940e9863103ee0c046d44fbd910e1f5a7ddc68b0d591abe34586ae8eef07341868d7d1f5e0414371832505a61f9c3bb880d1f6a3e8c6d883e90c4a00fc28d83f90e5610b433c8db29f731ab4342868b1b6e0a946c94fb78b9612927dac2391f671cac6d94fb18422006412e430d9f620c346d44fb180a23ebc0e981fd095f18c431d8fad1b6512a6257859709513ebe1418da89f5b1cac6dc4fab88da12aa7d4c58308bd3e9e0d981c08f27213c3c94fa58f22203e43c880e87171bac17641f380a235f40268d61005a00441f481d30bf6185c31b863b03e636d46dc847f0a360fec40687770fae09746c981cf0d02027c134825106b20e2c6d44fa383a6015431e81f89f4321e43e44f9f8d2a02d412f4f9d854635ca430c77b10c217da7cdcd731b6e3e6605786b58d220972358c6b10bf61ad27cbc7951f2b226c3dc4f938c963cd27c8c62f0ce503c62a287bd11022112077c0ef003203c27c7c6eb06121c2a7c6c35106860d4c50c4f8b868e0d545244f8989d6199c78d4f87848a08fc31886729f0b02d42d74f838dd63e0631687049eff02c42d74f7d815e1a2c1304f7b8d0a1b427bcc883103321c440c467b8cce2d1a33cc67b0bf219e27bbc5d70a2215e42b04f758bae13fc23484cc889f113c22085609ee71a443654f718d2609727b7c68f0d8d3db63a187410c293dae79c81b71ed3062401544618842108c109445b88c2152c22d4f6787da149c31c84168d1f1a3c34685ae9ecb11bc2d7868d09a53d8e2c1817c9ec3214c7afc88f106d3d760c480b69eb7065441c88810f613d662dc81950bc23d5e3d78f55911e214a7a9c47109a520c60e981d504851e1e3c388309ea306fc5474f4f8ece3d227a6c13902f93d2e2ec841f08d213f42664f498bae140420f84d09e8f107c2eb850109993d1639f86ef05d93d0e6c4821f1b391b3e34882608d9b1b3c30186cc9e8317540c28739034a3cfe3aa8f3d8f82216c4514f3b83060d721bac6950b5d0dce1ba85ad06e53ce60ad8187036d3cde36180ec9e6b18b43394f3389e6030407f4f318dae1b547864f2f8b9e15942d985e29e5b05440d14f2b8b9e13ec2b885e69e53029c05585ae9e4f04341754f258396077a791c04b019d) (ReplayFast.packedGroup 6 0x37483683d4972340e44004b8d9716360c5c28b970f5e2e1c2eb87230bda17ac0ac82c51d7e346427384f90ac22e4420f8b8c972b1cfc1e2818b1f32436a5c2c7af0e2a2e540df81bd153a285458d814903022e145c48739208b0eac79f4b858f5e2e5454e81bd163606040df8a1502921c545c38731069e2e1416a90d91e7f174c79f502d8e2a174c1cb873920261d527e7c7ff07a92e5654e8b8b172a2e142e28d830e2a1ebc0dd8b1b073e40b437986f9172604e48634d8386a628523e0c5d301ba06943e0885b1146420a5cac34b17151ebe3b983e50f5d2e3e2b785cf0b72178c428889b11324352492c73121ad1ebe54e8b950b6e15bc2e785e310a6223c4468925171242fc5c287370f5e060c83a81970a8e40843a681170de61be418f8b931f4614c42e59044924b1dcc5c38b8f172e0efc39185db124a1cfc3b48d83170a0b5485e4d83953a2e1c3b983bf172a15bc2e785b70bc6214c44787af0e46249486b85912112065c50a8117024e05645c985110afa360c0be4b8f972a15bc2e78a9d0b72178c429888f0f5e1cc486b8b8521be2e240c19021032e066437986f9022e0c7c5c980c11f4614447e78b8ea1bf2e1c5ca873121ae2e142b78715212e0b5486c50b78a1e048485b50dd827604cc01550db8bba05840c581b6a1b30e3c1b98b87124a0ecc58d85dd02c2062c1bb81b7015e3dc286bc6fb204143561d48754a1a7199c21e50d183064222867c55d0ab60cd2866c34f1709432e0608194a19311a42d75051970e0d4c8088a1490b30e4c8288858a18f14442be831f1f4614ba84bc5cf0b6e1cc484b50c58b7a42b2861c5790b022e4c85a8a148667223c43e43318662157c19950c18f6a216c44a50ad8e621c5428785690df242b285fc7370df61d2a846d08d0e593cfe79f81a2a17b0cd4199865702c6084285dc5990b360dda85cc50f216f1be429050b58b8a15dc37c905aa027404c1ea50b385aa0f1480850b18afa41c2857c3c5209142b62908837107a223c42d887d113a2254396875321571b4c3a350a99ebe21f2810c5cf0ade16dc81050a5911e1fd2420c89b10821512851c71d0e421852821c591208520264058808a1432284417c871105d2e1e5c38a9d2146429458d8181213e4282853c69f01821212852c1b906922852851cb8706862e2a850cb9520fa1dac5cb507d8baa0ec483e509f830217542b785b90bc6214444d87b9213b0eb4796509b8ade16e42f150998b9e1c6439c83a5212f1d5482685e2a0eb060c39b874d0e96065c34f90749f333e641bc5075822e1bcc37c9074a12b0b2479d452d827214b2849c5d3076640fa848c5150b5d423e794802aa11b14fc21e508b8e62410a844c11f032d421e31881f6a0fb1cc483e8f2ca10b15b427b85e0a1071af43ac50418b724102840c6bd0dbd400e2889002a0ff41040a4885d03461f0e40587c28f5322043d4507d9e7a410a83ad075171d404e8098898a0a7414c3dc507b8e7a1cec30a50798a2a1cec3785051a0a20f5283bc2ab1d8941d68388b92a0e7176c39f83c70ed141c628885cb0a5941be288852c8a530ff4294506d900e406c0d2506b8c561ab2834c5110a51419e42d885885cf043417350658306065a831c1810292402c0d1409d8846158204dc09b001e0272830c5d501ba069a82fc6b70dbd360e2ed83391b72360a82ec1850baa0e9c0d1505b8242408e2879022a0b30b541b950578e6e1d2a82ac2d506ed40962e99024a0a7226c42850258bc6214444d87b911324092813c5c5204d414642d8806a09f40ac41b504d90a2412e44d8898a0930b5419a504781ea0652822c69f171d410e2e9871b07621d52813c39f204d40ce81987b4a08315c42f1503f8d7a1d5a81ec7370baa054416483a306ba1fd444787bb034540ee20f845ea073223c4465037912220e42905035907a40ce42d88950e9540c641b888f102920e64408838a05f143c2b285211ec23cba816c5d30e6240343aa888d2057223c44e5029906e223c3d350278ba61cc4806888d111e1eec44e90258346150c3aa50238a4220e444087b1032d40863a585e31eab3d54446501f85aa0e3280ec6f30e95406e42d87c0a0330e3c0d15017911e1eba80ac0770201221642c885b1109404e44d87fea0230564807c72306694036398874aa017065c804c7b911361eb20efc04103bd40062e583fd0a553f862388f469f7302a435a4db98cb619642b04db58c16183c08982ec9b63183c3018d8380ce08423d5c85b0f5535f605480cc9ac31f9c3e24cdd8c72149c38748118c5619d23f6c62d0ce91f5e0e582cf000a078a3e4c68b01520a0412f427384e6366a33ec6511fc112462488294879b195c36440d7816616ba069c0d30022035a139c3e704e60b02197c68b04b50cae31583298ca208cc33a427383e6360c0e582630cfa059c6d4827305160a246c98db51ac2188c3408039013e0cac6d9822503be1f143e3888711121f5c3f6825106b20ca46d783a107260d5c17d82fd1afa3ecc6dc43299b5209cc6c982891ac2027c13181f31b06072c1458db50d0200e4311832b1b6608940ef87c5110e1f5c128835907ae1b4c6db8767079a0ca43e4432b865e36a41398d93051235840f98d8300720a2c6da86230cfa098c0e58cd919ba3ee41b183d71ffa363410b81df0f9a213c15288111b6e)) (q (ReplayFast.packedGroup 6 0x173c84d432f83ae0cba425c3511f1507460e88fbe909315f47a6480b83763d420d2c5d50349179e2e785e685a7074416942cf83a20b3a128c1cf04a10fde1f483f687f70fa41fd41e38396078a25bc5d1096d148628785208a3b143c28e45e58b9e17923aac5d30ea906a62ea81a8834317540d041a78baa069a3abc5d30ead1d4e2e987528eb7174c3ad44bd8ba212f225dc5d1097512d62e884b48973174425c41e1839607820eec1cb03b91fe640587f88b27216c2c9479d90b61e723dac85b0f69206e42d881a8ef321e43bc47c791121f1a412c87110491f7643887dc8f3721c43cd481d91022072422c88110fd210e44788429043223c41047db911e1f6a372c89b0dc9204e44d88448fe7226c3f947df91361f7a3fec7fd10251e2e427878a8fdf219c3f747a390ce1e8a2fbc8870bed1dd644387748dcb21dc37245f790be17da423c8630bed164e4268592908b21242c948439096164a2a2c8470a89207642285448f07210c2a24467903a119a006c78300191df63be800c8ef31de400651478e2a411639c81852089081632181cd839a0812842c5cf210945163168706a28705440d1c5d5034545062b885e18b9e1782294c57b0b9614a23acc5d30eb10b9e0ec82e69faf00fc7eb467d83aa19f27ffc1d71ffd3f260ea8fc89f73075c7dc4f7d83ae3df27c7c63b1f1d0e2e0ec838a895f0c24257446183aa118289fc6571ee53dc60eb8f709ea717647a94f4583b23d12367c1d70d9d07f60e981fc83f7074c0fd440f87da103a20ac3ed08291bc628a86f0822b145c08a41f783a607da0fcc1d303f107d60e981f484270754109425983ae0962108c1d50421083e0ea820e841b075410645318a2214c2295c5110a5514be288852e88e70fc4239441187da104289ec0a71e45104e1f68412899b1764266442b87de10aa130c1d704c1096e0eb825a84bf075c12f425d83ae0972267c5d9099d132e2ec84ca89a3176426844d38bb2134a3b4c5db0ed10bb60ec82ec85df076417742eb83b20baa174c1d905d13c9e0ec8f26a1b70f0c86d50798e3a41e23e4c1d70f913e760ea8f9c9f3f075c7cf4fb184e23ec279cc5dd1e7106de2ee81b6a27706842c784b6a27311a425551378086025289ac62d0e0a181433a51338bb2107c2b05131875e425a897c3c302c20cd2896c463017212aa895c2d517e944a628d8d28a24f1a6425450378dfe40da892c65f08ad448e2e290648f4f20543d381710a8213e421e51218dfe43aa88fc18120f9447644a882790b6209a81bc50f0b8a40da88cc83d112919de3188676a1ef01dc08150378e96049c81b50418b9e4102861c10f14560d543d750b78aee171485b410f821e40062c08772821f1dbc2ed87af0ee619a48008389058a346476091190cf217242818ebf0376139c603841f1eea11a4265875f0ec616bc2b0810f015a0642800c773058a430c60485110b8e43dc88c90010a520ff40bb85032237116c22c862d0c9e19d288ccc050d62034c34f80c11bd943de3d78669180619e427c90f6a1871dcc0dd8b3503021ebc3b785690df243ac86147b991361ee483a50eb8b8a43aa2f1c5cf0bc5445e0c0907497171cdc810489982922e2a446c3b31e7d20de38a87310ba6143c2b486f90e5a21ec43e889b111e226441b888d0ea614743a386bb07e61a6434f8c07180a445623491138b9213fc252511190fa1cb2887c5d50292068a886c4f50dbd421e0e99086a2170e4c1ea5109822e41ba40bc881102d1ede40587b6a20f226c2e988990ea91fa643c87e8a20b2144880c89b113240fe39c83a92057174c81f47f58e36440486a902b0fe9440e0c183ab204b409429c85371e7d440639c83a5212943fe28b85609ed3061c7b450fd8bbe071a86ac7390ba6435228fc50f0a3d2e3e38a8739171d43ee0608198a1f3405c40050f78bda3b5287ac8690dbd43ce080881711021e62878c41b087943be4148794a197170c86550238b7e408a876c1d3062d43ae0939022a1d3049c0cb509d862e427418c42f985f2065a873c7eb0eff0034427877ea1cb16e40c0907f8baa41fa871c18f0d6b075c35a50198baa4062870c18f08da16ba80cc7110a86406419a50df81822fb286cc117032d433616a83169e5b17541d88f2ca18f143c08b8520a1870d1c5ed90bda1662fa284ec05103f1420e38887190ac205645f450758baa427241ec85b10791e7e405879e9053226c414506d8c961b1a82ec04301993d0e2e987151e853f060eb8fc0a0a31e640804f438d7a1b7c3ac8e85a09621a2705c5910b0e065a6c1c50f0ad2049c37e85bf0a4114a62888528972f030426d80fe972b1444800466d8cda15cc041841b09c210f25c6c04f01992e2636f886f90e221ba5c3ce851c160aac7474b85868e1eba58dc723172a41ca54ece8b04523d0a50ac8a10fc721c43f147af8f5e2e1c0df81bd153a285458d814903022e145c485c5218641725c5c7370e2a41125c2c7af170e06fc50a8b8506fe43325c3ca9d17162e3458d8181170e2e241ca8f98972704840cb4b87971a2c6c5c58b850f5e2e1c1c682d51b0617a45c99051172d2e4e3d7818121860d4c8138a150de61be45c9852d8a2214b26c1c181071e3e62199c33311192e365c587af0376360a5c2c7af170a2e5c3b58b8ca0bb41743dc889b0f5a222c83a4f998baa) (q (ReplayFast.packedGroup 6 0x30527bcc56b0aca28ca3e7c7fd0f9d302e36286c30c2930260c081a2980f10e47bc872c980b10ac2b04c0382a245a25fac88b0e8d2f6e28e8ab7a1521cb249ec737102524ee38488898dfe049c73048878f5a3e544148837a41e06823d3c0dd0349043e3b78773106e171c3d38ab70b02175c49d893d0bda46fc0878bdb1112300c27c8667110e14ac09c838d1e0a2fa63168f35166b181438348878ee624f449d87a70bae160441b85c70bda46fc55b810f1112300c2b9866709f22f6c37981bb166a03741f98639245e221c1c687070c0a3cd478248898a22024c5ca83fd111204dc22c845b019a1084338907b1e512f6e3b985c70f4e160483785290272300c5ed838d09f21bec78548878f4e1dcc55b81bb166a06043de88910342454c0a890bd17e91fe61ae87f9112d20de6048837022e1dcc3d38ab703762cd40c085690df2408a41bc7a70ee62adc0dd8b35030230242b4912117b61be428790c30b8a175484180770126300c27c8667233e20dc8db87bd105a224460583f522a630145fa921d21661cb45f4887b02a221044438419205e13fc603508398121e9c3b985810bae05f490a81470aaa420c2f686f90ad21e9c3b98ab70b8a06ec59a818101ba06843dd87bd1ebe211428e872d07e6455291fcf570bc548f63748706a477029406652398e7e1da291bc64f1e6948d620f84caa2eb405c81c9174a467172c838852b0de60fcc8a452318b1a1212917c845102e45228f7c69f23de1202916c181032d48ae83385e4a453119440952278b5612aa912c04f244718e420a5183a3061482910c4150c6a12aa90fc06d0425221e20d8886a05f150420d81a1180e0364817521d8f4e1c5438c90bd1815486e34c86e0a4331a64256521785c21bc290ac54b0aba05f28cfc817108a467a387c0dd08361c3a909c63d1f99484618a8f83063d483e2a084b6a41b0fcc22e520b874606148a152098d76481e25d84b90a8248162c781a0a407107c283520180ce09028d8c0812361477e0c091de89070fcc24151ff8c961b2a8a6c081229947f60278412a3f71bbc79351f9a2321d1a8fbc4b521421d4a8d9c14901be05c43d491b2a3eb106c06f91f3236540a68148520a3e7205c21e51f1890a47be2c6874681fb037407e51ed82c21c8c1e48334a3d715d4379853107e61cac21f51e98b5212b28f3c049012d479605c84aca3c71c8c1e487688f4f1e9c8f0c5ed0391477e06e81a0a3bb121441287b2a2d306148b451db80c6025a8ecc731239f1c548e7488781be221a8ebc09723ab006c09e51d3905e1efa04ec06b0139431e37990c6a3a31cc43a951cf8d761d4a8e6c049008612a25c6c4a5014a2e328e5c04b019947262358614a38f1c7c16c86f0a38b16343a9512587e64492821c091080a1162796cf952096410c79651a183161d0e16a90db06ee0dcc3a18ffea3331cc4895c7150ea528ae06e83b3034e3cf43aa47a78392175c5158ab7038246fc2e4912b1806020427c91990f4e302428885790ede0d248d047a78cce15d409090b71ebe1e9a8e1c18b036d47060228096a37f301427991bea25715fc55b85d7145617243b7912b181214444448b950a520ff402580cd004211b4794813d094a1cf438186aca257048485b8349069e20fc5f48bdb0f6e05841e48723224644ac19a51bf956e301406986b101821a7c6fc51bd804204f28d0cbe90e46226c8d051bb8086129a8dcc6050e0946de21f9031a06214728b7c15d22dd46d641484ba8d6b02bc35a51b38f7a20b4443514d8cce10fc21e83f30a8214fc0b8872d022e45328d8c5710cce10fc21e85410a7e05c428d872ca35f1a6436e51ad8e7240aa884c6f3221146ae34784c708e546a60708e3ca34f11b425351a58e2a425a8d1c41b096d46867a08096a33f1be4846c6672119467629f872ca337153c0db51998582366a8cbc6330d5946561f9851ca32711ac2d7488f82c6223a8c8d01b034d461e8c388349eb717140908f5b216d463e0a48181034146367ca88510bc5462e2d986f91e5e3d8428e51898b72178c0c08851230f3e540d05185a01206828c1cf5f10a6178a8c0c4bb21421d5a8bfc8530bc145f625a86db0f0f1e1c439517b8836434a8bcc15b005545de38a9158a2eb382c3a551738d3e1b728b8c8910e9545be16b8114a2db18e4209516b88d2132a387c6bf09751c2638785fd0e1145a639c83a31e7d459e2c784b6a2cb187479251638b661be42f08f610a41458634786caa2bf1dfc423515d84e607cc18b515ba036228c8acc6bd0eb1455e3178412a2ab197c333845b1805454e2e29056a2a315dc09090b7205340a40b84777840e1dda8a7c0a901a945268a4872c911b1c54398888ca29b1bcc298514b80aa18f40fe51498a7e10e28a0c8510bcd44ee23284b490bf405c42f509b8cbe091a84cc5b92281422616a8330a0c716343a6505b80a6104a817c46909993efe35e83af0eb13e2e23186990955122624485ae9ed71cc48494f6588da00aa7acc41f08ad3d4608b90709e9b1bcc3a34f41808a0124295489b82c622660348560911f057401548898b960ff429484a9094e18cc23586ac910f174489d48818baa418a43fc5bf20b521e62ee8f6a90ef173c7ac4871830a2262433c5b3205d218e2b7909890bf1714844485b8bb23d92427c3ab1e81077e31481de909b) (ReplayFast.packedGroup 6 0xc7c08682ee9bab4c7c9868ddd04ce3752986c26926194c7e6f98e7f04ca3aba98ec011004204fa98dc00f003604fa98cc97112e6428a98bc1ad015a03a206ac025002e035298ac01d003e428a989c63703f1437e86f8ab2a6231e7c42e41038182040a987c63b03ed4c361358e68a6173ca48e553099eae06628bfd01722fd4c1e348825aa60b021c0154221844239920fac23703e94c0e0c0922d0f721eb273bc0210285396679492cf0199392672c8e7705fe392272cc2fd05f63962980c04b0285487e32b921e833b02fc5ff4193832616240ce52fb897216142f0415b8aba056c0af92fb09994bfe2da85e0a5fb039c97dc0e500554be602792f7814a033a97ac0a9019d4bce0288530a5e3014402a852aa5df181c30686caa5db180400a8613027a1c1c83752818bf61b2a796c2130e42195c3b443b182a21c642b783b125023cb42f152eb90de1b72945d28b10a54ba60ec81d706e6255a973c58d09694b962bc85c725ba1bac79392dea5c718cc38352dba0d24b6c83752e18316070a96fc7070c7214aa96ed06f20d2043496dc05302794b662cc859b06f14b5e6dc8212a5ab14245ca8506a5a73ce496981b710f216ac21384cca5a715740af84cd08e200aa268c4d1099e15742d581b6972b15ec5ca52d18f9e0782967c04b009e14aa8fdc37923f60dca944c04d25114b3605280eca59716a425252c98772062c1bb52c78a9e157422e52c58c7211728c1c5b323054b0e3e783f6a07b061481e4be1817a2f82960c4c10a0d4afe02180cea57b119425c52bb81ba03fa95cc18d05d54ade37782eaa2f3057c8bc4a718ad215cc53852b58296052454552b38e321c5457252b19efa0a52957c6990e994ab60c0910ea5571a7c39b874ca5531bec5c552a78b2622528d9c41b236540d62de86f9206a1482952c73d0ed14a8e7d08790a5431a943a6529f852a3df414f529d8df61be4629529b9cd63a8c1328de4a533099c76152978212059294ac051252718ec0fe52918cce3d0a229c56f08a546ce04091b2a51f41342f044538ad215dc53f444588a611142b0528d8c9e19342b0528b90421212883d1070bc14a2631b829103f94a1e88c900ca50b0aec7b8528386ee3dc41b94fc185023f02940c5890b0e3cfa93fc2bb053d49ee12a8614a4ef060c2e28198a4d313ec2f252658b7221347ab922ca36349a422b51a1876e0dfc16a90baa0c305448305107a20e21428c3c7b50fed05167b08d82828305140098140a18b13c406088769eb71944109488d8292060444646e5821e1b947ad8a31037a2cec0a4876b24a6305a856d15320721eea7bcc0dd109d3d6e08791b10dca3de42df81bd1eb6280c2ea81810ed628d42b490ad2242045c51281bd14060f941f383df218a28a48a8c3ab1d75431616a926506e60c6418a80b324ed3d6e08791b10dca06f40908f5b0ba7174c86250a78ba604842df90aca08f05240c0856b024216fc8148521106a20fc7ca87b7208e06827adc10f1eb61dac59f4f79837a3de45138a03030241f43b58a34a12f40e43a54f79837a3d6c1a48b309eb705240c08f5b216e454407a918697c3030405d83f70ffa0032459c04d01992186057802a8ea7022c015446790c2119a372cf792362043c86186e51462305459d85c50bc62144429885d0fe6405c3cf84fb0ea60ef40b0834f17c220345fe81831716448c39b872911661c8c60b83a9212d22ce19a82c706c20d740b682a7020122c63c2807900191d4e518834917dd1b9608786e50ea628cc59e8121216e0d3c41f8be3101a1edc8918bfe8ea7043c797885110a62154825884520723d7c2df927b1162280c37c8d830ea6454c5128a3514520dfc58d480d877a0dfc8d046e58dca1cd69398a328dcb3cbc42a884510a640e47af882110a2412c2df850f24fa22bc4598a03144e1be48c587531b061c648a98521146a289439684fb145204941e0873f06fe199c331866103160ddc16386e50b1a1ccc39a85f7101a429a372c7470dca1a7c34d8846a4fb3cbc429927b9ebe42da853d0a707ed49e62608508a4ef18ec382860b04b949d63dc8850a1c70b5439f921d0e460dcc87187689fb71a2c7ed527386922fc2938c3b3204949be8918f57208149b6054825c9e5b3cb4428526b80ce44da606c4f109ee3032934c0491f99499e1f885aea4cb0edc16a837706320c543a092638c761c12927d24f0bc549860418100a4bf147492ec3f3094d496e42e879f020149662d985e0a4af1afc25c51b1821e46c44f581bd150e49543b58ac2a4ab0524929c731240b1c5451551b1958227ac9028f79157e2ae42d984f50bc2215442288170f5246c2928c0dd020144c638d9130a36313ec8d85061875a4182927c3a3030a21447ca9142a49b1a5405a825ca49705b46d150498a9e15341db9048a4930e9c0d25247809a07f2922c08b012200aa921c66f0ce21852902cabf240a27aa423c8471fee0fda902d2051581490633883ff08ad487616a920f8e7e0dda3a9c7310e2a1d1c39686d30ea54816797885d0f3e214c81c84fb22d216f40878f7907ca1db437c916302da237c0e18b1b156a1cdc3a3869f02022aec06c80e11e962af28dfc0df240a12e28b4c349156545562c78484a187067c0e150bd81be0682854c185074e443a841c69f157540be0fc800f04213de67bc8a310ae2)))) (q (q (ReplayFast.packedGroup 6 0x52360f2927e844319a411051578896455aa45c10d06ed42e62b490b8a913043419a54878e6e47e2a42c6350d121aaaa41c33f14a9520631b81faa8ff1a2c355547d8d160982a3dca1f068e2942a3cc54d0a9e0cd2a3bc6e90e8951d62fd860b0e0d12de06f84b6a8e7516497154718dd21d142fd923ca8df018c04a546d8bf6182c382546b8e6e1cc45de54698c760a149bd5467869231faa23d44714860d34510546586620ce40ae82eca8470904a1182469f9b18e40278fcca8c75164a215461829242f25fac737127a2fd2a2fc5490b5d5176375942aa8b718cc31a8530a8b317f430586aa927b175449e5457a07a2eeaa2ac42308bd514e26b92fea8a318dc0fe544f84a60de2a26c6990535512e31d81faa8930ecc1d38c9ea88f0d3c1aa8ba0a88b3e5483054438c661c12a20c42709a550fe2ec841f1fd148069008246a87b020462d543b9eaa415aa1cc6f90df6308a883c3a9220d50de39b92a0a86b07bc14f5433a7360794900d201012d50c61148100a35b0eac8d6520388ba480c22d542f81b2134aa16c067013150ae31d8706a54b18cc99a92a50d5550a62ed873f1f0a0de2a13c08123d550963199324a847019c1095421a47a1c1c1708376a1ab412c86a541f83a60c52a0ec65f08b5506e125835ea83306149ee54178d7e4af43c386dca82b13cc35f92bd0f0e45ca95ec6bf25792e465c883d4a827003c00880e8a82315fc280903aa81f17b477a540d822e502e379831e9db717b476d52318e9a161e2c39230a8131c942128f76a80f490c3a9c57f0a02107c22b845f00921d4aa02c6fb28071a7c3a45401a056164488753ff8bda3afa9fec5ed1e0d209e7ca904b034a1644815448789e6030c35184870dc2209c439433386661d1a9fdc6fb0df230ea9fcc1e5047d4fde77c8eaf06b63bb29fac3ef0a261582282c4270a094fce16d811582a604529f8c1d903aa0cda9f7c5530a2a0bb419b53ed9d7a3b1c28d8e4e80eb108c03a53eb8c5e3f329f4c8ff120200aa9f3c8e911ce00aa113c667044d40c62b985c107ea1be48188438927b061449e51f98ad247e29f2c31f062a1bac17753e3921e244401553e19d0a1b729efc7150e721aec8fb517d8d3e199c2758465083645f29b0c1d526c14c663919318a557170495550fb8b8643ea9eec39b1f313efe38d8fbea6830bfc9a0532b878a4caa821c57b2085462e2b2918aa43b0f1490e522d8b7248b2813c181204d21fe31c887ea4d708c49354f5d88e23d720fac04703e929c62bb8a70a7b702bc12c41df8396077a9ecc6ed0c16181436586ef0ed14e562bc9394a52b0c4c94a53d78e720e5c81553d585ba41e2180c2c706c2092414d830105314eb62b4903686bb0d743fb90a5203622749d653d3a10a13d442b93d190de1b829ccc2d503da07ac9cc4fe98a223fa29e7c4dd083612d29e6c4c30d9546ae2d780b1235542be39190aea79705640498848a79301a4221842aa7174e2c18f53a789e2121c9d39258a06f44842c89036a78f020408053c59e2a0bf473f53c38c0e17fc33a50358aca40d29e0c69f0d4224fa9dfc89d20724032889c3ed07e2444a9dec5790b8e41a29ddc3ed0c2217fc2be852b20d204e438353b9a2321d229dbc7450b5d47e637c91f8926f24dc9d7c093275d393672482f31c994ed636484d2a76708dc0fc53b18cce23129d7c3ed07de160c22e53ad830a1d561d587552757150c0d15325a64a0a5a9d4c5db0a260fbc9cfc723273d4e9e4128856a74b160c22c421b8436367473782191d154e8e11c909ca74308e49be539f82b215829cec16106714e6e0f282bb048d4e66198820704123f8c7b68376a72f0e0c0f28316a3f316f48fc8520a2e713cc8b953958b8e14aa9c9c0bf01822ce243fc52708291d3e2b5887e8e931d242c3874ea7231a8436e51638ade458a9c7c5870b2241fa9c6c31f0c664e2e18a86eb0e09105e0278635082d4e2637c8bc4a05f19441158631205d4e1e0ec81d706f53f060548fc0a70b1a5c30a538380ce0252989c04d26254e069b981e0a6ff02a412c537d8c624dee02681f8a6f3061488753778c6208ec9bac04703f14dce3c587cca6e303240154d61859e35840f1536f8cae083a9b6c06d04194dae1d98c8ca0ab16842cf9054a6d3019c108536780ce4d963288210a6c74d8c59683ad17614d8e1d983af163d300e38d8c02a6c3084400f8614a04b1cc481251038b8a1cdc881535f874e0ea45bb535d8462019c9adc65704214d6602e81cca6af176c2eb876ca6ab0f4c0e3535386b20f3a9a8c6a70c2941b62ec85db0d2241b21e7c3df079d4d3e05786ce87a30f7c1e8534d830216e40ca534b8ade179a92cc56524b14d2603180eaa68f17642ed86cca68b195c7e45343807207729a0c2fb1d013c960198f24a67f01cc03684cca67b1a2c13b8ffea67700e479253398d821d5a99bc6eb05d54bde02192f6a66b1a143554f5d81ca3d72999c4510c5e012420a53318ada13742f0532f8ada179a996c06d1e594cae1c1921ca65315cc333922ea64f3794735826b1d854c9612d826101520a7a991c66711ed4c864c38347126d4c7e13082949b1315bc6c485e6a5d721bc42b4d89a5d6215a6bfc42d0ce52e7e00a80230199089e3348aa68443199c5cf421b8442089c10d8d88844308846bf4e939d523ba41508e92a61b) (ReplayFast.packedGroup 6 0x43dab04c6550d95581e33386daac0b12b425484690a11580e28a870a822b0b7c08a541f83b2507ab00c0891ec557fe23484ceabfb3d543a655fba652319aafcc517005557de2d9851cabeb145c28a82eeabe71cdcaf8c6a10e9957be03b817ca1931764864483789ca037c4148f950b22163441b55ed881214aa904c0df24110ade06e83b30d7a0ada10dc09b0cf2086aaf5cb951f6614a2af4c3e7048d57860f28296a37f578427291bea40f037c903557f87e655faaf3c0812119579623484fd2bb212ac35b91aeabc7037435f9206abc3150425d55df81ba4f1aaeec6a10dc142ae855872cabb71be4396507f874e41fa924c1852491576623484fd2469575ea228850abab13942da85e110a23e5441495d2a32b465425450918c2a3db484855d388ca037c41b55d18f7e3e54417885125f5492606e9248a7a7101c254534d8cce4f4a91fc5b9247e4d3255bcab70a41573e10a8356a11f15540ab908eab9b0cfc63555cb884a15820a2c1451e5d57269468674ab03560442842ff8e5a0bfc0cb55c782421482ae2c3a718b1570e1d390e4ab830054013813cab7f05b421f55bda0de14c42bd8fb4ab77102429855b9ab7228741a68a3aab730d3c1aa8b9cab6f0d245d355b58066188c0f055b3821a01440a1487f80a621faad8c34b2b5f0d4c4f655ad86860d4c4f755ab8d6e4436333910ca2db14ac8b6906eab530d2c1a88353142d4fce09793f2ab4f045c43b55a586860d2c56255a38b0604dc02b55a1a1b241baacfc1d903aa0ceaaced2eb0dbd566e3799002ab3307bc14a4075840e01d2acbc6690dbd56566058768ab2707640eb8372ab23045c8915275a4ea54f2ac7c3b30349563639183c524720cec89f837cab1702e40cd55898c6a18cc8345587868e2ecaac2c04b027d560e41987c30341560641492bcaaff1a64252557da1821d32abdc3b31951120e2328482aaf3180c3565577908a1cb28bbd0a30ac1413e8bb904f217155d63508f14aae7419caa44feb80de3faaab8d08b212e22728e3c701238d41fe2db907eaadf118c255556d80c600aaab5c6f90b7555a61a88343154147be2e091eeaacf52443a450f987aa43e40cc53f3831a4fca910d221094d55962e180c5033153b6a7681a486bb06141ae55638b7a558637c90568f0304143c0555f8e0655762038530aab720241ea5559872a0f52aabc25306f51e063c087eaaaab1d443b7555388fe27da893c1990e9202e489347878d7e1e1aa7ec71129f9554605f8198aa9f1a843a4554d80da03a2aa5d2cf019d015e2028f41259e4bc402b52318d3e171406084f303321ece3d987b7104a225c918554190a2550479f55498ade54f2aa3c117217316f485c525f907a118c92f5265822e4992aa2c73717221d2aaa1c407277955062c485e2aa7f1c242d48599247a101c31984a4aa7b16dc2f147878dbe1e1c25d553b8d9648e2a9cc86d0dbd54de2ed872302b248e4a9ac4bf0ac13ebe2958faf20dd54ce1a18ac4a9cb208481c848129ca1d22240c5c10e9a16342405531a1820662a97c86f1125221e06f8465110e0662a96cfc50ac154ae1e9876ea7bb06049ee552987a61dca2ddc4eb0b75549e2b495258dfa54928eec0c123ba43eaa92c18121d5548e1a1834b06a628daa90c5df0ee5547e370879f10e954763348667177d54661fa95188b7716ec1fa86671075546e0f2829eaa3315a42dd851caa2f055ca4e5505aa0a16baa8ac1471ec5209e06e83b3104d4b162c1809303ca48549c5831f24224b12a17c463285d544e7a0817caa231c8c1e29238aa1f176c0ac87231fd2110c7b1483b8ae620eaa86c15902f9542e0ac950981263d8aa83c0b905292f6e2b48bdaa29321cc40d84389077147441d8f5f103221f48a455058e7e50a4a81c37908e71a542395501873e45daa7fc2d5272d53f635b9238a9f721ac8b950038af2400aa7cc57f083e140422c4ff187de3fc28f8c821207247c2a7bc34f06923072a0bc4f3282d46c6280841f0afe46c4a0854f58c6a18ac22b54f38cce30d2a78cf95215153be32f8242a9db3e5c07f54eb8a76210aa74c8430f75539e4478723293953961f986f32779538e3158672a86f1704a1b54e18df21d2aa6fc7210ed150067ca904b2801537633384eb0dbd4af626c80e32579536e1248294a277119441488130a7644eaa6cc6010c261c1aa6bc04d28952cd62fc8b348ff31fe482b54d58bfe184438354d38c0e184439393f4a76f184430683f1276d53462ff86070ce5533e9468672a99b08fc33e8246a997181c10853b58c0e0fbc30683f127695326300860903aa074c3398240a98f0d1c61254c5814a52faa34c23728d1530e06e8e28a983056419c54bf80c603a2909c44d0896091c208c0552425103e208840f1f6a01243178246a97b0d2463154bb8bf6180c33a54b980a207ea958c1e525625232a5bc05128a152d60f2831ea61b4c3418b54b3814a03a2a58c5fb0bfa1d12a57c10d05d952b6900808b048d52ae2138560a95305245154071841a083c0388db8a94f15e4801916d2729529610880710669528e2268f410825528635180c31bd9527e05a8260a93b108c7f4549b8d16097aa4cc1d303ae0a52a4bc2472486524aa4ac1d905be082a7bcc7151ef1524e123823f0ca23cd2a3dd47b06aa0d245d65491a7a2224aa47c2c706c1)) (q (ReplayFast.packedGroup 6 0x186cb2554df83161cfc1e383788017002c003832505a617d40e6536f841e4dbca6f51558c561aaa43bc0c122aa21dab79c3b321263cf460450cd9dde4332b78cf9f0d16035c12f56ef8a0e14a428456ed814e033ab75c01d004603b2b74c1d903ae0df2b73c51505d91e1e0708786adcb256c19f8976816302c407656e387360e641c98b52ab2b41ecaca56e18cf23b827d2cfa5018d4e7e2ed939eadbf055c44c56dd843e3a42b6dc7650ac155e62fc9578adb351b48cb56d78df21bec5a656098ac21a3cb04508f82a6423ab6ac4f90cce3b52b69c4e71c413c3e7878f319e623c143698f069e1f3c2478786d91e254a6673592991d45446637c9153223242e2733c223043a399ab68c2f705fa39d2843c239210d5b3e15d939b04825b360338f2cabe30224047944f80563f8ca2750e98b7e43a26b0c4e72c711fa626480ee8faf06cc07740038fae1f641288003001635823ebcfa10fd21f5a850c6bb21424762a6dc5c52be14f8635e93e0a86f02e4a6d456d8fe65b22274c56d09d250dc97fcf5525fd41fe0c2907ea4df047c93756cb874e1fe2a0dc18328355b2639b941a9e771cdc79d56c78e2a59428d2c56f23495b168a98117058e1bcc18d5193a3261852b61c4ff2bfd5b060398210ad7f092414c5573aae6201ab5ec5150ac11fe639b87f8ad771cdc16487f89f9f1d9c68e4759873e1d647e756b9a0ce2132b5bc5550a8e05f28b6cf4122d95ad62e38f41294d5ace0f886a905325ac606480cb0055516eac9873f0e460de43bb8fe2908f0fa442351fda8b614c483784a10af647f2b57c7670d994e1628985150b4616949c256ad8c5e105215ec26305795aae3408250ad5318c47e156a785160b12b52c01900220252b51c10502511b8e37182d2ad4318740f05681864a5a02b4fc21703c14be697c92f708b15a760b095830b5a06dab4dc5831fe200ac0448458ad33018c966569782c21c8c8f183390d8a3f2232cc2d521120cd432c8fc8aba720a47ca81812ba55a56210845cad270c2c7935691a14611bc269568f80360084076568d82160642b45c5b30b6a16e458556898d3e2c9ab43c90d067e24428bfc56f0b7245fc916528b8ade462226bc46509ae1a7c94585e4ad0b1614b41d31101fd407680e9002ad031f443f393590bea0b4ab3fcf57224522162b78667210a2214396567d8a2e14440a150a1a14212ea0d4c18502a20e8c0d4567b8b8203048bf9276a9730c4ca5c5679815e0982b3bd0dd200559d603180972ce700440765671878e062ca82c73f0bb65412b37c5390a8210f2b36c18b0e7e41cc35a8378acd73cb4996815f036d05ae2ba854102d610f2296c57d0a59015e2bd8056acd306fc3725399876e3bbc16a837306620c5418b8209040e4374381870104ae1852777c3b727313a0677782f31d01599e9a5904d27ad599685981c0acc720a4825853eacbf171480b90392246597c82b56618f5a222c89191532cbf045cacd52df8afa172c96f9070acbb3d548a9565b8d161a1c1bc56598996133cb2bc42701d130166dc8c04a4531a4c12d4f5989fa3d628e9cf4b01b2474a2c2c5b509e2179225ac86910e620a483385e50bce161429a84b4a1df17442da9228972f119426d80e1097243bc5cb5655821604f2b29c5112c0559461ce9158a78f13e49e3564f81265042b18c4f7278d560e39187688a7f12ec25c853f23891d6e272963910a258c4ac144bd834e06942a085430b1e164425e90a10eb5593606f818103421efc3cd8b968c3300bc30c847f2c9710d41fb522ba4563efa653c4fb09f2329a875c18321d559263458ffeac8f482c829954890c716e443156458df22e2a931d2630631590e2dc85e2ac831be4810563f822e05b48f554a58662181438f94a4ac7b058c19a563b82422202b1cc8291f2a481aae8c7bf2ba220bc29a84baab0717942f385852b0512de8b38851096d58de00e802301d158d62db95f2822b063408a55f78aca57da90bc71f242d52162469484a93f1a54a4f52338ae648ca9ccc1d3273139662888e58a5db009c976519f8ace467a917c573245d46de2b391b6a05315ac814563388d61a5aa1dc5b7287654f23aac18520963e5439c8754a7570ecc35e93aaa3a703fc05c95e4896f037c272962b0bce16242c28535034a474c25b55838a72560ab18c5890bc933c61cd80dd19e1560e06f9583097158be1cd80dd057146fe06f84e52c5617941c788510ed23e5441486b7237d58b611982c2a1e743cc21e532f89ee4cbab15c4e50bca459c42853ab90a21d667ca904b0eae1d642c893aaac5318ec38654818536520414a555da0c2414c2f241fda52655740fe562787e20fb4256549585c25252b12c7310e99588e28b851505d54ce62ed873f24ce12ac25386352121464699c88a301c64642b10c4250999587e34786c8a88311a4a20538f87664e3ab0ec23f173948ae91588a2ac371adcaec561987664ce2b0bc01f004a0fbc07484cca2cf20a47ca80df034e06942a09166aa83024c96354f7a9ee28ec19f8a48a8033e54924538fa71e05242b7871528025502963c583258e05f2b0ac1e50629581e35b9606a31b463492456138b6e42fa82fc66920bd584623680b6ac1f160c89952678a26499ab06c72320e2101c2a7959f20f5582e0bb8244a4c7498c18a4c939926542c5de50f78172) (q (ReplayFast.packedGroup 6 0x1bcc8199122932b144c1f78581273e23d44bb8719132a271c39b89b50df217142b488cd8e9640e488842ff8ede10bc27389b911ea26b446188cd05fe265632f8667275e269217fc9770e3215bc2dc85e110aa21144299039202e060c17f899512b5233621784e70c1a144c1f780250c0e007c9cf858301da1b2c46649d58d7e38f24d6d71d137126561f691532c8a1bccba889b492fb16e447a49638bbe0722496c07f2e0d0c061f38300923b393417b8e4891fb5b4474048cd8d7e2332299c4e313a61cdc483818321de4aac29992fe919b14248d4442f91fa23342178353135923f647e896313b21c54496891d030210bcac789ac925b24b40dd89d692c70fbc289892d13ae16049cf897d085e0d0c4d6492d885e26b447e851307de2134428904b125a26549eb89d9068625f49cf857d2c8a2752496c42f135a23f442688512096258c48e892d24cf009400f910181da436a4b1c42f135a0d0ca80897d13b242cc1a58962a06b15f429549bf8bba062c933492d868625f2274d3ab1e5d10be27483ed0c2217fc81a89d70b9e15bc47e970d10a2214c42a8f5f108a5db44ea87050a1e1be48808d83216e57dc4b188cd06fe0c640dc82d5123a25f438c834702a21cb4420892d0cbe10bcaa089beaedb5c344299039206a275c2db851307de5db44b186fb069e0cfc466900d12fa15f49cf89d8aedb13a4bb888cd06925db4824897caee313a4b8688511f2a23f40dc93bb123a46840c0907512f95db6bb686f309d20dfcb8688550f52211481a89d70ade0fb4306802506920d544be892d076e468416a852b06e6097408b977102e201dc9cd865f0e5a1c544ec92ef2a215dc6274834912fa0edc012801f028e052448e80ed23855db627483ed2ea223341a4897d23424124834570d91fa40d442689d6a20340d44eb856f022e5c3286ac56f2e1940d647e81bf119a06f43b5891d111a27624e3c5c72775250638a90d489d344044eb976d119a23f42dc903512c626541f687372a922e2cb2288530de6275480b9039224649dc3a6811701721a6429785310af6172c4df89c706aa13a449689412edf0e14a46576da202275c81a8963132a0fb4b228b8b13aa1bccba8c57d2ea144060df88cd132a23f488089d52eda4462880c8fd132a0fb49de86f30ed6454c4ec9101111540d64ca86110bfe0bc481a89d50e0e0fb49de92a913ad40d64ca873711fa049c81a834f13ae06fc4664e4d9c920bd47265271830249c29fac5dd02c24fd2bb6c3ed022e04849ca89d4aed716942cf8560aed35a0c2f05311a62258c2bb3c6bf196d15d60a48574aecb0acc71457638e461dc2bb0d4592649119e27d9308883b106c20e8466abb7159c33395daace7050c876c00f2ce54276876909ca5074a0c12e860b05d55d7e9ec82eaaebb419c8204f5b847e3d6c123575b88361e1a804c4f320115d661a1810eaca3412cb284ff188be116c2008ff0a5cf106c26f86bb25ce44aaac7d58f0f862294b28529189f20e74948575785823aea80fd0db0316544439f901eaeab16ac252575386a6043ab49c1b9021d479634c91e48b0b5a4c2c24f57818216147ab8192aea304e4297574f89ce3afa871c37f0776438aba6c0dd231153ae27394eaae971dac087574987a6070280fcb1b0d6a407c1be574181824aeaa75c39f2e8147de398871509b211948ec86bb29d647da953d2a725555d1e44592aaa9d753ac44e57418d7614fc06f84bc8eaf404c3ab56ff8d7a46627dfc7c3114a3efa978c18125275bfc86551f5a5e24a4a7e5c6f3208d15d62ba808123e930167e58c04a013060406e974083470604916900903455a4e7ab90fa86eb0dd41be530f8dd65a4a187c30f261d5d1673682171d114e8e9d18316ae87181439282ed0669475e02291d6ac9700d4b255741818253b2b9fc01f005205949fa573d877e0ce26c5ce671b155cee0d088510a721782b9cce871c360a8c7515737804a00a40c89266a5f715c403f84e501c204043ca879b1052215c97d563b8b7e58eab9ac2f70dc506d60da80ad2e6759640775157892a455ab98c49501a53fe60278ff887f315f4834403f807e0fe2b40c1052d015cbe2e592f2ae5b0064066478d8ffa1e3404253b3808e4ecab95c36b1b695ca6305870cae4f030c05f89f6ae4b098c358572384c6034ab90c42d012d5c7e7d1852eae3b177c0b381c8ae3742fcb8cd0c122455c5e09c9002ae2b597c40053098b72060c05f93090bc914fe3e188a50f7e20bc06f86bb0a7d424eac78f3d21251f3e3e781deae2701b4076407b80f622c2979c05525e55c460e481c702aa470ab87d1790ac159be27c925101ba1e543cc8f95102e59bc0d353cf8e460ce2998c41b09c212ea8c0c6c123014a862e292a0a38b4cc436088511052412c8e293cea1ab49a486a8850ae1b1be48c1511da23a1d32ae3c5bf2b8d5c2e39894a8a2e320e42c8917080af04ec02b57098b9213fc25351a389c2468ab83c0e1020105ae8f5811702e21cac0b55705811a05f2ac7c0dd2b1d5c0e34c957ca8370ea444e90a528355c06b4185e4910f060406084db110d5bfeae987acadfb49248049276ad9f0794b6747a787361e9aaf7c1472bdd5bee26086ccadf35be41d383a916595be659083b317795bde31d837306120c32ae4c6312b9152e631d94b8adeb07640ea8330ac97) (ReplayFast.packedGroup 6 0xbfc48986070eda242445586cb002e00a4012801f2a220d249f149098da21dcc17f89130eda0eec217892109c615bc2dc85e110aa2114977951124721c4448b86671212246248bc56f07da5a1c39686f30df25d4448f49098cbe19a49d789088da30bfc489842f002e183401480250c0e007c48d891706860d4c1a593e311562434859892301e61b4436080e10bda139c71e491b927e247c46d85c5085e1834303876b12461b1c35d891b138e22ac2bb83ed277a1bcc2e383f10e2a1cc48ec889d113e40e442287470e5a1a6433384a50a06246249fc8db0ed6248c85381bf1155246e48d88db002e009426c80cf018217b46fd493183020692496c0c31bf124ae3b589a8896f0e6c25b48c5824223b242fc85f10a51ca60a481812179142635b93308a0f16e40c084e501be5744b1c973a85ff0bfc1ac842f002e184401480250bfe007c49585df0ade141c27185b70bc22144429904b20723924af99613120e238447285db0e521c8c462866d27524fa438285830df2534499185091e3d23162b785b70bc2214c81c961311ca57cc4708385002e184401485ff11522314382813f063e0d540f288dc918b22a41ac856f0b6e178442990392be62384b0988e50e5223141aa88dc918b177c0f282bb002e0fbc0e181611fd253449004729870a005c3088029004a17fc00f93e7068e23740f2930d27ca1c1409c8349115116ce428934a8a6716e45c945078a6624ac2dc842f05fe15bc27185e110a640e480b85070e6e57ccb0991530df21d344a1896911a21a641c29277017252341aa89308a0f10bc49582ff0a6616e42b784e30bc2214c81c85df0c1a181c2ff85b30d5657ccb0992ab127e258446583850e520aec36585070cea3c3a2d9c4e30b96060c39b892d205914ce217892b0b7215bc27185e110a2412c7248853207216cc2999153125223122d9c92b0b7210bc17f856f09c617844288f950a260fbc2d98475125227042c1939f19d2482c0dc89ac9263591449849c1885e24ac27190ef0b6624a42ef94d10a123c143339645138116ce49585b9085e15bc27185e110a6405c2d950ef87ca0bfa2d9c1830b664eec87d9645139516ce2ef85cd0afa16e40c18197022e16ca69ac58307da0fbc22b845901264f0a496d041137a214a495c92b05fe0d6400b8029004a007c4968d3527d21dac2e385d70a2600a401293b7037a064269ac42f125a34d43b582fe9a6b1cdc0c183ed235217142e889e323b247dc44e89cb0b9226f2496c2ff085e24b439b86f91a6a22a48a9888b2096473c3b588d89a6b0bfc7268d350ed6241c0b49147037a236a69ac5d30ed6241a496c1bf05fd24ae21786bf120a171439b892b030610bc2e8892d13ba24a44e684d922765d1a496c90512560bfc21786f922a6222c7ca88291259340e37c89dc925b139c90381b9124124ae21782ff1256235448283ed07e239344ee85cb125a22543da9277224602e408b92d5094d24b648285c50e6e1d2c49686f32ddd26f62e283ed07e2405c81c819923ca1d32495c905030618342ff89cd0b861aac34f846507ca34d2394c5b910a6405c868903910a215bc1ac85d107da183401289610e6e2e2cb22927722461bcc3a689cb0172045c29786990af626f420d8355125643bc12f893f04d2340c3948169108143be1c2951aa05b16e42b785e110a640e480b83ed07e21cdcb3d927711961d3405c85cb243133a6b228982935b246c4949645123d231637c89e28b670fb429786f317150bfe46282ff085e16cc4d68ce906a640b446a89e50b064ea48774ce98afe4a9c00b860d004a17fc27392d106a64ec4674834312f54ec600b860d004a17fc674952b2752232a953c90509ce18342ff92d111f64a9c35586f90d3e17b479052a78a3218442ff8704935b16cc17f92a7120224144e389aca54f16cc462842f002e183401285ff254e277427392d119d2272a968c57f07da005c1f883ef004a172428184a708ae116425280cd278608f41498ebe99d317140c1847501821a7c23280cf0d5633a2953c77307da46a69ca93bd2223045c3799107ae32454a877c343130d16ce46282ff0b6634c42b789012a7a214c81c92ab0b6e415c379852911f516ce21785b309c6179442990392ac13ede404910a9cfb160c9cf4d3190b22132462c77329a20bfc21783ed002e00a43b790ef118a14649ca93bd027a0c4c18882f1135a0d4c0c183ed276239f47808d310b8a0104314835108ca4b441fd48c5a9a218442ff870506a623149d888d109be3eda877c6110bfe271c38290ee88cb1cdc2e88465254d43be1f785130b024e7c877834312f143be1f785130b024e7c26f86671f6e0d0c4c14fb78df226ee2f68f1e935b0d4c454497d8bda3c12496c5c50e6e0fb41f891530e9a1be434c8fb713b924a62e593ba8cdb144c1f7857d273d0bfe21789ad13720bfc4dd84e5269621448258e4885ff26b44dc856f085e139417f892912fa178442e879f0cda24b4461466d85fe24a421789ad137215bc272897d0bc2215440b866d134a144c1f7858321dd26b617f89290a260fbc3b789ad0b0243be9cf834712ed40ce38a87390ade441a740c6f91369393609091189c931ce48e749d9a72a4a549de49d78bbe07124cac3c92d390bfe3b782ff132a26b646188f50e6e0fb40c185c5216a26d49ca93bd022e))))) (q (q (q (ReplayFast.packedGroup 6 0x26b62b48ab693431cfcac64993878a54da4c8c00f295926260709414930f16d49d341fd8b9607f24c1c0e1282d103e909840e92f704e4a874979831e50a24b9c55527dd25b6b0b82fe92d356a4adc4075811601d21fdc04107f5258636f92eb24b1254e856920a928713c4b4248258b8620942c7858d2afa43ea412c5c3018212148ee88250b22224c3a6493f8182170480b903921f6064c2c88117203924de0c09550924f010c91d49238e82485a48dc0431af924660b68084920f0c3cb8f48e58c524b0c0ef48ddae561a3a46dc5cb2bd9234654e821f043a3672465c8cb042e087c73748cb9cca089474548ad8bf65ca2443cef305ea398a416cdd71bde0ac46e146d19d1a3b8c1588e248a7f10b421545078df22dd226bc80720ce49a20cac5bf017a04940ca42ff8a0e548426b850705fe10be0cf81c085ff135c368850705fe0fb421789b90686261c41689e5204e0d2c3798d032ea225b2217c42f09ae1b44283819f0c2200942ff801f138e1c14075853f136a1be406f85ed09ce38fa29fc58106861714443853f12f64ea4a95453f868618442ff89c70e0a160427392d129a214fc9d4876e8a7f260c4bc86f911b9141e283853f0ed920de1bf860d0c22009430385ff076e42248d082d527760dcc38293610d8f0b549cb825c8a0f1b44465884d10a23e542dc82ff0e7e1b1c26b8181033e10bc012801f01d6141c41b80df115920de8df90bd0e4605444a94507909a21544228853207221447ca85b90ade1cfc0c090b30a0e57548df90bd106e1c440a8897b215624a437c8982919714fc36384d70da2060417f819f085e009400f80eb01be22b44b690b3130e1c640a890bd2c9a1ef44e688451252277468185692bb61cb41a389c30cbe24da456c2f10df653541f28e3491570ecc8c848a586fe22aa3e1c1e524211b1e29f90c309ad14fe30885ff11a20fb43829395022e271c26b819f085e18340128607003e03ac3b586c70a7e037c27389d48a7f1b4426b8181085e13543e185030a7e271446c8573115914fe06f90a10a7e150485e47c389aa1b4426b8181085e232c0a490bd25e21f0c46d89d3114a4662465c1812526232a468c42f09ae1b4446886f9003e067c01280eb0c1a181c3b581bf0d8e239482388d891cb1be406f86bb1c8d23461f693bd0302139c3b581bf13c6234429f946091bb199c4dd46d18da2237448246d1885e1b4426b88fb0ade5604a2946d189ae067c46e81c311ba24a4368801f004a00a400b93e90df218442ff8705120a16dc26b819f085e03acb15875b07ce5d9246ec6d109ae10bc3b589070e62473c45088a3105e406c273920891b71aec4e948ad89c246ca368c8f52a420bfc26b80170c2200a401285ff003e241436888e1069623941c1835306860d4445493e711ba271c16a81e50e0a0c5a368c19f04c60fb41f8860d0bfe17a42f686ad0da2129435094d111ee3e2447d482da16619b44b6952713b91b4669a81c08ba702fc07f44b78d7e1d6a17fc4d705fe067c30686110e8a1db42eb85e92e6d0bfe17f842f09ae12dc3b5899f09c615bc2db85e110aa2114429903910a23e5447681810ba61d6cae98837217a264c2a18929123242aa2e9c76b133e23b4271856f0b6e17844288f950ba512de17f898f09ae10bc368899f09ca12da368c98f033e070428983ef0b0253ac4d0939f068625ca2e9c729117d135e17f84d7105a267c2e988bf0da20d4c0de898e905b135c2e9882d115a261c1a488d4915b499c368482d8da2009400f91010da2174c41681bd11b520b61a983431175174e36881bb09ae1b442e981b91372009400f83432202261a2e9c6d109ae0bfc0dd899e8a1320b444f92e689bb045c2e944d78da254840dc82ff115a22fc26b834912e5135e21784d705fe22b44c884dd117e23b484c88511052246c38a850892370bfc45688bf085e135c4c884dd11da426442888290b724714284c509134122b62ef8025003e0ee407691c30abe22b248bd069062614aa489c307061214c2462d4d5027a14c2456c60d0c0e54ec3b644d7915a135c37988c507da005c0148025003e499c489857b1245244e46288ad09ae499c37c8916915b135c45686f911a122b637983ed0af614a429788a91226232a26bc8c50ade10bc1f683ef115a15ec49084d724ce139445d85e70e32215442e88450f3e1cb432f845d00ee5c1a26bc57b0772062c2ee842f07da005c0148025003e499c49f891b172a14ac2d8834927ce25ec06084d692370dfc08b830b06260dcc1bb873f29a6051c48d856f004a41041a4885513120d5442287a90e2a249c0b8872d250a01dc84d493f8af60fb400b8029004a007c491c5290a5e045c1a493e71eae25ea490c3ed002e00a409e94d50a5d22b646288ad1242499c48b49218ade247c933891b869223a248bc349130522b646286110bfe1c1445488d1002e00a409f83d30ade009481b88b706fe499c45d8347115a4e2c0f286e5019a02fc6fa48c58ade0bfc21788bf122e246c462899c923f04848c1491b8c1a17fc2bd88ed20820d24428897320964fd498c91d9134123164629182922f0bfc48b82ff12331be44ce49178de60fb42bd85290a5e23b44c98913822e3d5a284c42f004a007c07680e10a122652484c39d2349236e461834906a625da455c2d524c51b4646d86d10c1a) (ReplayFast.packedGroup 6 0x33f494a8cf3006214443d2914b085a0bc41848919228e341a01ec00119fa345c0b781cb000233f40288d1703f218c401e416f807e33cc0008cfd0aaa151c0be816f039708e401e416f807e33440b6800119fa14447d18d0d0a36287c10e822919fe40bc688403f800233f401f81698506342201fc00119fa4ecc9bb863b007d00b6216809a80171a14365400180023422002c3e705850006682800105120f8416040019a0a00140008cff0aaa151c66f802d19a205a4688800b19e605f40b680f519da0f841ed816f060a0d5a0b7cd0b0b4a154c2aa8d07066a0c8c9968a55073a2922005c00b1a2105a60168cd119be34140008cff1f3a03d46764107a6360842016cd05000233fc0338231005a08949b28d10805b34140008cff04624d7466f81d50b4614442ca83e107c633cc0838d110ca24cccb5393851a1a12b4689862d08fe00b45e64107800233fc682935d1a2a08c436996a71a2500b628d8d1680170c441ab40059a0a0014668800119fe14440058709007d002e1189366800b002c6798005000233fc2aa854700ee088c0b6817d142e00b401f82331a0900fe68b803d8e563442016c0050a8e002c2aa807702fa33cc0b68223142e00f40008cff03b6440468995b50f9a1e2c0168cdf007e33b402d808501f2343c682828904665cc468884351a1900fe03b81d50a26145c2a8854700da0294015804f1a1a00fc7ce8d1108ba10d451e403f8a2a14443858246805b440405c80f519da00fc31c96528017144428b802d19be050c022805319a203d4676800b007f3434314800519be00e411181e10f9a3fdc0008cff03b6168c2ca8d13095a09ac23f861917be34447ce829880170f941c6828b1a09001617882fb05fa0bcc6798d171a0e00146888225005a337c28b8fe7007e34340058cd0805b012cb3e400ba202344c0028d11086a09ac81340058a2a4512000c1ff0002001417882f3020e25cc68483631a0d00160028cdf0002342468283d705120b02002c005005a343402087cd0f961e8c3e287e70fa2000410b81cb00160b4a096c23d058504ae0228fda807f144428b80450616050a005cd0900ee0fa47fb8ccf0a2a143428b83d907c633cc00583630bde0bbc68b83211fae146c060847b025a04ac0b4816f0012073410286490c8e151440c843d007d002e0ff85530aaa0cdc6838325001604140e8877f06b2017c8028cec8bdf145428b8363060a0bb21f1c5110a2e01148d442d38be60002016cd0905a6337c2fa851107c617bc6689333089a00b468845ef8bde00022fac001009217ce66885ef81ea33b41ed8d0487c70b4c6878cdf07c6344436c86d70e5634146898d151a2e18cc1458fe487c7144499980fb19a10b4e3e6878b042e144402783e31a1e0b4c68893332d5a3344216803300ba021448c8167234233ca1f1c04f0a22455c24a8d111f9a0d5e3958d1685a7144420b86d91a2500b639592231a2d001600282170a220b4a000c21703fe14442a985550672041c00087d30f8e00b4169c6290c46189c6868d131a2e105c66f934305a3098cb6c402d80021f4c3e385530aaa07fc19c8107000b5a7c0168033007a33448d98cf28003154c2aa81ff0672041c6858327042e144400287e70f8a000410281cd1a2217bcb4f8041006634349998cd08003085c288800100ba5a7cb508cd10c5234449998d0c820f0bc417996231a0d001600285f31a0900166848d0b064e154c2aa81ff0672085c667850d0bde17d43248647240e341c16982d1000a041c082969f0f960e4c3f78d0506ae15dc3c18f5f07c6144485c8c6ca40f154c2aa81ff0672145428b82ef05d60dfc1c182c11a0917ce68483e11a160c9c2a9855503fe0ce410b85150a2e073400080090be6341c17782eb23ef0e0c16045f39a160c9c2a9855503fe0ce410b85112e6a0b4c1678d170be60e4cb4f8c1d18da1f2c18887ef19e60d5c0908ad8a3cb1d9c3b751dd8086144c28b80a52ad947162f68770a367144428b91a982ee04fa8d0c5110a2e56128c8ccf702da334a8c1c54728bd451eb408788a09b3b0c6f282691d451f5e13182c087b70f6c3eb876ea00f1af48b947d787b606cc0e385ed0bd207042c087d70eca401c826513b8302444e3989092996354ac65850078bb2168c8034d4d88fe35320dac4cb036a1312826c767036a4132880c6332ca541363eb8761098a1d9c0d985ed0996168c8264d4f8bf217ec364447d88fa353a877c0a52a99430e00f802501d142868299248a077160c049903a997f13cc27d8cbe898b17642a884c50b5d426e2d184ca9c974d0472582fd1cc1426600d802101d14136826847101d14136035806f0bd64132385c62d0e1541362ec96daa05b00cc0ee85f1a6e60212128c5f104a1409e23f88e49fb7043409f45e78bce16dcafe4f5785160b02779c18b241d3a362db856f251e4662745d04d2331399637c95189c93029426097129c8f0f1cb364df589e259ea472c04111c9247e2b2891e93af067c4eb4dd782b24f3a674c5792d6925ce28b897287f718a41fd4be184f63f6a5c9c68520d518962b595c6807f189401f4ab78dce45124b6c3f112d901d60b18074953b4ed417f49e5850a4e824f1c291262511ce05a847293a7444c17f49cd87da58324e2c5732bcd270e15d943284175bd410549c187d22f824dcc4e72bc5)) (q (ReplayFast.packedGroup 6 0x1cec0dc87ef12b60f9c3c1876b07d230941d18eba87d316643b5873b0e7e0fa41f18709253a3b1a4adc73b0b3224641f187090df625ca48cc5c5022e5c6a3f7c1830b8a166448c811702f2448c3c587ee92330f8c3848919169e5b5c5c549198df6398409392a916fd1fbe3978b4f2696408442983d72dad1f2e10483388f8f049c08f8a6a8e17562435544b3802246f2082c73f070e0ba431381830b8a041439d873d0b4a16642ed875d0ec21f2c48c895b12b212cc1f1857d07ae045ca5787bb10a6065c38587b70376225c5a291532556482c3798c37183a550c0ac87ee896724643af81830b8a16a439793fb0e121f1c82b8f171a8234f444585ed10263c2c25984f9187248d461a49198ec2171439d8599123206ec37d90bf275a22543da9123022e0f8c3848b7512e70e9c77e49198306171439785990f8e0f8c08b8a6c8f970ba431381830b8a0414397891912e61f2c536c78b032d25ce48c82e90c4e041439d85990b8a42fc9d688950f6a43448918a6b022e11ea48cc7610eba0ba431381830b8a041439d873d0e7e16942cc85db1476256c4ac90b518761dcc2bc847b022e52bc0cb83490f6e307444b915325561bcc61b92db2a8605743f7c6150fa736e419d47cb823e435c53647c7a7f61f1c5c58c3c8f8f1f1c2b490ea8f8f435c65c478b8f6e225c85f470baa9230f2324c5c521f61a7c06087b28c4f0ba42e281050e761cfc39785990c4e309c37d874b112a1ed441e8d83191219245b0870b21ae322a385c73f184e06ec1a78a568c93309c2e2834f0302192452b462785d2171439f872f0c4e1dac618856f0e16590c42990390f165384617478b8e7e06e45a181810ade590c4288f950f8e1cec2cc83e3295e1e2a3e3c38f077e450c60d478b8ade1cfc0dc8b432c8606044288f95202241d460d470b8e7e189c3b58c310ade0ba42cc8a392082214c42a8f5f108a205c3d490b7185e1c2c5a1878b0af630a427a914c8f171cfc39d85991f5e0d24a57864718351c2e39f862705d21dac6188a392082214c7af90b7185e21447ca873b0b5216640c08149221e4a2c1c780d90ebe1e2c7d78349295e306c867870a8f17052494580d9208221447ca873f0b52152c385c4d30e5230b2313c2e90b8a1cec39f872f0b3217cc31381b90ed62dac37d81810e9622543da883d1b06326c324d0d907c5189e2f9873f069e1dac53045f38e5e435a174c73f0c922b1c174833f15ad0ba639f8649158e0ba431389f10be62bc439d872f077e4044a57870b15d2542c1a68aa28e171bec2db9085212e214a324c6490be62b4c3858783a1425522324c70b0be60ba481e8783077e19223c1d2a915c5192632482e90e761cfc2cc872307d20f8c3c0c70907ce0f9437d8ec68e170ba432481b90be62a249548a988c9317cc31389ed0c874aa44fe45f38ed60ba631381050e7e2b9c56489f30c860ba456c903d10150ba608282e90ec2189c80889f285d31d843ae810515921cfc573862713e60e1c39d859905d252bc1f185f30e12190c0ac8581069a2a94a869341045a0ce2321d2a915f9189e0828627069e2b243b58ad28247048c57d4627820a1cfc3138ae725522b22313c73f069e2b1c313907f1511189e32183bf069e189c39d873f0b5a16640b081b72a92036442e879f0c8e52bc7d7857b2c622b2a323c161077e403a321c34f06922b12313c34f15a21cbcb2046198c5e18b483445f581c2386a2f9c709070e4fec7304545a62215122f7d0a1109915162dc908489af16e426b83d486af2e443a641058e7e0d2c1e98387020a17bc2f985f5038e171439f85450ebe1cf42d6872f02aa1d8477d81b706ae3a541ea867d10023bdc81c872b0e9517d639f834b020a15142f98ad32ae60f522f9c5ef020a1cfc1a583d3070e17cc56381bb28322a222f9c5c50e7e15143af83d30e5e0f540dd8801079640e477d874d0daa503a2f7c1052a4515161c98399183504162a2810507921c8c39f834b07a60e1c39d872f0b3217bc0dd83e907c61c242f98c31253a0e4c77e45f3a042213437c885d1f6e30ba2f7c3d3039204140b083c90e461cfc1a583d3070e1cec2d285990bde17aca0791ed295e11ec3848efd0df213e42738c432266313a2f7c34b0e7e0d4c1c98a388a8b041439183c90e7e0d2c39d872f0b3256c40dd83e915a60f8c81084af8df22b42082c34b095e15140828a89030a3e62082c5450b8a12bc190834b0e5e17bc80b90a520723cecab0874b0be6059c8329277006f041401b87810dc517ce2e290392ac20f4c1a981c52cbe29022f7c4af10020f522a2c73f06962b1c286d3dd168512be39f834b07360e4c5a1447da246461c79d447b8af23eba21ec73f1f9217e47259743002607ea1f4c159295e0cd21f1c57d1f5d0f6603692d687af17143978599202e40e40cb91090e950d8e0f48295052e1aa4067435785620a9471596791d550c3e28b96e685a71a7ca4892aa82d305a46a68d5284d7154c2aa833483b71454288870483a30d647be41cd8d0a465a0e5cd3f02df1cac699416988f611f201fc22d26d100f628a85111f0100c62168678800334140008cfd02d2000467e803d00620c3c6844031807e33440008cfd007a4a546798031042a08ac11c8cff1a220174321816f1a1a10d448c87890fa207341908325095e341a0b7c05d0002) (q (ReplayFast.packedGroup 6 0x23126a6c57928e6562446247cf8d7e45f2262c5c9219102c603785510b5e131405847c78f9e0fea091c7c7024627ca6a0c6e70e4d34f62cb859b016d132e1f783f109960bfa68bc2db1fb9097e054825e9a2b4e3c4fd4d13802a009c09f941e9a230ecc6664d0b9a1651241d48b829a1f393c17a8eb88de3184c38f802b05c61bc2686c01b001e050a685d44916d534268fa90689a0f044c0c84cff8042004c0664cdf802239da628c63b248d1f562fc91b88ceb0eec33a87d50e4248e2627c6310ce9310e1df8dd698830e9c0d24c3d89f6496c7954bab89f65a0c7954b9b84920ad25ccc52906162e525cbd5d72a91083e107833096f34224a8882d5041f195c1074a73965659145944a2b89f61b82508c06301de03b40dc96a4937b1afc5cb49858e62054451549358c0a3f7a499c8270d7a21a436e4907a7562132440c6fb0e621af489585c5277d1fe61b992b706f1083e10782110e4658f20fdc5fd03f51fd639c90928d0739e434182fd05f63bf47d98e5a834b03740c281a520a64d2a341ce7905e63ba2320c1830ff1186e0ab96008723088c737431b81c24602030c06101422caa164c1270a4106a61d096c881432c842db8737163e0d2450082c92c8a55245c58b2910a61bcc2be8139207241c4b44874c80c30e440308bbb213e2a8a030c391033e1fd455682c906862f1c2e28933126a0e8c0308bd103522204510813912a61bcc90580a10f760b1c8528f3a835324d4499806117a20d0c5e383a3022e254c379920b0f76429479d82c701420d2451040a18afa0c6a030c7190b8a0e8c0c2873702a2175428785690df244648a988cd0ff2049408d888b112a0b347ca87f3127a210441e81a906be1a0c05080610c82147430d915e8feb591c1c8c19f15422ebc5d282c92a922e2cb228853175a405c891954910aa205c379856f0fde2eac29485cb175214b46828a1886370c6418d8385120d0b2616489bd13090b261648b99163a2e6c0c2839120fa2e8a1c8cb9906861dac5ce42c985922e945908aa306862ecc2e286fb0ed651acab88bbc85930b245508b1f0b8a42fc445904b235a2ec43b5834b174d0b2681e8a85207a1bec16481830b8a1fd43fc8b2d07221dac5914985930a2e824dec9bd0ade1beca1d833f174926f658e8b9b2c8e2e624c2cbaf28ae2caa4b5d68f2ce5158e279869f0ac5257e28d874692bb199c27c86de929f05047ed831684b70974926825b031e16ba49cd6e312720e841d68b60927357145aa491da1ba2e52469c5c522e923169de905b200522e61e38ef2916b018c260878b815e03b2386c70d1f1a2872386cf8d2b6d18fe1ce839b16f1189e35f89f88be7172c864458f8b9644e22b1c58f0b224474242443d830648c21f4c70320dd0f861f2829e87af4b6c0a042e983061d3c8a98c532eba2252082c10507ae0ba41df96f485d30fa41eb81d703a60414174862703061714397843d116a253c1d0876b12d6410442888530fe6405c81c96c903321d3449c80b90d320a641f0829c887b0fa41eb95c103a618040ec810505d2189c39d843d0ac61464386891c8ac707640c185c50ac6047c2f9876b130917ce16483a10ec2395a2b1c8b911a6233c1d0959b2d7510f6937833f11710f5e2f983e9087a05041eb8c51020a0ba42b1876b14fe1bfc09387091ca910f61f48105087a158c2f9863f0ed6284231fc3d705d2189c2e290bf2802222a30fc117123117ce2f983d68ac70ba4313856307ad10f617483d7087a189c2b1c5c50f16434221ec1050ed60f5c62883e90c4e10f49548c3c887b1d743af876b07821cec39f85a90b32191c0b089951e8a52bc1f2968f1f5e5194a1f854b0ac6132c285861f28761bcc298843d0412273230fca730df6199c76391451d810f5e082876b07d2189c17485c50e761cf42d4872f0b320f5c3cc861f148215bc37c965d0bc5187e0c185c50ae241043f7885310aa217466f90172072205c3cf89bd032e066429990570e9a046405c861f0dea1a6434d84ad09560fcc26a863f1886199cadf463f89aa25944b383ff09fa185462780bb0c7e038403d81008f33290c7268c5287af33fc082876b07820fa417486270b8a1cec39f85ad0b320f5c52188c50a9e15ec0db8c4501b20d2427c8081278e30943cb87990c8e40e440b94af23d6415a462c76b0e761cfc2cc8faf295e0d243238c2487af16641f488c519fe041462882e90c4e0f040c185c50e761cf439f85ad0e5e16641eb84fb0a9e158c2bd86490bc24c242f381b710a6215442e86990d361a7406c9679202e40e440b879f032e066482b80b90176257451283e50535257608b81190de614c437a942712be257462084070202185431f807a9a0b13d4b1f4cff87d2070c3b5810499fb0e841d38b4099e7060c2e2953122a533b672594af11f9337e62490b5147d33463b58b3c999f15e496d4c5187ce041261ec33f14a52e4691d800f25992316014801707da2312536c0b92d7d25ce00791d492b7405c86c49198306402c92443d789f60f5a3f7c4ef25fe4aaa1f4c10505d20fa4313456dabe615b444543e98ec21cbc4ad90d712b60fa42cc876b0e7624641f283e30e12222427984f909ce331466087ef1991256e1f4876b09f613cc27c84e71896311462887ef8ebe57621f4c3e507d10f5e2e285e507ae214a1f4c76b0eba) (ReplayFast.packedGroup 6 0x54446eb80b90d6e07fc9c886dd2b2e0ad455f8699155609241c082bb05351fae57087eb106f0d0c57d47eb95c206e45cb8a9682534184829953c805f00bc13685df02521dca3c4c3c90e461ddc0aa81b710f2169c0468135242a4e7a094c12903722da2094c99b132e16e40b3954910ba1e7c06e84fb25165c040808543029a053c05e80bb0eea1e243d087eb025245fa3f5c6fb069a2214042402f805e54823d1c0cb28691e06046823e8eff0d2c5a645d389a60bfa017c2f904da00bc0dc85d30efe42cc7558b808eff06e42dc8b4d2dae1c24aa490d710a6164480b955116760e043bcc3e71d8d185e82596fe8ba700bc1db96f502b20c842e982f121660b54824837f27e642241358373066a41546dc871f114a20dc08b8135120e27844ef856f01ba48fc94580bd017e02ec0a6814f182e1dfc12982550f9a1fac0158615059e01b430b81f103c6381233ec06d262d174e01789070f020edc2dc896712ca315442695111bae037427d88510d6e07fc94597011b121f7c0a6814f017a02fc05d82b50ef21f64b55402f83722c2c0178b8103721cfc1dd8b5d0b72552419f885310ba215c5a6901720721e7c437837f09f60d1c59485d316fa19f46638b3a8cfb0aec0f296cf2422197c0bb86df27f23d6c35b867d2881174e07086bf0202174c36f80771676197c9cd477d96ba0cfc5a6402fa13e213442e879f10a6405c2b7897f130216e40b38bad05e2037427d918902025c040a6814f005e02ec3be87a3025248b25d6d039184650e4384954f069a2fbc78b8bac961706e44838b0b16b91516065959884db177c136854515de07244fd85710fb654f4428904b2dfe2c5c32382d513930d3c568472986a632222a2c963139209b417c8c490e523bec2a28c9d2082215c437885d0f3e13ec64c80d9187a2eac2e9807f01722ff45dc838505764ac264cc4fb077a05844ca81b70d6e06246c493912b2e1b3c34c8bfd17720f9c1f295e08a8b4104428904b2332469435b86c105663264aec8545191d3bee62489088e5331244e482f916d2410442b886f10a23e540a48571231203648728729056632647a5910d191d3bde42996429893272413685df0fb6312486d80d902c23aac63e87232a221adc1f294df2e7a092482088510fbe07fc15a4eab8ea232b62ef876c98fb0d3c62a4c7587ce393a4e4c5df039209b452f85df0fb62724624c2d50c8e1db24e4c78114811f6e2ef81c284db0be44e49521189209b41a48c6084db312465685712a7a215c43788530fb621447ca8ae106fe3aac64083bb0e7e51ec63a8b5d0316537c45c966b049231e41368bee98eb15c40a490e5231231f4159910d18e931f62b8814923121ca406c8f4b18f93aae2b8953d10a2412c5709199234a1adc36082b318fa1514aec8c74998f55442c894da998b125414f4cad869231264fd8a5114be3124535839909ad31265288c4909f64d2c64ac8530fb613ec1dc818b06fe27ec2dc8a5124562a0439f94df117259ac1248347143e31e4518826d8d4202fc1364c7985760794b679211025608fa624c9fb0bbe283c0c0845324e927264a08349139130462aa91c2979b1d443b84b7b86923202585c5b913af13ec91549cb86922b824e4c34f18452506528833f1481242652f834f185d0ec68828f2a85f30ec464a89d7198e0be4662968b12810ec61d88cad13ae331c17c890919890ec61f283b105f233144eb8cc70e62435c62443b193ae331c39883b105f23314b458b0b1396272416a927116f644bc38f88a514ef20341db905904a63c8c1db82d504d6415482490890316058486d83771b723f247b690cd0c665dba1d8cc79068632b41d88b7b03720d2453b43b185f233141d889d785f23aac0e182f9198a3aac5bd8ef7192a55244288f9513ae3bec62449d79d562dec4eb8cad1dee325417c8cc52a92214c81c82f10df61c24aa7834d18222f3478bc38105763b1a77dd0b31616445c63c4ef785f233147558b7b2a9221447ca8ef7215229da77bceab16f60be4662954910a23e5490588532072405c3f9816716163ae61d380369d570be46628eab192a3ae46568d3116153bce1c980369d732c2c75c8c791d56325439b82f9198a16dc0dc8a772082214c80b903924ee1d3405c869905f2331419f8c490b6e0d1caf98bcd2ede304275cc2f9198a3aac64a8b0b1d72312493781b914ed3ae60b0872307820cd47558c951616060c39b82f9198a16dcaa4885110a61fcc80b903924ee57cc3a680b918221a641804eab9d5629dc0dc8cad06863ae463c4eab83163aac1a78c4906fe48741a48c7885f30be45bd81bb14ee06f475542f985f232b477981bf14ed3bce0a482f9195a1dac66387312de62c2a774c14924093aae1a98cac8eb31af43ac4e95aca221421d8c3b1198d275e58582f9198a213442e880913ae29dc1a18c7902b2442c1a58c95215e31224ebc2f913ae331217cceab1d2a331c1a18c7905f23ae6859834b1891275e0b383d313ad3a5675c8e9516f53ae60dd8eab86a629da74ac39f0e2a2c2c06e915b12610be664a83930642059c1ea87ff10021fcc80b9039161600de0c18f3b0b8a454c891927705f200da73cc4f901ba577c73bcf97231d39be14f8e6f05290e461c88d9c9cdf5624a3f4e57a6fe4c9a72ac385264938ae7da8916918b171c2bc8be90c32)))) (q (q (ReplayFast.packedGroup 6 0x55945fe83850d3e13bc81c88210b82030486283550b0e045c5dc874703ca502a1d8c2b30db90aa610180db05f2114c6fa42a79bea2422136c59109de1a7c2f3420399362c540c180db05f24aac44a87b521f506a68408e852331036e15381bf01b606a44e589fa835311d401782a701b606f40df81a907620aa20d4c2a701b61dac15381bf2276135a06dc2a7037e11d4017876b01b627ec58b92550405036e15380db037a06fc2d881a903021dac0df911304d916c61db837f20b2092484481ff05aa433c3b581bd037e16c42fa86bd233222843f182b501b203847ba8b7c8beb06fc0de876b06fe0edc844905905aa433c89d85b1849207fc5408b811cf20374661918f0a061efc3f182b50d6e1afc8b58cca81b7036c1538aef037a2da489d876b19390a9e23a802f054e0f94384929d0ef10a9e1538475005e2c540dc8b7f0b6244ec66645b188ea00bc06d8c9b06fe0a9c0dc8b7f216631fc1d685368597333438a87311a223cfa153c76d08ea00bc53f80db1936070c0c583e5023e4874a3341cf86320a6c08b958a83530b2c5a640db87ca06a40df81cf0352036c1e986e50a6e06f415383a70ed62e0229bc3df12c9073e0d481bd039e14d63b58b168353036c23a802f035111162e294db218255420d4cb15182a1cdc2e294db112a1ed40d442a78e72506c81f40db81b606fc15342e98cce5d6a153c475005e2c5406d82a718fe06e45bf83a3067e482c62987bb202e429481c8f3b0fd6454a153c475005e2c5406d8159030606e45bf82a7199a176c391853517a20ba4334858307ce34647609133088a5d3c6644535877e0aec18dc3a71d750ba666086670cf20f9c76042a783721fd45bf40db81b61dac23a802f072e036c3b581c308ea00bc06d8b15023e1cdc53f89dd077e5bd4391835902c20cd416b82d90a6a0d545e881e505761ddc174831b054e253c664801101da17d229ac73714fe0efc3918cc1010214d40f282bb0eee0c6c8e08d968a6b29fc1aa8bd0823f2c5453f81410e124a74629811f1cc1135e5bd8a8087630d245ae4397a8ce29fa1aec24928990bd634c976e839f0bd44fd40db8eda06f406d81cf17020f9c58b85c515021cdc1aa8bd303ca187c18dc31f05d20c520e7c76d01b606f41ef83e7039e454450741cf90e20bd439b85770e2a0d5459481e50636045c89181cf0f590c6e18f85c50de60ba446683150cd2079459442f590e22a5a174c2c70b8a060c3798f8f22a6222c44a87f30f6a0d84a1b8198859b46b458b42cb869e283a06dc0db028211d401782cb07be1cdc166834f15010b361d5835d05ea396a165c34f055329fc0de8a0e84072c540de8a9681b711d40178c5318aa290443881bd169900be17c802f00f6036c57088370406036c57081b92c8e2a5a126c4fb2ab9080e4fd89cb01b7036c57d84fb10b24d2a06dc0db0f062a5a06dc24d09f6058406d85b7077e1c8c47f890106b23cac428885310ba215c3ef90390f3e21bcaf98abf2c262b441c2973d066a07fc16b82d906aa2aac15d877703ca0aa458782a71606080c75d42a989f61afc0708d8901fe0ad434c8a6c854f3d2caec8c0b269e5aca101c667278e0acc36f40db962e1ce406d8afb072e40fc451904b20ce13ec2d8953d161e14d418d40db81b6080c126c1b913f5080e1d88b1681b72c5c54b875510a254f429c8537208901ee03d952081431cdc1d08f3b212a0b3416596a30f4217dc3ba86b90406036c15c407b80f606e401785b90142213442888531f2a405c0d4924916750286017807b049a02841df9011058e060c2dc85df109a214442988571f2a1fcc80b903910de066405c873725523cec3a683610d320a9cbb784fb074e0aa4acb8a72854f49245a640a182ce5ae444a87f7054e0bc4426885110a63e5480b80a11d722d72153c77d109a2144b2e8f95241650e2126c02f00f606e45c785ef1701073e82584d68353060caa8407b92c606a40178cad077e1c8c1e981830b72259c937904110a2214c42b8f950fe6405c81c886f215225fc0b082e9066a0b1c39b912324ee1d2c3a695f31e760d8408c80b90d321a7434d81cf049a0a9c15486f509f60d5461e86df0cc201ec372976f125d0ba62ef896724de410442b886f077e1c8c08282e90ed21adc4c0c4fb1f4d25fe5a6873724ee1d34af980b90d322cecbb783551651259e2ef8453077e1c8c19081830e6e4aa4520896702c20cd4163954908ce13ec428885310ae28c42f387f3202e21bc34c8f3b06c249dc15480b92b2e5dbc50f4967941e250642688a5874e218e42888530adb1fcc80b9039006d135e81f8b80835300bc0d48795069229ac1d084d6835316e4431856d24de41044299017207206a4611873724ee58d43a680b917de1a64bb7947a8353218c1a4856c8143482c2dc835903522d3439b92770e9a0d1c05c86992ede02822b6c5df08a6060c2dc8a510742250445283c10ada28c41c2896587ce3aea452c5b9249e283a431c863208221448258349207e3202431ca5110c62a023f5c2c70de6564418c47959a6231b20d4d20b030606a459d426d98fa2a02017c26d005e1faa2d8c4fb0f2a2144434932f24d22c0c2d891d28fd72bbc3f588a515f6177c1a58ad121662f3458b48a58fd606e41db8a970ade13ec06e953d10a2217442b87df104e1e7c4378b172576) (q (ReplayFast.packedGroup 6 0x18142b64775981603ba08cd03902311d563f188048def3aec1938e868d7301dcb3742b981c2139c15c81010dbe07fc03b94ee8c9343043a4456d8c161b2a1abc4ef0db90a9e34f835682333cecb62912281431afc01bc0e1266100be01b8119005e02849ee81bb06862d72127c66905a5028608c802f006e4f7405081bb17021c541ce901322b102860dd824f100240e480b87ff0fe60c840b38ef30141093e88580a186962da48598b4c805f00dc06d824f054e00bc277884d10a22174825879f0ada5b1c1a18c8101823ccc95d80d901422d722b6c3430c910a9e1278037068631fa127c03702321ae4153802f109a030442889432096036412790db0ded093e426834b0b7203044299017049e250c06c885710de214482584ef16d230bcb638c9d132a15b435b9597177115b64ce8999132a1e2435b858329ba323a153c0370232036c3b8856d054e326a2b6c32102ce442c1c987ff0ada200237bc77f21665b1c5c046b9a7ba00da153d0b30d71093e0c18198834b060405ec3b30f8102861e39710806f069408c80db006e06ec5ba403781b6060401b9113197500de06d8119034a06042c085d70b8a26d44d88037014231b438c9117054e1eec3de87bf05f2405c422882f0f3621bc2e48937068e043c5e2833f18760e0c0f280bd194a024c28192c5097205cc659811f2c9e53e430285150e3a113a05ec5c50ae6199c396940d032d028606d8119034a00dc06e8581136a26c40ac83c52a221c8c85986b70e1230ec9fd8923069a404419c8bc505be0284652950b0126045c46980bd10d645cc17c40bd99be140c08f896b1fe258b471440a18cce13e44dd962d1db500de0c085c5136626bc0b38c890e6e0e9c92496fd12321eec3df80bd0176405c85290390fc60d7c8a98037049e1bdc0504729852a0954a4b46b98696314a29ac1ad0b5d046629a81190d720d0c52846b986a614d225cc6bf09ce038436e84b901fe1a64896464998c21e5463f453581b60464636834914d5142636e886910d620a481c90630971047eaec841f2482302a08cc0db2a42036caaa8118823b13e428488170239046606d8119023e14d43b745b18162158229ac0db0ee61c8c1e2873f0bb610bc1a988cf141e407c0b0818b21b642bc2f585ed0bd202c43848a410ac21bec6aa8d291a7e13cc2738f5705120be489c8a7a859b0e0cb0a411f8232036c65c8cbb0a6a1c8c1e280db1362047c5ba81610bda062c80f932b0b6205043848c3b27f6048c731411981b60b3421e811889774aac7db88968233036c08c82cd8e52297a08ec577010245ea08cc0db0ede047c06d82f90232171439b8183023a172425d83c90bda0b3432485d109ce442c1c9880121f23bd46a18ec90172210c7ab956e859b171439b818322160e4c40090f9207202e4166464986a629ea25dc353141d04761a98a7e82331c8c2ed85c50e6e036c0c18a6b135e26cc65c8b750b9205841e48445021e17b42d886490afe1ce489985611966106435c86bf01c2198433184bb105620cc80b90390f3e448c0cc91530e9a040408c811d01761bd434d88b08e73168c6908d2f1eae1b1e14484aa8d73106420f8787196519265358ca50102199c30f82c30136366a30fc335067209cc11a82311da916c62e489b5136213e42738ca5196615fc20f95d91e9644cc07280e70a2e14540158c0b019653d489c42cda55e44e20d2c0db0ee5047e0cf81c101b716c408f80db03722a5a06dc5b101b60be434f84f3034a2b841668b1727c2422a166c5b1034a2b8406d82f90b821dac1268b14834b16c40d280db05f213cc34f82cd12662c5a166c0db05f213cc2d8876b2a222c5435b8d88834b16c457785b101b60be40d28b17059a22844379006834b036c17c84f30b620e9c0d2876b162917de38f83348beb024c7ad45e783ca5dbc2e6d2f5052d16c606d853585520be226bc6bd1d190e5e3d9819a840713bc9a58f552555047e08f81bd01b60be410184f3152e1a7c08f89330a69080e08f81bd023e0e5c507913b04050e5e06d82f9023e1dac1cb8b810d7a1cc48b98869209644aa1cbc4f30182037473b92ba854f0eb4804420f8c12183c36542038ed62a0208fc11f13f6272c101820f023e036c4fd83971391083e08f89fb1396047c4fd8a97162a036c2e68203041e345458b420f91fe240406d820f1391047e06d811f14fe0be42e184ef0182158c324411f854e047c06d82f90b86135c820885310ae208481c886f018213c434f85870dc21cac3a344d798a60cf463f42a98d3e13cc41242a7823e080c15384d70552036c17c85c301b60be42778c950bc90aa610182a7023e135c3b680db05f2410442982cb05520dfc1dc818b0e7e22e4b358c7928f5135e53f9467023f036c10182a7023e436c06c82f9076303044a1411f81b6080c153839707ca047a1cbc16121b60ee41bf880d05aa1964ac9912f272e079438f8705062a17fc53b42a78fb60a9a1c2c5a90b560dda165d039202e55942c892a085530f4c37242a7872e29fc5bf80db0b9a080c0a4818113ba276c1a78c530596083e1db82d504d60dfc82c87232a22438c85789790d22083c44786c71dde4a9418a804b24fd09b6277869f0761080e1368aef0406036c17c84530fdd09b6101845301b60be415382a901b60be41018a5f2082214c80b845304da) (ReplayFast.packedGroup 6 0x504c848809d1fc51ce637c866709f220ec1f984a50d32559a284c0ef16b6139c35f80e10a121a8459883830bda38b2363d74906a61be42df86c70e72276c5078a5a8e731ce437c85bf141d1ce62df83530d8e22dc1e481610e460d2c1e98a3906a21ecc19a8a1b05ae0b642f58207041222fc2f685c907920584391959f0df2175c39c8469023e296433384f910760fcc25294e311620e244be4739917e297427386bf01c2142434c86a114521ce44b38c04916f0d4c2df86f90686283c52346c786a61be42df834b04fe175c1e9873f078e062cb748bef0fd6058439190db14ee1c2445b85eb0bda17a449189db147e56a43d98209016222c42b085a31a7e1b1c6944bef86a60d0c2df8bef13b629325f7c6f906860d4c7c6834b146e17240c5873f0b7e09fc5f78a4b0cce13e4bad8a4f09fe43246a8803d1aa92fbe39f85c9137e062c1e396e90afe140c5f78a4f2192145408f4bef8962139c35f80e10a121a8451387a1070609547858f090faa1b2a5e9c27f005d1aee35d86df10d220a482592e697a316ac91a448389064e525e6d27b06f1136e26d92f097730f9429b4bad8e465cf25c0c4db2ba52da61df90108f071cfc3c141db8c66076a57dc30928b92a0606d8afa94bf15f452f416b8ae605aa48cd5932be1107648c949687d70fac20e4a778786407a520c3c528b5271627c89c4926f1564847437f86fe3bba32cc3b70cb115d61e4969689c313842ba48cf8b8a24da45ec5c70af20a7c14b80a92a951f4e794954a86232e54188852886eb062c2e385790bae144416a816107865bd41ba87418e82471a0aec5c70af2175c28892dd199e248caa1818d02ba0dd61ba87250fa51e1e0c7846d212109fe1e9827f0edd143606f905084ff290413f44718cce13e4919443b8cce15cc21d427f88e2171413f81bb0b8e14342968139272a0fcc3c389db117a2e541a18c5c917b1bcc45e866709f248bc40196e307a91e1e13f850d02724e542e3852d08e206ec2bc85d70a221c8c9cf815912f6106490a923700ee226c8b68a7727ba175c1e98b630cce15cc27c878712fa2d9c1c484ff119d29ee79484a6917b0d0c62d450d84fe06ec238834b0a1911c62e2827f0376271c1e9847113b622f453d834327ba2d6253dc139272a0fcc2e3852d0e061bcc39f85c503762e541a184730cce13e491788030f6221b444883d50dc21b7c3a5838f0d321adc2c89239033217b405c84ab0b5611acb7490a2917b0f4c13f847103760d0c1a593dd168111ce9ee8b5688e31cfc0dd89c70b8e15e42eb85112cca54441e28723273e056432a959f14f60b847d78137067201cc7f1837d8b5e1a3c9e6427f87a61dbc13f83530b8a276c1be84711482296a238ca4107a6070423888bd117e15e45948b5d0b8e175c2888723079205847bb84730e9e1eca1beca4106f911ce0b087230f661ddc104887920f64c5c05844718686291a1bec34b147109fe1e9876f07a607040c585c70af2175c288873f078e16bc4df96e904fe17b41be846f08e211cc540800f027659dc1f487012146302c8394a818bae171c28885af08e211bc2bc92d322f2039c86e8a8088e7171c2eb851117010df628885d70b8e16c40c5873f0b5e0f1c239837d25ca1e0a13fc1c116d209fa5c3d14b13b12da61e3818b0e7e171c2888b692192287a5c0d5230b63062c39f90db2356544213fc1c1078e1cfc0c596e90bae171c28885af137e432423585b125ca22e43c18a1f071a09f413f8ccf166a1b2c83985ed27a6428a2d8c73f0316171c2bc85d70a22436c39181610b612dfea51939496fb1c0c20193bc86fb171c28885d70b5e11cc1be837916f70c0c182900296d3175c2e3851103161cfc2d7846b08da0f1cb7489bf0af22ca48bc802b238601bc7bb931516bb1c0caa14b4d860e400a59dc6190ce52ca609d88da962f04c408a4b15898a109c7f14b0f85aa44ba01bc6c1006d2c2e1f486149607176439295ca9557236c7f14a818a2202c41f4917694ff428c83945d387de0fc42e94a7b82b20cd253bc5c7272a05f47a08a7388860262320c5c50c810dd67b683750c2929b63798f5094bf04dc46d4a5186e64ae41bc41a3a45a068c80b85391ded2906b8a910a943f5a3c79c4a0f872655124f0cdb50d1d277e03784c90f1527767b6919293b703042b1923093971444ac48fac9393133417f49bb880614ba1abc69f06ad26ce5ca91110a5126c67cd86ac935f153c8e1493392660c5a135c2d520b20cc4a3c826b04aa36e49b0499d817e37921b4c13503de0c521b2c36506d20cd24cdc74f067126662d381b6932f0ac45c3448b8916034a4bfc74f066d25ae01080ce919f0f4c39c861f0ac20e3c20c88cf07a9259eb588965895212ac1ff91c8928713fc234933f0422109432b916a9267431c18a492f89fe45aa3a7c5611b725b02312c5bf0e9e45c431248ff824e23fa48cc1d503a608fa484c163111e3f8caab4901a50e14823abc6bd073a1d5a47fc6ff11a5233e8f988028233405c852811891631aa49a848598a2a44ca41bc093180920ce09a97048e1f137c38747f78d6e1e223fac5c90fdf13fc89c47eb82c242ba3e0c2330f671c8c1e4939c8f131e2483947a18706537a3cace1b20ee3a8a3c4c3c70abe470a3c1c3c703160df23bfc29729ae0a6a3becfb9264d1de611c82c28adb))) (q (ReplayFast.packedGroup 6 0x3e9667f81909dff3c146d484351dfd3e667cc8de4936f02744db49c987de0fc44e44f999c3603dc75f4f979b2e379407d8ebe843308647434f8d845e5aa27c0c6e728553df603681b329653d5e76082291b2d39de73b8d969eab12547814f51801e5cb27a3c26304b93d1673587c71d793cfe1fe8f909e6702a413c88b29e2f0d245214e779cee3afa780c285248d226603288989df7098c0664ef78b365d5210cc2191cd53bd62cc8fd09de716648f44123824628ea777c59b244d3b260aa81b6893f123c24f4eb9a44a1292755c0432859399e34686c89b17396c7f942fd85fa3c2a65fc4f9197d36066c58e67042e3602746c469267d36ae03692cc9b4f36ac78084371b4d36ae21884331b5539e634891fe843308646cb4b419682379273bc0f91c35398e0bd81750ac139862e586189cb71774b874e29a2f206da33bc64b0ced111622282469c0b011c9c14dd788fe299a6c4c6f901b533de69f8d2d0a3633da6b0d3db1ffe55340c58fd8882710b42094d3184ca34c2508c4c114220b0a68ac6911a29350e69892a3267534c601c8fee9a2b09d49364d1180da1e2a667c637050e4eca1fbc2710d6900ee01d8fa507ed2a9e4f48081154d33361938204999755ec5b74cc989823dca5e5c07f1795330e6618ae707422b6264ccc9907260e745794cc387260e6456b4c9d8d7a3272349c6932cf1330609c8ce8997b29940418a1c997703740708b7299730d246344bcb81022f2a64ec6bf1625326e345949f01ae098264ccae707522bfa64ac0df15f1323e37c8a80854f17041534c818d3e2dc263fc6bd13fd31f6350908298f30614a744c758d421a7c6094c618bfa182c3564c5796460d1c5aa483fa59612a425285a32615066e2df90b9107e20e43db889103361644a7043978b8a1a7c060839698ab48bc4484c538df229aa626c09d087a2dc2623c6f91911308e04e8cf316c124fe04e80c116e11abe09e9655291511160219200823b04742228a830eda1dbc0b386af0282036c0908c748d5f1dbc0b382630b8e15e45c38c230966472c49f83e70d5d24fe13181670ede308c25991cb04c62e1c2bc85d707ce17b449f93272536550c7dd4c2384c62e1c2bc85c70a22175c8018faf28ea1ba48cb8e5904b63752541c11d04c60f941c64881ab1226c2357c2630d5d1116222876c88e308ac6ea444588e204743b788810e620604222493f84c651d4a9f919716164c9a440c1bf1102308a46bc6892469223673f82f31dd91abe993929b2b121aba238c11d08e2223462b86fb0a1a0472446c8d7037e223452248d7813a30fc446c6fb0a1911c6238809d197a2e0c0dc8a8288e311c40df81bd142511c604e8a6f013a06ec5bb411d823a11c444688d69247402c8c748d791ae0474238892318ae060485a80db0b8a060406e918f0f76405c49f8197189a045c5ca8e79188d248e1a7847091af0474238888d08e202741a78c3e8fa743ec609447188e21db23e5c5110fa511c608e913b0ede11c40df8a4488e304743b781bf0ede28d4a4186fb275a036c2bc87cb11ae298c49189b3220e22544488a75022e206c422847091b3199c91948d78b8e144446b88d907020edc0ae8c5509fe54fc1a690c91446314c5ca841f20865952629ca7509f2314a62ac19f14fa037c2738c53172a140c259897301d638b2629ca7517d2199c4be4c3b93b632121b3c36706d60cd23f7c5c905160a243f74c17810201fc5df4bcd835a3d1a42cc167038119ee7b68bcc86bb02e41ae411d982e1dbc3b681bd069e2d442e288590e2a1cc42e285770af204744ed8b490a520ff45ca86f3022e234c466889d0cbe47647ac8b4a823b1c5439885c50aee059c5a380810cf623344ed811d09f21bcc5a48b4b200613fc08b83e51875312637c862490b3036c0908858987739748eb8da8985f0ea429b4563813a06fc08743e38afa05641f1906f0e3e1bac19a439789e6158c1cb4c178eda027460b81bb185e06fc5a24c2f837e06ec04e888116ed305e04e8c171476308e0de8a04982f305c0de88811425305e04e888114dd1f2e1548a788e4b1c943e54c15809e12925fec6f30df214b40174bef8d6e560a5e9cd6109ce43d25b3c0c10b0d2d066cb80f51c352c2e06985cb1cb11416288949d0a0a15824b3c73d0b3219b42be81391615248e2e290be921f41c47da49018276172cadd409d813a54a235dca4b07ea293226fc4df0cce1aea42cc5690df22402423c5810126140c90a84588cc319844234739a072558a363c3d3085d0ae635f82b8813b4f7404e464989f2467a286c6a10c92233a284d19f0a1911ce2f6861e85d3139c174427fa486140c9228ff0813b54ac5e9809d0d8e06ec37c85bf04fe276c239427f8a121c8c36381590b7e1be40dd93f10b020d449d4827f141e172437c8b21121e13fc234873916c6216408f490f81de2d9c27386bf01c222dc28182e916c522de71f8e3d0faa51b436545098d8e06ec37c85bf06862d4cb71954488e7283c5b2409d97a654ac36381bb0b021be42df834b04fe02740ac872321660f149d4959f0e12248c4ed835116922c742e4847309fe11a408f8739168d11ce0778b4b09ce03842f68e3e813b0d0c1a88b1f0b7e276c5ac890f12220d2c5a085090b920d0c2c085bf0bae13fc234873908e6593c08f8f470cde19c428a860b0e3a) (q (ReplayFast.packedGroup 6 0x1bec08289f315b22a942c081590e460f14a8890112a1a0d9c392877705be17b42f480dd09c214447bb88dd279a16ba270c70919be4c040748dd11af603ec71f428f87ca2164147437d8cce1382147c5c505120f942ef8a83070e041425d828f14162d142c086fb067e2d540ac872306ce54342f685e9022e276c9d688d316e200bc415879710d612e428884c516e50a3e0c085c505120f942ef8a83070e0e3408284bb0bae17b42f585e903820a3c0ac8723078a54441b3817d0672045c32b81970f6220e485c802f0a220df47bb428f8bbe2a0c0c092310b8a175cb7287330a22268452f898f183a25d437d828f022e4b7c0be93950bfa1814305898a851f03740c09231134217140cb88d30f6e1eec43e882b112e06844dc87490a72150c33f86990e5a1fbc58a9139051e211a4c7d6e50302175c19f8959222e1eec3df9017105e1e6c43781970972045c33f92df02fa48549ca892f0d861b144c749a1986e0cfc634498f8bfa262e0ab8153207d1cce0c085c5005e4fec2b493ad2046307408b8719242a445c3dd87bd1ebe211428e95db07e6116461a467fab9a30e2144c3e510b212ec1f2828913e612ec1f28289151e12ec2c085d50ede19fc57383832166043c56c86a102a21c642f685e91fae2a04647850f0b7a15a43a4888b112a2244420883d108a106428e95db07e6116457a467f8b0226842c085c70a5a04e47b286f3272a1eec3de83f320724aac57b83110cfe2bd2144c3e50bd217ac2f684bb0ede07045fe85c513b60a2439f8383021e1a8405f850d0e922dc44458895112620a43da879d10de06640c9817f022e5adc26284b916e50a26144950d022e04e401785690df24464811866183022d82144c5c513b60a245b08b7116aa1cdc38c86610a5a04e4188901d0de64e543998b6e8cc31cdc2e2802f0a0e15a488c88cd022e197c333921508be2dba144c5c513b60a246348c590e6e1984017852d02720c4480e86f3272a319c399c89107e619fe27c93288cc31cdc0c085c50a1e4464a708117111605f490a8f95127a051c0d090bd08c603642668c6a85130e242e289db068e414c642898f17660794330852d10920c440ab81530512524a330c5c513b6414c642898b0e3205440c0802f188e15a48118117024a485482d87bb0f7a3d7c81c88450a3a37ec3a495db0e5a188433f87330cc1416e0d090bd01b23dd46435053a416254c7ca86f92cc200ba828cad5069e27fa824c6bd2ecd41162d38fea910314444405043869e2d12312d3fb005e18949d68a3aa07f10243c3802aa03f091c11f82091675404e9dc90b6a0173214ab58c829faf14b440581392a1a1bcc56c8749288a222a7b2c80b02725434626d20b15b1268654085bd191e415c44588951f2a20f490590b91fae2b62145ca6706222992144c38905160a244c68c8516523d9425548478cbe19a4333824708be2efa404c1c103161e0c92685ae8eab276c5334739989a2d82162c2c51bd912ee1e9876f09761ce4ba48fff07a60e1c04e87232a220f140ac86b706960ce454481ff073658bc3aa83d48d1f14440c585c90bae1c8ca8890db02c217ac7bb868f1f8a268416f82e104fd1ce625d81bb1fb912ee25d83d30ede1ce48059749068642cc2c083830b92027455986a120260d443a48aa1112a22444498897103620f4422886f10120f541c790430b0216f42b490b90a3a045c1f9817d108e157c56d923909f2581a809c6f30df214b4570500b8e7212ec1e9876f207e200e04e900b1f6e160480f809d202620044019039108a205cab183432087409c57084f90cce04e4919503f8e4602748058fb70b020564a86811702720c0c1c783d510023d7c85c8aef28322a5a39cc3d30ede06ec39c87eb20091ce60dd8739200940be04e87a6a04f2b6c1888ae08e730f4c3b7872302c20f2418181bb013a0d4c19a89f1060a400c88589fb0e722002205c1d50bda132c205500f85b20cd2205c1610bda17242eb91e3132a17ac2d285a90b5a1cec39e806d1b7245bc45886151dea12942059370897712ec257c3d3070e1dbc2578fff813a5692257d5110d6e0274257834b159912bea7d9039013a13cca0294031ffe12ba25dc3d30ede027425d900f200e0e0c35880d306862b7455985ed0d45401e04e9007203e404e04e83432ab22a2a803c09d0ffe20047ca9039200e404c80fc34315ad404e04e920b25562b72807c4bb0376401604e95ac8f4f0d0c4f744bb8e4640148078fb70b020564a86811702720c0c1c783d50ffe20047ca8f5f2166027425d87a721722bba3d3c1850f4d3ede1e98fb68977027454984bb1519403e802900b87a62162127c09d15262a3454284f3049d401e54992ab1519401604e81bb0fd60d4c4fb89f109e63fcc95582d313ea224c32f886f2822189c8b9430386060cd2601c9e7180627c27ffc69f29c93fce33384eb05a53fbe23680ea8903208481c84809fcf139c8b34fdf86962a22496c86d0dc11a8e27986a312593f761a9809d069627b27ecd4f12cc13f5e08b950c9b8703ec6e14fd195ee399457a4fcd90961c327ddc5bd11993ede04e842f13cd3bfe0178a809bf716f4a704d8785560ac46c34ddf9b82373c07d8e3c9b8303e407a8dfa9b4f369c6ef80f91b81369e07a80fb1c2526de6d38efe879b1a141e64903936e240a7d3d63b01b5) (ReplayFast.packedGroup 6 0x274162c34315650a261f2876f049e06ec85983830b02056c08786a1072a034c35882c505122a0435185c702720fa45bf42898b0200bc2e38f4102722ff4a538749085a22543da8288858b034c08786a100ee1be43a4889511221ed441e864905122b6421f8fd085131ac408780bf0512024c1624395849e0e0c1f2810f0d421dbc0dd815b0b920e5423b8a810a5a04e418893950de62bd41f987490cce13e462a44778b921a841f2815b00ee2ff4017874902720c449ca889511220fcc3da881b108a0a242b986670877467421d4395821e1a8485980770df21d244488649072a2bd456c843f81260d1c552439580ee42cc08786a10df21d244488649112a1ed40dd82890126143462b4289919e2dba127c1bb051202741f2876f02b6163c1ca8a8d049e2a4c0498ff30e190e5604e817502ee401c391843f0e262bbc39b839508ed1c4e2eb939519d2110c7f44477854e0be221fc09d0b7a1be421f835115d62a8cab584768b1f1c4c18889c716f60a241f283890ede056c0ba858f10051c4e3898289013a0f943db941915dd1c4e144809d0b7a1be43898a0f15191c4e37c828902b601dc1a885bd013a10fc551839b08ca11de0498ae888cb199cb37443f872a5512144c3e507120a24573880b07ca1dbc0ad843f15ee4aac4458f9508ca2a0409c939519d225ec626446595ee4aac449886f112a20f444584f30b8206142878fd108ca24f40498af908c62a94280905f246910fe1f288ef11e60bc42c0816702b601dc2eb85c908ee14447a0852d02720c449ca86f315ea0fcc2b9866709f24ca421f889110321d24441869d0d361cb438887170e261c64b6f878501321fc4ae744778b921cdc1f2815b00ee323c540850f0ad216f46fd888b112a224449e883d08c614741f9829309aa140c8cf8af4851306ec1f2876f02b60a2423b802f0b8e04e49ca8bfd19d225ec46e88f888ef1dbc37c85ed11f205d437c807708ee024c04788dd0e464fc469a81810df215a42e2889724621cdc8a98bc1111622543348f95107a233428e854320320fcc0d090bd05ae5a6c06c8fe1195511de37c85690a1e1714805915319e6222c44a8891127a20f428e84771942106c8cf48f9927e308a46ec89722a6222c7ca8cf32416030463442898b8a0f941c4876f0b02056c2eb85c917fa17b40ba817711ba00bc2888b7b138e0c445ae9395299e0fcc2c788f916aa1c345b087190ae6199c14448f991f213e447d8c828b1f172429687010a2217b42c085d70e464e7c80893f1066e196c3b38c0511625b0c7be858e91f323e46418c590cce4ca40a88ef10f7a0c8c60448f9a2a6414cafd889091bb17b42e48bfd07ca0e243b7858102b601dc47c898b012623741c787672bb20b0c0778cbb13065b4c5b94983930624c45d98c870f7e19a427386bf1711262e4c5870d16c213e40c18976931706044c18c8309f225da4c1c5690a1e171425dd15319e6222c05c893d1f1612ea4bbc5c50cce467c8db87b111220fcc89348f98ad2143c2f685c917fa17141f2815b11f2024c4bb915319e6222c44a80b9107a315c49e84bb0a3a118cabf4977ab0e316247cc3e512ee13e433385c90b8a0f941c4815b00ee23e441d846907e60a4a47cc8f9233e25de6418b6f11f7414c63348f98f7a22446fd91530b222d846438c5902a242f246ec089011e056439193f12752404419c82d705b200ac23680c9052612ac22188b12ed6195cac146a395ee1a8c0874897813a171461d4293894a0a4c2534847813a23ea415c9a7013a23e23dbcb75013a2a5a399c09d15191c365b7809d152119fe2b990d289c30d3c61b44bb8e6e143c2de86f91bf62fd492f8894883713cc27c8ca0867b30dc19e8c6886cf29c45328a5718a6292453587370cce1c647dd42898e6e23320adc4bb07ca056c20d8af709e60a241b389f3069e0d245648ad902c21dbc34f90af23da1c8c5738b7b0e6e260c77f8af92ad647e457a816d0afe140466c91328837106c131847502b612ec1f2828906ce27cc1a7857706aa0d245648aa515b20e0c0f2876f15ce47b439b830516f63bfc64785bd29c22254448881b107a21144e290b90a3a05b44728d848837056c25d83e505120d9c4f988f106922b643b78a7707110d9e0cf880a82b70a241f284bb0bbe056c5418105070e062c0dd85d729ee058486d87230bd202c47bb8624851f0f943b7415b87ca1dbc14481bb0976175c2f685eb0bd2056c1c187eb03161cfc08780bf0d420a3c0178e59110247dc6f6428f8b8a31242b486f914921d2438c8895112220f4422851d2bb61cb41f9941d14c9056e25d83e5051206ec3b785c513b617ac2f6838902b60f240b087b323da1c8c9fa96f506062dec16c802f189215a437c8a5714ce454c679840b112a02e432b883d116246520adc1bb0b8a276c2eb884b0e1a0794147851105160d244bb8c5912ea31a40c187372cc20c445ae8b2918ce199c04084f919b6335c6d98813299e118c174815b18d50a2e5bd85c513b6230c4608a571492299c14587370e322d74333857309f2233437993bd200641e41f9811722461ec440b84390832106c5348c0b125d0a3e0178c4914ae1cdc52487190b8a00bc629856929c2233444a865f0cce20f41218a650a3a15fc230920c85130a241f2838709760a3c5648a8f0bae1dbc1a7833f069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe349d147d3871a4b123dac38d12651e161c692628f070e349cc4765871a4e323aac38d24211ce61c6938a8b6317742d84717822a503a389c30f13c11bc627c975a8aaf184437840b18aae02c223dc5c708f51b8e08a93fe8d470274ab4468f871a07bc18f804b052919661458a2886bf13ec2c941cf8e620e340c18f3b201a58941af82c70de61a6412481ce8c4b058432c90da8b1f0ee40f282bb1eb653342c745d181b24054a6645938dbe1b7432f8699048e43dc14f420da6da08342c7c15f238501c62ee8d190dee4db44d780708aef11a427e8f4b171a44e2299c35313e114361a48c668a1344ec5b544f7a47621e21cacc6f013a2b8a0d1ca9b013a2dda092c09d15e5028e1d380a2823759fca9e40a383061cdc2e781a32c8650ec428885310c63e543f98395024a046c604835f1e76028c371814f21cd138e7298ed10a363b92257c1d903ae1e0c4c6447783ae218443c443f878a2de221dc4e30d7e258203dc07b030614ca205ca27284e2faa1cac50f0b7a210a147c139051d0e361f281150ee50e264a9920b0de61be43dd80db202e14b42e587d2870f045c09c911901b50a2e2e2828a86d71bcc37c890101b50d9e13e8ab88623591406d4305ac8e2292181d5fd2a910a4e2bd89ba851f172caaf427d89f2020442288170f5209f2145c84d10a6405c81c8cc6851355245c584f70102215440b87a902d509f60b589c484df0604491424f8e6e060c40941238a320274090812281e317540a8871901e2482a0c2c18515cd07868f391ba833701a47ba415b8af23d0403241279e822e54032c09700ca01a47bb411583360d4c147819b013a049c08a89e702b607843f58fdc83c3066c04e81150f4d056e0cd8115013a049c4f3828f07ca056c1c389f1068627bc3d983c906a247b44f4830516f608c44fd86f907263b2a0cdc11507ca066c4f9824f024e0f940cd8a8f022a27cc3b781e10fd60d2456c41e1824e0f940cd8a8f022a27cc3b781e116f60d248f68ad883c30f941c4826303362b9c39b811513e615dc0938a8f0ede056c6478a810b7a538444a8891103620f4422851d138a0d541a48aa515b207943d991ed04620c1473988e509e63b6a0cdc3e5024e04540ad819b070e17143b7826f0c4a15e42e3892125da410c0f0834f13b630da137c76f0b8a230c4608a0b0c4a1d540f0c5790a22062c1e381050bae17247a084c50b5e11b4714806328de1e2c34792e50f05066e1f2876f022a175c13e83830e7e043c350819b0d6202fc0698ceb0512078401785c716f620220cdc3e504fa0e0c08786a10ede04540ad85c90336078401785791e820c448ed809700ca01a47bb8765238607020f0c6f92025066e2e4847507ca09f41c1810f0d421dbc39f82f1024e04540ad80770bae282c0c587eb017e0a4c5248719017e1a842e28c53005e1d242b4819b109622544488893024a20f442286490fba1474396826f0cc64b0c0f0427d87ca1dbc093811504fa0a24624802f16f61ce48f685c507ca276c65c42898b8a1d5213ec3e507121dbc093811502b617241448c49005e15e47a0831116ba025c00e801f00ca01a47bb875d0ec61c8438e9315116211acb1985ed04fa12aa144c5c907ca1dbc0ad88c31182282c14587230f6605842f683c905110a2e1f2876f0516292438c8a5703061cdc2e485c518a600bc1b390570a1e15a42bf8503112a233441e865f19e6147405c83f3094e3d642318a690ba2164a149d1f70af239644408dec8513019c181840b0cae403c45891cd0422025c43c857f023e4b344b2424f869e2b22093c3e5033e070408ac127049e12bc08a4127849e06ec08a809d1fbe172412783e50ede04141c3838d022a16040ad85d70bda05dc09384690fde0a4c1f6804908760dac0498087299248847f180c92bf216ba093c28900ee049c049836b869602741a88a9e824f02741a58acb159e2b4427c8508822b093c1f2815b022a01dc0938ac915ee1beca02834d09e622544488aa5103621140498af50ae64232093c76f0376049c01785c702ea05dc23d871d0e25049e2b4836b168a24fc093819a86d70aa4a928c36822b172412783e5070e1dbc082838d0b02056c2eb839511e223d456486fb0bda05dc1b5846905260fcc024843b150215a42de851d107222441a6833f0e922a9456c8699010e04549b884aa86d7056c1f28395049e2b2437d876f070e06ec54781770bda172408285d715f2325414484e70e1235544438e3f06d6018c21f4395849e0f943b78105070e0e340ad81770bda17241f281bb0bae0e5404780891a6a2e549fd8709005e4eb44ac8fe308ee1fbc69484c488ef2d1461c84e701be355471f843f9fde16ba1cac15b02ee17b42e285c907ca1dbc0dd85810bae0e54234829307da0fcc024843b27f600bc9d68c350cce13e441d443b8a224b7c86486130e3a5b7c7f1439580ee0a249fd802f275a30e45a28c3509ce06044bb428982ee175c28892df272a181438e93c91cc5093e1f2876f02b6093c1c190b30512027421f83950876024cab4443b998211da1cac5c902b6093c1c183e50ede42cc144843f013a01dc23b852d02724e5437983f3072a0d0c81343958ae6199c1ca86a10e922254448881b108a10ea23bc09d06862b8221fc09d00ee1be41ca86a10e9222441a183511542024c3248ada872b) (ReplayFast.packedGroup 6 0xa479b83630c2917de305945927b20a6c99280e5009a033a204c59b030e36d4ade976105d905fe03882c9195a13ec08291e30d6e16442e983e70c8e41041f2885710de172c0bf8fb3021a04f497980cb235e0a7a0bfc071059232b427d810523c61adc2c885d307ca01c42e585dd195a04148f186470e260f9c1e081610e46567c16484770d9617cc0bf818703120e2c367840888ef18143628a1f05d910262e5853107da102401587770ae252044328477052d174e820885320720a2c5ec915325561bcc5ef85290b96410442a828b04fa2f722c8d04110ae21bc06d8981123d114e1a782c880ff01fc61e42c988a6062c2e980710b2204141dc884d09f6214c81c85f70592185c45c86590be6501419f8a4c8be714442f94659943e5d7a30bc38105160cfc51345f788a6062c2e980710b2204141dc966b146e0a2c1a38a25142e0e0415d86f68ba7114c2c8951121b61adc1f280d929be1ecc12481ff109a173e42887df056916462e785910ba6520a2c8c5cf08a6062c86d80d90ba6051442690d70df6036c42888530b22163439788d30a2220a42c2811714f2172c5ca90c914ea468c53e45d3924a173e0388a45109a185c4284505867e291a229c4530a0a16e42ef85cf0df6435c154884d09f6164452d885310aa172c80b903911a606643a4811701721a645ca960514b20fcc99445cfa552114a282c14501b5114e0388a3908a6036c282810507822e2caa4856f0de6215c08d8df510de045c51f90711366153451e95ab0ed114160388a45171e28e2229c0712c8a28e203dc47510aa205c42990171836307c03d8b8b2246172c68242c981b60b247b09258859316e42ef80db08a61bec16444d1a5061fe2038c07112c511de05c95a723f9119e914930723c5102e1e1840a88c3027465c440b83160e343a143eb85b217da1dacfa312250d760f5831e855b552442a884510a640e42b785b90df242aa0e7c7372056227480b90a52072073a07fd1c11eb501c61f584fb195a0e349a5885d10ae1e7c43780710576079407f87eb02bd05c63d08255071a22e416e924303ca0c7c3e187031f2629fa0afc5d10fee164a07fccad07820fac07f8071057616e427d934b10a6405c81c82f5055a07942b8885710de21743cf88550f523d7c1c685df0ba2164c79c86b711ba174c08b90b7069200bc4b8813b0d7e317c0af810302e231740a3944110f1057e1e084d112e2174c0f282bb0bba01dca1e939b1eb608fc23095d90af619c40af96910a090ab60f284fb2696215c437885d0f3e0e3427d85930d6e560c4ca873d01b259e4a838baa80f31c0c09d831e80e3102c07f8cad07820d741f384fb26960d5421f838d10ae21bc42e879f0ea20274106819f00e23aec74383b5055a0abc3fd81010dbe1dec03c820486bb102c07f8cad07ce0d741aa834917490d7627d934b10a63d7c2ee872302c21ecc1aa90b7005e14443a7857b0cf2026c5da86670102367207fc3eb195a0d7407f419383ca16e40c980b92ede1a643a687491202382a0c9c5b90332064c2c8811712c240821aec2bb07820d740f282bb09f64d2c42b886f10ba1e7c1e0838d0b260ace2e88ebb0566386a17ad2770e6e1d3405c82f486bb079427d934b10ae21bc42e879f10a640e480b88510fe60e342dc872302c22c3cb7a833505b21c94163835d117e24cc1af85fb0d6e4c944ca88b101b20ec452d435d830649dc39b874d06ba0d8207fc3e7081632b427d83eb269621743cf885710de03fc47d838d0f420f0423380711431119e2b7838d11720b6c39f84fb2696215c4378855108a0f0433483472b2e1b8445d86b70d7e1a7c3b48789149e29342af871101ce11dc1b5872c81ff0f041c6872302c242bc50d86692b2e1b8435b86990ed226541f380d901fe02e4349829a881713ec9a588532072405c42887f307d616e40c192772246454c39b874d0172045c379869906030c0418c43eb995a0fac205884d10aa215c43788531ebe0a2c85b802f0b9e0f9c288828b071a17741a48be703161cfca6f924d0b5e172c06986b121be119c5f645cf87821c8c8718161066a173c35b86bf0ed22fec2cc943f04fa2fda2e7d10d22e62fdc5cc8bf888cf1a7c6f6440b8782196440683e7071a1cfc0c5828b144e59ac37b43eb909a215440b88532072405c4288cad09f60f041c685b90bbe119c21e873724ee448c8a9874d017202ec08b86f30d321a7434d83eb00f60d543d7831f0a760d245f689b30b96102a29dc72302c21ecc392822b045a3e5c5a092d5098250fc3b4850b139a3bca1f5c5df0b9e22bc517856f2c8a1bd451889b30b9628b4b02866707e610e429d83eb049d2586379831e92671854491d07b2b061a44342829692031bcc08b831e91f7291c1a38a1a849f171412743038b6e0c0a47cc0a71f4923ce08a897c91df0e3498648dd871a4f92452c11527f9225e4e492d291270e348ae4887871a4272440d52329ed0da61c6836890970e34a5a4843871a344a2a2c38d0a891ede06d87b6907308c47554819845a3812409c38d20b120261c6905490070e3490e431d871a0c7218cc38d06310c7e1c6831e862f0e3418b4315871a0c52394c38d283d0e0ea4c872884d70e0c13545e7871a179a3c3c0230f0d1fc61f78b14823f13f408f47ef8b8e35320dac1b5099d1f0e1c687c28fbb)) (q (ReplayFast.packedGroup 6 0xa3e0c98a5b0ae20524ba6428b920e325a144c1170a5e0fcc24041958b22080c5064193855a0a3c1448181051600341888193032a14142be884d0df60cfc429885511a6211440b811709f62e5446c8c5a832b0a2c1568105051e0a2400685cb0e460efc3b4819524ca0f8a0cac6b7030213ec426917f10ae045c4378b95221a0652188c105001a172c2dc884d10ba215c3cf886f0622093460d431189f61c8c1df91bf2b0630b435b92bb221a02e4af28c28855b0a3c1568311124a11da188c28903020a3c1568193001a0c44531884d0df613ec2be885310aa234c4228817022e23641a68c928623241c14442ad851e0a2414582ac851f17bc144c28b001a172c2c88289168621341a786fb067e24944298a0911a62d4c21d8b6c85130a24188800c85130a2c00685cb0b2226cc9548b4705122812145c00d0b961bdc2be852d027214ac49486f3172a0fcc1458565195a213442a800d0a2215f414781390b9614b43808b95085614ac1f986f30b7213ec994824d18b510ae2ed8729077e1c8c9cf8c432a1a226c32d9595085515962c88b63109a13ec333922f10a913d6531911f148d10ee08b83bf07c50d5e27a88d8862315f4145c56f05150ab64838c328517046c536943a832b30a452c819390be41020a7c5b910ed05360f282bb028b186c2fa40bbab3a178a006c0db028a0a2c656819301b615942dc85e310a6405c0c08195119e215c437885d0f3e215442288510fbe0c4437b84fb06ae037412692512576462405d8543029e053415689510df225348c5800d0e5a1ff4b2542ad89f60d64a888c430d6e07fc15a86dd0dbe5aac3ec880f2c96462a145c0db0aca16e40c983110bc6215c437885310421bdc2c8890d05162cbc1c0843b07761cfc38496d7231612141f98b470b061b3c20f82ad16923d2c27e909912321162367c591169603bc0708e3488770c442c880db0aca16e42f1885120965bfc5a843b1a2622cfa188c3110b72093418881930dee32b485983b101b613ec92c885d0f3e159406e925121aa462403b81172a290ec606d828b0e7e0eec1d890d5022e1cf437c84fb24b221743cf8855108a159406e9189090a150c5d494310e590ec627d9259077612145f5431181b615942dc8591032632b42f1885710de2154422885310421bdc85983bb27e60e3421d86cf0b060c441d8841f055a435437c918b0e320d1c08b83f30e5a1f4c32f8f59164d0ec639f83bb27e60e342b282ff1232435437c918b0e32045c1f983b10e590c462b285b90bc62154422831121aa1be48c587190d3b045c1f9869c8d9f0a2c06d85650b7216442f18855108a1cfc1dd86cf0cc643541a381170e7a2c92367cb370cc71c64aed443b851615942dc85e310ae21bc42e879f10a6208439f859112222cc486a918b022e0fcc21d8b5b090a2d5c2c1841f12320ab422c84fd16b1121642b886f10aa2114aed94fd221910ee27d82e92e0e10ec5ab80770763197c963435789f615942dc85e310a62084060869f0b0e15942dc85e310a640e4060869f130e257c86243118b220a2c3d7834716610ab627d85b901821a7c1ab83b1090a1adca1741938cc60ab40c9895501b615942dc85e310ba1e7c42a884501ba0c448c4466381b615942dc85e310a23e5492482ad8326036c2b285b90bc6214c81c85910d9e5b5c8a9419381b615942dc85e3032621743cf8855108a21447ca82ad24920374830918912de0c462a1814f029a13ec37c918b2bb61cb495d866313810ab60c986f7195a0f9c06d8159055a0c441df83eb16d20e343bd8159062216e42b285e310a63d7c42e879f09f64944aa38077071a0c7c7b181f103de10549f6477ba8da1c147c79424862315942dc85e310a6405c467885d0f3e215442290d509f6494406e811700ee46247b185432bb62fda156c0db0aca16e48c6419381b615942dc85e310aa211437b859105160c4459990d5022e064c5a98719068e576c59087d316c5064e06d859105160c4459982ad0ef60efc27d80db0aca16e42f1885710de214c81c90170b22064c6fd8b210e5e2fbcacb477b8b2259145b6474393ae2cb2156c7310e2a15942dc85e3055a3a2a39ec7c32d9d1bde2c887da8deb0e3468b46cf8b2205145a1469d8e5a197caa0469b8cf23d5a274c4e901b51a4e2be884910664c121aec13506b9191e2f984271ed1185e1f995408c170e343d145f783b2074c18b45cd8b9a0a7a2e9d08509ea19acace459180e2548223bc33f18c9114e33c85832b9110263698ed8859301ec6a087270dda0c5a0bfc1d90c02074c3098705062d01ee30287d511dd01c60dc896308a60b240388cad020a01ec820885710de05fc4298f5f216e036c20486b705160d240c583c117ae0e0445c86590be645cc6104409859241044298f5f216e036c0388cad00f641cc0bf871d07ca22e479383630b961e2406c8349076230820bfc8510fbe01ec656951121b61adc1f280d90f66537c0ff8b9a80f70b241a782c900e205fc03d904110a640e41a48c1b2556308203dd27d01b60d248208c1b136601ea1b1c54d0e3a3eba0bfccad00e2041416491e30d6e16442e983e70c8e0f940bf83630812166c0c496551f6644f436792f3052910261f38363030e0e2c2044363820a0f9c1e081610e46567c8f181b70f664d14036934f08ee17dc17680210026) (q (ReplayFast.packedGroup 6 0x15bc27d866901ba217442b80bb0f3e21bc35b86bf24c21b8456f8adb0d3e576456e48bba55a3e5445d96611f4d041e3ea8106919f44ec5d848c995ca1cc495a92051515231e06e8b6a917f2b9458c8b97153522ee89d8bbc915f0e9c5dc45098a12327a3ecc56f0b6e1f620e7c5c5039d22769248ad691370d34a6345b98b725524428904b068e3dac57241a98d7a06a243bce610ce9218e1a38a8a90bf1cfc7f1837890430e041dd873f0851203e8538c6490130e841d38b5e8eff1dfc55647fd83de004408a85790b8e1ff227ac4f514111ff659480988757298c89d8a08874b0eac1d28a8a87531e8c1d48ae48ff729841a78c308ff30d144ff47f78b6e15bc33487d989f602ea3d1c3a1075e2bca3c4d4bd14c11dfe571834513f91bde54c8ae315e240f456946dd8b56166c253829109491b3e1a38a528c072b4c1a789fc8beb06041a79113174517be5579255150917964f48a23227628022f1c0db028224ea2b5c4931989120624089fe8a4315ac29045b98a0a2ab22c3cbd516562ebc88f8aac8b0b2a6c8988a8a88ef01143574429804a11da0fdc57d085207ea23bc01900220084145426b813209ac23b4565869227f2282c34715c513c63348ee089df0cfc58e448193ce0ade7b58a15056d10364c289e6851f0cfc4f740698876028c1c0800d0dee15f414985b90bbe0a3c379842904d601a408b8527261e0dcc1c282530132046c26a85e511a6214a04cd54b1cdd01a61c0857d085209acac985110a560fb42408253081a2e5446d809902ae05f4034876d0bb60d8c2b04099805602640a9817c890310a41b9877f052a4cdc96784a112d509ae2e590bb25b24cdc1298013019e1734319826a88532194a5c944b0a56004c99b90ba851f564c2be8511051e094c12a81fb08ee0fe48378053081a04c40b98cad07da00ac20385db2146158491c8429084e1b2a23bc57d0b9642ec206852f026e3c9ca2c85cc881b11dc206804f04d511de06785cd0c6a09aa0fdc57d10ca0fe429790bb026e07ec793428fa5b215f41fc906f10ca014c8fd8295051e0a5a21dc00d0dee177c201441da1862a72201c57d0a221db41f0c1590bb61c8c3a78c4287235bb44e54361ab2607a40f38afb1f0248f4484833486bb0b84a524311ab261534390871d06c624842cd867a86072bec375841c860319a41c842f5911e1c92101d3f3027215f41c6852d2ea20c7c18c859907da07bc101861b05150b2e215873f0776176c09c87290afa0e3428882570e060b2c046808702ea024c79694cf04822bec85d837727763f8a165c2570e7e176c1c685111092157c0ab92391eb62bec1b990bb0d22096a12bc73f027215f4ba8831f20e20d741f68fb50c36024c79682570489064e18f819306310a4e37b800d0272552442e879f0afa0a4a144c6790cea17e4144429389f6037492895ef2515087610e8e90851f1284b76428bab26513a144c6750fda0a4a136c64b2471095e37a838d2b2600ac7f1837706f20b7412b924284d70a5414f82550d55080e183890f0a5d065638093d483270c1cb8f413385aa0cc4099801f299504ce409825504a60b543a0814f062a0c5c09d81330e06082a0a7c81304a620241c6959303de07c4447826a823712947e084a68147046c0a787370146064c2c892a906061a7c5a4411b829e028c0c9811b0406164439b83030d4255244299039202e16e45ac8b39068e0bd4593411b829e5524429901724ee02e442887f30ade046c08b873706061a645c586f30306064c006831f032a15f4ba8950d1f6a100c9e5830126e906560a780a303260654101873706065524429901724ee060c42887f317161bcc2b7811b022e0c64163836104d240e42c885b916720bd41aa8b26829f028c0c9859116ca053c2c883051685053e2c880a303262d94aa48853104240e41658b3304da0a245a940fd818213c441085b901fa053a144c00d0b2216e4277869f068e2c841a48a090272212c3798b670e8d09b605185912a922144825800d0dee10acb7f8b6c81470a240b3826d0146003428c859105165524954964719fa218a145c00d02ce14641908940851309b405181932a924aa44288f95051242a451f4289840609b60518181032600342dc826d0afa0a2caa48853202e0a241474305aa92214c81c9404851f30ac19f8c5c851709b405181932a9221743cf828b09f65d02145d54910a640e480b800d0afa06042dc8c2b0df624940cc922d069a1d24aa78c970172045c5db869917f2310ca8682bb045a0f82051c28f0146059c0068519060a5522051c28f001a15f40c085b9014655244299017051313c406090cb0d3e03f681c88210b0e3d3414440a38146064c18840a3851e06040c980fd0b0a440c006842b0642059c17889cf13a2028a07ec00d051e04e42be950d00ee064c145954910ba1e7c27880c101f90a2e006828b085704e42be950d02b214442ed866d0e460efc621889b07d636e4108803f27960c7c381842a851f064c136828f2b86080cb238a4c851f09b4101819304da570c19082f11192231c051c56f014509b6147884d10a23e541369117148d0c4642688511f2a445c62e428f851e32b4391800d109a2144414826d0d3e4af452e80dd0ade16e48c48147287e4d3452c426d909a215c437828f10a23e54872826d231d0ab62fd86031245) (ReplayFast.packedGroup 6 0xe3427d85b70ade178442b886f10ba1e7c034407b869227b2033c067117e01ec54c8585151501ee03388bf07661cc481588a320ce406caa4906115c5019e03381c300f62a2c54683a1177101ee03082bb00f62b8c10e86f70e32079403c81391096053458294930cce1ae203cc0db0b7a01e203dd54910a23e54830889c80f3079415d80db00f61be4a11865f03f61f0a033c06105760e041dd806715322a2caa484fb067e217442b8a890f3e21bc0f2806985660d7a033c0610576070c39f88210776019c0348ae3075a037470e932d297e0cfc9fc8ad280d3144439f83bb0702176c03082bb0ade552442a884500d25b3c0f282570272197c0a286f30e5a48dca4987111cc501a6aa4885d0f3e21444148f950afa1444ac9873f0bb6418406e88e9158a13ec4dc86fb2576040456f80b900ee3b1ca3a83031a1e0ddc0b981371fc6109c2b0871d1f020e0a033c06105761cfc41083bb0702036c37c806715c60eb406e8e1d1d964cb4a5f93f90e11019e06d86f90576219c08b873d0df21c24763406180f2018403380690ed606f40df8115083a179407e96f911762c846178b2c81fb0edc07e8b2d069e429c0f78b1c81fb0edc1ae81330be901a603381bd00f206fc4f4876b0bdd019e3b68107037201e4034807100c20e340b080fd175a026c1f38bbb00ce10f47268d97179e036c4d98bca820f01a40308079020e10ec595913b17a9041e03c806100d2070c1f2810701462eec4578b2a820f310c85982892a22036c006870926b62e84686888880d301e40348aad09f6041c26b8aae820f01e40dc89e900c205841de85dd09f64d2c42990390b6e1c8c5d691ed01360f9c1f28aa3217e2a7c1f58067020e14443a7857b154e19e41138d9c820f036c3bd91630df2492a034c079150a2ab427d934b10a2412c0348f6b155d01a61f381c300f22a1455684fb269621447ca806924922a8a034c07900c242cc1448a9f01b61c2437e88fa80c301e408381bd00d2053c03088cf163d01861a48060829f1dac083c07900c2059c0e1806900e20d245d7406980c201e41a48aa080c301e403081bf037a28644f48a010ed6447c511406180f2041c07e80790b8a01a458f8b2b00c21d0a07ec1b900e22882030c0690b8a01e40e18061163e2cac1dd800d109a13bc2b787190afa214c09c82030de622145928b952d1203f459340698b8a01e40cf818100d2161c9b19025049a2ec2034c3e700f2067c03083bb070201a45d783ad1d75041e03c89e915422ab40dc85b7049a2a1203cc3e500f101fe03f81b913da190c4f8407f95322a249548a8c80f30d540838079037a06fc03f814f0ea230bc1d5414f80f206f40df814f0ed6284a0a7c10700f206fc0f88a63074e14da099c2d50266053c06d8fcb062d041e03c817b00fe0edc1ae85df037e1dac0de85ed12da041c08e41f18ed601e20f7c13301b5041e0a782d50266422418b81070f0905ee03c807f0ed606fc0de8355068e281c89d8a5480cf019c6d888192d4a44dc98f409b91b61eca03cc76d07ce01fc0bd807104520f040dc85dd00f207bc0b087230f6647b41f581f10a221d3c2bd809b0d3507c606d877b0df23b1a0f7c3550d9d01e61e081b90bba4b84a6f88b90c4a208439f95930dea59ac12a82dd2642100c28880790cea19ec85188d1119641cc04d81ef0caa15ec6c58e2880f307c438180790436232c294862b0b99100e06d86f9080619d438296dd1dc1100e0f888cb0eaa18acac2829e845301c40dc944683f7045c4d6417b87ce100c114817b1a1614da0bdc22903f6070c5b4817b08560b6406d877b0df234a41f085830cf213c20bdcb69061e0f840bd85830d3508a60fd81c308061db462190b32a220a2432b870926b64da4686861b253a19e46d182291dc1100e03f81fb001a100c0e142898afa14441f041fb8eda01fc0fd80a30a6e08764048b6b10120eb463141fb87ce0a241dd873f26de070c03f81fb01b600341dd873f26de4c849f983470cd21be410e81f103de19d414588d100c62d7c06e8e22843b232c3aa913502ee08746d1428987ce0eec39f936f038601fc0fd800d113507ee2be85110776564c39f85db03f6080c09c87030512234446581ef2dee2bec12a90bb06ee4eec7f190a32dbd07ee1dd88210afa07ec1358877119502ee2dc89f080ff103403f80bb0a0a0f7c24045b993fe3de44f34481837e06f41aa89ff13ce120406e87150492213c40989f08a0b10340df8355069a27b2206c0bb0ed901fe05d807f037a06fc20688c913dd10363fc871b068a103203fc50501761dfc2db860b15ca27bc35e92fb1e5601fc2e98adf10ae036456d886f1e9616e2305c5850ff116e68b98adc8a0b06e405d85048b0b16dc4eb45058a0a15bc2dc858481771dac43183bf11a6070c1f380bb06aa27f205dd1ed2dea1fdc16b954910ae21bc2db856f06aa19a427d8a2b115202ec34c869f0d6e189c4fb89950c164bf23fbc10517de1fda46dd511268a436a469c86311b60f9c5b488d308560b6406d877b0df223ee69483e10b06089cb7048d398862da40dc83bf020a0c3cac183e10d6e4d142a5817b11a5236e62181b9216654441f386b7268a4d6c039806711a7234c06e87f71531234e6b68cef069a020c73e8aca90c71dac431834706aa27ba431c1b910c60d1c57195490b6e)))) (q (q (ReplayFast.packedGroup 6 0x4ac015411982320d3c147412b86ee0b9433d4119a0a22a244f692b32e15041e0df806680f31cdc09d97032245019e0338061020e04ac0518079023204cc3b6413b8e6e060c0f2838d05765dbc14b80b9049233cc93b86f30f5a0c5c3f9948e82670aec1c681b903ca0854131814507da23544cf8e4d087a3d1208cc13b00f2041c03081b900ce04ac05181e50232053408b8132829b11f488382c70de60c5a09dc067023201e4083838d00c20aec0dc812b0146079410a82630276294c21e8e4d18f639ac06d89b30f8e31dc75e84f90ad63afa09dc3a1023301e40dc80670256028c3c4407980ce04ac030810700f2028c68581e5057604ec08c81cf0f7649245c1413b8146142203cc12b00c2041c0f2838d057601e41df96f50386310c2158159202208241f5877b109605e40bb93a9273624cc156862b1ca901e603c81c282670c5418f82c70de619043c4407980ce04ac051810700c204cc1c3813918c61c6403c4133843a079415d884b029a0c543799493058e190403b8b6b08ca3242095c10702661db41c683b92b2606e40c5806103ca0aec3d088210e7e22e440196cf0b1e095416e966b03de04ac2e585f3137e05c4921813b2cea38a2095c12b0f8504ce3b6810700ce01841dd873f038642cc09980db001a5b3c32f87c3022e171437c90b9135a20d42a187191f2a477c5af4133a1661cfc1dd85110afa04e410196cf029a1c0c0af41078eda041c03380610576041439183bf0ed21adc09980a3029e06e43fd818302f6290c3cc9231189626cc2e58c4509f2199c13e953882f7019c08381330146018415d814f037247b41f283bf0ff61bec6798ec701720e2c57d929f1e71053e1f283bf020a1c8c3b481c320220c3c0a78b4f063630c20a7cc4302b21c8c2ed86fb275a036c2be939f0fd2053c8838cf3022e02e4a858f99097e30120a7c8c71c3504ce08383bf020a1c8c3b486b700ce018415d8381104204cc0a7818b0372058486d94df0f66036468884c7099209240ff817b14860ad43f087e51ebe1e7485b93c701b650fc622417b82c20efc39181050bb6178c28885af0ac2148c2928e4b04f609e429d414f82660efcb7a87230eee070c80880e905be023406d8709275a2d3c94e94c2811b14440464133877e5bd43918777001a164428881c3162e0236336857d00564e7c04681372429041e3b680670266041c0a7833f069e294a083c0670266041c2e281b902f615f40f88c25169e30c4154818112a6482c62586f30f76256c83841f18b8a1bec0f8833f18ee318c15484f9217e441c63d88951122045c40d884511b107c619f8c63055226cc63d417b81b64eb46128b4f18624a744a9410780ce04cc082806105760e041dd88212b26041c0e192e12592537cb11865904aa59ac0bd85f303de07a40f386af062248e436281f11f0e142c8ed889683e315ec20f89211cb507be120823f22aa4afc14f417b8bc6053e78b8c24820f06e403082bb07020eec41080670266041c06d8709029e4a74765414fa75a30941d68b4e8267018415d80a3001a16441c083bb1042070c083c57d2b26144408285db020e07a40f3813302be053c2cd818d27760a2c0438157048a01cc0bd8560826715f428881ef026619bc0a741efab26176c2cd818d27760a2ca8b817b8e3a428c12a8a50829f0ddc0a7837904aa564c2ed90a3247205ec32b86551cc609120bdc37906ee564c33d8f7305ca0a2c0ab94aa82bf176ca6786730abe09b2099c3770266053e014861105d504ce1bc825506ee564c2ed861521460b94a8b828a820f15f408285db04d6172c083813304825b3412341338afa14445f48619299e05cc8374107812614a41238f5b156e545a03fc06103ca0aec477852928b2179a03dc31f021a0c5a034c34913e1019e3b6806700c201a403d81b900fe24144fe8145020d01fe030806700d201ec15d85b700fe0e340f2954910ba215c3cf886f0ade04ca0a2c3bf02c20fac0f2838d0e4a5bd4391877705760ab44998e550d5218cc315831f048e011443c92f7253d04ce27d835f0d6e265406c929f01725da203fc067077e0414ac1807b00d247b427d86b70b6e067c03082bb0ade1784429885d10ae40e43cf886f221a45cc1f2807f0b262bec1a78ac715962b3439b85291bf6036a03dc06700d21ecc0ff838121b61faca8894df0372036435b824900f6180a083c34f15a501ee2e7954880d3070c0308067077e1c8c3bb82bb202201ec0348a9915e203741d38e1d213252cc083838d03ca4a7a083cad307161bec765406980f6019c1df901100c2041c1df901102b20aec0344107861e0efc08295830d6e13ec0b3807f0eb631043ec8aed0cce2ba420f8e7c80f7019c1df80610e461ddc15d8381104203a403d8a9901ba386a03dc06100ce0efc391877710420aec80882df2a220e0462196f50d6e13ec9a5885d10ae1e7c437835f0dbe079c117802b275e4c8a034c38d08560fac06d877b21aa045c42540678eda019c0348ae303721592034c5b700c2019c1e082bb09f601a447388e90ade1784429885d10ae40e43cf886f00f62b5c85f8ac5071a07941af85d10d6e1afc79c8adf11ba045c86a80db027603f607e855d084e21e207ecf5309a616ac714407b85760e040dc89ef02be07941a78ac480d3019c1e081b900c20aec19f807b03ca) (q (ReplayFast.packedGroup 6 0x46320a5c14d076a51e2093c0af249a3dc42d7408da64e35f494c40718b6e004c046807102c2049c406814b156a15bc27d85e110aa0574215872323da27ac0b88abb0d3e26249a68abd287e2ae20b8c5cb2bd60d9a0aec0130b6e40cc561414b80260234093880d071a05840a58cad175a119c0ae86b101a611c4826415d824e023465691ed0856004c40680710b9657acaa4885510a640e4b1a89f104fa2ba20a5c013011a049c406838d00e232b41f391ed02961ac406984672099052e1c695eb0295049e04680710026057455881b9024d057604683bd002605740b88cad0e4604148f687772b06119c1f38013071a0ef40b087250bba05ec0c486b101a641320c4c5cb0be61c4c365417b871a06240c382ed071631842ab8111009a41320b8c08d077a5bd40098cad02bf0f9458d415d811a0ef40ae838d195a0414ac18161077a004c5d683e723da4d1479c82ed0bfa31840fb814e82bb023404d8cac829f395c94c414d9f46245a0a5c679044e3b02093c34f13d504668a58d0882231df494c408d811a1f6a05bd10d15950236088857d02b216dc0098cad0bb60efc2158723020a2c2cac186b7011a2a1c2b791bf2a7a2af442b943f10de443455c408d877e560c62187230afa056428880a3016e44cc89f8289162e310c288857d273e01cc1df96f5011a1fa41f28d3d12f102de0518b17077e560c62185110afa4e7c03996f50e46176c0ac8013180a3f144c984c307c202340c780b70be60d9460683e71d7d04462db8cad077e10ac08295830d6e13ec2b785e110ae21bc9c841078d424d3207fc1372a2503c61d487a315ad02ee1d28ae507462a6a04cc5cb07f101fe39d91c680f303740708a9480cf1fb4627831e80cb3efc8304061ac6e430c3ba401380c201940f282bb00ce004c03c87fd01320f7c5ae81e50b8e15e428885d7057606fc2f6807f0176480459d94cf0412058c04b93f8817714a41fe830b0662433c22c823508ad01fe288831f172a524c900809702c6533a032c067037a0f7c03380790b8e15e43b5841d020e4bb403f85110026177c03082bb0bda03c425989732d1a03a407f81e903ce04f4447810d0e4a0cc48678335045a08bc38f845f0c2a216c08e80bb00c903fe2e38579013203fc8eb901e81e3019c08a8061057617b403c85790ed61074083807f0026177c23d90030e3e24d43758331219e03c40f3822d045e117ca53892f023a343c03240f1a006171c2bc809901fe049ca49407f80ce01e4009811500c20aec1db9593037e17b403f84b312e603c404c81e903ce0bd409540f1822a564c2e3815d28ea149ca9f811b08ee0c0a03fc1152b2615e423d90030bfa1c7c1b094210eee2aac04c407980ce06f403c806702fe1dac03081e500fe004c08a85d70576107408385e907be03c43ea946d28ee39543b2946303b622c498e8c9b07d6151444740f183ca0aec18f807b263a253cac2868f28fa5dba03cc0670bbe018415d876b037e06f41ef807880ff004c033811500c21dac1db81bd2b2617a42f6807f05aa4224a7f8813083a0b34104820704a603c4bb794630c66046c029812a81e3564c0258f23025618e408d407f80c20aec0098067037e0edc0de876b0bbe01e638480db023a41443988079069e3ba4544407993da279c37f83b31d95019654489ed15960df4567401380ce06f403380650232004c03f86f300c2175c2bc81e5037e0aec3fe809916ba03c408b876b00f2441c27a834918ca44ec5a94079829e01e203fc06105761ff40f281bf277a23bc03f86051f22270a078c51103ca0c5446e8b950222533c4e1407993de300c4ff401380ce06f406d85bd02320184009811701e201e4033806501b61dac0df8013022e03c40a58349101d052e88c84f481e3004c0328067023206fc98e968d26364a5c08b85eb0bd201840f2876b0592036c2de850f0bae0aec07886f328da51dc0a592b50a4240a441a807720964e6ca49803d226616bc23181710e6e24f454a91cf1535052e4ff814d209d03c60338065023206fc009931b252e045c2f5806103ca1dac16480db0bae0c5c03d95f52b0a1584bb784190d3203c4a43806502e1004e0338065023206fc2eb806103ca1dac16485eb2e7e17a406d85bd05760c5418f88dd0e721d94afa86f328da0c0c00d801302260444a58976f0ac201dc04b85af0172106420f846302be33cc27a8121205205240a58b5282bf16f4287815f01e205c439b817b152a2a6c27393de82f7175463c937882e30d2456b40f18a1e279c4f889ef0ad203c20afc14d029f0d245728a8b10e22b5a0a6c9e713e20e8c4f741458db23b0209dc8fd05ce392a04cc5c70af204540a28011013102ee1a780ba81ff144408a85d7172a14a4259947528e25a341308491264901960338107023201840f282bb027603fc2bc85c70ffa270c59d864d0ca2019411f40ff80c2079415d80ff2736264422291c10eca5dba07fc1e50f864c6c07f413b80c2079408a82bb0afe04ec2e387fd028a140c2948b9507fa0f7c987811a828b171c08a85d7117a0e44737413b80c2079408a82bb02764e6c04894230bf21f544a787388277079415d876b0f864c6c7ad866f0afe04542eb84470122253c09f803d1a8204242b0411b870a046c1b9411980ce1dac0de81070bbe047408c413381165152095cf6d1fc6) (ReplayFast.packedGroup 6 0x13f408388f681a3004c012801701a218342ff86ad07ce076a103c72b1dc900361c68013006e003468186110bfe1c1430686ad2ae9080e17f861107de17fc49780611ee907ee461809d115107c64e484cb05821ad40af41db84ba06a61c6815e83271ab4b13415fa09a0a6c01b414b85fe0fb41f89708829302741cd8a8882370a746ea8036821f043c1cd936a821f2db41ce8b6081a7176ca734037823600dc0a4811d0236034c04e974a81a700dc08d80d302922f8c087952703e1043e0a4811b006e2f8c1a78a330df625144a381050bb6027408785110afa052c5f883bf18864e7c03982a91826297c2e583e3022e04c4883802b21c22ffa069c149006e046c08e81a9029200dc08d809d021e064c668814902360274087876b17e2057c37d8bff22a6225441e8d8301a506a608d809d021e00dc0a4811d067e064e3b58be282970cfc5f140d381a607c20a4c03702360274087859100e20524598833f165d05262b7811b013a043c038800d006e590c4298855202e211440b814917ae0d3c513857d21ae382c08b830517da2e541ab8bea8293427c08d4037806e05240a587350296046c0c98591213e0d245014193823616440a48b31013a0a4c087414b806e052408d809d021e052c5f8859105262cc20a5c0370296046c04e810f06b2028c0c181b907122cf20a5c11b006e064c0f881db029606a45c241db813a043c0518bfe8353046c04e810f006e06e416581a9167a447c60c41a9813a043c2b782930761064e08d85c50e32027408780370a3215a437c800d03722cf40c083470f5e1ee443d88350cc61cb485c851d181e197c08b8616829702741f3810e8293052401bc11b013a00da0a4c11b013a043c03881930296046c04e810f00e205244578bfe8327046c0a4809d021e01c45ff818303722cf40c98f791832404421582c703e2171437c96ca83270efc7bc8c1882972cf408d809d0325052608d809d021e01c401b809d021e0edc409824921c6203459e82b71831046e08d8ac102922acc03881c701a607c479788532072043cab181a91569052608d8ac10ade05240948a868293046c1a1814a8237046c01bc0372cd2043a08dc3d302920b0408a803702361be476396d91d8631f423485c909fe1fd42bb8eb883530d2c558840b058906760ed8d548297043c0dc81928293052c4f5814906a62b044f5810f00e245a20c9c0d30dc905260a581491586064cba586c7150d064e08a88df0ed6043c0c98ab316360f2455a83932ead064e3b597588297052c0dd814b02922b0c55e8a872e960e6c0c98fe70ffd064e1cd83d482972af4560814b096e2a1a0a5d5292d25052655e80e10d82052456084e52cc616ca0a4c14913d61b040708731037606fc543810f073e586479e84bc82930384360814b1582052454381bd2ea5052e27285712cc645020a4c1490e6222aa069c0d3158206740a581c90b6e552442990390352064c379905708162ad20c9c1390afa5d44838831f03264f2c7da41a981a62b040a582c5021d06760698ab11582052c1a5810e829706e403881fa81a702742c8810f037228cc069834f17c5034e2c8809d021e034c0a5880d17fe26cc21e8c128297164404e810f03721cd2069c591013a043c0dc8a33128a251c069814b01723d441a48bf1077a05844068bff19e60dac27b414b81a616440d48203033a1cdc2e585c50b22303c1c6809d021e06e4519834904fa2fc43d88891077a448c8a9874d022e1bcc34c831f029614ec3b642038b22027408781b9040628ca0d4c0d30b22027408781b91466303c0d48bff0407203493941a98b9602041c68cf324ee35741b587b107ce476c40b87a91f3213540b540d38b22303c60980d3018213b434f850b0d6237e208dc1f1006f00dc0d48a870ac6046a0d4c1bb0237080c0d48037037a280c59b8a8707be17b408d8b390d3e081a08dc34f165e171c08a89b307fa14a45ca8b330616046a103ca870d622ce4069939309e637e20d4c1a90ed6080e087809d2ea627aa0d4c66709f2080c0d48a34840700dc2e3827d113e5bfc59f81bd021e027456141f78b8e09f201bc037021e1dac01b810f037e080c0c081f7006e043c103894b129228d40a4834f17ca03740d08f952cc20d5460087830f5d081e89d8203806e043c56187310e2a06fca5489ea83ef00dc08781bf03ee07ec0c0820322262fca101c1fb03ee447c1a48a3483f72acc1a489ea83ef5d2c01bc09d006e07dc56182c5033e0f4c04e966506962ac20fbc09d03ed00de04e803703ef506455a4037aa020d4c1a887af114220bc1a5819f24a6051c0a8809d0af2171c2eb851111be3edc4708ab115664fcc09c93cb10921d0434983e919d22ae401b818f13ba502455e41f181b6043c04e8abe816302c4056806f01d107be657809d1619073e2c888f08313256404e88e282f7075c93d417196460274542415d82ba3b5476e86d51dbd05760ae86d90dae3b8a0aec4091dad05367678e510a363b8207fc57d01fd01c60ae8071029a004c1e981b90dc9057e1de81610e46567c009815e829b01c400983d302ba1b94038800d00260574543817115860efc80880db02f62ac416a814c82f7435408b8f2f25520d3455a87af2a16121455c417180e213a20aec07101b61be479788532072553a0a6c5b70026028c55a8a870ade))) (q (ReplayFast.packedGroup 6 0x201440389f7105240e43cd886f20ce558caa489fb13fa1e9c2e383c902c21c8c2f68717097213e44fc943f13e913a6637859115b107860cd81e1012d066e031819a89cb351c6a4856089af09743b444d381ee356a25bc0f9096d13466e18e20821f043c1c9935e84273a3410944978bb254d2244c49709110c8e7cd86350645132e04e8ad6898f04c401544c3813a27fa25fc03303b912f6563809d184d12de71080f51bd11246645809d15e1122e31b831082f718dc0bd42638cba0912066c26301990466131811884bf098c12f417b84c63f92093c263024d00de0bd8036811b098c046411184c60442095c12b006d121636e803689034a7c01b42f585ea00da214c429006d004e009803688fb098c2bb447b84c6134223bc2632af111c6131905c88cf098c7a8446584c64dd2222c26311f110ee1318d608857098c245441d84c631d2206c26318c1102e131883e8813098c8e5440384c62c2a1fcc263170d0b2e165803686d30da401b42c1858200da1f8c26313610fbe131930a87db098c4ec43e984c631421f1c2631165096e131825a87c3098c49343d584c633fa1e0c2632de10efe131906a839b098c0e643bd84c62e421ddc26329350ee63e18036876f098c48d43b584c659221d8c26317250eae13193b28753098cb9843a584c63fe21d1c26322950e7e13187dc873b098c871439184c6421a1c5c2631c8d0e261319228870f098c92641fd84c607f21c1c263232d0e063e9803686ff098ca28437d84c652da197c263065d0dd6131914e86d7098c9bb436784c64df21b2c2630d690d86131923a83eb098c0fa435f84c64a521aec263110d0d6e1318fb886af098c7d1433b84c63e7a199c6a7006d0a461488036850f0a1c01b41e783ce00da141c283006d09e613c8036850b0a1401b428d851a00da140c281006d032e065803684f709ec01b427184e200da13bc277006d09d613a803684ab095401b40c9819200da0f2c1e5006d07e613181f8857f098c15f425984c60962191c2630d650a7e14f803685330a6401b431b8d5200da0f4c1e9006d0a5614a80368623098c356425384a600da182c03703ca1ed2181c52f05fd03367a880cd04fa02a41bc4119922e046217fd3ed01b502160b6822327020212069c6910489003600680d282f700340bd412b801a04aa07ec00d01f90bf6006864685eb0034b5842ed801a4bf2175c00d0d250b9e0068d8a85cb003472d42cd801a38a2165c00d0cf50b26006878684ff003413f42c5801a0dd2160c00d1161047e006811e8577003448e42b7801a45e2159c00d126d0ab60068a40853b00341bf429b801a5a6a14bc00d21210a4e0069494851f00343a9428b801a501a144c00d111d09f60068fe284db0034921426b801a302a133c00d21450976006907a84af00347b6424d801a21e2122c00d0c2900ae006802a845b1cc438a86f90666576a103c2071db9089e006885e844b0854113421b8ece353a0a7c013029e00da105c2fd1cf5080e34f8c6883f72dc404e8a9283e300342ac855500d63f8c7bf802a83b704143b641cf9a3e44a467a40418c520104112843125865a820c9c5cb25c614c20c4c63f1995041e142822b26f50346009937e802b005408380d1039e005487e80d081ab027447540d181aa03420a5c72303aa07641e481610675035600a8189022a074c0ec80d4820f00541a5818881ab536447e40d1802a240a014c1d703a6526494d8036804f0a5c94c8036802b0f9400980370052075c0ec814b0c1e074c300801501a2035473a82670d5a4fda00ac00d03ae07641b986130c1e074c013801500461804083868304160c8c4b8414b8052004c01b861303ae074c0ec83dd25324b8c47e410783ae07640ea8e9281ab034401481d703b20dcc0e9835b0d05034601481d703a6076475482f31cd100a6068802912ae0ee497440d18046007448580e901ba004c01b860f0c021ab43508e308053004c01b824b002600dc0eb88e3173e02fc6ee40258bf24a0200fc5992595005e00681d710c1003600b800d003e271c3b9401f8bfe00a430686ab002e00341f68025003e04542bc9395277a2484791830b062607ec08d826106a626a447a869f09e603040e08df911724712014c00d0b9624a400b82ff0bb20fc428983ef003e24bc7ba876f03821d7c29a401f8ee6005e0688013002e0094066800d0c1a17fc2e58192801b007c06a81db013a003408a86110bfe1c1417f860d07de1aac116814b125e080c140828d0ece537c0838ecb072623b200fc0d5001a045417f83ed002e274c00f94d1278653e411d823d0b99007e0ed800d13a602742ff82ff236223dc00689d303e2076c04e80170052009400f81070b764fa20f8c84703b503560ed83d304364f042ff860d0d66003408a80d503e208a626a88a48437003430685ff0d5a274a0edc1db1b123a040edc1db045208b410d89a8845b003417f860d07de181c364892e8453003408a86110bfe1c14306822913a6052c356828d1d8d08a60ed892b0019076e2ff84750c1a1aac00686110e0a0bfc1f6821b03b61a7ca7c91b1278608f4772421b8bfe1834355800d022a1844382801327823c520edc9b52ad62692006c00d0ee5041e00b8029004a007c37c93e8801b003448280130c1a17fc356800d006e005c01280d1019a16dc17f83ed0952) (q (ReplayFast.packedGroup 6 0xee0288307028500061c68d37020e00ec1c68001045652e437c8d3e80033ec4000838d04d2168c2ca851103ea1e94256816d018a338a0b6cfb1045607d41e940c5802614440fa87a52d6e031469691912aa5031628881f50f4a0274b5b8d2d2322375a01dc38d02da041c06282710a2207d43d280010b461654256803b1a02334c69682a503ea10d46998d3b047219da062c16d018a154c2aa83370b46165428881f50f4a041c2568d011a560d7c1928ce31a5a34fc669847f05ee31cc6108435072234ca0b6c0c50b46165428881f50f4a041c256838d046e52e40b6836b039505b61c6823702de14440fa87a5002609c4000803b07ea154c2aa833702d905be28881f50f4a34b2062c5a30b2a14440fa87a5020e12b4062838d046e117431d84651a5a004c2a98555066e338c23f816d9a5634041a0832504b103162d185950a2207d43d28107095a03141418ce3020e168c2ca851103ea1e9425680c505065adc2a98555066e05bc19e8cf902da335219ec01308fe0d140f2952306790d161a2834195522bdc1a08adc868b02746348345178105be2ca80132d6e168c28881f50f4a12b4696847f13ee027453340c5871a5adc2a98555066e34046958325232214440fa87a513de293435d80c519c9041e1428107071a0d7c69f89e502dd041e1c689e50a2207d43d285530aaa33dc6968d2b1a6618eca3481072d6e334c8c883371a0210d41928a4a8a8f036c644445d8b2a14440fa87a50b4612b42e78d3683eb11742e881f506ae173222ec1f50a2210442a885470b6e174411c823708b909a669b826919c516de1f385d088bb16e422f43ab87ce1f5a1cfc6d51a4d07d60fa85d08077004c2a98555066e34b46958ce31a02188404f847f064a00ec12cc09d18d107d60fa8259062707942e642598ba207d412c8313060e0e441c681ca872318c41cf4367845e0d9a12cc3ab0aaa0e447b1838d0b6e09621d5c0130aaa0e447b185470aa2478422c4391872218ec1c6845d0756346222ec1f5071a079400982c31a310e462e883910b6e5c8c14243918ba2174c28880db0a8e15441c8877908b9174e1c68cf687230e4466785d1871a34622e7c5110ba233dc17c439183ea16dc1c6839103ca004c28885cf05f217441618d248ba3338c23f8d2c8b9f07d41c685b70722079400982c3039d0e4667b851105f21a9469b41f5871a34642a8854703ea11741c882390b9907d611b81f50b9b004c16145bb869602da2dbc5b70b4615442ca8547071a16ec25685cd08ba333c68c45cd871a346411c82be8b770e342db85bb06ce08e468c45bb871a16dc2a8854708ba346411b82be8b73140c3b945b78b6e140c00987728b6f168c2a885950a8e1294253845908ae0dac14845b3816e28ea2ccc32f0025161eb928012818702fc0618b0c87cb0f941f385779d8e1cac760449b827240d20edc3e700260f9414a857703b65c9424d8ebf07061a1c23b8587039a346468d83ef05a22e5479a85939d82163e36b8ec483b70f9c00983e51a320a5468d85770d32161c2c785932e46128404c80db0b323bec794872f03b60c7c08b91f88b330f9c00982952e46126c25080430096485418f8e4b0b324e9433c94e30ca21e022ccc3e71d824b1caf482208b27163c0e145918b0e0fc22c7c57707ca004c1f382950b0e5c940df84a1277a0f54ac285848b0f128cb924585852a47f420bc29501b6105c9f6457787ce0f94013457188d215c2267c4cd099e10943644571899a57fc32a8da48ad7386470a86d71c250bf62e595ff05fa45aa01ac4352c9600d43c6456589f6139c58842fd85fa02c225ac51702163f521e9c839285a011c08d4387ae463bec25180a707e10c3e31b805103f10966b918ce323225c9a06bc3870712035c12c42b5816e2b22124c49b2e4507fe14490ff0055052608e8ad2816f02740ff80b7151203740a4952b0bb6092439183c52a220ad436385eb0bda056418784f909ce2b2c567943f22662b4438486f91a950c3e6a28e370fd2158215ac0b726a9092604e953283ff027405b8a8907a6506425e40b79ffe027405b8ad50e2a0d4c4f681bb15a613ec74a934a816f02742b58ad309f60e3405b90db29be092408291e30d6e03649a588510fbe0ad40ff87b2816f02742b283d3013a15c425a8acf15a613ec0e4810523c61adc39181612696215c43791ed016e0c3cb0744b5813a2b4c27d83d3039215c408291e30d6e12c425a9597153e47b42b694af2a1602da2b8c09d07a612f42b58ad309f6599c56a456b813a15960dd95ae82b7171c0ad413b80f604ea132c2651a850e761ce966487bb0f748f244d381f2134a10fc21f199913be0ea84ee81a7075c0694563908600521cec39d0025155e7a38012852b4a6c14a45458bee005229dc729002914de0ec86eb048910ee057843a84ff15fc13f453580fe259a165d593059514be2a887f0873f17dc1cf429fa64e0a7a293cca3010229a2292cca3013a2c02291c11d15fd14860178aee83c311a42e481e08a2715cc6034509860e0df2282cf2907c505fe0bf801489ef305c65e41f3896e07cc2698d6c89a3157490a80ff098d12de25b84d0827733b409d82e311f913d6380971689e3164455244ef814a01b401544b9870e16ba069c64b01a50a9e04e86c713ce0e4c39b875722160a9c4ff87ff1002) (ReplayFast.packedGroup 6 0x1cfc2ed81c10316537c2f484b9071a0f1c2aa85530716470a1b7c38d06be0dbc068829486eb0e3475f436f871a5c941c18d1b1a32128c34383ee84c7154c131431d871a386a188c57d259e0aca01dc043014a00ea16bc5931d7d08862f68e88829b125402783748223004c0a683f90b8e044408ac1bd002604541f385ed07be08820a6c1bf0282036c0de8111002604541f385ed0bd20f7c384814d0443076c02581cf011a053e3458310829b053c00941118026045408883f90c760f9c0df80db0282053a088c2210c66161c31586352a8617240098015022a0f9c2f585ed00960f7c0de81bf11fa076c06d81410222073c25383d508e257a47f8814c8443004c08a83e70bda012c2f483df004e073c046414d84420532116caa5068e2b62103c72b040e1b4c77341cf870a0cea0a2c1451d7d073618e8014829f0e8c9f64113860e56ca038c0710226012c0a7804d03b2029c0158467002501c60a780130096161c0388509094647f4250863707ce036c0e793570b21053e1ef8587029e12741f38013071a012c5f08d1b091634647cd822d06de05ec0e682d705aa1db40de819106e302b43ca436f8026122c0bd86872b0508b61c6804b039a0f9c009814f00aa161c249848d093a0c1c03881d9091605ec20684770d0e346c68c822d02260bbc0c7827d03160dbc3b592390a9a41c43d2861b03850dbe025838d07ce346468d876d0e4e17ac44c973303e5053e0258587039a0dbc183801300e2053a1b7c5cb122507362c3804b002601c41bf972f06fa0e8c0a7c3e702930e3417f407186be1bac18496290746064a025c3e700260e340258071052a0a7c068c68b070501c6009972300961bac1f38013071a01c40138d1b1a3202a4068837106de3d1c235814881a30f9c1c6807101a2009a0a4c5fb0b5e172c382407180961bac1f38013071a18cc25180711a3634641ea82ef07e21f240ed81bd002607341ef85ad2b061db2038c01300e205240c581da80e3012c1ef8013071a596c1c1404b80e2161c1f38013071a053c28885cb07be0e242ee83a5052a12848fe804b07de41a41b085ad23350e961c483df00e2161c0a785cb002605241da90690a9e0e921c4c14f00e2076c1c483b5802605242c385cb0a220f9c1c6848d1a3616bc1b885988713076c0098389029e01c42c385cb20d2152400981db0d16144412d414f80e20f9c009838d029e1a2c1df8576874b0ed40db414f829e01c41f38013071a0a541ea9585082d053e038858707ce004c1c6814f09460a543458323877e0f920a7c3e700260e340a7829506460e261b8838886470e34038814f07ce0a5434580131a36346412d414f80e23f040dc81da829316b42d085a70b360dbc1e041118152469a038c38d07ce009c0a7836d06de0dc414f80a9002610241c683e70026346468d829f00e2165c1d2853101b6004c1f386a109c501c618f838d1c960f9c68c8d1b0b5e17a4038838d07ce009c14f80a900260f5423d4071871a0f9c009807102920444a88414f87ce0e340a740998966026466f42638aa21454131422d9faa0c8a094c7632a590006000850480d308b43b58af100e22b5c2b78129151a06e4034422d845a2bc42b78af300e244c456b422d88ca17242eb8af3002608b4288847915d22e5429483fd0a060d7c20581bd03b610341a083c088f31c54009857309be199c27c8aed2bba11e4abb886c88cb0f9c2324479837e1bcc4f886fb158e0f9c23284ff0a522ba40f084f90102224a232c0130b0e2bacb9194a0845b036c0098af30e2a1cc42de86f90d4208b43a38ae91116412c8e791d12c362bb20c2c185030619820c2c185151d04de09b84c685333ca41b1829888bb099c3b444078696101a1a2c34b0689101e1a789f287a714440c585f30b610e46015836381663e121a2c33f15b10d063438744867b00cc2f88f24866f074c0eb802685f3540c2d742f78abe1534238840902f90a0e57b84d915f1023614f808d182a5c8a134c4e71529072e2738c6a831b139c27c8ca2819f0ad40678c39031a139c12c8c37039606ec5a242598b8e568c28880150bae140c5ca83fd0a5204c40bb845b053618b4236923d14f5072e2e180c109b62e0408b881f0905063661a80cf05d230e2067c1bb168a15e428880cf14be072c61a84f904b205dc0ba9395031a30745818f3f29e623ca12cc0cf0af2297c0dd8b4504b20634a868c1c831b400c37982b50af2171c28880150bae447c4a98c3f097a04141b1852f098a3dd42b0818d03e1096606781cb186a13e42bc8a5f0a22175c098817304b2101ca7994cf11e5096623484ff0b8e144400a85d7277a4454253863325120e1c17a828d1d1a5d14b0e41cb972a0ff40bb94f8819f0ad42bc85c70bae30dc27980c10d3e072c280841f2b4609646fc80cf25f23f8212cc5112b123eb499a8bd0839730dc34f84f329e61fbc46285ed1e3505be1a384e882db13c45e3410783da0412062c6910d0a009a01dc06300550006288800101b600ec3eb8284807700ec000851103ea1e942d18595095a0be406285ed020d05a611582c2820f00ec00085110b4616540fa87a5095a0be428580c582d23394675847919cd00ee3eb8286800300041d582868003144428b80010076000428881f50f4a0e34062830919ed031628881f50f4a0e3467b863b2c05))))) (q (q (q (ReplayFast.packedGroup 6 0x1a846f640c3883a030c6f644c7837a1db2260c08703850e3603880ba82330f9c08c41cf871a073a16bc38d05ad12e61c689b6828b0e340a2408d871a023219bc38d066d12ce1c6858e85f30e3417c40c5871a031224ec38d1ced04ee1c6813a86070e3418140cd871a0332113c38d044d082e1c6820a80530e34014448b871a3602095c38d025512061c6848088530e342144489871a3e5a241c38d1f3111fe1c6950485970e341654385871a0e1223dc38d129d11e61c688fc88e30e3445c4465871a537a156c38d055911261c68f0e882f0e34b38429f871a0a7a206c38d2b25102e1c6938688070e344bc4295871a0a521fcc38d21750fde1c68d3287cb0e3478543d7871a34fa1e0c38d1df90eee1c68ebc87170e347164383871a3c221bec38d1d890dee1c68e3282370e3408d4027871a009a1bcc38d1c9d0dde1c68eea86e70e3468d4371871a3aea1b7c38d1a5d0d061c68e5c867b0e341bc433b871a0dda19ac38d1e090cbe1c68f10864f0e347354321871a3a5a17fc38d1be10b7e1c68d5c85a30e3473d42cf871a36a215ec38d1bc90abe1c68d9685430e347174271871a3712130c38d06f508761c6837283730e347564193871a35ba08cc11901b6004c350832f071a0e8c1be848b115a4fb208cc0bb00260e8c2c3837d081a064a07ec6a1000d03c61c68ec08147028c05dc0130d420cba051c0bb071a028c009848b0d0e11dc0bd83df07ce161c3b6876905a215342e5811909263cfc16b40a380e20f9c051838d002610342c383190746064c17f40a38c6e004c0a7848b0d0e05ec0e9805101fa028c3b6838d0372004c1f38637029e0f7c0288d191a36122c343817b0b0e1da42ad916b04c206b47cd85cb143e04fa051c38d002605ec31b814f09161a1c0e9805101fa03c405183e707be3aec685838d01460f9c1ef8ebb2b060872078c38d07ce01c41ef8ebb1d7e161c2b2916b0ab6433c3b480f081fb0e341f38d191a360f7c2c38489021609c40dc81ad027e03f4b774271871a0f9c1b8968c84c30e341f3879481770e3403883e70b0e004c05d829503b6128c1ea81b9081a098418b8ff50b090986319836f062a1c1a05dc07107ce161c009868b077602ec2e5849d07060e3406d831719be4fb205dc38d00260eec05983e71a36346419d80710b5e03442068317020a0d02034c0bb00d108ae21082e4845316042bc8fda843f11a4b10410982120f5a0e6c1d9039908661c68e4a840b0d441aa89f283bf2ecc04e8aa283bb0e3417d8e7a82df00bc2df89ac82db114433c41698d4605bc0b6415f871a5ce2096c38d00c65a643c5815e818f0e3410c405f85120cd2020c3c7059900e6130826720e500d61c68255078222e200bc7630fd240042b04009871a01340658365004d001e1c68ec307ce0e340048dad025a001c7864009871a3fec01a8f1300be38c43eb82291be605a469b8d3901f63c1c26083db2df65bac00483f7015e277c3c58e7f0bda1d8c007927925820b9c2168475089223947814009871a3be474c82a11d5d001e1c6805f1c6208a401a8f13000e22d450882370235001e1c6805f1c62018c0b48e991ff600d478987d7045237cc78383db1df2081473f811b007245949a787c50f9a0d643e887e70f260c9c0ef821f0082001c0048f03059e0124776801705b60b7c60e84f3013a031a02fc38d0fae08a46f981691d32017c07a8dad03ba081611b82c283bb0e3401a8f131be639fc08d80391ff60b0c11e8f0d03ba1f143e8821f040a3be419083251dda0db47e94229871a00d47898d151d5e05a474c82a11df20f6c1518e30808313cc0204169871a00d4789935d1b5a0f9c1d5822b02d209c471880f51be60e3401a8f1326ba36b40b482711c62016c73f962d1e1a18741618215045207240b3833d085a10d47aa850a84e30e3432b8e491992046a115c38d07ce00d4789935d1b5a195c69b8d391e0e03ec07c8df31c6236ac877806d1f923e7490f931702c23c3421b822b282217ac2f481292c3d08ae1c68f07039240ec27d8ca7013a2c1201ac38d1d8600d411583ab04e108ae1c680351d5e001411582ae806b0e3476180350756004c114877285630f9c09642af854a3a620efc38d00c639fc178888d05f6005472f8045021a005c01d811a83bb0e3473f81df22ca07747818f0d278a0bec22883e4806b0e3401a8ec305623e7474c838d055e00d2158c38d1e610abe1ed82af1df1013e0278360806b0e34761838d006a38c41c583f8806b0e3401a8dad1c620cbc15e8231056100d61c683f91c6239fc02d803307ce102c15e9723042a11d420b840307523c3478180352c963fdc3e6834f2d41105e1c68e3101f23c1a205c38d071709d41c54403871a08cc15843f9871a38c41c68df307f20e3414f840304620012201c38d05610fe607a8dac87df10b443f43e590fe397a158c2b11d310f06316853687170aac757432f871a0f9c761424b8fae1a841c6824b1d460cbc761400180021f5c1c6899c84b7160409b85c71f5d00063eb838d1a320e342ed873f06fe0e2c00080a91df6013c204858108065c8c2e4802f07823b1ca36825a87830e34727851b1d7900061c6858108065c8c2e4802f0002009c68c83ef09420ed616883a5871a4fb2000c38d00020f8c68c8f288717071c1c4c37f03761dca1bfc38d0392) (ReplayFast.packedGroup 6 0x1b7c436884510e61e741748a690d8a15cc0c5873f020601dc27b81471dfe40dc3318a3b0fd629220a3c01303760f1c0c5873f0af2171c1e985f316762204b358e2b0485040e00984f90c92040c53585f314cd049e03f803720e61adc06cc08109f2199c36f887310da1eac40d88450c92271477f85c702d500de009872303763f3400983c70abe470c39087230e22154c2a681bb08e211940c5873f0bb601fc2f485ed0b5e118c06c8147098a039c01b8c69040613b43338f89267a3b5201bc0130e7e062c23881bb0a9a154c38887230e420f1c2af91c30bd217b42ed85af08c6036438e8465024e00dc0f483d900fe090c04b8f411dfe0d24ab58a66828f004c03f9675031a09cc174852681b3004c03f857301b2197c59d8eff0b7a1be43968bdb10f60fd441491a3028e1314b3a818d0a4e09ca0a3c01315ee11845334121868e026a08ac0132a41036e04d8679044a0cd203fc01300fe045406d870c822b004c03f809d06862b6c0cf8111160e50641a58ae9073a0ad2088c0132aa901462a885a31a8a014469040cd89fe43242a88d451a420f6c7ba407f80261dbc00980cd16de2bd406b8a65069e30d403f8ca51c9a044203fc013019a2dbc06b8a65069e30d403f811199061fac286407f8026023457a80cd16de035c532834f186a10f46508b5d0af22ca428885d713460d2463381610e4617b403f87b31b72301412e826b05f9035e0dd808c819b004c04680cd0242329406b811119525c5c37985790b8e144457a85d71346046408a8c83194242cc9f9873f16524384633802b068e055c1758bbe81af004c066808d0242329428880dd15ea06040cf85d71346035c9249117034224c46418c67028e0e3c0c480010e7e1c8ca8884292022005c170831d04b61ddc16140d780262bd42e28121194a03740c0808d0f761efc80b9039105e066487d81970172328408b90030de61d2c3a4858d0d321fd406b818d24ad048600980dd15ea16fc0a48a65024209ba0a4c013011a0444654856915ea16fc28c818122421be461a81151942046464190b30002319c1a39117075a2efc3dd87bf03ca3d7c3cd87e310de42e428e82b9022e0fcc06b812f8eca445208cd0ad2491045600982a915e9044638a8013034a2bd206dc19f011a0d4c009809d13ea06ec38640d780261492059c0130391026e009877300265554009809b013a02cc1548bc081a3004c7e640b38026026c04e8bc90b9202cc2bf85030b8a034406b802f2712143c2b480db03762c8c08884bb03bd044600985d50ad2143c04e90b3174e1c640a891170f761ef47af8845103a147439684192249036e009809d143a39345d9843f1f99035e009809b013a03445ca8529136604e41858bb308e20702068c013013a2e741a793ad143a09645e240b380260b0c009809b013a547433c8bbf002613e41748ed509fe2f0a04dc013154a026c0ef80c301660344a0c817081a3004c1e482c307260dc204dc0c301a22a1404d80b281a3004c55280cd016642cc1a58a9e819b004c21740c380261dba059c01301660d0c55240bf86ea0abc21983ba8177004c2738af8816b0a7c12f80268167004c550809d174d02ae0a9812f02f9028e00987708133004c0e3408d80261dca038c013079501461ed84cc809711e47938218807f3dcc08d4013802600fc02583e707be014408885e90bda04540de83170c66076c0e7808c80a3004c01f804b07be028c3b6821d0e7e11c419d81c30166014417b835b0ed1014601f804b0146004c1f383df043a0a7c34580d1064500fe009803f06ae02d402889e307c65c8c05585c90bda1292028c0b5002600fc1ab83ed01b6014404c835703520c3c1da4051816a06fc009803f06ae0fb45f082bf01b6004c1ab80bb074a014498e81f90bf601c205dc0130c7651b40fc801100e102d601f811900260d5c051838d016a0f9c1ef876d0ba20fe423884030386126c7a385fb28da0d7205ac0a307be087204cc013007e0afa038c557035100fe1ef803e80d302bcb99403f802600fc03480a30bae04440de85e903da0f8c22280ab00e20f9c2e885ae80e3004c051804d0bae16941c380ba80d3026414e81ed00d200fc02681d300260d84799846707aa5c8c066821d0b4a167c12b8071016a0f9c0df81bd0bda17ac0b2821f251a1b340ae40b580d21db204cc03f009a0f9c00983a307d20f8cb91809903fa0522034c03f009a074c009873f019900fe1f381d3002600fc2ed876b071a028c08c821d07f20e14238873f03d62f840e1833b0dea17440c7827d0982055c4248069016a12b43d2861b089611f41af81791ee6081c07840b589aa04640ab884907ce142c20785832406197c06d83e70026030c797885710de5772034c1d309560dd4208829b197d00fe1f380130eda175c2f480b5007e174406b403f816a1db408881ed0bd217b42eb84c707ce004c2e881a906e201c41f88477007e01a415e403f866200fc33e81f280d3004c05f8068816b0f9c05a81a900e2087205ac76d02220a742f485eb0bda06fc1f3801317c20c1c05a84ab09b2107205ac11103a6004c2d48695039e02d437a82dd06120c0c83787a504fe104220ec01307ce2f8420e430780260f9c3b685ed17c2044414e85e9037e0c1c1c284ab083a1366b938349017e528456e417982f2582c0b98db8883b)) (q (ReplayFast.packedGroup 6 0x2de14f8027016e0edc15740b780ee0022053cecd086a3b52004c3ab0011029607c80fb04e100ce16780330715021664e809d072d016e24983fd00fe13e4167803309f20e2a027c6f9005d00ce07c80f505fd0026231800900661284b92404d844a0274588403388c600cc24e826d001218ac02683730ba20f542c8404d88c600cc1368467001218ac24e80a50bae02fc2e8807f29f216440d680ea806700241248462801300242318033009a0d82004c05b08c600cc1b985d1009e0d9c17c807f0012001c042849909fa140c1f180990166029c79480b70b061d84b4a8f6f06fd0216b91846280b700241d48462809f118c019804d1e660d840af4033804e118c1ad837d000e09fc17e800908c65c8c0278651055e0dcc2e88027093210ac21d831d00b602a4204837908ea001c1938623006605341dd82fb2b6a02143e6842d1fee0fec79a83a4809f031c11f809a8013118c24e804f2e460d8400495d90779013e03f849d08c6013c05f4463891210fe2f6808c87ab06b404c437f84fe0df217cc2af05f203c21aac3750daa0df217ec2af04460c9a17cc43507750aee1ba80f108620eea13fc6d301e109b622d84b900fd071621e8206826702740e080a1016615fc2ed835906fe1cfc23883c708ca062c1ea82db05ba10a412a828b04fe09b42f685e902660be43c58c10801b0854435903906aa003477f88ff0df20d1c0e2915303fa10fc0f4400d86aa0b6410a85c90a0615fc2eb851107fa14a44d9911b03d23d0439f90e101a20bf400682ba88c33ea403f444ba82201fa045c08b00fd111614384a8885f145c172441d883e01fa20dc3510135103e32f86672c9e01fa203c57f00fd0a4e12a82530525093e127809d15290fe609c950c840f27dc04e820684972c4c04e825e8027004c125438980260e221bfc01306fd043e009810e840b004c1024001802600020b4c01302d10616009818487eb004c203434580260d12116c01304590a0e009828287db004c2d941cb8026072a067c013019d0fa600984e8856b004c15a43e78026148a1efc013092107ee00981fa87b3004c25e42038026080a0f7c01303dd0f5600984ae872b004c1ca41a38026068a091c01302450f4e00989a08797004c27043b5802622021cbc01320910e36009841a870f004c41543858026311a1b8c01319010d7e009893e86bb004c65d43578026330a19dc01319310cde00985068663004c49c432380264712187c01319610c1e00990008607004cbb142fd802625a217bc01327f50bae00989aa85cf004c47842e1802624520e0c01303810b6600988c085ab004c63842c3802625d215ec01319550aa60098c36853b004c634429b80262be2139c013196509be0098c3884bf004c65b425b802629a2127c01316e508be0098c6a844b004c65a421d802631b2103c01314cd07f60098a4883f3004c53741f780262b9a0f6c01318b107ae0098c8483d3004c52b41e1802626320efc01315f9076e0098ad8839f004c57b41cd802627ca0e4c01315fd071e0098c1c838b004c51d41c380262a3a0dfc01316a906f60098b60836b004c5a241a58026282a09bc013191904c609885cb026e0bd47d5419f80260712014c337094200a20ccc51103ea1e920cbc6e90dde0c620c6c45b00fd062630081d30c261c140e6418380262bb404e8c8682f31c8c0b0913282e3024c03f416b8ece0e0a0b2c5ed0715056e20f8f4b0afe17242eb86c50d861d8c3af8149014a02b489c84c529ea1454135414985ce0a6c28a83ff0489051e0c583c305aa0cea094c469024f48d403f41079196026a034c5350209005e23484ff0b02040c0ac80a1024e005c3928f9129c6445200bc01308d205642ed8d511daa38e49cf8b03002e1f5c84c80690162109c12e831b05ea041c08d4127802619e41618ed481b7004c42c40a1802601fc06d803701420ba457c40a18026036c01b80d713e6023403f84f9010202840948af682071d9c3b081b48143004c06d803700fe13e406b89f3011a199c34f956b0dc22a040fb886c806f00dc06d808d00fe028406b8013005e159c28785c50e6e446437c8e4d1bf6045c091888b112a2244ab58667107a211453388cd0a3a198c2e4853d07e629243d991ed049e17b416c8463094a129ca21876513c608bc19740a1811a06ec0098127014200dc06d807f0102040a093c0130142023406d81270e4617b40ad841b059d049e00980a1011a00dc39b80db00fe049c1548cb8824f004c2e28a6714920e5c2b986670e32045cacd88cc8143004c01b808d01b6049c0a39661105201fc27c812901421b8c1618667069231ac0b083c90e4611ca0a3c0130b8e15e42e2818300fe15cc33384f9025229a48788815202e40e48a986f32b4104a627f81e1059d049e00980db011a171c2bc807f0102199c27c86f114d223cc59d864f0c9624ba081c43d14cd036e04681bb068602741a989ef011a01fc33384f90bda0dd419a87c101b502de0098ec9039100de009807f022a00dc24880b70376295c04084f90cce0d2462c816107921c8c2f6861f06aa026a05bc013006e0454248809d037614ca01bc08d037600dc80285db02c21c8c86d87eb2a2217ac7e280b702523ddc37d870907ad00de009803720e61adc0dd807f020603644f94103802600dc0dd812700fe41cc35b866709f2) (q (ReplayFast.packedGroup 6 0x5e40504061801a02340308075818601c60b08723029602842bf841f282253e40bc976b0c5e145413591e280c3018402b800d00e245bc04681bb02c214ec061872301420f243d9857f083e06dc40c976b01ca1d54147857480e3003404681bb008a3f6c8f680c280c3023401b85ab1799015e006808d01ae015c0618161013a1c8c050943f0afe00bc17b81410e1205e40918cfa80af004c04e80d704b60d3c1374013811a26f406180130962027402b81bb06ba03bc17484e700fe140c1c540578962175c00985c90d7e003439181c102c202842f6857f09ce03841b78383071606b4b0440138186004c010c6f90ad2003404e802103f6549482381190552081c85981ea8043003404e81bb040e393403887eb03d5004e35f84b1001a027401785110b8e030c39184e701c2004c0b084171eee07ac20c91b52cc1004e258802f01860ba403f84e70b8e144435f8387001a027407781fb2c720594b30866903d6026c1e2807508fe09f402b95a300e1003600981c100c20034009808d01b201fc01785690b7e1c6401083470136445c3dd87bd1ebe211437c90b90d3a1472010c02f067e02740da802103460d1c04d8093001213741c04021813a00bc2b485bf0e320cdc01081fb06be0dc42798989049e47c443e83470e5a038e207809a8043027417085030042027419b824f01de0d7435f84e7116d0366046800d00c200bc19f871900260274333834705d2026c09080d906620eb40718001036a093cab581e503f60cdc0ca816f07e6045c097412185d20184017800d002602341e8956b0242445c3de88450cc5048612781fb0b9211a427f810281b313e438b406180c201fc2b98667001a1c64090808d0026036488b87bd108a1cb43799003022e171498140d9813a0362090c08d0b8e003404e8121093604ca090c06102420fcc03f8013011a003404e838d0cce033c91787bd104622448f7911703f50486030808d0026003409083f300fe053480186f3032b13e438c866705d24ca428987bd10da10644ae86b7125e445c127414d813a04e4099412180c202342e393bd093601fc27c8be90cce23ca030c08d0b8e01841fe812109360962090c013038101c604e83cb040d018609080c300260184038873f071e003404685790b8e0274000814d2012445c1c387bf06921e6c3f1886f040e568c04983d30156079409c9509057207c47a782bc819f171c04e8bfd0df6033a090c1210019018604680c3002600340308331075a1cfc0a6c09d06e207ec2bc85c706be05344c484f3049e14046fc9589266a235c3554061811a030c009819516fa070409c84f5038a58dc07780610a0248d42d4846f08b907160e28f490a7609aa0e2c09d06ba057c2f68e36832b0234006809d076a04ce19f80ce81c70ebc1d681a28027038c046809d0026030c050857f005e14442e380d705b20ed45be8057026607a40c58389078e1cfc0ca82cb08521c84115413393660712009c013006f02840614013818602340dd81330df2003419f85690b8a027412d82d907da00dc0f483a122a6004c3208895058e034441e8304806f02341c480368267003419f808d0d7e139c4c481bb040e0fb428181c7078e04cc106809b000a080411041c7813a07a41d0816b82d61c5a073ce4d0305038e1a4800c807f002c01f40d986920692006c09d001a0a742798203104900de39f83c708e2119437a842905ba095414580d0801b003404e80e307d206ec0fe80e700fe00dc06c86bd05a9039e04e83e909fe17240dd81fd069e071c23482c31e9657640fa80c3035a06cc07386c30d8a1d7c0f693390dea000417a400d813a038c1f4822f03961afc174898900fe0a740dd80c303fa0d3c0e381f503da04cc04d800d2b2d07d604e8e4d136608720adc50300fd038e0e081f505f203ac04e82c3022a0e5407181652276402411782d5053a1404010c1492bb20044010815a83eb01fc17c80eb0302027406e811509f2402449894ed072a0a743df80b9105e21bc071870f03ea08ba17cc0eb030202741c783b306620b5439f808d01c60bec03f800105d213e4214822f05fa0a7410180c105f10bf627c80dd0ae6172427f84692cb21adc4ae886910e63e5440d879d03424aec2a080b924ba10e217dc0db011a027407583b305aa038c198873f071e0b0c0fe8001085205941178149053a080c06084f305f3547c95d4149883e14042bf85db1e9657643b1941321321b0c362814882cb1afc5e940e381d6027432f86670cd201fc04d82f9045e038c07781cb02c90be6b2781c0855f0abc6af80f71ae10abe07c80fb1b8d03d671b8df701ea36ba0a2c145000d09fe2ed87210ac109c647985ed0e560f920eec1dd0681092628885590622054c1c8811a848f168c0cc84a4814f116c03f82470492029c6cd4249886210dc6cc424788b601fc76a8d9d08663b3a112c5551331057e27384f302be027415e41f5a4361fd2096c50100fd025e0318047012e07d42bf8247044a04b405681ad2691091e0d881c0825b07040318047012e17240fa80951032175c3d9812d0c6e0fc40f283b4825b018c02380970afe07d41128095046e04b2112d1330ec657620dfc58300fd04ae206812a829b15e40a6415f89e6139c584414d8bae171c3e54107848e0c0404d40eb951602740df40c7813a279a05fc241020d) (ReplayFast.packedGroup 6 0x37bc00283ab046208f46ed8dff0db20a8c70082771bc5071e26a800101f6071427981c71b9e389c00283ab046e085411e8e091c861b6430e8e4504ca09dc2b541c781f6071436a86d7038e39041588e24838f1b5c26a84f901f6071427981c7000a0c720e3c215038e388c06d823b01ca387c14a8e03029f053c47241c7875608c413b823d0ad60a9470740fb89aa03ec07c84b71bbe00141d586d50dae37346e582770466369c1528dbe838b071c36a86d7039603dc2698d651ac600141d58277046607141518d5683971b5c36a8d6d1aee35d400283ab04ee08cc0e282a51ad1071e6b380f71af1064e16f80f7032507166ac80f71ad503d615780f4837b02640e08407242a01fa0d3ce371d620a8c74d41a38caa14fa0cac137019f033c03f418386b212020a6c75f0ec60524822833c822f00040ef4115804e128414a410181aa226403f40df8002099205ec001039d02c600082b480e7000410240658d160efa030c00106ad015e6908ce101ee33ba028c7230bb607fa017c4690299004e00081f706a602f405880df032a004c1a18060802701cc08a83df00ca00bc00b80bd0162160408b869f09e6004c0c181bb0d6e000402b86db03ee0374434887307360d2c7ca879d00a20f640d38101273e150403b841d2062068429040138e4601cc0ac84f3022a0f7c00985810b4a0414bb58419083a40c458185350a41060e0398159022a0f7c032802f002e02f40588581022e1a7c2799583071e00040fb86e100a20d2c4358873273e0f647af881b08321074732867f0a4201dc4244117822a17b41ef40df9312060a05ec11507be02f40ad84ff05d2060a05ec1a300e604541ef8065005e17240dd8057017a0ba40c1846909f2199c0098581000207dc1a5839b07b259bc0288077273e02ac00481a1084e0bd429084a70b7a1be41f9883a817b01cc08a83df0376015c032802f017a060c06f84e7022e06f4000839b03ed06f60dd80ef1c6d045e02b818301be139c3b380ef13a902f6039811507be06ec02b8581083a005c49787670ec600040fb8343073601840ac939f09ca3474a60823300090196039811507be02f403080650376015a05ec195017a015c039811503760f7a05ec073017a0d4404d929102e102f6039811507be0e6c38a85812a1a045ca758183002e0d2c1ec81a10a4215a44138f43252202f441a84d5083a162428f83f3025d068e0d18060836b22645398560834b00ac144948883470d0c0ca41a18afa0fe20cac00103ed060606a856082f3033c099416f81b20484295414d883a13320a5c36d052503362e480cc8073075c01c40418316010201ac03508c905262068226828316541234137885a105203fc45f00fd04ce22b807e825f116403f4125880a01fa091c44d00fd04861fe807e823f100403f411d888601fa08cc44100fd0246048807e820719bc03f40e787fe01fa072c67100fd038e223807e81c3115403f40db88a201fa044c08900fd023e047807e81b315ec03f40d5884601fa067c42100fd031e00a8244813b0a7404e8adc8183031c0d240b183d60274575407383d202744f84061899607b202bc7330379013e12d809d13f100de26181f8805f049409b402185b20274453401381aa0782006d34722c100060008037013100060618001006e004c04e800d049e008412d804f0231008600080370026093c1d3809d2c763f64139400d80c2003439181590b02005c017805700fe008427c88f2809f033c0274021801a1c8c0ac8581005e015c2eb8073299e18b4315862f004101ce04e85950a2200f41eb8bfd05ed015e20f8501213644ca017c581001a0564391805700e650fc899802f007a1be41eb4073801a1c8c0ac80570d8a3e4c7c894e300434ef488a8007005e1a7c0104057802e16041fb9133092e01fc27c8334802f19a40714001806e070400b80570bbe00dc006809d02b2160400081bd07b20374039811d0a8e1c8c08285c7281250fc7bb8b3b00fe02c4050c6670541000600b8057014244ec06e81810b0200340ac80150bbe00dc04e83e70e460f1408280012a2210a435b80c101b201fc280943f226600bc38482f7004213cc6aa40d9830215cc333895d10d221b47ca88450342150caed872d019e00ba060c14900fe199c17e40a18b0200542ef8037001a02740da811d078a0414000951108521adc36280a103f6172427f814900fe4eb427c86670f6e2cec19a40a1a80a54bc8b94017806e027400b81bd038202840064017801a018400b80a1a166030a00bc06101ba015c2e2800d013a078489d8137002e07ac06084f30d3e4aec3cb91f1019e0e1200bc7230b0205642e484ff08d2040c19c83eb1286047c207807f09f2005a030c0370381015e01b8013013a093c0c1835d00ae09cc039826f001a00dc009824f03020e7403040738302549487485392309015e01b8013049e060404e82eb0bae003428885c70af2015c12d81590142036412f8723078a100c9cf94c1133601cc41b84d081b3177c3a8811c814342cc030d1130495015e06d80378026003402b8061006e060c86d83c3102634448444037802602740308037087a0af201bc01300c2027401b8273011a06ec12d80c300c2015c009800d0fd6039a01bc01300c2023402b800d16ba0b140c189b3006d01860068061011a14442bc80c30127)))) (q (q (ReplayFast.packedGroup 6 0x399a0c3c5950b46129a0b6c407025d05a623d80d882a7054c2544163802a046a0adc2530025055e08f818c82ab348469186d71a4d054e00a829e82972264b9041258b5e0a5c3b083ce809b07bc094804c8247099c26b40ab82c602ac2b04119840e262402741138d7e070a082c157024a0922075c39b073203aa025c2b70095006e056801b030e03a206dc2250ac206ac2d740d984320c7c05840c78de6017a033c06301d9017e33393291259006605e89890385005600c80b1002a07b202ac103019d0106156825302960f1402f4015811a010400c80b10df6005433385ed09f218f402a813703d606640338b351afe0cd2033c4f90bae42c478f8173251a35fa00ac0190162010431e805503d62194090817102b61c2406180152a1a07fa00ac1050b92175c02a863d0332050c089810b096a41e42d7801508d6031a020c0190c7a015420980b103d60664020811901864e7c0ff40418032219431e805503d6104c04680411ece02c437d832f0696005c0fc8270808305c40be85ed038d006600c8411008218f402a841301b207949ab8199011a019c20d81fd02b225fc055c7230185028e1e38012811f11c4009406f84ce1d8c34b406786122d3200cc01900830794104401980aa01bc00c863d03d607949ab8199008205540da830302d1010604c801983ca026c00c84f90cd600c4479401980de010431e805503d600649ab819903a6048c08e80db0376071c7318177011e019c0cb82c1048a3bd4346828502b9023e13f80c280cf4d5c0e9806706321bb4160824508d616bc25580c91a0d019e0f2809b26ae074c37382c1048a11ac33484ab050a0d44033808f000101be020863d00aa07ac00c81e5011a028c037815b019e01fc06a81e5013608440e980ab11a20bd401582871f5501be04d863d00aa04dc0d0806e814700c431e805503d6028ca869357033204842298fed02a60bbc3c240a3a6ae06640b9845280df0d440fe40418b92023200cc1e5000a00640e9805527e606649ab81e303c200ac0ab81e50c7a07ac0d4806f04aa05b402080f901aa099c22980a300fd05b604d81d300aa00ac31e81eb26ae066444c816d04ce0c8a0d4c09b27e6074c02a802b092a05b40ab863d00aa07ac9ab8199008203540e2406f83ca026c00c81d300aa4fcc0cc935703c6078401581570c7a07ac0d4849302da07cc020806f038905b6044816d09f219ac76a41e1831e03241298fd503510066189801903c607949ab80550c7a06640e9804103c202cc2e4813121c207040c582b7219216bc24781f301da01bcae4807e8083026c041866b0062367200cc1e5000a0794016812300aa0254031802f0032074c0e08041010a1b3407b8ed8841301cc04d420584ce030a101c4fb09ce0132100c6a303f9078e39f80c2833f06fc203819e81771e443c78fa11f7a09440f14001800202ea0ffc001068907f6000822c83f3000414141f7800209a203cc00100f107c60008c8e83d3000469841e7800231fa0efc0010675076e0008626839b000440541c980020b9a0e1c0010535060600081da821300040e6408780020722035c0010385005659a8014809701ac0744015821205140008087095203f406582b5021207a42fc8f010096000415a8479002a0862084c00103d2040c15a86fb09f20f92043c00103d2021c0818109056a13e41054109810e192c0f482390301021e00081e90bf2021c1d181e7056a077c084815d046e033c27c86670df63c7a084c0010bf2021c1d181e903ce0ad40ef81410ca6195404685d70b9215840849071026e07c41fa410982e604220efc131011904f6217802a8263101c2bc8136810f000415a8219000207a407e82b50096014c23c8015802a043409e81430262021c121404b8c0a082402540f3a93e16742d18feb01e611c415b81de83eb38f471c86d31c7507c60b880ce83db00041fa41eb837e15f409b41e98002026c1a682b483c3056c05940a382b6028a0efc5ab0b3a168c1b696092471073e690839f1a49023e0ad8407083a00bc3fa94c500fd022604780888397038c9cf41c78aba05d403f40679a423b549468066838b114c03f418186aa001a0a7c46922720c6c2538049026d03ee176802e8113022401540f982ae060207bc0f7038a00141d581c704ea03e40a7823306f61b5470b82a51c2103e607b81c5075609d40e3800501f203ec0e581cf0daa1b5c1558eb2839f36f436c8dba839708cc6c38d950546363a0e2c0f7063a03e407d8da10daa367c7e082ab1b21053e07b814f0daa1b5c71181c71c81053e07b8e430db2389c0e38e4481f703dc07d814f038a12cc76f41c5800a0eac11881c704ea071436c8e9f05463ad20e2cea105463ada0a7c2b109f213cc0e28043029e02a477d80db1da609e473888e5042a4d9c10b8e8e829f3a9c0138f8d029d07160e3837c829f0a8c74740fb81ee135436a86d701f63f040a781c7038a08d44cb41c787560a320e2cfc10389053e7e08005029e07161558ea4829f3f049b3899681f703ec002815d26ce1b4207dc0fb02ba08d436840fb875608c411e82751d3a0a8c75940f789f213cc07d81c5038e03dc0e586d50dae053c6fe82b11bd9053e0a780051bd618ac7e1882c829f08540e78deb01b6039411d8de7052a053c6e941cf875608c413b823d1bb20a8c6f041cb81ee) (q (ReplayFast.packedGroup 6 0x1fa00dc0090036009c14280c900020014033824280370234004828d0192032c21f9115003617e43048425026200ec8b585170ca60b940e0401b8012032c00d85170a2200ec09f818880370024146808d222a175c0648001087e006c01d801d01d206b424f8197089100ee00480cb05da070200dc08d00120a3488a85d70036127c0cb8035801210fc14680010891009e0468009051a0324065843f03aa49ac6d5806d09de012c88a80e90a2e009c03a8212804f175c2fc81311b71003e000843f02e21182004c3ab01fa002421f80010942029c02184a308ee0aec1b985d106ea03c42598027083a3dec3af800e804f000421f80410119003e7948efa8013000421f8145087e000c0bd829506ca120a001c001087e0b5a000c08d001e00d40018027001210fc0e68581007a13e40008129005e1074106812f002a048408a83db000a00ec1d381f10e120f0201ec00f000600d42e481bb030a073432f843f074e0374924816529da1efc0e180b910de486c89c400f806a000c0138009087e00f41ba82cf001e027c1688223013612fc11987c506421f4404681bb009a0d0c9ac83930c8a05aa026c1df26a61c5a01ec08d083600d40dd800309f2139c1a580b100765064127403b818603949ab8035037e009c004843f025210743b1812f024205fc1dc826b02e65af201ac209004e023406180350076139c1a981c1009e01c4817403b800610fc1ba900506a61f04a0c80c0806b030c21f8109006a0dd41a481810f82070201ac1c9018602349ab843f09f200040728407005e04a420e81c103621d8cb5e826a804f009c11e803509f201f201ac027046a05c4018c0c303821ecc016d00502120d240c04027813601cc013802d007a00c406181cb040100b61589357000600c407185d11cc6193404680c3189e52ec40885c90eba00b405a8298805b1514044813b00f602c2013c0e1060e00b200fc033014a064a007c43f13ca08e415f8198800700d43258027003e000c27c843f268e003c01780250d96002c10780d30d9a000410181e108d6032c0ff85c903820acc0fb84a52d5e1d8c678844e801f00d4013803b0186063c0c580e9001e00d49a38027000613e43b38099080e053201dc0c303a61d9c0e340358006009c27c843f025203dc08980ee804f007c00184f909ce13ec21f847503ae058c0ad803b006a009c09480f701da019c077800f01aa013420381bb025e18bc090820502d200f41724027803e00ec0138035887e005413d84a8804f000c27c864b003e3dcc20e846902c61b2401d815b03ae10fc02c818b006a009c0fc80d9023e1724022812f037e02ca02cc4f9087e00bc074806d00c6016413b87f50131016614f823f102100ee00f815b02c6075c00184f9087e032c13a828104f200ec02c864b0d923dcc836802f083a012c01387630ba2067c2b04027803e000c27c843f004e03ea02cc4f909ce13ec21f84750252073c07b804d01da03bc2eb840701aa01b40dd80ab047e034201dc00309f210fc01d81292d3203da01dc01f04f2058c0eb800309f210fc32586c91ee600bc01d94c5004f023c01a810d01b1007e001801f004e0eac054806507c602da013c01f00ca13e421f84a902424ccc004401f803e0eac02c8294803f007c1d5802700b30dac004401f876200241f080f68007000c21f83ab06e9000e02e807d050a027c0588275051a10fc0dc82d1000e1a04311801f062e0ddc3168003064a0ca4190401f80ba01f421f827503720a3402c862f003e3bdc0e3821b1ffa0e0c152832080b3017403e8285019609d404f80b1087e0dbc05d80d903b206a417a805905a24d5c061808d03fe08a40e0817702e6059c194889309164a346bf902c817707649ab830b1f06030c04685cb02de15e40ff81d3038235fc159928c813f10fc17882d104160bcc316830d06ed017602e807d887e0dd202ec05d0d32197c370886b207201f434c86fb0e9101f6099809900ba09dc9ab83330c5602c406181d30656027c325807d056210fc6c98db7054a363204fcd7f080e070404f853b027205fa04fc205048a14540da81c506d203e40f5407d887e066423a864f0c9645ac002807901de040c6e48e131c0e01f40f4809f017504ce02e8277022707fc06140f3887e11d473688e51d99017621f81530952005408d82b102b6058c3178ef51dde07b402e80d900a60234061820502621fd42e484ab01e600ca02ec43f0952005402e80b119ba077202ec2f1087e054c25480150236001411982150562056c0b1862f1dea3bbc0f6808d01861fd473c845d007206ac0778079062a38f46b98e071c1a0fbc089805d06a640b2020c4070265004e0208012829b0534009410f86b2043a05ac3590169051e0a38012806b00d4009418586b2061209dc359027505260a48012825704ac00942218852004a030c35900c1077e1ac81de843b0b2400942198a5e004a10bc359066108461ac9678841b0d649a741ff88ca004a0fec2ad002507e699c801283e7103400941ed8816004a0f5c27d0025078e859801283c3095c009419186b206420c7c18f0025074e39f80128317062c00941c7867a004a0e2c261002506d616e801283570db400941a985b6004a0d0c01d040a226206fc66501bd066600a844482c7095400940d3804a15b432580d30016058c25441978ebe) (ReplayFast.packedGroup 6 0x5b403f8f67016220ccb8b93ea80071c8c0094001800210fc0058003000a0b5a001c2150022000c046843f001645ac2128551025257fc23485d9001a00242e487f50376129c18d8333004e005401180ad015e08742628125003a097408740038022000c00780d701dd003e00580f7001d0046001821500160034000843f003602cc2eb85c9038217ac0088129031a01fc073855101aa009408d8ef509560d8c23580ed007203dc0fa80851b8236da012c003001602cc0e0843f042a006c0088129005200042f5807f0aa215740c680e7019e17242eb800d091a16bc01287610366021407b8ddf1b6d00a6005800d087e06b407b8032804b002419981c10b5a06dcb7581230185004621f800b01660704006800909f200443fa95ff22d60c6c19981ad0366154421284c5004a0b3c1088081003a0e4c084402583e60782008c66709f2002c000843f1e3a36cc04081da8007004400182310061000e00580028037002c0068009000210fc00d4011801600340048001087e004400dc19905ad00460058171011a10fc0dd801b02ee14ec0ba830726ae13e4004800103ba036405883150dd60b0400881551b720902008c21502e202340dd801b0462004200dc00b001a1fd401d401182ee036421f84f903ba02c418a86eb0a76002c9ab800d0012000423a831b06660b0413b8263040a398c21280ef00f238e47038e1301be3722005c08d0022002c01480250016000421f818d0242006a012c00b000210fc0128156805313e4007402589f2002c008800f801a10fc019400b801e00942b6800b008e012402293950e0a0362005c00f0d9a4d1c0068001087e00a428885790ec622640158121095205e4005402b834600aa014c00f004a083c3669347001a0024000843f005212a40c383330016099c32a80410057398c2f5814a805300440078025041e1b342e49347001a002400a8131026e00fc08e86532d5e1d7c014802f007a003421f85170056022c0028056805f003c2b686cd004a1c1400885c9268e0034004843f08da0884255803d0b4e584413b8fcf1a520e9c1c983368053089406d846d05c9004600786cd004a15b42e4800d087e03bc0dd90ed0052019c031972108da129c0908705002100a600790ed001a03bc0d880250d9a002401480150262006c01f85110caa09fa00dc00f004a00340048015003600fa014c43f000209b200dc001087e04c40ca401181de06ec0338097002205a2007c5c9001a002421f8469094e005400d8029005e060c1ed800e805f10fc2e4800d08d2129c00487f50092066c1f98699005e13e40a7972102ee031c858400f8052172421f800d08d2129c00487f50636006c02481310336005419993470992060c0e88005042a010c36481df0c12194c00e8035001e3d740e040438992172421f800d08d2129c00487f5063604c43af8763008603a401a81bb035a17cc2b1404380120c6c01180ad04d614547ea40298b9200343fa801b033610fc23484a70092002401484c9002a4d1c00080430ece0f6c1e680be8087172421f800d08d2129c00487f506360124098819b066607cc102803502b608847ae85a5007b398c0e04035827a03a2014c00906660c6c9a3843f043e15c410e87670255006e00d86c5018500760068001087e11d427c8f191bee3ac406f8e828037002400687f506661b2400d8277087e065c01481c100e207fc030801d07ba03d200ec4690b92000421f84c9035a460c00e80cc8053002400687f506661b240cb801b000a10fc2e48469094e005400085810ece1d8c121883104263a341609011065a543428a83eb05c6014c0d28143219202b402d401b801210fc00685c908d2129c00a8001020d00360048001087e006c00680a7002a041a006c01b000210fcb6a808d0b9200d40048001087e101c0148015052205042428179222a0032014c08d080e00d400d80090192032c000843f018a010cb4c84c9008200a407382050079010e00d8035018a000421f802f0d96195c05f403d8bb2012c8ee8fc6806b00d421f801b000205742508009014e05549ab833305220c6c06580b30bd60684b90809502520854b4c80f701e500d6046843f003600040ae84a1014e06eca6296c301ee01e4710401b803600d201dc001087e03bc03c80f703e9009eb2b96c2803710fc046801b0376002406580272d5e0f6c3b384691eea087c2678e6726a6183c10c4027811a006c0dd802701de001403c803b007a0354007403d8002028201dc009019602342e4801b004e083c21f85810d9a1d7c15987630376175c146800105ea145c2b096090caa3bdc085853f279206f2013c08d087e006c0dd8009050a03240008469004e001407494c5267e090a013c009011a10fc13a80c901963dd410f8427004e05246a7812a804f023421f802f09f23dd42ad855d003606ec0048275004e4d7419c8217034d009e046843f1eea15442ae821f0b92006c0dd8581001203240cb90c90322042c0be401b811a175c00480cb087e006c0e080271eea5b0c017821f0a96156c2a884f9029600ec44b82cf0102008201dc1af0ece399c2624027801210fc146800108920704b57801b044a1adc04685d7001209d414680c90196000421f820f0d9a009415b824d059a16ac2d68ef707e604c403782e50202106427c866712ba15cc8a4401d89f2))) (q (ReplayFast.packedGroup 4 0x15e42e0869f040205c4225816d00aa03941f9800504ba121c7908015001e04140be4007800602342e081810e323bfc0f8956b080e04b40e0801717b60fcc003812e80131cb443d887d108240e42c58746800f05c410040038016000606185bb001a1a7c003808d09e6106c0008581001206ec371828d0006171cb8b8703004a126c37980110d120fcc21f805f024e05c4077801e800706ec00481e50d3e001c0bf8765002604d4138865f0c561b84169800310ea03acaad400d80360034000834b068602c40f180228037006c01087590039008604681bb00010036000808d0376506400e400186a6000401b800d03ce45cc74296c6800b18d4a428011024d00061a98021000a197c04680090cce19a4203809b0382009c05181d304420004096841d00fe022c04880510059009e1a982a6800b0d4c00680050d3e1b84434904b004e5b1c01b4027800a003434f86e110d640e401381d3280a02c40e08147205d009e1a982d30019000600081188033000400c402580021c2a011c0010139007600081fa8037000418740138002518a008c0012669003e0008f66801b0004103400b800202f2004c0012e4a03f2002c00109e6001410383530179001600084f909e613ec0f7815f09aa0004203841d017a0d441a1809b013a05c4a86834b02b2) (q (ReplayFast.packedGroup 3 0x7f2005c7230ec201a432d94c08013000c0028159000e044404387231eee55ac77f40078006044404380050e461a7c0468407000e002c0ac939f1eee13cc0f88009025a0062005c003000e02342038111010e1a7c00287230bb613cc0e081611eee15840f885ed001306746a94007883a0062002c02d011a06ec0468181000a000c2e0869f0e32106403581510baa001c0e1841d0ae6199c1a4956b02123bfc2e3800b0011001e2588018800b0064001808d000e171c34f81810222021c38c81c909e600142b9866706920424005872d27a2220a002c5c703820014005c6f30df614b405840058006005c09684f30b8e) (ReplayFast.packedGroup 2 0x40018111010e001400380090016045cab58eff0a2215e43e781c301260702005c0090bbe02ca004c0030d3e000c0038009022e16d49a640098006001c3338573000a05642758111010e176c0e481cd001210642a8956b1dfe171c07f800b0032109c06e90f30dc201dc041886909a2026c7ca83632492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37029 : (runProg 6 (evenMask 217) (s37029,get4 s37029 0) p37029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h62 h64 h72 h78 h80 h87 h120 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z941 23),Z4921,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1770,Z5463,Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z7031,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3861,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1131,Z5046,Z1131,Z1131⟩,⟨Z1964,Z5697,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7459 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4168 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1338,(R Z5158 u78 78),Z1338,Z1338⟩,⟨Z2080,(R Z6366 u30 30),Z2080,Z2080⟩,⟨Z2982,(R Z7777 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u45 Z622 45),Z4491,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1547,Z5302,Z1547,Z1547⟩,⟨(R u107 Z2275 107),(R Z6784 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨(R u107 Z1818 107),Z5590,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z7112 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1159 23),(R Z5076 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1988,Z5753,Z1988,Z1988⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7561,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨Z2178,(R Z6470 u24 24),Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z7838,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4552,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1583 23),Z5347,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2321 109),(R Z6826 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),Z4985,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1866,Z5617,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z7163,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4082,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z5097 u78 78),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨(R u23 Z2807 23),(R (R Z7655 u24 24) u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z508 u78 78),Z4344,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1418 28),Z5235,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2223 43),(R Z6595 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z4600,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨Z1608,Z5374,Z1608,Z1608⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6888,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1094 u87 87),Z5007,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,Z5657,Z1889,Z1889⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7263 u30 30),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4132 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1293,(R Z5132 u78 78),Z1293,Z1293⟩,⟨(R u8 Z2056 8),(R Z6054 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7680 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4440,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1491 u30 30),Z5258,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2241 107),Z6725,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z907,Z4691,Z907,Z907⟩,⟨(R u80 Z1665 80),Z5437,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R Z2457 u16 16),Z6966,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z4926,Z971,Z971⟩,⟨Z1775,Z5467,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z7079,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,⟨Z1135,(R Z5060 u78 78),Z1135,Z1135⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7506 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4192,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z5165 u78 78),Z1342,Z1342⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6414 u30 30),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7784 u30 30),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4512,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1569 u78 78) u126 126),Z5316,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2301 45),(R Z6794 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1009 28),Z4955,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1830 107),Z5599,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R Z7116 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1163 23),(R Z5080 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1992,Z5760,Z1992,Z1992⟩,⟨Z2779,(R Z7579 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z483,Z4276,Z483,Z483⟩,⟨Z1397,Z5202,Z1397,Z1397⟩,⟨Z2202,(R Z6486 u24 24),Z2202,Z2202⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨(R u23 Z1587 23),Z5354,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2325 109),(R Z6850 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z4992,Z1042,Z1042⟩,⟨Z1874,Z5626,Z1874,Z1874⟩,⟨(R u49 Z2591 49),Z7191,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z4091,Z283,Z283⟩,⟨Z1255,(R Z5117 u78 78),Z1255,Z1255⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7661 u24 24),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4366,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5239,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2227 107),Z6612,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z4626,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨Z1617,Z5381,Z1617,Z1617⟩,⟨(R u109 Z2357 109),Z6895,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R u109 Z1918 109),Z5664,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7414 u30 30),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4144 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1302,(R Z5139 u78 78),Z1302,Z1302⟩,⟨Z2060,Z6085,Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z7697 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u28 Z568 28),Z4448,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1497,Z5262,Z1497,Z1497⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6734,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3263⟩,⟨⟨Z922,(R Z4905 u78 78),Z922,Z922⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5444,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6976 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),Z4932,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z7091,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3876,Z183,Z183⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨Z1979,Z5720,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R Z7510 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4208,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z5173 u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6430,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7789 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z665 u78 78),Z4520,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1573,Z5320,Z1573,Z1573⟩,⟨(R u45 Z2311 45),(R Z6806 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,Z4960,Z1021,Z1021⟩,⟨Z1849,Z5603,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z7141 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1167 23),(R Z5089 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1996,Z5767,Z1996,Z1996⟩,⟨(R (R Z2784 u120 120) u126 126),Z7606,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4292,Z489,Z489⟩,⟨(R Z1407 u92 92),Z5210,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,(R Z6581 u30 30),Z2206,Z2206⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u80 Z755 80),Z4566,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1591,Z5362,Z1591,Z1591⟩,⟨Z2329,Z6863,Z2329,Z2329⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z4996,Z1067,Z1067⟩,⟨Z1879,Z5633,Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z7233 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4100,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1276,(R Z5121 u78 78),Z1276,Z1276⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R Z2839 u87 87),(R Z7669 u24 24),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4423,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5246,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2232 107),Z6654,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4647,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1623 u87 87),Z5403,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6899,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z5671,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R Z7431 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4150 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1307,(R Z5143 u78 78),Z1307,Z1307⟩,⟨(R u8 Z2064 8),Z6138,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2942,Z7718,Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),Z4470,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,Z5269,Z1510,Z1510⟩,⟨(R u43 Z2249 43),Z6740,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z927,(R Z4910 u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5449,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R Z7003 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z4940,Z992,Z992⟩,⟨Z1784,Z5502,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z7104,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1144,(R Z5068 u78 78),Z1144,Z1144⟩,⟨Z1984,Z5732,Z1984,Z1984⟩,⟨Z2734,(R Z7535 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z460,Z4220,Z460,Z460⟩,⟨(R Z1356 u92 92),(R Z5186 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,(R (R Z6458 u24 24) u30 30),Z2155,Z2155⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7803,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4530,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u23 Z1577 23),Z5340,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2316 109),(R Z6822 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,Z4980,Z1028,Z1028⟩,⟨Z1858,Z5610,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z7158,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5093 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2020,Z5774,Z2020,Z2020⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R Z7634 u24 24) u30 30),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z501,Z4318,Z501,Z501⟩,⟨(R Z1411 u92 92),Z5214,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6588 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 Z809 80),Z4572,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1601,Z5367,Z1601,Z1601⟩,⟨(R u45 Z2333 45),Z6872,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R Z1089 u87 87),Z5003,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z7246,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨Z1284,(R Z5128 u78 78),Z1284,Z1284⟩,⟨(R u56 Z2052 56),Z6006,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),(R Z7675 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4430,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,Z5250,Z1466,Z1466⟩,⟨(R u107 Z2237 107),Z6718,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1654 80),Z5432,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6954,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3854,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1127,Z5035,Z1127,Z1127⟩,⟨Z1955,Z5681,Z1955,Z1955⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7453 u30 30),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4158 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1317,(R Z5150 u78 78),Z1317,Z1317⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6206,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7772 u30 30),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u80 Z604 80),Z4480,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1516,Z5284,Z1516,Z1516⟩,⟨(R u107 Z2269 107),Z6745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3321⟩,⟨⟨Z932,(R Z4914 u78 78),Z932,Z932⟩,⟨Z1755,Z5456,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7023,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u23 Z954 23),Z4922,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1771,Z5464,Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7070 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3862,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1132,Z5050,Z1132,Z1132⟩,⟨Z1965,Z5708,Z1965,Z1965⟩,⟨(R u49 Z2700 49),Z7462,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4170 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1339,(R Z5159 u78 78),Z1339,Z1339⟩,⟨Z2086,(R Z6401 u24 24),Z2086,Z2086⟩,⟨Z2992,(R Z7778 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z628 45),Z4492,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1550,Z5306,Z1550,Z1550⟩,⟨(R u107 Z2277 107),Z6787,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1003 28),Z4951,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1819 107),Z5592,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z7113 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1160 23),(R Z5077 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1989,Z5754,Z1989,Z1989⟩,⟨(R u56 Z2750 56),(R (R Z7569 u24 24) u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z475,Z4252,Z475,Z475⟩,⟨(R u28 Z1361 28),Z5198,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2193,(R Z6474 u24 24),Z2193,Z2193⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,Z5351,Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z6827 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),Z4986,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1867,Z5619,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z7164,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4084,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R Z5101 u78 78),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z2034,Z5806,Z2034,Z2034⟩,⟨Z2827,(R (R Z7656 u24 24) u30 30),Z2827,Z2827⟩⟩,⟨⟨(R Z510 u78 78),Z4348,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5236,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u43 Z2224 43),Z6605,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z4604,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1610,Z5375,Z1610,Z1610⟩,⟨(R u45 Z2338 45),(R Z6889 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5011,Z1095,Z1095⟩,⟨Z1890,Z5658,Z1890,Z1890⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7281,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4138 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1296,(R Z5133 u78 78),Z1296,Z1296⟩,⟨(R u56 Z2057 56),(R Z6066 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2902 49),(R Z7682 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4444,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1493,Z5259,Z1493,Z1493⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,(R u128 Z3242 128)⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R u128 Z1666 128),Z5438,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6968,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨Z1776,Z5472,Z1776,Z1776⟩,⟨(R u113 Z2515 113),(R Z7083 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3873,Z177,Z177⟩,⟨Z1136,(R Z5061 u78 78),Z1136,Z1136⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R Z7507 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5166 u78 78),Z1343,Z1343⟩,⟨(R (R Z2101 u72 72) u120 120),Z6418,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2996 u124 124),(R Z7785 u30 30),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4513,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5317,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2307 45),(R Z6797 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,Z4956,Z1016,Z1016⟩,⟨Z1833,Z5600,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z7137 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1164 23),(R Z5082 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1993,Z5761,Z1993,Z1993⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7597 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z484,Z4284,Z484,Z484⟩,⟨Z1398,Z5203,Z1398,Z1398⟩,⟨Z2203,(R Z6498 u30 30),Z2203,Z2203⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u80 Z751 80),Z4562,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1588,Z5355,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z6851 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1044 23),Z4993,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1875,Z5627,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z7193 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z4092,Z292,Z292⟩,⟨Z1266,(R Z5118 u78 78),Z1266,Z1266⟩,⟨Z2043,Z5842,Z2043,Z2043⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7665 u24 24),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4368,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5240,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2228 107),Z6622,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4628,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1619 u87 87),Z5385,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2360 109),Z6896,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u109 Z1924 109),Z5665,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2647 56),(R (R Z7425 u24 24) u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4146 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1304,(R Z5140 u78 78),Z1304,Z1304⟩,⟨(R u56 Z2061 56),Z6086,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),(R Z7699 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u28 Z573 28),Z4450,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨(R u43 Z2246 43),Z6735,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3300 128)⟩,⟨⟨Z923,(R Z4906 u78 78),Z923,Z923⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5445,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6977 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),Z4936,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,Z5483,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z7101,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3877,Z187,Z187⟩,⟨Z1141,(R Z5065 u78 78),Z1141,Z1141⟩,⟨Z1981,Z5724,Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R Z7513 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4212,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R Z5177 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6434,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7791 u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4524,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u23 Z1574 23),Z5321,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2312 45),Z6812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,Z4961,Z1022,Z1022⟩,⟨Z1850,Z5607,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z7142 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1168 23),(R Z5090 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1999,Z5768,Z1999,Z1999⟩,⟨(R Z2785 u126 126),Z7623,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z495,Z4293,Z495,Z495⟩,⟨(R Z1408 u92 92),Z5211,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2210 43),(R Z6582 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u80 Z758 80),Z4567,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u23 Z1592 23),Z5363,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z4997,Z1076,Z1076⟩,⟨Z1880,Z5638,Z1880,Z1880⟩,⟨(R u113 Z2612 113),(R Z7234 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4102,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1278,(R Z5122 u78 78),Z1278,Z1278⟩,⟨Z2048,(R Z5994 u30 30),Z2048,Z2048⟩,⟨(R u56 Z2841 56),(R Z7670 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4424,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5247,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5407,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6934 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1123,Z5024,Z1123,Z1123⟩,⟨Z1939,Z5672,Z1939,Z1939⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7432 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4151 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u28 Z1309 28),(R Z5147 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6182,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨Z2946,Z7721,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z592 80),Z4472,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1513,Z5270,Z1513,Z1513⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6742,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z929,(R Z4911 u78 78),Z929,Z929⟩,⟨Z1731,Z5453,Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R Z7005 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4941,Z993,Z993⟩,⟨(R u43 Z1789 43),Z5587,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R (R Z7109 u24 24) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1145,(R Z5072 u78 78),Z1145,Z1145⟩,⟨Z1985,Z5738,Z1985,Z1985⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7540,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨(R Z1357 u92 92),Z5193,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,(R (R Z6460 u24 24) u30 30),Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7833,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z696 u30 30),Z4531,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u23 Z1580 23),Z5341,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2317 109),(R Z6823 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z4981,Z1031,Z1031⟩,⟨Z1861,Z5611,Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z7159,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4076,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1238,(R Z5094 u78 78),Z1238,Z1238⟩,⟨Z2021,Z5778,Z2021,Z2021⟩,⟨(R u56 Z2795 56),(R (R Z7652 u24 24) u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z505,Z4330,Z505,Z505⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R Z6590 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 Z810 80),Z4588,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1602,Z5368,Z1602,Z1602⟩,⟨(R u45 Z2334 45),Z6875,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1090 u87 87),Z5004,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1886,Z5654,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7257 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4124 u78 78),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1286,(R Z5129 u78 78),Z1286,Z1286⟩,⟨(R u8 Z2053 8),Z6007,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7676 u24 24),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4432,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5251,Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R Z6719 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3237⟩,⟨⟨Z883,Z4674,Z883,Z883⟩,⟨(R u80 Z1659 80),Z5433,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6956,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3858,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨Z1956,Z5682,Z1956,Z1956⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7455 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4160 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u28 Z1321 28),(R Z5151 u78 78),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6226,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7773 u30 30),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u80 Z609 80),Z4484,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1517,Z5286,Z1517,Z1517⟩,⟨(R u107 Z2270 107),Z6746,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3322⟩,⟨⟨Z933,(R Z4915 u78 78),Z933,Z933⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z7024,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z4924,Z960,Z960⟩,⟨Z1772,Z5465,Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z7071,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z165,Z3863,Z165,Z165⟩,⟨Z1133,(R Z5057 u78 78),Z1133,Z1133⟩,⟨Z1967,Z5709,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z7489 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1340,(R Z5160 u78 78),Z1340,Z1340⟩,⟨(R Z2096 u120 120),(R Z6402 u24 24),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7782 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4494,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1556,Z5314,Z1556,Z1556⟩,⟨(R u45 Z2299 45),Z6791,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1004 28),Z4953,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u107 Z1827 107),Z5593,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z7114 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1161 23),(R Z5078 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1990,Z5755,Z1990,Z1990⟩,⟨(R u62 Z2754 62),(R Z7573 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z477,Z4254,Z477,Z477⟩,⟨(R u28 Z1362 28),Z5199,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2194,(R Z6478 u24 24),Z2194,Z2194⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z748 u16 16),Z4556,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,Z5352,Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u92 92),Z4990,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1869,Z5620,Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z7167,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z4088,Z267,Z267⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5115 u78 78),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2035,Z5823,Z2035,Z2035⟩,⟨Z2830,(R (R Z7657 u24 24) u30 30),Z2830,Z2830⟩⟩,⟨⟨(R Z511 u78 78),Z4350,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1421 28),Z5237,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2225 43),Z6606,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4620,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1611,Z5376,Z1611,Z1611⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6892 u30 30),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨(R u45 Z1892 45),Z5662,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2640 56),(R Z7399 u24 24),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z341,(R Z4140 u78 78),Z341,Z341⟩,⟨Z1299,(R Z5137 u78 78),Z1299,Z1299⟩,⟨(R u8 Z2058 8),Z6074,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2916,(R Z7683 u24 24),Z2916,Z2916⟩⟩,⟨⟨Z559,Z4445,Z559,Z559⟩,⟨Z1494,Z5260,Z1494,Z1494⟩,⟨(R u43 Z2243 43),Z6727,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3244 128)⟩,⟨⟨Z920,Z4708,Z920,Z920⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5442,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6973 u24 24) u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),Z4929,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1777,Z5473,Z1777,Z1777⟩,⟨(R u113 Z2516 113),Z7089,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1137,(R Z5062 u78 78),Z1137,Z1137⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7508 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5167 u78 78),Z1350,Z1350⟩,⟨Z2102,Z6422,Z2102,Z2102⟩,⟨(R Z2997 u126 126),(R Z7787 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4514,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5318,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨Z1018,Z4957,Z1018,Z1018⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z7139 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1165 23),(R Z5083 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1994,Z5762,Z1994,Z1994⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7599 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z485,Z4288,Z485,Z485⟩,⟨Z1400,Z5207,Z1400,Z1400⟩,⟨Z2204,(R Z6574 u30 30),Z2204,Z2204⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u80 Z752 80),Z4564,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u23 Z1589 23),Z5357,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2327 109),(R Z6852 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1056 23),Z4994,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1876,Z5631,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z7200,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4096,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1267,(R Z5119 u78 78),Z1267,Z1267⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7667 u24 24),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4421,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5241,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2229 107),Z6630,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4632,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1620 u87 87),Z5391,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6897,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5016,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 Z1925 109),Z5666,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),(R Z7428 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4148 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1305,(R Z5141 u78 78),Z1305,Z1305⟩,⟨(R u8 Z2062 8),Z6118,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2934 113),(R Z7701 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u28 Z579 28),Z4452,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1503,Z5267,Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z6736 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z924,(R Z4908 u78 78),Z924,Z924⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5446,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6978 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4937,Z989,Z989⟩,⟨Z1781,Z5494,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z7102,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1142,(R Z5066 u78 78),Z1142,Z1142⟩,⟨Z1982,Z5726,Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R Z7531 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4214,Z455,Z455⟩,⟨(R Z1354 u92 92),(R Z5178 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6438,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7792 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4528,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1575,Z5322,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6815,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z4965,Z1025,Z1025⟩,⟨Z1853,Z5608,Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z7143 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4070,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z5091 u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2017,Z5769,Z2017,Z2017⟩,⟨(R (R Z2786 u120 120) u126 126),Z7624,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z499,Z4295,Z499,Z499⟩,⟨(R Z1409 u92 92),Z5212,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6585 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z764,Z4568,Z764,Z764⟩,⟨Z1595,Z5364,Z1595,Z1595⟩,⟨(R u45 Z2331 45),Z6870,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5001,Z1077,Z1077⟩,⟨Z1883,Z5642,Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R Z7236 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4104,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1281,(R Z5126 u78 78),Z1281,Z1281⟩,⟨Z2049,Z6002,Z2049,Z2049⟩,⟨(R u56 Z2843 56),(R Z7673 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4425,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5248,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2234 107),Z6666,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5411,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨Z1124,Z5028,Z1124,Z1124⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7435 u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4152 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 Z1310 28),(R Z5148 u78 78),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u56 Z2066 56),(R Z6186 u24 24),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7770 u30 30),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u80 Z596 80),Z4474,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1514,Z5271,Z1514,Z1514⟩,⟨(R u43 Z2251 43),Z6743,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨Z930,(R Z4912 u78 78),Z930,Z930⟩,⟨Z1742,Z5454,Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z7007 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z997 28),Z4942,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u43 Z1792 43),Z5588,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z7110 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1146,(R Z5073 u78 78),Z1146,Z1146⟩,⟨Z1986,Z5742,Z1986,Z1986⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7557,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z470,Z4228,Z470,Z470⟩,⟨Z1358,Z5195,Z1358,Z1358⟩,⟨Z2176,(R Z6462 u24 24),Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z7834,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4532,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u23 Z1581 23),Z5342,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2319 109),(R Z6824 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,Z4982,Z1034,Z1034⟩,⟨Z1862,Z5612,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7160,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z258 8),Z4078,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5095 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2022,Z5782,Z2022,Z2022⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7653 u24 24) u30 30),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4332,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1416 28),Z5217,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2220 43),(R Z6593 u30 30),(R u43 Z2220 43),(R u43 Z2220 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z813 80),Z4592,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1604,Z5372,Z1604,Z1604⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6878,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u87 87),Z5005,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,Z5655,Z1887,Z1887⟩,⟨Z2626,(R Z7259 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4128 u78 78),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1287,(R Z5130 u78 78),Z1287,Z1287⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7678 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4433,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1489 u30 30),Z5252,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2239 107),(R Z6722 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3238 128)⟩,⟨⟨Z904,Z4676,Z904,Z904⟩,⟨(R u128 Z1660 128),Z5434,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6962 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3859,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1129,Z5041,Z1129,Z1129⟩,⟨Z1959,Z5687,Z1959,Z1959⟩,⟨Z2681,(R Z7456 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4164 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u28 Z1322 28),(R Z5152 u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2076,Z6298,Z2076,Z2076⟩,⟨(R u60 Z2962 60),(R Z7774 u30 30),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z615 u92 92),Z4488,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,Z5292,Z1518,Z1518⟩,⟨(R u107 Z2272 107),Z6758,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3323⟩,⟨⟨Z934,(R Z4916 u78 78),Z934,Z934⟩,⟨Z1768,Z5458,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z7027,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4925,Z970,Z970⟩,⟨Z1774,Z5466,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z7076,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1134,(R Z5058 u78 78),Z1134,Z1134⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R (R Z7503 u24 24) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4188 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R Z5164 u78 78),Z1341,Z1341⟩,⟨(R (R Z2099 u72 72) u120 120),Z6406,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7783 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4496,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5315,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2300 45),Z6793,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z4954,Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z5598,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R Z7115 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4050 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1162 23),(R Z5079 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1991,Z5756,Z1991,Z1991⟩,⟨Z2770,(R Z7575 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z478,Z4268,Z478,Z478⟩,⟨(R u28 Z1365 28),Z5200,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2201,(R Z6482 u24 24),Z2201,Z2201⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z749 u16 16),Z4558,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1586 23),Z5353,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2324 109),(R Z6849 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u92 92),Z4991,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u49 Z2590 49),Z7170,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z272,Z4089,Z272,Z272⟩,⟨Z1254,(R Z5116 u78 78),Z1254,Z1254⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨(R Z2834 u120 120),(R (R Z7658 u24 24) u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5238,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u107 Z2226 107),Z6610,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4624,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1614,Z5377,Z1614,Z1614⟩,⟨(R u109 Z2356 109),Z6893,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z5013,Z1102,Z1102⟩,⟨Z1913,Z5663,Z1913,Z1913⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7402 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z344,(R Z4142 u78 78),Z344,Z344⟩,⟨Z1301,(R Z5138 u78 78),Z1301,Z1301⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6078,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u113 Z2921 113),(R Z7685 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4447,Z565,Z565⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨(R u43 Z2244 43),Z6728,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3246 128)⟩,⟨⟨Z921,(R Z4904 u78 78),Z921,Z921⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5443,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6975 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),Z4931,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1778,Z5476,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z7090,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1138,(R Z5063 u78 78),Z1138,Z1138⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z7509 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4206,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1351,(R Z5172 u78 78),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6426,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7788 u30 30),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,Z5319,Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z4958,Z1019,Z1019⟩,⟨Z1840,Z5602,Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R Z7140 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4061,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1166 23),(R Z5087 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1995,Z5763,Z1995,Z1995⟩,⟨(R Z2783 u120 120),(R Z7601 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z488,Z4291,Z488,Z488⟩,⟨Z1401,Z5209,Z1401,Z1401⟩,⟨Z2205,(R Z6578 u30 30),Z2205,Z2205⟩,Z3105⟩,⟨⟨(R u80 Z753 80),Z4565,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u23 Z1590 23),Z5358,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2328 109),Z6857,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1057 23),Z4995,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1877,Z5632,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z7229 u24 24) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4098,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1275,(R Z5120 u78 78),Z1275,Z1275⟩,⟨Z2046,Z5903,Z2046,Z2046⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7668 u24 24),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4422,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5242,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2230 107),Z6638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4645,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1622 u87 87),Z5392,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6898,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5020,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u109 Z1930 109),Z5667,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7429 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4149 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1306,(R Z5142 u78 78),Z1306,Z1306⟩,⟨(R u56 Z2063 56),(R Z6122 u24 24),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2937 113),(R Z7703 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u28 Z581 28),Z4469,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1509,Z5268,Z1509,Z1509⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6739 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z926,(R Z4909 u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5448,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6979 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z991 28),Z4939,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨Z2522,Z7103,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,(R Z5067 u78 78),Z1143,Z1143⟩,⟨Z1983,Z5731,Z1983,Z1983⟩,⟨Z2731,(R Z7533 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R Z1355 u92 92),(R Z5182 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6442,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7794 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4529,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1576,Z5326,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R (R Z6820 u24 24) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z4979,Z1027,Z1027⟩,⟨Z1856,Z5609,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z7146,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z4072,Z244,Z244⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5092 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2018,Z5773,Z2018,Z2018⟩,⟨Z2787,Z7627,Z2787,Z2787⟩⟩,⟨⟨Z500,Z4296,Z500,Z500⟩,⟨(R Z1410 u92 92),Z5213,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6586 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z776,Z4570,Z776,Z776⟩,⟨Z1599,Z5365,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6871,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3458⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨Z1884,Z5646,Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z7240,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4118,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1283,(R Z5127 u78 78),Z1283,Z1283⟩,⟨Z2051,Z6005,Z2051,Z2051⟩,⟨(R u56 Z2846 56),(R Z7674 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4426,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1434 28),Z5249,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2235 107),Z6717,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1653,Z5431,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6947 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨Z1950,Z5675,Z1950,Z1950⟩,⟨(R Z2677 u120 120),Z7442,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4156 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u28 Z1311 28),(R Z5149 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u8 Z2067 8),(R Z6198 u30 30),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7771 u30 30),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u80 Z602 80),Z4476,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1515,Z5276,Z1515,Z1515⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6744,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3318⟩,⟨⟨Z931,(R Z4913 u78 78),Z931,Z931⟩,⟨Z1754,Z5455,Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z7010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z998 28),Z4946,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u107 Z1815 107),Z5589,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z7111 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1147,(R Z5075 u78 78),Z1147,Z1147⟩,⟨Z1987,Z5746,Z1987,Z1987⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7558,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨(R Z1359 u92 92),Z5196,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(R Z6466 u24 24),Z2177,Z2177⟩,⟨(R u107 Z3041 107),Z7835,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨Z1582,Z5343,Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6825 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u92 92),Z4983,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1863,Z5616,Z1863,Z1863⟩,⟨Z2575,Z7161,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z261 8),Z4080,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R Z5096 u78 78),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨Z2028,Z5791,Z2028,Z2028⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7654 u24 24) u30 30),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4340,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5221,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u43 Z2222 43),(R Z6594 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z822 80),Z4596,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1605,Z5373,Z1605,Z1605⟩,⟨(R u45 Z2336 45),Z6887,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1093,Z5006,Z1093,Z1093⟩,⟨Z1888,Z5656,Z1888,Z1888⟩,⟨Z2628,(R Z7261 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z309 8),(R Z4130 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1292,(R Z5131 u78 78),Z1292,Z1292⟩,⟨(R u56 Z2055 56),Z6050,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7679 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4435,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1490 u30 30),Z5253,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2240 107),Z6723,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z906,Z4689,Z906,Z906⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5435,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨Z2435,Z6965,Z2435,Z2435⟩,Z3536⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3860,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1130,Z5042,Z1130,Z1130⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨(R u49 Z2686 49),(R Z7457 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4166 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u28 Z1323 28),(R Z5156 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨(R u62 Z2965 62),(R Z7776 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z618,Z4489,Z618,Z618⟩,⟨Z1546,Z5298,Z1546,Z1546⟩,⟨(R u107 Z2273 107),(R Z6781 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3325⟩,⟨⟨Z936,(R Z4920 u78 78),Z936,Z936⟩,⟨Z1769,Z5459,Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z7028,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37029 ok37029)
