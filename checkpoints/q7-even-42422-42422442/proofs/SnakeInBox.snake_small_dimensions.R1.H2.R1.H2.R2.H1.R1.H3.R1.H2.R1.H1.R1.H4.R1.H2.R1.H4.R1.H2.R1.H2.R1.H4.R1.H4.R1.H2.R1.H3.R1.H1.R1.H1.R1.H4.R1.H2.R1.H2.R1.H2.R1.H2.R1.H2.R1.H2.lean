import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 7600896311467144855576) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 846754804398145544) (lf 614467) (lf 614467)) (lf 1925283)) (node (node (lf 92918464454789) (lf 878300893987373086) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 927853678659469340) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 12617629710) (lf 1679437) (lf 1679437)) (lf 130307833233580)) (node (node (lf 87420906365063) (lf 1008913531800387648) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 7600923341861002149928) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 134151828045866) (lf 5436416017) (lf 5436416017)) (lf 208914994790492)) (node (node (lf 7822230218758660702340) (lf 8264952072126085890064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362510377) (lf 8265060181606887161914) (lf 4362510377) (lf 4362510377)) (node (lf 729113) (lf 8707655929791062081578) (lf 729113) (lf 729113)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 8265069170114444247064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 846767998537875464) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933)) (node (node (lf 1006739467) (lf 1008898686447255592) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 6862963501421172195358) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1098981672701820942) (lf 114912724033677) (lf 114912724033677)) (lf 7449944145)) (node (node (lf 26939175837705) (lf 6346364587667236257808) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 7379535393577343860780) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 15973449838) (lf 696403) (lf 696403)) (lf 3178761)) (node (node (lf 1253401) (lf 8265060158517142978576) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 8265096221399022469198) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 936852088397889584) (lf 1810635) (lf 1810635)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 900803493189935128) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 900812289282998300) (lf 7046766631) (lf 7046766631)) (node (lf 40136939708425) (lf 12617613324) (lf 40136939708425) (lf 40136939708425)) (lf 860233)) (node (node (lf 15944059559941) (lf 837768490630152227) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812916909) (lf 7600896314765679738910) (lf 130304812916909) (lf 130304812916909)) (node (lf 100948774286038799349235726) (lf 6567833605142233874452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157)) (node (node (lf 114910844559497) (lf 927820693310242832) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 134155988795496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3391773)) (node (node (lf 10671579283) (lf 6862900447727854010392) (lf 10671579283) (lf 10671579283)) (node (lf 106115557187757) (lf 14161412144) (lf 106115557187757) (lf 106115557187757)) (node (lf 761941) (lf 882809993186279486) (lf 761941) (lf 761941)) (lf 3490139))) (node (node (node (lf 1122313) (lf 107214463729692) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 954862082686615580) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 6567833600744187363340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987)) (node (node (lf 918813498284261508) (lf 927848738104918074) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259855) (lf 7600833269868454576168) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412365) (lf 127554355527716) (lf 53331750412365) (lf 53331750412365)) (lf 974951)) (node (node (lf 29139004497941) (lf 7600815242275805528080) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 7822338320538517733428) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 8707664933691781955620) (lf 1777863) (lf 1777863)) (lf 3244331)) (node (node (lf 10551960982613777367054) (lf 7084324427007554584600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 116012436914256) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 1099008064067895404) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 684626312694005776) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 7527136356769936703512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 12617580552) (lf 1613893) (lf 1613893)) (lf 1876069)) (node (node (lf 110512261111941) (lf 878307491057238046) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944578930204834) (lf 1008919572671741980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551661581) (lf 130851414065166) (lf 59928551661581) (lf 59928551661581)) (lf 130307430383788)) (node (node (lf 113810124955783) (lf 1008916280780783688) (lf 113810124955783) (lf 113810124955783)) (node (lf 401449) (lf 7822338313941447966760) (lf 401449) (lf 401449)) (node (lf 114912858316945) (lf 114361021104176) (lf 114912858316945) (lf 114912858316945)) (lf 16779165886)) (node (node (lf 2080579607) (lf 7600896307069098344464) (lf 2080579607) (lf 2080579607)) (node (lf 434201) (lf 7600959383852160712768) (lf 434201) (lf 434201)) (node (lf 15101272265) (lf 1044938479052324906) (lf 15101272265) (lf 15101272265)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 878294296514854936) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 810734797835190300) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 7674638242969750470664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369543845)) (node (node (lf 9597722763) (lf 837764099630121004) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 7822194193255813709854) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 90169885884436) (lf 130306960629957) (lf 130306960629957)) (lf 7315726385)) (node (node (lf 10035389090457605750796) (lf 7379382255796850196496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995944592) (lf 8264979109117012951084) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 129755123646526) (lf 1745107) (lf 1745107)) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 774702701744455704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399583387) (lf 116011094343692) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 7674701315354766327856) (lf 2056403) (lf 2056403)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 918817891968114712) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 810742494416699420) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 129751768203276) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249)) (node (node (lf 42334217805837) (lf 878307492533633076) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 7527136360068471586846) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 1062952876085444628) (lf 114912858267791) (lf 114912858267791)) (lf 958517)) (node (node (lf 936845489248256140) (lf 6346391609265000529936) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 7600896326860307644468) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 6494001601647080685604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522845)) (node (node (lf 12550627467) (lf 7600770210677578252312) (lf 12550627467) (lf 12550627467)) (node (lf 864795044787683500) (lf 13154017348) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761885) (lf 1098982775300456510) (lf 761885) (lf 761885)) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 105557411520540) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 918836583665713180) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 855787292689154060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187)) (node (node (lf 918828891648401540) (lf 954870335869190202) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2886000655) (lf 7084360464600666636328) (lf 2886000655) (lf 2886000655)) (node (lf 5436465225) (lf 96768163708966) (lf 5436465225) (lf 5436465225)) (lf 1693418338862825560)) (node (node (lf 46732801187861) (lf 6862963493724590800912) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 8265096207105371308084) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630359) (lf 1062952877159186468) (lf 1630359) (lf 1630359)) (lf 3309875)) (node (node (lf 87421510402190) (lf 7822194189957278826520) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819325087) (lf 130856045215854) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 9003056057440805912656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 878294295977984016) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7527172385566955733016) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 129751499767816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693605)) (node (node (lf 110512261243017) (lf 810740295393411107) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 6862945487022662680606) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 846773496498749454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909415)) (node (node (lf 927828394321764486) (lf 1008918479804039244) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288703017) (lf 8265096200508301541416) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 134152230699056) (lf 123709085556937) (lf 123709085556937)) (lf 3227907)) (node (node (lf 10671562903) (lf 7527136352371890192400) (lf 10671562903) (lf 10671562903)) (node (lf 335897) (lf 7822338327135587500096) (lf 335897) (lf 335897)) (node (lf 761931) (lf 7674728333653995716650) (lf 761931) (lf 761931)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 810737553325326360) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 918821190502694940) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912811079) (lf 1044938476770623496) (lf 6912811079) (lf 6912811079)) (lf 15638257831)) (node (node (lf 10403045515) (lf 878307491996762156) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 7379508364282998194206) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 114359142055956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657385143260479536)) (node (node (lf 97316511015053) (lf 8264825971336519286800) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920812058490978322) (lf 7822284272944942678060) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1744981) (lf 129755526299716) (lf 1744981) (lf 1744981)) (lf 3490065)) (node (node (lf 118757524684948) (lf 900803493189877784) (lf 118757524684948) (lf 118757524684948)) (node (lf 102816351084699) (lf 1098994317085540366) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 9002866888664269963312) (lf 2056347) (lf 2056347)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 954870333587488792) (lf 11208302727) (lf 11208302727)) (node (lf 3288670217) (lf 918828887084204060) (lf 3288670217) (lf 3288670217)) (node (lf 110514274869385) (lf 6567779557548658819084) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368)) (node (node (lf 95117487743115) (lf 954862082686738484) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7822320294045380313118) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717199) (lf 9003074038853966594068) (lf 131405532717199) (lf 131405532717199)) (lf 134705544077493)) (node (node (lf 10403094675) (lf 7379409277394614468624) (lf 10403094675) (lf 10403094675)) (node (lf 7852171301) (lf 7527136372163099492404) (lf 7852171301) (lf 7852171301)) (node (lf 974931) (lf 846770199440212004) (lf 974931) (lf 974931)) (lf 3473695)) (node (node (lf 1279072873654468628) (lf 6641584554839210524696) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105565801316524) (lf 116011094638640) (lf 105565801316524) (lf 105565801316524)) (node (lf 123160135106764) (lf 1071964476071067716) (lf 123160135106764) (lf 123160135106764)) (lf 3539297))) (node (node (node (lf 79791760605869320014209030) (lf 109964249595932) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560081976655523119240) (lf 900825483422728220) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7181295691) (lf 1062952875548573708) (lf 7181295691) (lf 7181295691)) (lf 893029)) (node (node (lf 5301739535) (lf 900827140743299136) (lf 5301739535) (lf 5301739535)) (node (lf 7449436175) (lf 7084387486198430908456) (lf 7449436175) (lf 7449436175)) (node (lf 5436465169) (lf 130853024677926) (lf 5436465169) (lf 5436465169)) (lf 2056427)) (node (node (lf 117110136283283) (lf 7822194185559232315408) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 7822284280641524072506) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385289) (lf 9003056033251550101540) (lf 5973385289) (lf 5973385289)) (lf 3359035)) (node (node (lf 855771350710796430) (lf 7379508360984463310872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1044951125986181200) (lf 1581121) (lf 1581121)) (lf 1876163) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 864780748316999696) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 7600977376260437671960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 846766899026231304) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645)) (node (node (lf 7379454317793297612932) (lf 900827139132686376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 7600815249972386922526) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 855787292823371790) (lf 130306155323595) (lf 130306155323595)) (lf 131407344877774)) (node (node (lf 26939175854093) (lf 1008922877850550356) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 7527082324569524437036) (lf 3288670225) (lf 3288670225)) (node (lf 941365585509941392) (lf 13154877508) (lf 941365585509941392) (lf 941365585509941392)) (lf 3318163)) (node (node (lf 1237139) (lf 7527172381168909221904) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 8265096213702441074752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 614427) (lf 9003074050948594499626) (lf 614427) (lf 614427)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 864774695634100248) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 774711497837576220) (lf 3288670247) (lf 3288670247)) (node (lf 15503843527) (lf 846758103201513484) (lf 15503843527) (lf 15503843527)) (lf 1071984270166769830)) (node (node (lf 13624500363) (lf 927848737165393964) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511141) (lf 8264952079822667284510) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 846766899831537684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679219)) (node (node (lf 114910844559503) (lf 810727101253779472) (lf 114910844559503) (lf 114910844559503)) (node (lf 12550824083) (lf 8265042159511796252716) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 130855843250256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3408153)) (node (node (lf 1269787) (lf 1008889885857382424) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1098994317488193556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 8707908134668730171440) (lf 6510321741) (lf 6510321741)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 107213658325020) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 837768490630152220) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 846767998806310924) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235)) (node (node (lf 112709673787525) (lf 878307492936286266) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259883) (lf 6862963506918730334248) (lf 4228259883) (lf 4228259883)) (node (lf 1071971074416656526) (lf 97867541135396) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 6862945479326081286160) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 7527172400960118521908) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 846773497975144484) (lf 581655) (lf 581655)) (lf 3227941)) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1098975073886953520) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1062977068025610344) (lf 1843297) (lf 1843297)) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 116559171977244) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959791659) (lf 1008911876090232860) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 90169483231246) (lf 13758980235) (lf 13758980235)) (lf 7315497005)) (node (node (lf 43432789794823) (lf 954868679756480547) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449600015) (lf 7822257249148155150376) (lf 7449600015) (lf 7449600015)) (node (lf 53331750395921) (lf 114360618450986) (lf 53331750395921) (lf 53331750395921)) (lf 1711434936395595868)) (node (node (lf 117110136283269) (lf 7379508356586416799760) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752142486) (lf 7822320309438543102010) (lf 12752142486) (lf 12752142486)) (node (lf 794713) (lf 882808892198256678) (lf 794713) (lf 794713)) (lf 3350935)) (node (node (lf 417827) (lf 8264952076524132401176) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 1099005866588143720) (lf 12953575601) (lf 12953575601)) (lf 1892547) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 1990851)) (node (node (lf 110510650499205) (lf 837759151492251678) (lf 110510650499205) (lf 110510650499205)) (node (lf 129204227498123) (lf 954875276826345500) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710789) (lf 104463134605326) (lf 59928551710789) (lf 59928551710789)) (lf 1067481769849749676)) (node (node (lf 113809185431687) (lf 918844288233209928) (lf 113809185431687) (lf 113809185431687)) (node (lf 401453) (lf 7822284270745919422504) (lf 401453) (lf 401453)) (node (lf 6510223377) (lf 12617908272) (lf 6510223377) (lf 6510223377)) (lf 2056431)) (node (node (lf 954862087049461892) (lf 7084387473004291375120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362510361) (lf 7822347331036307374138) (lf 4362510361) (lf 4362510361)) (node (lf 15101272277) (lf 9002803834970951778346) (lf 15101272277) (lf 15101272277)) (lf 3522881))) (node (node (node (lf 872488965) (lf 89620398440472) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8560036922513145774088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676901)) (node (node (lf 2885787659) (lf 1008913530189774888) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 8560226076996030562318) (lf 130306960662733) (lf 130306960662733)) (lf 7449944113)) (node (node (lf 44531361882121) (lf 6641512492847125954576) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751733905) (lf 7527109346167288709164) (lf 106114751733905) (lf 106114751733905)) (node (lf 680003) (lf 16376103028) (lf 680003) (lf 680003)) (lf 3326217)) (node (node (lf 1677910037) (lf 8265096187314162008080) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 116011094310920) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056413) (lf 1044938479454978096) (lf 2056413) (lf 2056413)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 900803493190197272) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 918826688060915740) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 104463000387596) (lf 57729796874309) (lf 57729796874309)) (lf 860201)) (node (node (lf 24740957921293) (lf 878304193998700596) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 7822257243650597011486) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 846773496901402644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 958579)) (node (node (lf 792713258540826760) (lf 954842291477118992) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3557187621) (lf 7084387492795500675124) (lf 3557187621) (lf 3557187621)) (node (lf 8117540287063797563540) (lf 130857722298476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440925)) (node (node (lf 10671579275) (lf 7084261376612771282968) (lf 10671579275) (lf 10671579275)) (node (lf 103916399665325) (lf 1540179) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820701) (lf 936853188714823742) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 102258473984028) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 1008905279020367900) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 846773496364531724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819)) (node (node (lf 7527046280383705464964) (lf 954865381221548067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600049) (lf 7822194198753371848744) (lf 7449600049) (lf 7449600049)) (node (lf 5436465229) (lf 129753378816036) (lf 5436465229) (lf 5436465229)) (lf 974965)) (node (node (lf 46731190542357) (lf 7822176171160722800656) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 8265060178308352278580) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777815) (lf 882808892064038948) (lf 1777815) (lf 1777815)) (lf 3391789)) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 127555966140499) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 8707800055974254477374) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 878285499884830736) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 7600923333064909127704) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 104462731952136) (lf 46734412161093) (lf 46734412161093)) (lf 7047258181)) (node (node (lf 92919001391241) (lf 1008913529518686238) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053936882281627786) (lf 1008922871206674460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947140) (lf 134149948997646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999)) (node (node (lf 711647915559436422) (lf 927853686511222860) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477585) (lf 8265060171711282511912) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 127555160834096) (lf 123709085573321) (lf 123709085573321)) (lf 1843393)) (node (node (lf 2080563219) (lf 7822257235954015617040) (lf 2080563219) (lf 2080563219)) (node (lf 4362412057) (lf 7822320312737077985344) (lf 4362412057) (lf 4362412057)) (node (lf 15101272217) (lf 1062952877561839658) (lf 15101272217) (lf 15101272217)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 774702701744513048) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 837756396002066460) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 8560081958509419560968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535)) (node (node (lf 10403029131) (lf 837764093187670060) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 8264916051025648255006) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 96766955749396) (lf 121509793800333) (lf 121509793800333)) (lf 7315529777)) (node (node (lf 10035389090457605750792) (lf 7526956208386795044880) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995911824) (lf 7379562415175108132908) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728707) (lf 130854635290686) (lf 1728707) (lf 1728707)) (lf 3408145)) (node (node (lf 119307280490633) (lf 810731499300290584) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393259) (lf 1062926485121818636) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 8560145030894435418160) (lf 1728667) (lf 1728667)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 918841536568459288) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 837764092583575580) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527527676485877828) (lf 134149814779916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108474212521)) (node (node (lf 81000834017446539126980612) (lf 918841538447507508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 7600923336363444011038) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 1098981673104474132) (lf 131405666967695) (lf 131405666967695)) (lf 7852433461)) (node (node (lf 936845489248256136) (lf 6641539514444890226704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987412517) (lf 7822257255745224917044) (lf 64324987412517) (lf 64324987412517)) (node (lf 729171) (lf 846768000416923684) (lf 729171) (lf 729171)) (lf 3359007)) (node (node (lf 837756402512576650) (lf 7822131139562495524888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565801365684) (lf 15838576723) (lf 105565801365684) (lf 105565801365684)) (node (lf 15101305045) (lf 936856487249707076) (lf 15101305045) (lf 15101305045)) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 105564055535644) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 927843783054671900) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 882808890453426188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610)) (node (node (lf 1171471) (lf 1008908582051905594) (lf 1171471) (lf 1171471)) (node (lf 7449436199) (lf 7379508369780556333096) (lf 7449436199) (lf 7449436199)) (node (lf 44535523123217) (lf 12617826342) (lf 44535523123217) (lf 44535523123217)) (lf 2056315)) (node (node (lf 83418980840614172431630340) (lf 7084324422609508073488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574692) (lf 7379562422871689527354) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 118761350283414) (lf 1098981674178215972) (lf 118761350283414) (lf 118761350283414)) (lf 3178809)) (node (node (lf 104464276209814) (lf 8264916047727113371672) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564859) (lf 134154580099188) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 9003074085033454960744) (lf 1892581) (lf 1892581)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 810727101253836816) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 7600959361861928157208) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 134149546344456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564549)) (node (node (lf 6198790635083801870468) (lf 810740296400142376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 7084306415907579953182) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 7010555459613533536270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 909391)) (node (node (lf 927828394254614662) (lf 954876383787122766) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 6862999537914772619308) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 12617924658) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 10268893319) (lf 7600923328666862616592) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271601672216) (lf 8265060184905422045248) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1007709) (lf 8560172049193664806954) (lf 1007709) (lf 1007709)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 878300893584719896) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 927828389891653660) (lf 2751782949) (lf 2751782949)) (node (lf 13893181639) (lf 1071960074534895624) (lf 13893181639) (lf 13893181639)) (lf 16040911047)) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 7527082316872943042590) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 129752305074196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657385143260282928)) (node (node (lf 114908697059469) (lf 711647907975233552) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550840499) (lf 8265006130714777223212) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 134153572876356) (lf 64327135043605) (lf 64327135043605)) (lf 3522833)) (node (node (lf 972861642219094152) (lf 918817891967795224) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260109995) (lf 950356288330924052) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126020867216195738) (lf 8560226095687728234544) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 7046832169) (lf 927836086473162780) (lf 7046832169) (lf 7046832169)) (node (lf 114912455614601) (lf 846766899294666764) (lf 114912455614601) (lf 114912455614601)) (lf 128108541313192)) (node (node (lf 112709673787531) (lf 954870335466537012) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7822338308443889827870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 91270471270436) (lf 131405532684431) (lf 131405532684431)) (lf 134706416615636)) (node (node (lf 12013707411) (lf 7822131135164449013776) (lf 12013707411) (lf 12013707411)) (node (lf 7852171285) (lf 7600923348458071916596) (lf 7852171285) (lf 7852171285)) (node (lf 679959) (lf 8707628904894762926116) (lf 679959) (lf 679959)) (lf 3490079)) (node (node (lf 1279072873654468620) (lf 6862945483724127797272) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564735) (lf 950367285326413872) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1044949475376562256) (lf 794719) (lf 794719)) (lf 3162467))) (node (node (node (lf 79791760605869320014209028) (lf 112161125400604) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044931881915957384) (lf 918839882200645660) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99740291179273090748661770) (lf 1071960074803331084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 893005)) (node (node (lf 2080497675) (lf 918839888039215168) (lf 2080497675) (lf 2080497675)) (node (lf 4228177935) (lf 7379535391378320605224) (lf 4228177935) (lf 4228177935)) (node (lf 53331750395977) (lf 96768432144426) (lf 53331750395977) (lf 53331750395977)) (lf 2056379)) (node (node (lf 99516071190661) (lf 8264916043329066860560) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819259559) (lf 8265006138411358617658) (lf 12819259559) (lf 12819259559)) (node (lf 729173) (lf 9003074047650059616292) (lf 729173) (lf 729173)) (lf 3391803)) (node (node (lf 303139) (lf 7527082313574408159256) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 1062965524495695952) (lf 4362592305) (lf 4362592305)) (lf 1876131) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 7822338305145354944536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 8560027915313891016712) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477)) (node (node (lf 7379454317793767399558) (lf 918841537642201128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 7822176178857304195102) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 882808890587643918) (lf 130305886871749) (lf 130305886871749)) (lf 7449976937)) (node (node (lf 44531361898509) (lf 684626310076760080) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 7822230229749414133804) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322190992) (lf 13960183888) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326211)) (node (node (lf 10671546503) (lf 7822320286348798918672) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957843482) (lf 7822338331533634011208) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007643) (lf 8707664940288851722288) (lf 1007643) (lf 1007643)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 810740295393411100) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 90169349013516) (lf 13893165191) (lf 13893165191)) (lf 1908841)) (node (node (lf 7453250302387237781643) (lf 954870334929666092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 7084387480700872769566) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 9002749779680795328532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 97316510998665) (lf 837748699420655632) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308986035) (lf 7822338316140471222316) (lf 16308986035) (lf 16308986035)) (node (lf 134704738771093) (lf 134154378182736) (lf 134704738771093) (lf 134704738771093)) (lf 3424537)) (node (node (lf 2080612379) (lf 6198817661073102192664) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150619963546) (lf 14161313828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794717) (lf 9003056039848619868208) (lf 794717) (lf 794717)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 94568939094044) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 864790088797028380) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 6494019602851450667020) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603)) (node (node (lf 112711552868493) (lf 900822184887795747) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288686607) (lf 7084324435803647606824) (lf 3288686607) (lf 3288686607)) (node (lf 1071970524325265550) (lf 12617809956) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1103514964915290292)) (node (node (lf 15944596496403) (lf 7084306408210998558736) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 7822320306140008218676) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 8560081973902582349860) (lf 974871) (lf 974871)) (lf 3309861)) (node (node (lf 10551960965571011592206) (lf 8264898033328603856920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341791) (lf 1098994319367241776) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517712) (lf 1071984267280367720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 116561319460892) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959775243) (lf 927851479636181020) (lf 3959775243) (lf 3959775243)) (node (lf 15772278987) (lf 91268994875406) (lf 15772278987) (lf 15772278987)) (lf 130307900154029)) (node (node (lf 5301854223) (lf 954868685058244672) (lf 5301854223) (lf 5301854223)) (node (lf 11142328842870677880846) (lf 8264979106917989695528) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5436448785) (lf 127554758180906) (lf 5436448785) (lf 5436448785)) (lf 208915397509228)) (node (node (lf 810731505810817156) (lf 7527082309176361648144) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11946737814) (lf 8265042167208377647162) (lf 11946737814) (lf 11946737814)) (node (lf 6510288921) (lf 936852087726800934) (lf 6510288921) (lf 6510288921)) (lf 3375425)) (node (node (lf 1351843) (lf 7084387477402337886232) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 1071986467847127148) (lf 12953559217) (lf 12953559217)) (lf 1892515) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 8264979098121896673304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 93467615510536) (lf 1630403) (lf 1630403)) (lf 1990819)) (node (node (lf 92919001325701) (lf 878304192522305566) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167022219) (lf 1008918473160097820) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 114358739402766) (lf 59928551710733) (lf 59928551710733)) (lf 130307833036972)) (node (node (lf 113810124972175) (lf 927851487487967304) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477609) (lf 7822320299542938452008) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 104465416306736) (lf 114912858317001) (lf 114912858317001)) (lf 2056383)) (node (node (lf 954862087250813060) (lf 7379535378184181071888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 532533) (lf 8265096210403906191418) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 855787294702420010) (lf 14564368585) (lf 14564368585)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 107212584484888) (lf 4630585349) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 756691601501437980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 846770197561163784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547845)) (node (node (lf 5033271307) (lf 810742495423397932) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 8781587005880947834894) (lf 121510062301325) (lf 121510062301325)) (lf 7449747505)) (node (node (lf 44533509398541) (lf 6862873421732043227152) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995944616) (lf 7600896322462261133356) (lf 105564995944616) (lf 105564995944616)) (node (lf 942163) (lf 107764890763326) (lf 942163) (lf 942163)) (lf 3244301)) (node (node (lf 1677910025) (lf 711652306021744664) (lf 1677910025) (lf 1677910025)) (node (lf 103916399648939) (lf 950373879711924232) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 1062952877964492848) (lf 1810587) (lf 1810587)) (lf 3408207))) (node (node (node (lf 7231862348606289805445) (lf 900827138058944536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 954855485616750620) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 107761535320076) (lf 44535120437257) (lf 44535120437257)) (lf 7047028777)) (node (node (lf 42333143965709) (lf 864790088797028387) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 8264979101420431556638) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 9002803822876323872788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 958565)) (node (node (lf 936828446616682632) (lf 1008885487810871312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187605) (lf 7379535397975390371892) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406036) (lf 134156257230956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473693)) (node (node (lf 12550660251) (lf 7379409281792660979736) (lf 12550660251) (lf 12550660251)) (node (lf 106115557138605) (lf 1728700) (lf 106115557138605) (lf 106115557138605)) (node (lf 761933) (lf 1044939579771912254) (lf 761933) (lf 761933)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 102265520603164) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 864793387331960860) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 8707655913298387664908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787)) (node (node (lf 918828891648401546) (lf 954865386523361338) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485327) (lf 8264916056523206393896) (lf 7449485327) (lf 7449485327)) (node (lf 44535523155985) (lf 130852890460196) (lf 44535523155985) (lf 44535523155985)) (lf 958569)) (node (node (lf 46732801155093) (lf 8264898028930557345808) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 7822347327737772490804) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728711) (lf 936852087592583204) (lf 1728711) (lf 1728711)) (lf 3359023)) (node (node (lf 87421577519247) (lf 7527046284777389129752) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581247) (lf 127557510332520) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 9003056047545201262654) (lf 15101272273) (lf 15101272273)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 107212047613968) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 7822284261949826400280) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042054213) (lf 114358336749576) (lf 55531042054213) (lf 55531042054213)) (lf 7047258149)) (node (node (lf 110511187435657) (lf 774711505823563816) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 6346436652957855711262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344237589254090412032012) (lf 846766899428884494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960527)) (node (node (lf 927820697673220230) (lf 954875282128011340) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 532529) (lf 7822347321140702724136) (lf 532529) (lf 532529)) (node (lf 114912858284177) (lf 129754184122416) (lf 114912858284177) (lf 114912858284177)) (lf 1835200)) (node (node (lf 2080563207) (lf 8264979093723850162192) (lf 2080563207) (lf 2080563207)) (node (lf 532521) (lf 8265042170506912530496) (lf 532521) (lf 532521)) (node (lf 14564270233) (lf 1071960076816597034) (lf 14564270233) (lf 14564270233)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 774708756306296856) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 864777994168942620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 882808890184990728) (lf 1630279) (lf 1630279)) (lf 16040927463)) (node (node (lf 11476770955) (lf 878304193461829676) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 6862999530218191224862) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 12617678868) (lf 130305886822541) (lf 130305886822541)) (lf 7047094321)) (node (node (lf 10035389090457605734408) (lf 7600743184681767469072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 7527136367765052981292) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 134153170223166) (lf 1990867) (lf 1990867)) (lf 3440913)) (node (node (lf 84122707067016) (lf 837753097467166744) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911211163) (lf 1062965519932293132) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 8707718983484380266544) (lf 2056395) (lf 2056395)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 9597689991) (lf 9597689991)) (node (lf 7046766629) (lf 864785690750451740) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877768) (lf 6272631652368769122316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108541542600)) (node (node (lf 81000834017453136196747268) (lf 927848737702264884) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 7822284265248361283614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717255) (lf 9002866873271107174420) (lf 131405532717255) (lf 131405532717255)) (lf 7852433461)) (node (node (lf 936845489248239752) (lf 6862900443329807499280) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412501) (lf 8264979113515059462196) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 8560036937906308562980) (lf 729111) (lf 729111)) (lf 3408159)) (node (node (lf 1279038238836817932) (lf 8264852997332330070040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565801365676) (lf 16376291444) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305037) (lf 1044942878306795588) (lf 15101305037) (lf 15101305037)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 105557613084700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 954865381221548060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 936852085981970444) (lf 1663051) (lf 1663051)) (lf 1941613)) (node (node (lf 2080514063) (lf 1008913531397734458) (lf 2080514063) (lf 2080514063)) (node (lf 4228210703) (lf 7822230227550390878248) (lf 4228210703) (lf 4228210703)) (node (lf 6510223439) (lf 104464745218086) (lf 6510223439) (lf 6510223439)) (lf 1007675)) (node (node (lf 99516071190675) (lf 7379472327789397770256) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 7527136375461634375738) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 7674728330355460833316) (lf 1777753) (lf 1777753)) (lf 3277113)) (node (node (lf 104464276209806) (lf 6862999526919656341528) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819325087) (lf 936853181668393022) (lf 12819325087) (lf 12819325087)) (lf 1925349) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 810727102260609040) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 7822320290746845429784) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 6125057697579801018376) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549)) (node (node (lf 7379382255801213173892) (lf 864783498371137576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 7379454321087469649950) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 8707655914397899292686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823)) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 7084360466799689891884) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 104465550524466) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 1253527) (lf 7822284257551779889168) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 7822347334334842257472) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 8707800044979138199594) (lf 761883) (lf 761883)) (lf 3490121))) (node (node (node (lf 11074084997) (lf 837759151089598488) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 954849988058529820) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 78074720927756) (lf 15503794375) (lf 15503794375)) (lf 16040911015)) (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884139) (lf 7600869293167915466782) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707800064226900869260) (lf 134150351650836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657385142991847472)) (node (node (lf 97316511015049) (lf 756683904920027152) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 127557308317776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178773)) (node (node (lf 118757524684936) (lf 927825091356753944) (lf 118757524684936) (lf 118757524684936)) (node (lf 7010609527555859234970) (lf 116011094409236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 8707800048277673082928) (lf 1810525) (lf 1810525)) (lf 3473749))) (node (node (node (lf 10134610055) (lf 107212987154460) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 954857684640038940) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 8707601870102859120652) (lf 128107132035269) (lf 128107132035269)) (lf 128108407095464)) (node (node (lf 112711552835723) (lf 1008913530995081268) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 8265096195010743402526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656582) (lf 93469494558756) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 134706416615604)) (node (node (lf 12013756563) (lf 6346436645261274316816) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 7822284277342989189172) (lf 103915996995749) (lf 103915996995749)) (node (lf 974943) (lf 9002776810074652622884) (lf 974943) (lf 974943)) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 7084306412609045069848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592315) (lf 950373882396278832) (lf 4362592315) (lf 4362592315)) (node (lf 778319) (lf 1062963873886077008) (lf 778319) (lf 778319)) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 112163272884252) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915941000) (lf 927847081589604380) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893214411) (lf 1098981672567603212) (lf 13893214411) (lf 13893214411)) (lf 892973)) (node (node (lf 43432789794827) (lf 918841539252813888) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449600039) (lf 7527109343968265453608) (lf 7449600039) (lf 7449600039)) (node (lf 5436448841) (lf 12617859114) (lf 5436448841) (lf 5436448841)) (lf 16846315707)) (node (node (lf 117108257235077) (lf 6862999522521609830416) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013854871) (lf 7527172404258653405242) (lf 12013854871) (lf 12013854871)) (node (lf 5973385241) (lf 8560081975002093977638) (lf 5973385241) (lf 5973385241)) (lf 3506491)) (node (node (lf 319523) (lf 7600869289869380583448) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 1071972723750453328) (lf 175926223028272) (lf 175926223028272)) (lf 1925351) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 954852740864573456) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 8265060162915189489688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 9002749773083725561864) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445)) (node (node (lf 7379454317793767399556) (lf 927848736896958504) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 8264898036627138740254) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 936852086116188174) (lf 130305886871693) (lf 130305886871693)) (lf 7449976913)) (node (node (lf 26939175854089) (lf 5829855753602429288464) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766697) (lf 8264952087519248678956) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322158224) (lf 15570796648) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3350935)) (node (node (lf 1302679) (lf 8265042144118633463824) (lf 1302679) (lf 1302679)) (node (lf 11585104749883086422042) (lf 7822347338732888768584) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608356753915930) (lf 855787295105073200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440973))) (node (node (node (lf 13221601413) (lf 864774695835664408) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 837761893560287260) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 93467883945996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 860263)) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 7379535385880762466334) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8560054943508725055508) (lf 1695823) (lf 1695823)) (lf 16846315699)) (node (node (lf 114908697043081) (lf 864770297587531792) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 8265060173910305767468) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 129757942218856) (lf 134705007206549) (lf 134705007206549)) (lf 3490073)) (node (node (lf 3959660571) (lf 6346391613663047041048) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 14161330214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 9003074054247129382960) (lf 6510321693) (lf 6510321693)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 107213926793244) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 900818886352863260) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 846770197829599244) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091)) (node (node (lf 112711552835717) (lf 900822184887869498) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485355) (lf 7379472340983537303592) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 104464611000356) (lf 1712209) (lf 1712209)) (lf 134705476960436)) (node (node (lf 46731190509587) (lf 7379454313390888255504) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 8265042163909842763828) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 8707655926492527198244) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326245)) (node (node (lf 10551960982613777399830) (lf 6641602569237720039448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 1098975073887051824) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 1099005865044639848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375473))) (node (node (node (lf 110512261111943) (lf 123156241842204) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 954873077803057180) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 93468018163726) (lf 13893197963) (lf 13893197963)) (lf 130307497500845)) (node (node (lf 87420906365067) (lf 954868679756505152) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567661928462) (lf 7379562412976084877352) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510223433) (lf 129753781469226) (lf 6510223433) (lf 6510223433)) (lf 208915397509212)) (node (node (lf 954846693886673028) (lf 7600869285471334072336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12752044182) (lf 7600977394952135344186) (lf 12752044182) (lf 12752044182)) (node (lf 729161) (lf 8707800042780114944038) (lf 729161) (lf 729161)) (lf 3408193)) (node (node (lf 1368227) (lf 7379535382582227583000) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 1099008065611399276) (lf 106115624304816) (lf 106115624304816)) (lf 1990891) (lf 3441021))))) (node (node (node (node (node (lf 1138821) (lf 684626310546522128) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 7379562404179991855128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 96766150443016) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850)) (node (node (lf 110511187370117) (lf 864780749256523806) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 954876376337989660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 127552879132686) (lf 44535388872717) (lf 44535388872717)) (lf 1067481769849749676)) (node (node (lf 113810124955787) (lf 954873085252239432) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288670225) (lf 8265042157312772997160) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573325) (lf 107763951239216) (lf 123709085573325) (lf 123709085573325)) (lf 1958079)) (node (node (lf 1237015) (lf 7527109330774125920272) (lf 1237015) (lf 1237015)) (node (lf 434217) (lf 7527172407557188288576) (lf 434217) (lf 434217)) (node (lf 14564368537) (lf 936852087995236394) (lf 14564368537) (lf 14564368537)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 878288798956634136) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 774706000279355420) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 846773496096096264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547813)) (node (node (lf 5033517067) (lf 837764092583575587) (lf 5033517067) (lf 5033517067)) (node (lf 11068532859376786243596) (lf 7527046288075924013086) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323533) (lf 9002947934765865107470) (lf 130306155323533) (lf 130306155323533)) (lf 7315726417)) (node (node (lf 44533509398537) (lf 7084234350616960499728) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318323159184) (lf 7822257251347178405932) (lf 97318323159184) (lf 97318323159184)) (node (lf 679955) (lf 127556100358206) (lf 679955) (lf 679955)) (lf 3293453)) (node (node (lf 1677893641) (lf 756688302966538264) (lf 1677893641) (lf 1677893641)) (node (lf 103916399648923) (lf 950340894631034892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 1098981674983522352) (lf 1728715) (lf 1728715)) (lf 3440975))) (node (node (node (lf 1105927) (lf 918817891967852568) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1008898681950502940) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 114358605185036) (lf 57729259970569) (lf 57729259970569)) (lf 7047028777)) (node (node (lf 42334217707533) (lf 864790095440904244) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 7379562407478526738462) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 8707664924895688933396) (lf 131405666967751) (lf 131405666967751)) (lf 958549)) (node (node (lf 7674638247921714299016) (lf 6198817656675055681552) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852171315) (lf 7527109350565335220276) (lf 7852171315) (lf 7852171315)) (node (lf 9002984002601856041108) (lf 134156391448686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490077)) (node (node (lf 12550627475) (lf 7526983234382605828120) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787683500) (lf 14161526846) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6241755165) (lf 1071961177536184382) (lf 6241755165) (lf 6241755165)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 107214866432028) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 900822184887795740) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 8707664920497642422284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155)) (node (node (lf 918828891447050372) (lf 954865381221621818) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210727) (lf 6862999535715749363752) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412361) (lf 134151425392676) (lf 53331750412361) (lf 53331750412361)) (lf 958553)) (node (node (lf 46731190509573) (lf 6641602564839673528336) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1044938478649671716) (lf 1728663) (lf 1728663)) (lf 3457327)) (node (node (lf 105014032031887) (lf 7600833261072361553944) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 129756533588076) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 8707908152260916215888) (lf 123709823844560) (lf 123709823844560)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 756694357259911184) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 127552476479496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693637)) (node (node (lf 110512261177481) (lf 878296496611885096) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578863022218) (lf 6641584558137745408030) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827885064449117683724) (lf 846767998940528654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449927759)) (node (node (lf 927828394321764490) (lf 954875284275494988) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 401425) (lf 8265069178910537269288) (lf 401425) (lf 401425)) (node (lf 123709085573265) (lf 130853695766576) (lf 123709085573265) (lf 123709085573265)) (lf 3162371)) (node (node (lf 10268893331) (lf 7379562399781945344016) (lf 10268893331) (lf 10268893331)) (node (lf 532505) (lf 7600977398250670227520) (lf 532505) (lf 532505)) (node (lf 1008925627771322520) (lf 7674701312056231444522) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 878296495538143256) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 900806791724777500) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 936852085713534984) (lf 5302198343) (lf 5302198343)) (lf 15638257863)) (node (node (lf 13624254603) (lf 864785697394393132) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7084360459103108497438) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 104463537258516) (lf 130306960629901) (lf 130306960629901)) (lf 1657385143260479568)) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 7600923344060025405484) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 114362363281476) (lf 1728659) (lf 1728659)) (lf 3457297)) (node (node (lf 972861642219094152) (lf 864774695634042904) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610987) (lf 1098994316951322636) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 8781505959779352690736) (lf 1663131) (lf 1663131)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 954852741401444376) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 900814488306286620) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 6493992581253686394892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 128108541542568)) (node (node (lf 81000834017453136398098436) (lf 954862082686615587) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 7600959365160463040542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 9002947938064399990804) (lf 113813078204559) (lf 113813078204559)) (lf 134706483601589)) (node (node (lf 3422724115) (lf 7084261372214724771856) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 7379562419573154644020) (lf 3557072917) (lf 3557072917)) (node (lf 680007) (lf 6494019616045590200356) (lf 680007) (lf 680007)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 6346436649659320827928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916332548268) (lf 792726998475997226) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832804045) (lf 1062957276816310340) (lf 14832804045) (lf 14832804045)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044931881915957412) (lf 1008908577555300380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302231115) (lf 1044938477039058956) (lf 5302231115) (lf 5302231115)) (lf 893035)) (node (node (lf 43432789811215) (lf 900825489529700416) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600043) (lf 8264952085320225423400) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412305) (lf 127554489745446) (lf 53331750412305) (lf 53331750412305)) (lf 2056435)) (node (node (lf 117108257235091) (lf 7527046280379342618640) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 7600923351756606799930) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 8560172045895129923620) (lf 6510288981) (lf 6510288981)) (lf 3326265)) (node (node (lf 104464276177038) (lf 7084360455804573614104) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564831) (lf 1062965523690389572) (lf 1564831) (lf 1564831)) (lf 1990885) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 878304191582781456) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 8265042148516679974936) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 6493992579054663139336) (lf 125907840344261) (lf 125907840344261)) (lf 15906709733)) (node (node (lf 7379454313395251101828) (lf 878307491728326696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 7527028273677414498334) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 9002803819577788989454) (lf 114912724082885) (lf 114912724082885)) (lf 16040911055)) (node (node (lf 9346855575561) (lf 1008922875703066708) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 7379508371979579588652) (lf 4362477609) (lf 4362477609)) (node (lf 123709085524113) (lf 12752224318) (lf 123709085524113) (lf 123709085524113)) (lf 3293443)) (node (node (lf 10671546515) (lf 8265006115321614434320) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 8265069192104676802624) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 9003056036550084984874) (lf 1007691) (lf 1007691)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 878304192119652376) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 1008893184392282140) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 846754804666581004) (lf 13490512007) (lf 13490512007)) (lf 15503777959)) (node (node (lf 11476885643) (lf 918841537910636588) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 7822230222052832739358) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 6493992585651732906004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657384043480219696)) (node (node (lf 114908697059465) (lf 774698303697944592) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 7822320301741961707564) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 129756331606096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293461)) (node (node (lf 118757524668552) (lf 954846689523630104) (lf 118757524668552) (lf 118757524668552)) (node (lf 9224227824150620029098) (lf 1062965520469164052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 9002947953457562779696) (lf 6510321749) (lf 6510321749)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 92369915805724) (lf 11208351879) (lf 11208351879)) (node (lf 7046766601) (lf 1008900880973791260) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 9002749775282748817420) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763)) (node (node (lf 95117487743109) (lf 864793393975787578) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288686631) (lf 6641602578033813061672) (lf 3288686631) (lf 3288686631)) (node (lf 936862535504150670) (lf 96768029491236) (lf 936862535504150670) (lf 936862535504150670)) (lf 134706416484532)) (node (node (lf 7748434236364146507923) (lf 6641584550441164013584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 8265006135112823734324) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 6567833613938326896676) (lf 974919) (lf 974919)) (lf 3178789)) (node (node (lf 1279072873654419468) (lf 7379454317788934766616) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356244511) (lf 1062965522348212272) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 1071971073140834384) (lf 778271) (lf 778271)) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 113262784528412) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 954868679756480540) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8707908114877520871436) (lf 15772262603) (lf 15772262603)) (lf 7315497005)) (node (node (lf 2080497671) (lf 927848738507571264) (lf 2080497671) (lf 2080497671)) (node (lf 7449403407) (lf 7600896320263237877800) (lf 7449403407) (lf 7449403407)) (node (lf 6510223437) (lf 104465013653546) (lf 6510223437) (lf 6510223437)) (lf 16846250171)) (node (node (lf 117110136316053) (lf 7084360451406527102992) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752142502) (lf 7600959380553625829434) (lf 12752142502) (lf 12752142502)) (node (lf 6510288969) (lf 855787294433984550) (lf 6510288969) (lf 6510288969)) (lf 3522875)) (node (node (lf 352291) (lf 7822230218754297856024) (lf 352291) (lf 352291)) (node (lf 12953575613) (lf 1098994321514725456) (lf 12953575613) (lf 12953575613)) (lf 1990887) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 954870333050617872) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 7822347312344609701912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 6494001586253917896712) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413)) (node (node (lf 1138699) (lf 954870334661230632) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1044938477173276686) (lf 130306155323589) (lf 130306155323589)) (lf 7449976881)) (node (node (lf 44533509398543) (lf 6198790635077291409424) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390276241) (lf 7084387488397454164012) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229187940496) (lf 15839232108) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3514795)) (node (node (lf 1237127) (lf 7822338300747308433424) (lf 1237127) (lf 1237127)) (node (lf 105016045559987) (lf 8265096220299510841420) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 882808892869345328) (lf 1810643) (lf 1810643)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 864783491727163420) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 96766418878476) (lf 1646665) (lf 1646665)) (lf 860261)) (node (node (lf 15944059559947) (lf 1008913530458210348) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511117) (lf 7527109338470707314718) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 9002776801278559600660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1126034063570387122)) (node (node (lf 114910844559501) (lf 900799095143366672) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061900174174208146) (lf 8265069181109560524844) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470204565) (lf 130857453863016) (lf 134704470204565) (lf 134704470204565)) (lf 3375389)) (node (node (lf 3959676955) (lf 6641539518842936737816) (lf 3959676955) (lf 3959676955)) (node (lf 106115557187765) (lf 14161362986) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241820749) (lf 9003074055346641010738) (lf 6241820749) (lf 6241820749)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 98966985670684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 927840484519739420) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 8707628891700623392780) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059)) (node (node (lf 774698310208405636) (lf 918841538850160698) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259879) (lf 7527046293573482151976) (lf 4228259879) (lf 4228259879)) (node (lf 44535523156041) (lf 114360215797796) (lf 44535523156041) (lf 44535523156041)) (lf 974963)) (node (node (lf 15944596496389) (lf 7527028265980833103888) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 7600977391653600460852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 9002803831672416895012) (lf 1777875) (lf 1777875)) (lf 3162407)) (node (node (lf 10551960982613777399822) (lf 6862963498122637312024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 116011631607876) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 1071986466303623276) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408241))) (node (node (node (lf 84122371432581) (lf 123158389325852) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 1008916274136809500) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 96766553096206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307833233612)) (node (node (lf 113809185431691) (lf 954870336271843392) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 7527136365566029725736) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 130853293113386) (lf 53331750363153) (lf 53331750363153)) (lf 208915397443676)) (node (node (lf 954862087250813074) (lf 7822230214356251344912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104465551376534) (lf 7822338323837052616762) (lf 104465551376534) (lf 104465551376534)) (node (lf 5973286937) (lf 846773498377797674) (lf 5973286937) (lf 5973286937)) (lf 3473729)) (node (node (lf 1400995) (lf 7527109335172172431384) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 846753704886501384) (lf 565315) (lf 565315)) (lf 1925315) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p32700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17241c28ad71eaf06c40ac817715c615cc3638ec2835b2b6c7ac8a3915ca06b454681bb032a174c7a187c70ff61fe43a085bd1ead3d8619983eb1d5d3d7e2c38f1e835b28e40ca8f2915b2174c7a187c70ff61d042de8f1302b20fbc0f78ea703d607047af87d10f0a1ccc4aa80eb032a2b6c0d681b100c2163456e84ff063604aa7afc88d111e04040108f5d80fe06da7a3c5b514723d1c7a485cb151a2b8c0dd85730d8e3b0c7818159139e3d6e0ca858b03613d1e56d8f471eb30e3c4e74ef78b4a3bda7a3ca3915ca174c7a187c70ff61fe43a085b5032a3d1c54681bb1eaf07440ac81b10b0e2b8c36381691dfe2b5c56c8f5587d63bba7a9c08d1c3d3d4603f807500413d3e3768eda9e9b19cc71f4f4b836a06c40198f329e9306747a3c5a51d7f0fbc0f547bb8ba615e42dd8ebe8ee71fec3b9455d900a1eec2ae47838f0a1e0a3d4c7e50f513d160628c489e8715e42de85de9c9f393c1dd4f418c8219cc6ec4f3f82ee15122edc57709fa176a79ec1051c1d3cee29685b29e73155c2264f3782c2074279ac61d04353cce1f18f31009a07ba798c3e31df23a9c0e080209e5f15dc27f85dc87bf0f7c6fd4ee98b7a3ba2784c77b0f0220143e7874b0f9a3c240ee4e898a523a223aacee903121f440ee87850ea93cb6691835119b53cae2e685150bcd3ca61f48dfa8e771fbc39d4f278ff61fe437f4efb8ba606fc2ee87c5100a06241ed8efa9dfb3bf43a54f2589961a62791c6f10dde181a778c03902f6005c07347538ea63bc41fa4f218de60fb43844f1f8a52173c2a24f1d8a5215122a0c4150a813ad63c08eb503bd3c6e30b86809e3311b425c4f178a52150278ac7cf0f993c4e0de81d09e23074439cceb10e713c3e0dd81891d5a077204ec1891dc1026e04d800501393c3618583f49e171a2c35a4f098a9a177a783c5d71e0b0f6c0ee4f0382c63b0e2908ec29e030ccc1da4eff8dda1bf277ec8050f893bee3a581dc9df30f8c77bc19d03d53bd6196831b1a053bce0e180fd03d13bc63e787809ddf0ccc1bc4eed822e073a765c1691d953bae1f4819d1bf53b6676c87469dd315ec2ef4ee7861a0fd2772c43308d13b8e3fd87f89dc3175c1eb81bf03b93b7e3fe87b30a713b763e38df69db71edc76cc7cf10021bf276bc6851dab03143398c489da7113c768c7b11d9f1fec3c74ecd8f5637da3d9c7ef0f653b2e2e18ec98a4215bc29c8e1d1bed3b1e3d887fb0e713b163d887fb0e993b0e29c8ec18f661fbc3a181d09d7f1bf42ef87ab8f561fe275ec19503613aee19983d09d7303bc0954eb78d821bf275ac7cf0ea53ace70981d09d631fec3a047f38f9a1f3c3f94eaf832a0de2756c1d11d571d2c402873e9d5306446fd4ea7838607aa103c02f040d3a962e784150a853a8e23e8e0c9d4302b47264e9f8c6e15aa74ec5fd0c02055419f4e9b8c0217d4028822c9d3300e4073473d8f9e1cf229fc6250a7e1b7274bc6170c9d3a5630c864e81d302dc2d940e581ca001c0744e938cbe0a22748c6170c6209843274e8b84023a2a747c6250da93a3637286b480ab042c02a856a9d17054c1af8e509d13172c2a24e8781660a2a742c3ff0912104a3c4c7c30f111d7e30b87d88eaf1d7c3ab449d893a12bc2d94e83886e0082740c5850ad539fe020853f0305198e02086629cfb19643404e7b8392071c0104e7982a605ea387c70f000539de0e383b89ceb188c340442b880612b4215461387fe184c29984129ce7100c2154e7180ba15aa737c05704591d7e3fa875e9cdb07ec0218629043d1f66316864e8e3b17a438e87d89cd7101402c84d30c6610f2734c65b0cba16ca733c607004208ac0108e65833e0df2731c01704fe0cfa730c6bb0da9395612c81fb1cc208742f585ed1ca939860028007045a17d41454e5f8c62193a72ec65f0515396e20180430c52109a39bc403008618a4214471982d61c6439b4e598cbe1a0a72bc5cf09613956116800f051512ee2b1837c896b12ec2d084b49ca711e425b47278f861c9a3c3c7250fd21e1a728c6bb067d1f560fd80430c5208723acc7e90eb11c4e38987d50bd1393e0598e4d8cca0a2a725c5cb0b06179a344c2c90d0b1a142f686889c931ca4723c8050e9539163168dfc9c8718b432641118c361932087c10f001e0442720c6bb06ba1b6271fc4f50c82379a71ec0b90b6538ee35d8e398c321b4a71bc55f016202d42d94e358166197c1474e338c82190c54a47938fca1e4a718c5890a2e179a32ac6411389194e32a85eb0ca538be29485830ad538b611e8231183538ae283847509ad38a633286989c4f199c1454e258dee1bd43034e239c0207c4235c1c300411196235856108c9198e201853f0c4a10aa330c6630cc216ca710c58d0365387e2c681b49c3b1f1c70dc7fb0f6138660e78e178f661fbc3a14e158b7a073c2ee8e138e821eae3fd87c68e3f1c7c3d54e1182ee06ca707c43308ea141426b4e0d8866142c26b4e0b8de61af419f4e09983e09046154e078cca0a3a702c1bd0731380e33485b2836f06dc2b181ac876f0ea405b828c876b0edc2d883b49c03065c0e081f09bff1a540864dfd8c3219326fdc1c503d537e6350869d1bb137de2e9856f0b6e177a6fac1eb038205ea6f9c5b909f212326f8c5d30a0615ec2f140af815602bc2d94def83e6081a6f6c03901c1) (ReplayFast.packedGroup 6 0x1fa62e18f028fcb174c78447db8ba638523ebc57b1df51f4e2db8ec88f9f172479b47c18ba63cba103c615040d1efe2e98f428f7b07fc749479f8c1e3a1211dc23b1c591e1600c8e628bc7161c70841df8bae077a198c5d30bc507e60fc833084fb07dc13e440f87fe103a208c3ff0821104e1ff8412840b07cc10244c18baa130229cc5210a7114d629085348bc3174c2f041e38bae078a0edc5d703b507862eb81e0898b175426244bf8baa12fa261c5d5098508260f982088eef1e143bb459d8f9e1672398c7cf0e611d1e3e787468f2b1f3c3ca42258fd208923cdc7e50f3d1cbe3f2872e8f2f1fbc3f647118ff61c423c5c7fb0f351d8e3fd87628e2b201438a4771900a1dc23b2c8050ec91de63bc878a8edb1f6c3b645e98fea17a2387c7f50e1d17a63e985e88e371f5c2f4459d8f82167238ac7bd0b391c463df859c88e71e5c23940038e36000a315c71500050896388800283eb18ac0fa82248bb7174c2ed4fe78c321b520eec5d703b93f962bd85dd8ba617722a0c5850b9e15027f1c19103d53e9e2c68fa68c2700b43094e8783fe3a1a737c1fd1cdd3a860ff8ea09c6b07fc71a4e418c4e3902728c2011ca13f8631a8e289c4f07fc7134e0b8402382a703c1ff1c0d08860fd8220843f07ec10f44238806108a214c40308511afe29686be876f07fc1db41578a5e055a10dc1fb043508760fd821c843307ec10c428783fe0a1a116c1fd0459152629485488a8714a42a145478a52151a23fc40708fd109620184249fbf02ac6f644278806109a21ec40508790a3e0ff828e851307fc144428d83fe0a32145c1ff05150cfe100833e9eef16247bb4fdd87d22b8a72ac2a91ca93f6e0c781ae9fb310d42b54fd783b616642604fd5886614342344f9f89da3e7c7c34fd388ea12da7e8c4330ad53f3e3b9874c9f9b06c40da816f1ea13f2e2998bda9dbf1b3476f4fc986321ad27c8c5c91e251e4635a8f910f213f1e40087a18f9e1e8276fc5210b923b7a7e2c7b710013b3e767879a9f871a2c3574edf8dfa05a476f4ee98ba63ba26eccdd913c23f061c881ac9efb03f4080802095b716042e48ada9bb337647b3c58b0e1937660d6870d0c863d9c1e68dd912d60cb418c8da31efa194c7bbc5cd0a22179a6eccf67079a06b4321870d1e562cb434286731bb2194c28b83251eed3df64b58b2d0d0a039433980c518c93d9e0d686430e1a3df42e58e4b1ece25ac19683191a16194c2888b2d0d0a19cc6864f67835a190c7958e31165a1a143298f669efb3aa455181bb166215cc3638f7d1f1717247c545df8ba6177a7dfc6ed0f753ef623a8fbb8b9a141c2584fb98fd61ba27dbc177111d3ed62eb818903b93ece2e181631e253ec627e86b49e6b07ec79a4faf87aa0fd27d6c1591e393eae28484b09f531fbc3c847498f0a1d227d3c191011a06ba761c5c30ae23b0a7d2c0c5188d3e8e297856a9f4307042354f198d5e12fc3368f189f3f04145974f9d81b2008229bc5210a6d3e6e06281d29f333ac43be4f978fba1ad27cac42f08993e4e1c381ac951b171c5464f918fde1f827c7c5c31d853e360fd836a9f1705a47614f8982d207427c3c4f709fa13b45968b2b1c1e2cba7bdc36b1ef60db21a6c34d03a11f0e3b4871780061f0c38b4f858b7a06ec3aac5d70ea93e0e0e48e4d83fe39327c0c1c908f216ca7bfc52102b214e27becf6116293dee01f821c9ef306542b54f778b1a02340a6814b0152039c01e803908c63dd62b481ae8f6f1f3c3db47338f0a1cca7b9c05902191e8e40287a29ee3019403489e29cbb07fc72e4f6f8b36164c0e84f6d8a4215cc0b486cb0b8614e22a0c5290a813a962948ea49ed7191c2be8069085e13ac22647e38fca1f8a727ce4f1e413aa61f68ea89ed3140c35a4f59832207a40da81b101fa3d62704cd7504ae38227acc16d1ea11d9e3f287669e7f058c0e849558a523cfa3fcc9550ff13ad62eb830b01da3ad41fa4f059dc61df2727c6f307d607147278ae295b714840b18ada95cb05e40b8802095c70674570c1c503e12b7e36487ba95bb19042264ad9837a3cda56bc56906f12a3606281ce947311d42d947cd87aa1f343e787811dcd273e0b485c30d963b0a4aac7fb0fd5151619383fc835b06b438585448f631d1c3e788008e971bb436486fc8e833ce4374454594722b942bc85d30b7a177c3e287c7100a1fec3a587410ff21ec456c81bd0a8a2a3437686fd03a21b1c0ac8ae3111e273c0c48f04911f0654446c587036115160de81ad0af2174c2de85df0f8e1fec3fc87410f8a20143de87a3111a223c0ce83e31df207bc77b85ab01d61bb437f86fd03a2074c36086c702b22b8c2a285490b0a0df456e80571e62108456f80c509e612144aa859d020a153c2608ae08f6306b457285790ba616f42ef87c70ff61ec43a0888d1dd62a340dd8f59139e3cdc56b833307ba1bcc384837906ee18d40cf822c9ec7168c2d283b89eb33bac54681bb035a0f740ca8f570362161c1bc8ae3066614843638ad702d214e27abc15903a13d1e2908adb8d8e14e20d6cadb035a3d6277ac5c90b021b1c78141ad835a28e40ca858b1ec62a340dd85c91eae3d1c0d6858b0bce3da44aa8adb07a23bd27b4ce310a2a2b743298adf0d0a19047b3c6731a793d96265810e9ec706b42c5819514722b6c7948ad9037a)) (q (ReplayFast.packedGroup 6 0x2442198463209611a2622cb2d08de40542b98c44a02b138c5964c458b7e31145958673202931164f0870d0b16024470f8567154715a47bc496b8fee1be2458c74f165a2cc44f08a4d1bb206dc0458091010a25ac0728b2b084a03142058c44915f1bb438a474f8e1a3ddc59589e1166215c42e090b302b21d3c5518191216222bc58a86cd149a3b7c2cd8f8a915f2784386858b115e22c40b68173149a00846ec8079036942c64f081910e1a3ddc595858b0b9a179c2838b2f085e15c426e8f2b12d611e40e181e901d602a41878693098a1e943d18e1b0fba14dc85886b28e9f42cc0ac8b310b821c347bb8b2b13c2162c2e685e70a0e2cbc217857109ba3cac4b580ef0d8e190429c8e1b0f661fac3a7855b0dd142ce59889e10e1a162c8598aa3216f06440d850b58d9a05a466550b38e1a3ddc59589e10b1617342f38507165e10bc2b884dd1e5625ac07781b7036201840c390230e9d42c633684090971410682081daa15f02bc06f50ad81da077a855c6191bfa42a62fb86d48eef0e643bb8802a14f424c70985dea14b02a406f50a38de61c22850c62f1bf9427e21984d4a13b06540da509b8f8e402e7588ee3201542662e78f1f0a861b042048fcca12f165c24850958f2e3ea47e6506f8ce641bc245509383760742848c46f0e29404e2db856f09e6102c809508f8206008280bd0170a71423621788048c8f01a43238740a1173bf42ee5089811606da843c66d0971421603081b6a107022c0da508186761afa7bac5611ee9408e7d48797204541fe23a84da8dbb10bc36e507d8c5239ca71dc3691c760dc282cc7a90f9541360c881b4a08315642604ff98b32076a799c4330a3532c632c8682963f014413749e1963e32c44b589e10a0213ec5958f7716593b5e75881ce93c32c7c4f08cb112d63b5c7bb8b2b00ce15fc7998b311c96141c597842f0c8211343c68e470f46416455183ef033a07bc07586dc9e67278458f8f77165615fc658896b00ce293456d86411fda1ed42ac9040966703148264b1f93c22934658896b1666140c79987c91f521e5c7fc8b310af63b5c2e7907f1656019c320844d0aae41f458f507f93c229345998f331ff22cc42c28ea502b22c7a76bccb112d6293459680e51dad3fe652689e102c62ccc2bd8cb112d6140c7fc448d88121232769c40b0b7e3b4c29b507d8dd20564834507b807a109a83cc53520ef3f1437c50759d9209d2839c42f01de41cc3a74ec79d8e14e2839cfa9089941c6248906f8b2e1be2836c5c102ca1b3429c506b833a0fbc1bc50698afe1b042a484090dca113a833c5ad0971419601b8094a0c702f425c506187de1c2282fc0ed03b54176248905b8f361d1282cc189100b03bc4025057812a4156008817aa0a71ea43a84f7f8d823dfa828c30f0d69413e01b8031096941362e38eb10f16073c2cc848ca097192c73950498072037a23bc4770c0d411e19b86bea08b0224821c41d08c541063c9844ca07f3b8c7f746f7838a0ccc7ee83b9076a1bdc743503d802e05ea812ce93204940ee01884b2a07318646fe90378bee1b4a803c199200d40d63d184c4a06702cc726474f8e9e1e9c4025031881212d27d6c6c11f5940be33084d108fd40b621984d6a05703c4652502988f212ca31cc6391e45409e01b8424a04b3b2404a50238d8e406e32087409f0f0c3c0954f098c3e1a02658cf87196213747258b3120362cb478489e10d0a13d4271867316562cbc2c4808f08663f54231864b149a39cc0b1804119653fee7238ffa9c5b067c7164ea381fe3a8a80dcf871962278479584dd1c962cc42e685610abe3ddc59584e9165e11d471584d501d6041455181890e0616cc0dc902320361eba811cadb149938662e481631c322b6a810c1890376076a80fce470f8a177a7cfc5b70d8e37dc70e85349f0f2784599857b19623e1c7cf80eb15460624526901d8b7a177c0dd87c52037391c0ed50199d56076a80bce1b0f8e177a80ac40b0a6e122c3cd87b49fef16dc3658ff6a02714dc70d90118f8e1772658ccb10e1a145c59586410a1e2cbc2178515165a11bc339900f8d263b3e25f86af0e3f1c7c3f34eb388963b3c2454b1f8f8e3ac47c88b1f1dd63acc551500d832e0082805cf6f0df9402633986b29c231a4c7084fff8ffa1bf2658c70d1c962cc47ff8cb113c20e245268b1520121b1c56d8d3b0f720d941af87491f222c7c1f58f62a0131c342f385630e1a392c5988fff196227841c48a4d162a1b1c56d8d3b0f720d7c3a483791f220fac58f5007866a055a802c625084d400e23a84d4a00310bc26246dd8d26131236bc6dd0bde1b5a7ffc9e102c629327fec59909813fee07581da9ff316dc3638ff78bba387429c4ff5832e055a7f9c7170e353fc630d84269fdf172477f4fed8b02058c56d8ec79d8e06a2732c2271cc93fae0e48ae49fd32b5c2314fcd9f9a1ba2759c1bb0b923aca7f2c0430c5208827ebc43108953f362ab844a9e8711bc25f4f379d621f3a799c5bd1fc93cc619983769e5f01042134f198cda12da24cc4990b653c3e30d84229e1337645264f038866118277dc1591e3d3b2601980370a853a4e0cf8e8580a615aa731c03f0a8d38b60cc80209c2b138c339848b097e1e8c3cc4e118baa3c62402c5d51fad1fee2c38fcc8feb067479847ef833a3cca3f6c5d71e1d) (ReplayFast.packedGroup 6 0x484e33a86b2a423178477e81dea41f164c2cd8754a41b0dc430f920b86d21aec369442b807a188421552098d8e2c0a096c0610259481e0028007022548161438289000e47fa880c0ad2201480e0288092a403187410e519f8076467a8ffc5ed043947f60568286a3f7187401d821ca3f306fc7da51f78c3a09a48fac035043947ce0198096a3e3014411651ef80a218c41164a9981e203b454c51ed866a0de28f5c22d002a181a8f4c25f00a2479e31a822ca3cb013408951e3822a03828f0c67b0c0d477e0598e06a3bb15e419850bb8ade42ea8edc6351cdd35ae1a78d6a999b05a466651d980ba015c26b51d78cbe0ab47434f258cb218d47924def805237ba8eac03704e9474e3bc8722a2db162c79544c38d2613b4261412f806204bc8b651d1869e0d146ab51cf869e0d146b051cd8cb219fa8e5c41f096147260a880b10041471e2bb8330a38b0f0c62251c3833a0f8c0f751c18afa190484a51bf98c635641528da4a37b0a2414780ad05a9116601b861b08b2109a8ddc65f0c460ac434151b99a86343c3548d3ea36f0abc01d80e6a36b19044385189851e0b2a60fc579183e0cc28afc7e30f95307e8af87ca982f10fc3264aeb8c862c1212ac6431481093e3208aea847b093c124823d04aa3052127cc17049e08dc60f4c17a312305a8d9cd891ace0a4c6d151b19ace31bc14f8da2a35f303c677823519c146b632181ac9acb359414c8c6ca32746b48c98c5d0536314a8c9c29d232546b66388d690532362a8d5c237040946a6098813f09ad469e002801102f9469600d800d01cd468e4b48a4b018a2c8a8d0c6411211467e311821ca33b24242748914a3371ccc3e851998c4e086a8cbd1970192030c4c351979276031c53451959aca31b414f8da0a3270a946a85191807608628c7d08b03b5404605790489ae7384c0e94d5f9d6240426aacd551ae60a5c6af4c5798ae35cc1518d5ea31b1994144518b810a01e40105189848635228c3c34319b946161328218a307005c0c15181815e3df406f517f820a1a628bec623043545ee01c818283af171c06481d4839b07342ca81d6a2f315e42ef517782b23a928bac5b90bb945ce1f3846aa2e316e427b85dca2df04240838020a2db02a4070516b815a03828b4c03f0a9143ee2d290fb0a8d459e01f80430a8545962fc85ff0d31458e316864d22c317b434c515f8fc61aca8aec6750ce62c6276bced70e99456e30f86d4a2a73c5c8a98f1ca2b3173c2a451578daa18942a151559e3a3c5c0a99153808205ea8a8c5a30b4a0eea8a7c51d0a363a962c28ea4a29b2c54104514b8bea19327bec039007a150a235d13d1efa066e89e81ef03da066c2354081810201dc0105105807644128a4c0a90219451e2bd85dea28b158c2b48466a28710ec08184d6a283023c23143499a2632b41a48cdaa27f3f3c1cc513d8382065c0f550178b6e405a89dcb15081d3fd60e08ff480070304001513989c244de23784c2a26b03b41878128a01b066c80651338ae615f450a4e359c6a0b2a898c66d0dfd44be0dd8fb49f8719b47e1512d8ce61bfa895c6730dda1bfa86ad0d503c533363668ccca2531b247df51278b3a2002892c5c10d8e3b6e76d8538a247044c287810aa2431bc438447598eb21c927a7c5750b821b347a7906ca23f19e437f511d859638d416a511b8d921b1c5b45115a22a447488d8d7ea23b0a4c14f8c5ca2370a6463151159ab244546a8511985260a846c551178536369288ac29518a5444e01f91118c4e0882887c08f08c944362bc85730b02288a885c62f0ad544262db8538a20f0d2c69151058c460b1c1105103800e0a2a1a5cd130696336a880c2b71cb943fe18e82d4a1fb0a0430350fb8ac607aa87cc1bd0b92074a87bc5030bc143d62de87bf1c26424a879c09121e3065470f50cda19a1182877c3dd077e0ccc7b14f119e2206a276ece1d1ed906167588edc82ff0614004817ea1db13e406287daa1d7416426250e99fde3b8c3a64eed831206ec2ba81630b863b1c29c87af0f72391c3a48eed03b5439e77186fc8007031405f840f0ef2000a872c03b01bd438e0598020a1c301f401044738e2611ca031c71d00c6000a86fc66f1fe51bde1f183bf0ded43766fb87c71c362b6a7c1c3330de631141da8f830e1139d632f8e74a1b718c40cf822ca1b33e4486bce131dd1435682984c4a1a702b414550d189f213fc59a50cf88ea278426a50cd806e39ca865c4070b6543263d19000a18f03ec0ed50c580d204aa861c18706f1430629a90bf881212ca85ec7d10e6604aa85dc5b70bb942e634984c2a1670c3c076812aa1631b3477f50a18cd202e4145504b837e40561ed81de9ff300ec110464b8c92192c3034dd98e361e242074d318c96105c2304c4586661bcc1dc47878f0e103a598c0ef1ff2130a596c1bf07b63ed258ac7790eb9278634b86950c0d22c60e1810703d11d3e4f0874f116205dc1e88b15165a2cbe3398b2b8d0a347a58ac70d1eee2cac3a7864113c222c40bb8b150d920f442c585291a4634748508f78954706ec0ee4a4d887a15aa458c9e10e1a1d3c2c58529154606c23a7c74f165a2cc44588159149a2c542b986cd0b7e14e43d987fd0ce61c02526cb310e9e22c45268dd902b21c344f08173188a2cbc80a8b2b084a2cb420586730d0a34c280ac58b0a16))) (q (q (ReplayFast.packedGroup 6 0x4cbe217846f09ea1fdc40087ff0f461e843ca87e3098212447ca86b701d602f403082ff02854cb62c18e88a6571624219850b08c53a0e2028e82a6533b8c37d50718f163b8c838532789f60c3c93f53258812123a991c1592429433628584330b12433477253218c42185c2304f0f8c822d3a595ce4716590f261e48b2a8cef13ec0638677092134be6978f0f1a6941be3ce87fd20dd4c7e2879142a63b1be43fc88010aae1e542264e0d81d6383298dc4090d8248c298cc50f1c954c5e30b864c9ccf082c18f8e66a537171494d53158d8e1bf2989c77d0b363c9a03bc07700414c460cf92dea61f190427a86b4a61b138c07d927a80ef38b41138077020610ec02f530b88de1e8c38a854f1e854c260a684cb02854a9e01d92a6a15317ac85453078eee3bfa982c5f10c061b52981c03d0a914c0630186d2a59317ac96452ff8be617ec32652fd8be217e432652fba2161932137c5f30bf607f40fd864d04dd4be62c68096a5ef0134085507d808641f297ac5ed0bea193a71ac20b1c6a4b62979c45d0ca54bc61818d0ca5df00fc95652ed84160dc2975c0a902154ba60a9833ea5cf3fc48559230a5cb160c74490052429016e116805b06f14b8e22b8ec9084d4b8605c828ea5bf10dc2734e6780ee089c136459184ea192c96e449584020ce4733448f891e164424a52dd84ea09b43188dfc9d033a043ff52db87c20ff296cc20b21fd093e321824e9fe311547f852d782a60ee296ac5731e8d4b4e37690768cbb188432e867ea5a30e444ee52cf8c46087a3a0c57d0c8213d43a052cd8cbe19fa965c6170c9a4b262fa867ea58f158c1bc529f8ac60dec932929ea58b10dc03e8466a58717b42fe86d4a5834acc8ad52bf8bda17f43694cb39966069c60852a5a54a27e41c389daa57b0ddc1be8199067d4aee95992a2998f0d0c663496b8dda22bc4b552b985861a1295bc6bb25294ad630f86210a914ace2f785fd0cfd4ac61f283fc915f175c45752af886e11a2956c6230441423e05680e281ff03fc84752ab84fe0eea954c66d05a14a9e313821ea54b0e241c88aeea547187c36952a18866139a94fc22700412c7e58f8274a53b1eac77f529b8dda447a58fcb1f01290c06076830102513cce2338f3308c94a6607584daa52f1dc413c839ca4c310cc23e44839dc6386c2e285730d8e14d42419260a52b189c36a52938c3e4a468e691210cfd4a3e3798e3d0775120e24186f8a51b187c8de528b83f60da2944c63b08c94a1e13c839aa50b084c1b852839d9206ba940c1bf1d6949fe349927b0e3e1aca93ec4fb0d2649ec38f9008a4f71a4c89b52798b8a44ac782cf0507e949de002800702153b962c4850b1dc949d60ac92738d820dc2938c11703b5425e37f85938b26425a937c33f06fd49b621c8e2ea1c31624285843308c211a401b90e0a4d71b24934c6730df51fe637487f90df1499e36486c716a93f6e105826c9b33034406b80209b07161c0b78fda9aab35546c182a1052636626c1cdbd0536360a0abc18f02ad499610081fd06f5330e6cf8da70a66330a931c43700bd39ce30d8e72a4c314842df871084ab21e443d802080e7190412a407182ee4222000c071000201ca769c4f50c823b4a457c1bf115d420e0ca9082a0ef15cc83b525f812206da92ec50d2059495e271846f0ce6190492b525b8ce6190427a846f085e3b3a92cc5890a16179a92bc57d0b8a1b1c20590950f3a122a92ac1ef03da158c2d285e6a4a71714363840b1dfe49467e28534a49f15842f3524d8a1e179c2b0856309ae16bc0f451eb8c8619044eb51a383fa47aa8cbd1972345492e2e2912a9f37171c7cd4ff78af23fda769c5711da53ad61ec8eb48d07197c34152498c321f620cbc19703d146ae30691aa9ad70d4c6b551c587d6471288bc293222d41162c290449f3f15bc7cf4c4587d63112849c5bd212546de05691b6a30b00d48c251338b0244ca923c0b3050d3afe0ce8ebea0db15d4836420783e6081a3cfc02b0f3d1af62fe85f70d321af438443df83220f7a90ac5832429444e1b39112a48b0cbc1ce827705a20d5416752438ae648e2920c169214d48fe3a981dea433176c27e87cb1d031f8c35b42118666084c108921889cf14a474044bf89ce10bc25f523d9c8e175c3768ee1037e154c38a502f8b6602d481745e3832a02442f1523b80a6114421e4e1588de171470a520ba4160dc291cc9cf0b363b7a7c3c0671f0d3d460c881b51de63d42853c5b70ade429a915c403080a17e42f88585245548de36486c711a548d62fc85f10c9d3b6e3668edaa24b15bc89252338ce619d445b4fbb8806101c7dd52318b06172c78b522f8806101c2e68515096148b620184050bf217c42c48517245711842319229811e193a910c5132441489e20186030be2161c2a18f1702ee1b52912cfc50df541de3639076908b0244912423d84ca087211dc641108908d611e8235047635341238c22a44b100c202858d08cd35966b28d86875b0eb42d951bda37a0b32911c52b080a3de2910c403080a02342c68462846b08f46158d5b046a35d290fc26723f548760ce837c8d070ab4341521b87ca3aba90cc377044e08a473d8e250771485e1e1820b06d511f607f847d09ad41de2e090770a71402627d9008a42b172c2a147e98aea1fa2380c31524251bee37d85930e01) (ReplayFast.packedGroup 6 0x3472403cf7d01c1011620e8ec91efa459c022475381ea4df4293c9ad061a49e207ac38f01ea3b9c50d86c70ea6149c4ff475383760f5c3768fef0fee200c72387710f064d52293c1bb07923d540c383d9061a03e63a981dc81eb0e3c77385c903760f242938841100e2024497906f0d8e4dd449280f901ea24b2420c6730b92031427d81d30e8a1d243cd8803212d149e1c78ee703764df429385171c621684421884124ba03ac1ec9378908717240dd8842908319cc5018a010d8e138c69b92bb1a75149e2e481bb1082143c293884387ae49e489582ff0fee2004723874703be074c07580bd029121068999253212a210c4208a13142a1b1c07a5253a4a627f29bec3c926eb0fac1ec93749dcf06ec7258ee7071e3ad49bd892b0a1e28629bdc3d901f64de6186923ea6eb345c1e19374a6ef0ccc62283b503fe39ea773c3d91c961374339931b0efa3b9a9b2c46f085e19cc9b253758d0a19cc69453738af2351291ec1bb24794db60ac93538b824b52768c5c1085e15f40d881b502b2018496a8ed1089943062e085211dfe1fdc40088af0f6e11b486050f581b612d27f8c5c11dfd351e06d814c87930f2499d497d82b243d21e4c3c9070a3fc41ec897d26da351c3638b4b071e27dc8b693529a8f0f241c28ff107b225f436b936d1a5a1c1c6a3830d0d26493c5b28b490b824dc63768f050df9493e2e68507249e400a9b6cb4716c21bb42e086c70dfa200c3c18ee692fb392c26e83c9070a3fc41ec936d1eee1454283830d26e206fc940897d247d4dc65a28975169219049b7c0ed0d2610bc5e1536d968e06fc940830d12f648fc28780fb16bd3fc67f8933aa6d7161c84153618a0e179a9abc5171c953fc61ec838507920fac85193570d821b1c7f88f770b9a0e3c3728d270c5a19342f692e70d3227dc283935d8b16179a7f8c6c116c2392c2c18e89246201047f886e51a4d4d5e1f590a307b20e141e48d2d0dae42a49618e4b0d32141c28784cb26d625ea973c41f246148f62e481d09a8b16ec2ef4bc38d6a1c7c2624a5f832a428c242c4c70ad50f261c285c50792121453185790bbe1f143e88e470ee21e0c9ab838526de12161e485c526ba0e1452f83f10bae06ec9b683cb17861bb4242928113010f269ae838514be0f2449c8a59063649e21e4ca5f07e20f2c6a28e4b09ba17149ae8385090206ec1e483d7247a0fd41c785831c964d840ca81b5111e38bc019815908a64b9c0e88d1d0e921b944018feea6c30c2c491523d837617143bd877d247a3ac49b0931a879312041f88975018a19cc18d8c410792347c1618d02a6df297c52c44858af2177c3e287c71d623b8c24281d2a6bb0fc49ae870ca6db297c1c28d45169a43d40ac83d91f0a223c4f644858b8a1c5424286fea6bb297c1f883cb1a8a392c28b8583070a0e3c240935d1a3a19cc9658d1e9d1f150c7478f1ca6c312140e9497d81f625f252fd33b070a4d8452f8d44a6d703b46414a5f8ce6392c26e8a5f12720c6c98d877d07b20fd298dc78b1dc64d8c98d86fa94bf19cc72584dd0b96143c7188a5f14ba4da6237842f26cb19048075361870a351499d81bb0b8a392c2c184dd26c21b04744923102b210240e887450e921e6c401867326c7171437f859709154d867258583071a0e3c9b0936526c54d9e3d881d2a6cb06ec2e286730df620043a381d303a203140ac895724be248a9b1c1bb090214641f590a3098e38bc0ca8eb512454d8626e851707d64d74851868b0ce61bec357935f8fc61ffa9aec641049e420c4f8535ba1524d669618698a69b39ac2b5533983763ad26a2cd45269a171499c85790bbe1f143e88e470ee21e0c1c28b4b26af06fc1eb86ed26ab077c1fa934f85b60e6a99cd34d1a8a1b5c1f883cb269e2da45a59339071e27dc2c5908326a74a044bf53519dc6492a9a7c6c91a454d366a286d707e20f2c9a1c6c71a454cee1f8870c9a8b4cec6a285c5269e06ec1c28b5b07d6428c27a86730c821a2c357934d0fbe25fc75881d102b24ce48449342a69f0e14530534d8b8e031418d81d3261e4d2e3f18744a6830e149a0534989ea38329a3c573267f1b2c99f4d459a8a4cec9a2c38526870e3c4fb505d818a41747cd533b8d8e1b5c99d5341871e26aa6a2cd4521e64ce26a2c6c70dae0fc469183d10ce63514160830d1a214cfe0dd8f8aa67b1764386533b87d60f646964aeb8c822baa99cc38d070a2bb2969cb01070e2d4a94ccb4f070e2bf2847c6430c822bf238dc40b0e353f360ac92d29c1b16fc20586410a4934be10582d48e3715cc2df8534898313042d94717855e423a346c46d253115461f590a288a3065427384511c4114962be8524836706540d9454b817a0b2a293c48113fa280c32084f51a5d149629a87b51c361e4c3f58fcc89831bcc94783bb08ff19a423f40f9837e0f5c77f87f71c8e48f42368e0d03bd03d6271867308de17142eb81bf0dda3bfc4b587f710021ff42a5854f0aa2149429387a326161e843cb86e909821a3c346848b092218fc07a80f90e3600ac38b527987ae49e292bc6b726521f7a929ca0324ae280284ac6410ce617148959253265e287a837d1330b8a24bc494840b0d8e190427a909520dd34be2058d2ea66f1ff43cb87f71c8e4cd6374855b1dc14cce34590a2a4a3494437d53318fbe1ada249d31b0925)) (q (ReplayFast.packedGroup 6 0x4aec16a80d71e0f0fac9bb4e89837606245b88feb249524a61c88389090606ec38680f51c96137428b850f12523c1c81c931b212e23d44798b511d122bfa84bc6410712425c5a983eb08de10bc851868b1d9d4c6e5a7909787860ccc1f583b506ee3f8485150398e9e1a149c08b8716a22bfc320833307d634f41bb826125e13c1e33686730cea23d44798b5115fe1d3c1e1820b063e471473382d501ae39ea494c70d1c96143c28b84dd090606ec0c480f5125219cc81c86410e822dbc98d874d1e0d1d063398e4b09ba1d0281cc6731c96143c28b84dd17124c6c3d2930c925316045c38b6d171e190421789291fde20043a387951f22069c226502d83764e0476984dd09c613d439f8b951716391c2198e3103b6168407584d69fd71fdc7238f069d130ccc8e28e670786082c7f583689253160c36086e51d1248c40ac84091f2224a4225500f87d63e0a7fdc66d0cea12d406d874e8fd7188434044838e1a062407a81d9090617347958f770a2a157c2b085830fd61b1c5388641207213a453a8475249e38ac38180eb0b6606e40ed874d1c3641b452d8e87a12e49e2706c0610f5e3fec0a247eb9e56160c53b44838e1a03d43f58a770d8e29cc706851701ea1fac53b86c70e1a120c532838914b60e4451f83331c1a38c404785a30b4a0fac1de91c521463a843328e870289383670684f514e11fae07a870d1c96137428b850f0fd629ca706ce0d14e1120e38684830a1e145c26e80f514e603d43f5c67314e24da453a474188de10bc807448381ea1c347258a7714e61b1c2e085210dda06fc0c485d70ce6120c83b896b0e9a1fac3c781a708da11bc0ed874114ea03ac8168a70a70719d468f5381819219e482dd3811da6416c2c953818b9219e4769937f8f621bfa9bec0bd03a54dee3608546891b11bc24650d7a1ae43e29bac5f50d014dbe27e84ed16ed2e7627e84ed17390ede32f83b6a4a319b42049250a66f19d46f0533590023c549b948058cea20142ed46018c021a0286ac3db0d264352994ce6d09714b8e21084b2a5ab200478a85daa08f1b3c823523d86460ff23aac5bb0ea947fe19083fca26711b425b512b8fc61ac2860c04d0041425601b814c9f331b1c9a4475787ea3e640e941f5a3561d5c0fa4f0d810a3b9e0b981b69dc314547254ed38b8e03240e94ed1807602b415791ff05153ae62e08b0d8d8e3bfa220c14f08812c26368841f0a91267e23a8509096d201699487c681eb0fc407a870c87930c5c52240f5933e201407a83c90d8e17042c5909d032a3af40ac92d50f661ff477f8b0914d23ddc2e6916d14ce179c49d86410a02141c7688a6a9613170436392d50f661ff477f80611da6299c8798b05871a28f21e4c99f100a03d41e48fb714da2c149408942960b162c841838d1489267e40281bb01ea162c1e4899f160a162c2e685e70a0e13748b68f770b923edc84e8ebd00c2056491e873f0e861d1475887491c8e3ea4397877d10062c241eb8eff1dc20fd437386e50ab20c6c226899a9613262c5c1831b1d71267e0dd80f50b16267c582c5730d8e3b9a4cfc0f50b160f247db909d1d7a056491e87431d621d247d4877d10062c142f3859f161206ec5868b7f2502267a584d09d1d263af40ca8fb7210602343298aeb1a3a0d5c1bd8e9f04592c160dd8b0521e6145c586838d16112c1684a81bb160a2c345bf899f07ae3c32586c5c9225621044c54b0589ba01842c590830a1e05043298aeb1a160c5c3738b051f2a2c3284ac5c91dfe1bec3398b7ea0df15a40da503f8b1606ec773cf8f1d6b056475e4a158cea3122496c6751a7924a63c98744900b03d47b083c88e3305dc72585cb0b16485478e862525c606da220c7190ed103d607a838f088220148378a150b821b1c7bb91330b9a24a42f385611d6a06fc1eb8eff125a1fdc23a84d71c8e03ac0ef4eb593fa4dd449249298b821b1c7bb84dd0a0e3b9c0df8eff1d6a1fdc3fe89291c8e1e5c32093349dcf27f44928a010c820c6c9b74e378d262f0a50aca03250224ba402c38f20de285422085151eee44cc2e683c903b226c44d69279037e26d427490c08883285483783c9071e494c7bb91330b9a0fac4db89b11236428c2e086c70c82140418d868b0a4a1ad43ee87e11c8e1e8c3cb90230dd211042ad88051eaa26d42b19360942b0e3c773906f142a3ddc0dd85cd03b240fc2f3855f0ac224b423a924f09ae1c0c71b85b3021600440e5503fa26606ec283903f0d8e3ad449289291fde190499b503f9406287c84a892e942b17348378f7722663b9c28a8f2b0ac606ec1e481d924f2430450a86c726fa0f4c186937b07ea280481f877ca6fb0de41ec8d1706b234b2860c3f11a360f3406d937d0d8e43049bd8a00a6fb4dec50f52799e56158c2b0855f0a2a173423a924f08fa1c1c38185b323da072a50aca1509d2287a773c38f0b9a0f2493c8ee7212e179a9bac5010c8240e2773c5071dcd4d5606181d2a4f30f24929d0971e5540e669d90391a69425e2b18f54a0df0e3c72585070a2a13747bb909724a626d448d89ad01de0c6c0df906ea4a726d44d8891b01de10bc18d8641178648fe3458550a12f392c28385151dcd425618d80ef20df0f5c91f4ee7837624b675a937b12591d4e33a86fa81eb1d4c07a838f13651d4e1c787529087015c08548098c86) (q (ReplayFast.packedGroup 6 0x169494192270fe94a0e2c381752505501e06c814ca80b17140628d5f21f101260248023022e01b2a01c0b3051d5006572932ca37f001c0864c53a37e314a9ffc3ed038a130637984c0a7fb15342ac844c834b15fc2ac81a5089925562c38954808b161402253fba4b2194a9fcc26b1a394fde40186fc850b0f749fa8333076a0ddc1b4836b0452089c57286d10d9e0a1430353f587ba084241ec5c91d623b8c7c8883d1dfd4fce39f87f71f223fbc41ec1591079455e2c385cf22ae3c7a9f8c4d509b210ec08553ef8c6a0c8419193ed9c9a003c11653eb8142032a9f4ccd704a633828dfd3e9237e0a7c63853e9854a0a846314c539ad2314c8df53e7848a093468553e59d3e2932333c66705114f8e0b087eca7c30f041fe53df8322387a781c5051e054f762dc84f90bc14f6e2ea85b921214f660a8817a9f0f14047c353d781223b929c3c4ff270d4936082924d0b42169426b856903d13e2e0c881ee9eb306f47c54f519eb207047a853d58d8e3efa9e9c1b507fa014412f822ca7a3065470f80870fdd4f3e2de85dea79b05649e5c1a720d14f261bb85f700b54f1e0b187eca78b1e8c7239394a787004c00c810aa74716ec9d0527b89c649ea884c56f2211055e0e38156a5c315bc9d1465d893619720cbc1c1032d19a633492e0a13315f484c421183f608428c0c5292301191e2be8646a04715c4811508d89d64232763c5751d8d1fae3f584b2a53b16ec94e8d449ffb02cc42142fd87b20c2c07682fc966303bc2778ffd0bc20f4c3e287091c8e1e8c3458b30a78309841954ffd89de17847fe87c4a77f189c36d53bd8c8a4862967c2d1259e0b2a629c2a318a50e7e1cf837ca777101c20184b8892b0cec24a4ffd8f46391c07781e103be15647fe53b99c8e4052930c50d24c11c5e01d8716a03f407c80a53b7860e04aa9dac5bb0e953c2e32183191e15432e29590caa7673c7c20f85631d0e3c8a9d8c7d50c52497c21453af8a060cc2096c0bd02594eb632086aea75712e425a84750a39055e19c8156a517080494553a985ca07829d3c47509b14e963d586fea74716dc29a53a18dda4e7e33a86fea0831e8c723859b0b2e41029cec4210a854e6e7528e8b0a814e4e34586b296634e4c2778b30a72b03bc9ca4ff38d861b147f9539980ce406a9cbc0ed0d264e5659893938ab213129c8c0ed1f0d4e3e33a938d862a1ada9c5c6c70dd11d561ed8754a02b06fc80a538988ea141484f538780ce04aa79dc6071c4a3cea9c2c46f01de410280ac0ed202924a62748928a703190490c537d811a06da9bbc22f07251b2e3659348a6d310e42b54edd9dba37da9b2c63b0d5d4cbe0c7816d035d4c760b18538a6370e245aa52d387b63e122f4c08f063e17a295dcf1d0a92161472d52998712296a494c303125149e62108548a4c7498c4ea838713dd498e1c4839115d1457e14d8cf4a1e300fc0c150d586260fd284bc2a51a191f963f283f49f6319047d850058a86401478e49d1870a0e341c789d08fb705643ed4ffb8b1a05d40224f199eae3c72751c33903053a1e10081fd06fd351e8af86b4907b1b04996483987e6340a3fcc22724c50c5e32183170d691dae4f087088e8308040ff83b48bd3144c6a3440d8e82425c2064483811a43c2206cea30d8e14c43a0848301ea26bc38685cd1eee1454503840d0dae27bc0bf81691eda333c66587b309d20f443fe8a0b01b61bec23a8f18881b0d0424180f50e821c347bb8a071e56158c28a85cd135e20e441e8ea303b23a1c505840d1eaa27ea206c6410b821b1c274852508123fec20681bb0ae614842eb86ed12d6435498e87f908e21f7c37086df0d6e17a4128876b07253a1e7438f2aa1ab15cc36385c10a423ac470d87110a6a11b4204937d09653a8e3a08ea3212f45b43864fcd82b23e42751c741090603d45068ee10e191d0624180f50e1a1d047518a091722162c8418aff14e63f342b986c70b823af47b0815916da3d1e7a38fc51fdd40e62c5808d21393f361c38b509d473f347cc8fcd0afa10fc3868ea30b16420c3a080f516062bac81c838716a940e627a867311f623fc2c585c51ec2427475e8b7100c201fc03a816d0dda008437f8801265e1e545ca844d0a1e10b423e4fcd8e1a3a8c07a90390b16420c0ca8f5315fa19cc7e68387169d3f367b08ebd1f9a2daa81ccea3032a1d0407a8f5317153fae3c98f949d471d0424180f5135e283475189ef1fd640b67e28f6c9d471c343a080f5090628343639349140e38c42d285a30ce6148441d883f0b8a3a8c505846f12d627ec1f5833321460ef47f083769d4738c42d0859f0a2e16242198ea31fa2135434b8e2d0e0e020c77284630c3600f432789e1029a0cdc13083768e831c3424180f50e8228247db8b510b06420c1c38afe8e8303d4241870d205a160c7db90831c96145c94c86410a1e1d04969502d9c96137428b850f140e4d945054feb941249ac4f74e198c42187c78b4e0d89d224a621780fb1c6d120e0c480f50e1a120c0dd89291e5614542b1858307123fac8168e191fda2b6c05e8e0ca05b3d545aa4feb8376062477a8f2b0b063ddc0ec8b8b16aa2dc493c8b951d1313a421780fb21a9399e98b861726e924a624181bb1dea120c386818901ea0e241c88929172223fc5aa8b03205a1d3c733820b063e3a2419983c3242e) (ReplayFast.packedGroup 6 0x51f6148947901ca51daa3dc363222151e6a3c82a3053a33caa3cccfd052a3432a3bcc3f18920a5c61e54759e1a00823f2c1bb0b7a1f92a39c7d50a8d51c63d88f909ae705dc9964b158b7a06f40618d730bc1104630a8411162a081a8b4c04322d11af635e833ea8df3414a36c3fb1a2d4ff675f85b120c11cb6806856a83c3140485980ed0e521cb47238fa927fa0782a35c3230116050a88fc5c9223d14de0b18536a8d31b1c80b502f87da1bcc81781ec9f8f3f1c37f44938e8a1d243cd88030dfe1bec2cb8492a63b170c98e4fff8f66166c7ff546782f20112a32c1590089518e00780e096671024599505f9c8e417a834c5cd0a0e12ca0e7c5c302c6073a0d2d06902b206a437281a4a8c305645464ff1a7ce17822cec6ed0a421b1c2ce88011fe1517e9c2873ea8bb09e467a545b8d823efaa2cc1870361515e7589092a15b0f648564fcf9f9e50eaa29c0c7189151462d785a50a26106406c84b29cc3189c1da835d1cc13dce0c88f72a89708040fe8376a88f071437983ed0775511630b867ea887173c20a84b0a7bf0ccc1ee8f31076a0dac9cfce5507f93f263218fc8a6eb045c0d453618a36150428e4dbf868636fa955c64112a147ce10081ff077945e6296833e9db7056476d4e37832a0df40da81b100a247ca6d7c0f11c6d02d605a810c9b5736ac6d7869b1b591dae791876a9d0b064c7425117a22e335a6a7c29d1a9d44662f59374a22f33cc14c8c3e9f8b4afc7844df98d8e20726efc45300a610f26eac6c70d922ada344c4a70d1135a62c590829ab335646fc8dd30d3637526accdd71bb61a9c6ef4d519aa2446488b8d7e9aa335646b482971aa13e2608291c29bdf1b1c7f78d4b9f8a4d4a4d1c09127bd26560e181e89317092c11f8d4a810f099c79a407b80f6021c4bfc0211cf64aaa4b8c5c31f11258e27893c492a7134c08749438c220a946f7492f8b9a4d8240fc5c9273d2076497897f288a24bc4bf894322f2265440e870b134520762e49179132a262c1ef895303761b241ee881f103a15e42ef87c71d623b8c75781d30df60ce405e866d0cea0e1c4b8896307820c7416a820d05a2399413f8020925f45e44ca898b07ba0ccc757898b22f226541df83dd0666207c497944306d60844a285443a88640de2f59036a887262c1999179132a0f741bc819f077e0ed479892bf188a072411683fd063a0a2a4cdc3db0b921bb40de91f90e9a3ac43b98ee321f20e6c14e86fe9317511c4c585bb133625c499a93a0933745e44ca944b078a266c4979443063a51461c88962a88751448bc83fd1329266ea21895322f22654a2885bb2896262c40f881d1fc606442d881ef28121634384899b0d1613f42ed86410f8e1f2c77187e327461ad44b882ff078a0ff2a21c579131606fca29892f07b6250ca218d4512e21f14a2ac7712875514ea26898aa8a345e41f28994a89f0f6c1cc529b8aee13cc94d91758f5645d2a26c1bf0ea943660b090d8a897262c4bf9129288d512636483db260d511e4d191790e162652a22c389125d510e4c59443037a17248bc8995032a0f94757837d065e1c2c702930713461dd43728f151b8a176c318899b0b1a4f4aa21c98b22f226541e2894312fe17240de86c9260e0cbc90d5441837a4a1aa1dc6ed250d38163768e04a2f345e43e88783071e0e14497897f1ec250dc4c55179a88250ec8bc89a2a88350ec4d185bd128550fe1ec81bb01f150eea1d80f512a540be8178708a8771324a1f4f738b1650ec7c544c98b1606741f78ebf1e923e2c75385ab0bce15ac2648f72a87f0e3c497543d80ba08b2a1dd40903d550e613b82cea86f0c347d753078dda4c1aa1ac19300f6387aa19cec920094b962e58ec925c950c610b867d059e035606a80dd00414f6e270917527b61f12a17c7410de60eec7328e7a9bb30ffc6ec48399072345a83dd2b50a923c74256858520f550b665683531a450e5e68b839719e90c961488324a85706542c68fd884fb195c13e4e5f8c3a397a055c0df015607a2a14c11b187d1ae60078007012507e635c81f88c1b18341045427833a1c242d881f0a84b1634741802100f6118aa11c673061a49faa10c19d20c20df434b8e6ea70b1e8c72381bb27094936287924ca83f02342c685cf082a3a942898ffb08c605bc74180d3205111ee23d84daa83b004400b810ca8374b2474b54198ce62a5a7acc6cd1eb109b60fd81fd04d9087e736821f0c3a119a8c7c1bb0af216f48c74d5f8af216f46af9092a82f15e480e521183764842a0ac3c125b54fa69ee93e7a33604a275bceb72659474e9f393e88003182c223800123a6103aa09ce131f211fce2bc86410bb61fcc374540f90023c5485d5409836a06c4026803323914d4601a861d043d404e297852903053d1e77c81c107be06441f181c303de0df402b81fd28125034010940f006606d42c5856d02b23d1c1ef8ef903220f8c0e181c103de0df402b81fd28125034010940f006606d42b68041007205649e885b10b5e1694a08941520262d6ca098b44a02713cc8ba90130f8e4d445a5541596c22d1ca09c6ed2249504625984b91e4a1c227a3cb4d14c62da42e1911b1e8d503e77c81c3038206441f181ef07be0df402b81fd281a00840db8379010a0cfc2fb8e6ea81b180ca05c33f06f150260c883e303de3be41be805703fa))))) (q (q (q (ReplayFast.packedGroup 6 0x21d423785bf0b3a06e475f88f6922b395c2618fb310f621fc44e89149f67395c11d84c3109a00342ff801b0be23ecc40e8919063613c45d580e1121d2eae2c48403001a101c202801b0b9a1444259846108c612c406f923504d60b246d040e18b9206f424080c50ce6242c070867f17553ece3868403242a48c47b5c1590d823b66a388fee9caf08ec2618e571db216f43df87c71d623c4c0ac87d10f063b8c7b58faf10393dae20185850a8e1b047f74ed98af221ec40693af0f8e3b8c92585bb1dfe1b042a088749caf21342db84ed0bc21f1c7718b0c966f1e0c7d748e1871e214a3e6c7cd0f7d08ee38692fd09862134201800d003e238459b8531242a48c40bd836706ca0d0448a838f037a100c11d8d671b9a2f8c2e4802f0c2a0e34485914d08252cde97e86030be21b4c1c7823b10a21b1c6a04915871e2092485c6ed0baa11bc59b4829922a20a2480c5c90dda100c2038fef0dfe1b1c3368e571231225e2e7922689df14ac202890a89873b644808579109a4a6c40d84ef0986225c84585dd0fa21ccc7b58fb3107d3dae94d881b0986225c4268ed9120215e4277908b0bba1f247d48f6b11e253262958405298b16347bc529ba53651a62ff85f90d324ff2466c6c711fd130e466881b098620fc6b4870ca2cb058c6f744c3898621342ff85f922ca10fc97e8699284f1a4c69f53b7a42a444c9184e89837e3a228b2c8cd103623c48b2929b881a22228b2c19d119a206c9168901080a139c9ea88fe8987233440d884d080617fc20285f90c761904478922d011e2404233846509da161428988ff11ea16dc85d846f0f8a1e8c34c87d709862224075902b87de509a466c8cd1db3238441f886f0dda100c0de85c91dea23fc90a923102b21b0476c8f9091c314ac20288e09f731bf47718fb8919b40ac41f884d09e204542ff852b080a006c2fc80151ef216340868699119940ae480884d09e221bc2de81152055422e2de886ea057006c00a810d0fae22241f7819d03dd3ece03280f1276d245603380651131233634988cc9227422c55148f7837e06f442a48cd8a3a40aa43bcf150e8e3ecc6fb887e909b23344268877071e23da466c4050a56233448a88e18b163de2466c52b080a23344708f790b0e4f5448948cd90ee23dc7b083851199432e2c385429db70714865490b8b0e3de243bc877120b45942a848b98af251a244ec5cb244d21de3858915298a213443b85bd1db6233447084030dda4dcc7df93d50f8e1b044898eb11dc63e4487c86ff02b202f433685470a9216142e7890512160e4494d889d1172531e1e292d8a98b1c2c48a8edb119a238420193d51f7e244c3608f838b0e3e0a76dc8e10c0617c41a08edb12261b5420192312252245276dc57311c217043768edb10ee05a48928389122a3d6c426535184d24d428afd15f19b5530e1ed93c6a9830c8c11654bf8b5215aaa5ec0d90106053263bc0c518ed4e1e9f385dca337466c9c353e583124f92a5dc3c10d0952e67348f1aa81f00fc1b08218881710bc2058e14a1373ba40b0909aa7174acc8de4b158b76503c85844738a062c52218c42f086211ca8dfc5710c824e2a7c6c183000a46fa446c17711193dee7c68f7aa96f32b40d38c08a96b0e1452454b38e9e52c61c789a8883311a423284191d0552be1948d9c92933f740e285510de62522a56d1c323b64ff2a54c64120a13ebe1858faea0c70cec1bc50398cda418a7c9d4a927b9384e06293dd1c2607327c1c1770a8d3d0e0ac90891f253aee1df83e11f051c7e076901c89bf10bc26f830d0d264c3c38f8f42965f1c2c3a749499c9e40cc75d83bc91671c2c45994ad207222cca568f77296252cca5789491d520f3459754af9eee52c4a5980e51eee1a1476a94af079a19cc68f54b38e9e2a9c4b78ea9079a0c6c1948d02a96303d43a75187a30e3452a57ceeb144d449e2c5909c966f449c9254b358fee492a45ac1591bdd22ce385874f149e22cc45a94ad01ea2a947548b21166e200c3c194af166a45b44b6831b07ea0f4c7b954afa95a1c2c3a780f5154a3aa41e68481165d2cde2e48fef0e96492c36086c7162e2cd459b85cd12a952b6a5694af13c552b6385874f295e3ddc4f286850ce652c4a568f491c6152c64d489e501ca3d1449054af8e160e3c3a754ad81ea26f29efc3bf27bd517e0dd945f1519529e0c480ed294e078aa55c6d71a8141ce2759072a0eb41d458f5167a2ce44429f2c57f00ce41ca868c5c31e7d39c673893e49d5706ec3f444f3a1a225bc279896c83bb06ec8498eab03b952a67098f9a9c07380c1de4cef99de093466947398e7206a2a05c5f72815415e0199056a94f39247c354a587ca0df2a51c005000e05340a184cb022552862b88538a93f262c610549d8a9a1772a4dc15926f94f8e1ed85c927c53dc61848d0a8397006c00f81cb219537d67b88c0e883b161478b8f1d083a37d29e3c5c3278d526632c8f0883cf079c0589497a7e2043aa4ac6e51a15524e0c1817b0b0e3c5aa48c095291f003c06f548d827e0ca2a43d4871881457e8af8d1e847b00d411e548b874e3a72a44ccf50532336a063d489018e032448d54899256030c4d954879a3e0a7467a4cd58d9224e261eccd5187a0a4c61d4cd5853e0a5466a5485852a33d2a3ed47d29070a44342548185220392a3fc43f0129) (ReplayFast.packedGroup 6 0x318c14e8d7e989b313414f82a3052a354a626cc4d18aa0a4c62f4c4d852e0a8462650b185220ca26dfc3511b7d079e26a81e7099d085e10b82d2a14b005400d810a9dfb3bf480a44cf8aca133c2d9509b8b4e135265ccd6b19720d4466543af8022005c08543ad875e0eb2845c15302f90cc619885bb274930f661e9116a10f17b42f585ad08ea1a64384508585820ca238dc6c70e35213618a884c804b0c34187881a8003009400044f989f25012704c30f1c112eae0178baa910b15bc44250818a2652f2208c02f082141760ca837c8a6f15d429b50398b064b92209c615082539d61588e74a02f196478d4fcf8aea4c723fcc19f0ff13eee15d921e876f0ad41db447f858e467a05cc0b908fd3ece7dd809c9e7f100c9d943ff8afa4e62001c3ff00053cde278939694bf0fac52f4e578baa4c2a708c4e324fd3826078927c9aeb010c9d84d5981e24c9a228c17708a135360e4928e9a93170485849d193a2498a3fcc07d0ff10d861b0803f02f5104e0178412922716f44894d2f837e405463ec3db1f9d30ee27c93e88f37171c3cd85990b2e4dfc7cd479b8b8e0314248905d0f36166c3ff86fe984706ec9aa4bcf841a09d25e5c03121492f2637a90809757185489d820682ab0d641d381551ca12cd6a45866093470a841518c3a925b091466949158b9e4e72484c9091c12094c1288c22921308e4120823f1855241e4838233047209046ad4907920e09141268d74920f35241298d4c920b16cc2b381ea833707fc003801b0166066a481d24712051a8e8dc89050d3e1a8c69e49059a1a1a6c685490383da070c14349018b7a484247bc51524a91fee0c1802103261fea04ec9050139234e1df85ff0c06006c2fc85f107ba3cc48778333244e0ed436991a311970ccc90b828a918716f484d486182b6089228dc5ff0be2146a426c0c30251027604e884d10c2232c385886711da13b42bc85bb0bba1f1c77187c511a6205c46180fb2081230e4768adf103e230c45688e1878a236619092b091a713b42bc85bb0bba1f143d18e47272d232e04e886101ea2362451c4e909892186a34886086cf3c5c1b38542913f0d6c1ae854891374c1444cc17b0a91222e201800d003e05ec9828546910b058c80b4861813a2414442451ba45e226c28d48299052204242cc1bb03bd212e33a8d0c90131c2c47a464f9dfa47722aec6451f29146e20184070a2a1734259428d9e6e1f1a070c1890376431a04ec09d109a0034301801f003617c400a828d01c213b428d84ef24460954369858d0d8e4bf48da8d408a3720942bc85bb0bba1f1c77193a110ba4ed4430823b0722216211dc3c5063a4ac20d1c5bd1e7d038614685bd109a02742bc84ed0bba1f1c7718eb10bf217c407086ed27424ed47f786c70dfe22ec469866d078a43e405e92d90c9e202411d40e1909a0a3404e80e10b7a15e427685dd0f8e3b8c2ec85ff0bf217c42ae867f27424ed492588b71196212c1e281a306420c7434c851b0c9e3562405c31d07f9157627685cf0b7a15e42ee87c71dc606f437693a10aba238437f882f101619b406d93ba81c314ac20294c501c108ee9ea889e81c3213404e828d09da222c070823b112e176497e851d1a6a19049ea89068477488497e86e304763472371c32325610386426828d0dc60a342de884d0af213b42ee87c71d620382445c28d0b7a213404e857909da17743e38eb111160384371c5bd0af213b42ee87c7080623dc371488b912e16f42bc84ed0bba1f1c77193a11fde22641e292368dc74f5448740e18b0e16f40de81d102b203822aecee90aba1f1a146c28d0e160272146c84d0d2621fc2e486ed051a06f442685d50dc6246444b891109c64c2c59a46e390fe172414681bd109a14842b986c71bde242c7f7815912221fdc40087ff1c8e1e8c3ca87e30dc646848ce8909210a3e52410c6c712311b8e910882109e24e547e4888b1346228a146c84d051a214c43f8403080e1bb48b289190b9e1b8c48088010e8e43e47c880bd02b2453c259490190fe172437686fd12021b049b046e38806101c2ff85f10dc612c4259889b81b61a02371c5c909ba144c97e91a112121b8c06d84a7125a22fa371c42f0806101c25c866d0dfe1fdc3ff87a30fc638422aec5c90806101c7588ee303a640e437f428d90fe06f42ff85f11222171c33f86731796242a0d1c5bd0f8e3ac456c8ee30f8a15e41ca85d5080617fc00d88cb0dda3efc9ea90f91f221b0437f890f017a05642a3866d0b0a240c21783911136245414688b705460a745e786e30346157248ac3c51a5d23de7718eb10b7a06f437690f927b61bfc2448bc891c316f42bc85dd0f8e3b8c7588403080e1bb4a0290f910961bfc05e85cf210d22669ea88ba90ef31ec42acc7d05d63222261c3e71fc508ee320864311310386201945b0a8d027611d84c30a56101407087cd013a5314412409d801a007c42684c3047603843e6801b002a13b42bc840506621f143e38e471dc6027442a819d09ce09542db8b0c8b3b1e0ca1b40e1898608ec070922d0b3a246427788e08b3b16742c6885310ee1e04a1b459d871e488c42940e18476130c4268e57122a0384410858924460e3c40540e181c20e3ca64885281c316242ce831b09e22eac1c7800d0bfe006c2f880e12446212a2cec87f101a13c418d85d51756)) (q (ReplayFast.packedGroup 6 0x344c94a82d3051e1e1446483489a27348ca1692e9068e344a1a5d2d90dde1bcc05e82bb263a1b041a592e919714c766658d6b261706f42e493671fdd4be665c92e9220d4b6693f839907e6332c6b592d90de61bc4144945d1ad54b6696c929b153e4364972c70b15554b664de929b87b6345a004c00907e60c743788f090de60a24377929522be08bc94a86d70daa14c430c8625257a097c6048d1d19b6346422384109c17160c8a940098de61bc41f9831d05120c8c1cc8d6b0dde4af412f8259072e382c9748017001232e406f8c41181232b4a44928f834e277293fc3f31ad61bbc37886f30b620f9c1fd913d03da0cfc93f50c7a18e194a93fd403072f0e5c689489b803e0034201889aa4fb02f4a1c522f8d9a1fa282ac00520a9488681e81bd1dea0f6c7c28b68a07b27e49ea89f68eeb142426a4399999635ac1f983990eea488438585b109861bac2c3856d0ac606f42e483e506f20cbc76f944915a91dd66b591290733332c6b583f30e0a48bc1cc83db0b461c2c2d884c3037a15e43ba903d1f7e1b0478b91751566105455884fd193145d627b9175249540f69ea8ab68eeb17242c685871562375481e4399837a1bac0ca922106f215b419783990eea3c549e7522f87e61c2c2d884c3157235ac1ed83f30e161c146658d6b037a17240ca922106f2161c197911b260d485e9d094550fed40f696a8fee99331bac55c91dd0f761f1c64c8dd49f6b15bc4e74e8184520df26e4c1850345283e0b4816114192326003903c87e71bcc1e58ccb1ad606f42e483f30dde1bc42d485a30e0a283c6e488c9118e3a046e385871932056497487c703a23ed43a488031fde492c3608b5125ce065490b4e81a4ce1b5c6914dc98e0a172437785b10b463f8c364874b248620043a38f9102b2371c36b8acd07b63722507cccb1ad606f42e483f30dd648bc7408a0f21ce0742740d22f199635ac1f986ef0b4617243a5924310021d1c56c8f91141a0564740522f8e0a332c6b581bd0b920fcc37786f10de616a42d189ef1192231c77a8b550e1a160c740815925d207443a488031fde492c3608b5122a64b9c0cc92178c0e466e74f837e941f058456f8a0ea1cf1d24401874a9f6b4dcc5ab4d6b999617241f986ef0de61bac2d18d6b16861b2437e88010e8e1edc7b68b711f6a2c3455d4fb5968617241c481bb21ce27ea6b5cccb0b921bcc3758d6b0e162d342bc8fb5279e1f1c771919b262a2d2a8cdc6f307ca1bbc2d18dc725d23aba7dac6f31ad63ed45868aac9f6b1bcc6b58ccb0e162d344f68ee90f8e386c56d8b4b0f8a391c37785ad0b4606ec0c48fb5282e0f4c0758703242e3a3c9748ad72335485e0c4941701d63ba43e28e470de616b42b0919b89b603845a4505fa0be1cfa6b5cccb0b921bbc37985b10dd6168c6a48d6b09861c2c56286c903761bf440087470f6e3db45c290e79eae371a6b5cd490de60e243858a049a931bac56f4ccb8de6352452c8ccb233626b46b58a6f0dde1bac1f28eaf25d2439c533925f070e28f2873c6c90b76176c87387c69a93466c6a48d6b242d36ae27e8b149a93332c1f28dab1ad61bbc37985ad032a488438183790ac215b42c6858725d206dc030922f151629fc6a487fd2046137427484d5151148be2dd922f24c717743e38ee3276948be26e84fd09da135453d4daba33626ac6d5922f21e62972917cd6b14c616ec2ed87c50ee2332c2d8919b1356130c51481bf0dd60f94757832f289d36ae2d88ccb233626ac2618a2907b636ac52e858d24431bbc37983e5032a3abc97481b09b5728ec18486431ad6298c665919b135616ec21f84fd0bb6486432987cb0cda19d43f18a490d6a1a2c1f28dab07f645e290fcefd26e5485e4d59129137135ae3858ccb87e6332c382919b1d5e26ba665c70507e6296c3798a65233626bc1e586ef0b464ba46e38ccb0dae485c0ca858b070e28fc0d98d6b04b60df290bd12914f1466e1f9919b0712296c3858a6282cb059453b519b8de60e2452c8b0d289a28a28bcc6ef0de6065475783fd1c164ba418e8321002200240d892f9036d42b630d86191e2d3eb61878c9099971b5c1e5926719951f068cd87c09e27002404b47c18b7a1f02782cf050dfd0fce1f98b0d8b623afa1f9c38507e23eb48bc8b0d145206fc1f9877b1c8e1034856893887e71bcc1f883cb07e52c368bc85c91f5a0e1437592171d621dcc7718e05161a1bf490f81a11e2643e4220c14f004e11040fc521f81ea0e3c4df52179f5a1bcc1f883cb0efa0fce1f983f4a2f31bcc1c291789f5b1bcc1c28faca2f303d45564fad87b20f545564e818b063a3a6e3c5871d1d32662e486eb0b463ac477181d11f5a1bf21f9c6f10de60fcc38187051b8e0b741728c988fd71fac3424c999932500c6c24bfb8a5e45e25fac6731d02492a5f9cbf30d3e1aac5fa4bf397f61a945f952118ace0de215ac2b50f79409e22b9026a3730a8c5f34bef976e2ff42998bee97d31a7c5f447699cea2efa295c1ff0a5a14ac32f86230c0d1c9e3938768a33f18b430e8606a33b096c8f84e398a5a14a471c4651887e19428a6c43f0ca5445e29485650abe119c23484a120f943c6294852f21e1184e3ad87890c25431e30d8462a1831b1c58d4da58cb21a626bfc0392025354e018852b0a5e02a48604c5f976a069c5d14c559b4a) (q (ReplayFast.packedGroup 6 0x5dc0db422b863a02e41fc870b012608ac30f840f0da6512c1bb870906fa4a4c1af85a30ac615a475285430ca6100c31c422b8c3e103c36982ad058602e41e28321063a3edc10381fd0c3e103c36986c105fe4ff43848551252616b42d886f1234617e41158637072602ec075810f06920ecc20f839706be52da20fcfbf13b50ece57d89d315e61f0451e439383fa210c6b584db0a3a2c3c6068c47022e3212049c3f901720c8418e83930126187c20786d3076607f48f880511f6e17e4964809b0d7235aa1d9c3f907260ab4190831d0766417435c93fd25ed0ece1d9841f19da0be463d441f87660bdc43b440f8dde1c22049c393057a0fe405c83c506420c7404943b399fe33c41748c8881270dc438485a9012606ae82e819503563a7c8f84393857a0fe405c83c506420c748f4905d0cb21c0c1fc809b0d72024c949861f0726383ca1092f68727027434c85f70bf610d43698d6b009e139a049c6b901360dc41b58153006608047418093009e139c8d342f59a4e1b9469642e78a06307a103c321063a247c18e8321040e1c2c4b2420786420c7449a857b06420c74408880f017216f4103895f09da13f44b0895d1c1e03ac2ef87c50f8e391c70d9021128e04240838d6b15b62072103c5bd0af60c8418e8811101e02e42ee87c51c8e081c4a387d701c244bc4ac896107a60ccc79893c900b615442f589e0840f15ec2de85dd0f8e3b8c7588321063a204440780b9078a3bac4ac8f911fde05643608371034e08543f78c0881730fe418e864f0172081c7758a8e840f0c7405c832112ae0bfc51d80ed112622441f885c90e162bbc2818ff1282e030405f8189031a062c315876d072502e63278eeb0c9e0fec18e91790daa1d144a180b90a7a1b5a05cc31d07f6193c8bc86d5083e1d144a1866302a6056468b86c106420a4417382ad055609fc1d983b1188202e4421820719020bd44a380c514490bd60768935018a1c2c4b2895f1abd081e2078a428173250c0ac82071776334c2d980b905e60bd463c84d119c9081e68c8d1f040e12243ad8a43152e2eac3c481bb1d861e7a173c31d07f6345c67a82ef1a420b9c67591db05da32024a1ccdb069e32b23a2c31d07f6398436ad42d1e5a054c1548e6d007e4544a49441f8c9e0fec18e841f1e5a0aec15e82a91cda39fc8a890670775107e327917907f61aec4a183b1252a4d841fd89430b4a0c748bc86bb0c9e07242d785ab03721d0419080bd058603743858551260a1b5c85486d525861a6473d8e2d083e10ec258856b09ba161c3a28389134d1d162e481d30e8a3ac439787c70bc2259489a8a9c9cff16bc2d282bb265139861548e60928745e435d93670dae1b5429485cf210e16ca207ccdb1882347c1a7894300521844656875b1cfe1e2468c840f082615c491c53678de6193a9b0d15b05a545e61fd864f076a0aa4883831d2152016c1bb495f8a0613dc4af464f863a0c84327895722f22b9c6ad8a8f0e162bbc28181dea2f32b9c1ed8d5b151d193e18e832128da0fec32789591ab62a4438580ed15f61b249b985030fa21ccc85980610712274c82e8eaf22f206dc3848e8b23b6322a327cd5b0e160f6c8948a9c83bf03b40df864f03bd39be0de93069ab744f40ce81ef243a502c7374251849609446ad4f7b86660dac31183b504220ac47bd532782d214e298ec0391d4239ec93f4fd58b1a3f5296cc3fd27a60c8c2c3865329553e36a0e8f8ca50f13ec339889a9f5711d47d5518ba31606da394c7290e5e391c3e5949d03b549fe37983bc9abb31346ae8d8105323192917c5c909f60314339889b1f35488632085010d69472e34e86a51a19439e0bf908b06d5402e14590a1051207242d94fc7a8f251da797c2891a9a0a2a587c503160e13ac5874d6b95ca3a926a4c5c92015344e9188f2f2659183e307802b081d3336059810c999734246068121188d326626585189907188c15e823d093e0af439b87d504ce11a2586c69313692b662e78a38913716642cd8fc709210fce0de88408693161421986ef271214144f0932106910e663688f1c869316b42d191ca80130fcc00482dd87ca512a004cc83073200240bf82dd07e635ac665834927c60f943858a2307b61b5c666434987320fcc2d883490e163afc4e6434987e61c2c66582dd001235ac0de85b1245e3afc56a400987320fcc5868ad91906002438589cc8013320c56c82dd00120e641f98ccb1ad606f42e486ef0de61bac2d183e511360d241ed86c90e961fdc9838e470ee20cbc80a928707360e1c49889eb04ee276c73292bd06f208a42b181991e46366470c820f059d320e6a482dc95b3332c6b582dd0b92439c56c478593f245945b442dd961a0b7222dc15912f213f49e542dd8e0a00241cc8d6b0de21bcc22d89bf0e060b72393c0cb0e4e07e222dc70500120fcc6658d6b037a172437886f30dd6168c381870b05ba2ae42c0916522ea1eec9b98ab715661b043e387c90a823ac47d48ab103a20d2e27e93cc85bb0f6c16e8d0486931c2c1f942dd9a560b741728cf72806320a004c3f307f61c1496c8009055a1c0c68b8d2105de33d2004c3f3001249fc1cc8ccb1ad606f437785a306921c0c3858d1f1a420d2c69186e51a3a194c34e8d1b08b6115464c8f1724410d2e36a86190d3634721a4d2d906960e6437786f10de6) (ReplayFast.packedGroup 6 0x1f3654a8a1b0f9a0e245b047cd95322e443e68b7f07c2134454c8b91045e1f345bf83bf07c20ff405c8eba952b1f345bf8a951ec22d8254aca9917221f345bf8a95173e4dcc3e38ee306821b2436b875316760f04691490d837e0f6c89f8b2c8f9b2a545cf87cd15a64dcc3e28e47121a2cb450d4a838cda49141b6490d8f9a2b4c54a8b9f26e61f143e38ee31d621dc40d08a8307b60d323e6ca95173e3bac5bf890d17221f34541490f87aa0d32486ca95173e16ec7758b7f121e24345418b0f16c21d2c86c880114363c549e885db17352c3e0ce94a507ce3bac5bf8a830dda2a545cf85bb26e61f1c7588ee321f24e8437f80bd167619b4a6382e6952b1c2c54a4af7862a030c6324a95952a2e4257ac08d1fa92a665418a95173e1efc3e88783071e286c0ca9437070a2dfc7aa8b60952b2a541c78a1a952b2a5407a8ad2952b243448787ef87de3dca220c58b213a1fbc0198f5a869b06f470285c91fde3e4487c834d0881290e28080ed2722283e724902093af303c1258ce093470b544d182ca84a3094461582451835268e70c92cc92cb47f46294961878a46f24afce5b06cd25767758d5a8aff172c2c190ab215a344a2aec57f00d615724a3c58325823864689491f8d26496a0d7c58b032206ba267c5cd147102d602c85650b66133c05a48a58d9243020b2ca0f02ca26ba449d14308ea039a1a3c34711260a846df434786860d1c62b489398a2355c1518d6081cf001400780e691230a546c4487799b6210e67a82931a051f5e05687d6905310249444811a206087200ec58f1ce1002e005801d02fa4a2a407cc55101e204414a8c709023362c407c2a3052e31723ebc03101cd1afe3028021067a1afa3e0c5f724dd1e7e008800503051e2601f829a8ebb512c7c4809d08d51d6e10c940f1eb91b9e33a87450dce34323a2c67519f91b9e1498ce28dab1b544d18ce3053e312236accd7212e30fa055c031179602aa14dcc4d0535198e05b81e88c9f459c78b429b9aba0a6c1528d4e8537313c14d8c5a8c4f0a848e78cc68c230a841a18c668827104c1a783431981104e8e88cb68823001c8c142f5815a3a62129c6271ff1092612e8f34846300d410c4205809e38ba0f9c3fb1a19024e1f08663012634a40f98cdd1a2e0f041df83fb1a0a0814696947b22264adc01a8caf036e34543278c0a840b1b0436490c105ea1a7c8ae861d1a56150472141f387c2092469380931a5218440f98231045e198c68b83c1077e1c2ca3782531a5a0d448608205114a2c74298875b0eba1b9c36193730d5619bc339915d0f121f2438e854108263ea47eb8b1684a7080c7f390a90dae37f435d8531087e461c2088d25082a4572124c3e1012634a4354946e848f02e41fe42318cc60f841298cdd0e8a341411881ad0782345a118c2310492091c36a474587c2094c66e86630e8a02e40d64745849a08cc12586d59a4e33b48f78c0a84a70f84a36866307c234141fe83c1077e06b479a82531a4d024e1f086d50782024c66e82bd07f9024e36a83e107821d14693809307f91db61f087d92145024e0498e91046633b23a2c3e10daa0f041fe824d01251b562a8901729320f8417a46b98c461a0432c85508cc70f8433a8d290cc639d433183e10cea34a41488bc719ee1ae4621829528dd1ae61f086f3007611fc88283bf247a4544857466387c233743318cf7052651ba331c3e119ba19d4694910118860a7ca37464f868a4a3a103c63123e2081a31cc3e520b918ae1c880b88bf70f6c0ef45b799de09041198ce08a7b140c85e8df089cf140c9f38df08767065477742178b9a4d72103c1951c3e194a05cc31d07f2107c05c41ab8a820d7c75240b987f20bfc18e832101720f1438580930356081c10b87090b4613441d98a9d13762a449b987c70f923ac47d48a251f7e3e441f983930696056454b8ea515290ece0d582070e160fe405c83c5063a0ecc94d8afa876703b42bc93af0f8a391c80a89d3204228f210bc4d12896016c19b84e706fa067c1d9810f214a477c08589e10152085a273d1db07671a2c64080ed15322a749b985030f96307c3f194191c1e0eca02dc05b06ed134679885510666016e31a805a883f0674173837c835702e47db822b01720f1418e8f6103550ece7198f6883571c2c1fc905d032a0b9c1d9858d1c3e3af48f481ab081f16a438443b387662be451e8afb15222bcc2db86c70a0603b43f9855b231d0ece94d8393953a4f5454d42e7a7fa476c0f7422b8e1602e4190831d12ca08ac40e93d51ec22562115cfb70171024e38583f901720f14190831d05fe19b415e822b06e20564049817705ce259445c881c85cf05dc0ac839305ce3d8457d42e7a6e622e43e58af90fc6428c2819392812702e41e282bd04560dc4049866d0e160fe4190831d05fe081c1738393872605643768a470b924dfc7c843978d164ff21c9c6ed0b764dcc3e387cb1dc61f8c37c86e50a061ada173c1590cda0e4c9ef82e715f6274c34586930a0637c445c8af70f8e2be49c4858528362bd451e8b331e650e4e329839318261b9460743938cda0e4c41480671ef62bca1c9c9db13ae16ec9c0422b81260ab4336870b07f202e41e2831d05fe1b04115868b0726081c1cb835f07660ccc17343b3a96e107a1cbc3b5072e0b9e1738afa872706dc1af8eae8693)))) (q (q (ReplayFast.packedGroup 6 0x286e32089f7885e27661878dae848f091c0ca83e5294a0ff405c831d0c86081c68e42478e160f94240806f048e288a471c27725511d5633694c6848f0e44123412987ca1af41bc406f8f9a01bc1c9933d0b76238c40e8129090629f427e91c70f8e3b8c9d093b514aa23845304129825228d40df8755136d238e094921f146904a643c887b025245cc75f91c31f1251440758a87173a29f4349842f21d6471a094c19d07ca21e443d881d025226dc7f1905d27fa3d24173913d03de3a9c2d78e6523160954086814b22f60bee02084cb096504a6281819d0b760f9443c887b072a37c43e287c70fa21f2c3b28ee30e661f8c9d08a55276a29841e294a506f2088c19a83370722291418e8e6504160c3c0948a8713b229f44718d9c82530c3c281869301e2307c09482fb0cda49f24ecce0f271227848ef943091c70c3c3208f8705f21ad21c9c39326790d363bd834d0ef922ee2de90f68fcb168c2d684b28a7b35d41b8862524150e4e29e806f037a16f41ca839303220f9c261913d1d4e07bc2d58eaf294a4ff4a2582e7045243cc7358f790ada1f9440e85df0f8e3ac442689d91176238c7c849d9a8960c741fe83c503a25034471c15923151f960c881ef0eba45fc7868e9c872701bc2de87e5103a0e4c3df87c50f8e391c758884d202a2aa21c9c7e5103a01bc29e83e51d5e0cbc0de85bd0bb21efc3e287c70f96391c3b88eb11dc61f8c0e980bd0dda44a470286ff073a19b447194c70a060f6c1778fc90725238e80a8ab68fcb01bc29e83e51d5e0cbc0de85bd13b2238c3df87c50f8e1dc47588ee303a61bb43f286fe91c72aa447187be93b314f403783e5032a52940de85bd06420ff41e280090e1218d43df87c71d6207440ac908911cf47c40db48e38f8a1dc41ed8e0491a3422432948cf9dfa1efa428d24506dd21360de93548fcb0a741ce453da67a01bc3e683e5037a16f42ec87e521b23ba43e287c71c8e1dc47588ee3165a21340ce94a506f20cbc3768f911c0a0e7416c82ed003a20740d3853c803b0f940ce8e871f12027400e484f8a060c3c746484d956e1bb487c86ff274202f43368aa9298e0e4454d47e58bb244341f281bd109e2144376912913ee1f940ce94a506f20074197881d26e611cc28187c50f8e1f2c4f483310ee23ac43f1866d1c0a0e7487c82ef017a3f24a6389d88fcb272c39ac7bf0e430f6c387c7c50f8e0d363b88eb1044b3b8c1a6406f909a01bc536822514ee0e147b08a60844b0f7c1ee8a350af2089440e830f0a0603b49d787c50fa21f2c3b287330fc644d42a8905d017a1a2c11192130d663f2417d8a550cda291413b83c1063a0b42112c3dd032a120c53e84fd0c823d848e38a610f8e1b2477183870ea6291452a94a504520f0496c406f844a21342ec87cd00de1c320b5c3ef1cca06440f88e230b5602140b98f751ef1052e0c88ea728e901be0378ac311d223942de8579029617743e287cb0f461f8c9e88b790c824ff45c8868b20a220720a5c50309fa13b440e8b791e7a2e0a037c06f0fca2dc2037c8e711c616f40d0819507ca3abca5293730f8a1f443d1873302962074076830f0a06505c7f8812b0ab6062c0c680c1017e1c3c390873500de05ac6af406f8d920e1c3f9806e829723a4472848316f2190427e86dd1706142469a820704c60984844814b029a054c06c80fe8dbb03ec36e48a5870a2ada3b0ceeb15990896112933c845719641674225909a08947b083df0b7a2adc115881d26e62b7c3e3859b1d624d54554827d8782286a115c3df1baa2adc1ee85bd022a120c56885db0f8e3b8c3a98387155208ac9f0422587ba0ecc0dd85bd0dae2c6c40e822514360f041fd87bf0f8e3ac40e980c3114a0c3c688422587ba16f446888cf0f7e154482e80ed0a060c3c3e2868b0446505c7f88c1f0eca062c0c680c1018602fc17d82250ec209f258dc3dd09062d845ad87bf0aa2190427e87cb0d161f8c35a82ff06060ff41e08b1a96c31b5c1ee8a1b1d5e024c1fd83a50d92344416c8d0094371b5c1ee8f2d285a3abc01f8ea2909b21345368a1b136e0e3c53b4a1b87ba26dc2a88a1b16770e24530484d967621345b08b9b871e2dc25c8c3ef033a23a44728ebf27fa07bc235868b01d60414a288b8316f24dbc8004b619dd6213459d838f0af62b340c4901d081a03b440e484d967617643e68b6111ca23a45c8819d1736529400e881d1dd21f44399830f0a06470c075853d09ce213403280bd164e2be41e2831d1c6900760ce91731f123afca2885ab00392e6e5b08a9897232d8459d87cd15863ba43e587e30f8a391c0c4857b203a03ac7c280e105f20b845c18e0f1f622de25bfc7c7279d2d867758b6096cb0c3c17d4b6187ba2d841df8a95952a3aea5b0cb3b16c21f32430c15f10c12d8677487c51c8e0e2455b902101d63e143e587e30aa21a2c07082e116ca383c7d88b5a9677280c59d8eeb141a03d44e547e587b20c343f24b3b940612547758a02892b0f742de85d9139606ec3798551221a4f3c3e38eb11dc612544fb8a1b86660efc50d8eba892b0f74428884f0d92074c3a986fb070e02f44f4866d13b20f0418e82d105aa3994332827f041a083c73d84950771034e0698f9c966719c486f4b0fa6aa166c40f4ad389420b5254cca0307122d2a54ac5510666286e958831d00b5) (ReplayFast.packedGroup 6 0x25248e280dd02fe1b5c5aa926702ca333a094c00b141a04a440e4109881a1d82031d30d20a6038200ec00b00c6002c00e81092496053e2ce8802821306f45cc924b0fee200472387a30e8e3e6c40e8109159a06741f7924d03de2d6c5ca4109965a283200ec00b003a018e5cd8a02803b007400587cd029e018c40e85c90dda06f418d81090b9a09f41f782c104c6056c2ea84f11f5e0f543be87571b862fb46d480bd0e22421489942638636172437681bd1f5e0f543be87571dc602f413d415b871e287a084c38f1445018e40e85c90dda002c0de8a0d11f223f45cc8acd0b9a06741f78aa90e9e0b0418780dd0212162415f8fd10ad62e5421682630d2603c431e863f098a1e943d68eb11dc61ccc7c881d31fde1bfc095815b02be02fc361866f00c50afe2d38bd517c2421415f84b684c710b421989d917290426506881d1716019c32081090656026c614410986fa3034131825f1b6503762e688ff11f614042788b8b172a162421993891c1e3f4408381090a5e14b401089e101ba4c847e942c187de06742888ebf27fa07bc2d58e6b0bca15aa0a7c00b0f9a053c0ef87cd0a3614542e683d51e563ddc2b1827d07de493475f93fd1d0e11ac2d780d9096e12cc32c80370d321fac0a6862d063e0b045758dc484fb0e3c4e5427ba2623f4a0efc00b0e19053e47d88ff17322b342e68515249a38c40ce8ebf07de4ff45ca8b8b0b5e07bc235868b085e190427480eb01b22f0c25982ff2129007600587cd003a03d45068b9902533ddc5218b8a803b002c00e93452636283200ec00b0b921bb40de834107b6485c00e8a0d121a2cb43f6814f0e9a057c75887731dc6074c1cd8fef04f61c9a00ec3db071e0d34a1b400b825200743e685c50016077c51a83df14da21e443d8b6127a22a2c5dd8a7c83bf077c13e801d0f9a2074339801d0f9a13ec094870b0aa22a2c345830f183d24061fd8c6484fb077c13e800b025200743e6867307ba120c1d983fd14fa298436b83230642190436486530d0a37aa13ec129003a1f3433983bf078252ec53086d714aa1b241fd83031b79077e0948a6d1202207400e87cd09f604a41ed81df04f92406094890114d90b969c082e527592406094800b090629f400e87cd0b8a2eec13ec70b151504a613e801d0f9a04a440e93dd0f8e3ac491741298252002c13e83b316351ca68b582cc8b27064c0da427d8252002c385827c888315e427c4129803a1f3409488e911ca164c0058441170a13dc0c885c707ce07bc2bc80eb22e21f143d18729103a03141878ff08e5303ac082927b170504a600e87cd0e52002c09485928eef01fc773412983220f8c7c4875d227a3d740b981288e530fcc40e45938b2600743e685c700161ddc40e80c512022b0c27d80ed226a1cac3948eb1170a51847ad490187e61f323bbc777158624043858b84920300743e686730b8e002c27b85e10f96120c3f18b79275a4e0417182e512011dde3858593001600743e687770f562b523bbc3e51d5e0cbc37683db0eee492a5ddd2d524951eae27b91dd0f56492a5cec00528c5283e27d80c501da283c89a400b8e16002a59dcb3b0fed1be61e286f896771a4c72b4593837606f4561400b801626dc00e85d10b2621e443d801d173a2cea3cdc0c51875125633984fb0f35002e2c98eeb00162eec24a85928b5b16b42d783b891973b8c7588ed30b36447a005c593003a17445dd83891dd21f2c3f1857b003a1f340058ab71f0a062454c901c80170f841df8f011d76002c13f828109a22e7446585f126012eee511801d0ba2164c48c891707122da45cec3dd066648441df8f010aa23aec7aa8d4d0cca016c71688cb27ea4a4c1b48b27807243fa54cc4f70ce62f2a470c33501011be619082fa8b27164c5e38a6c8b272e74886801d0f9a2a645e3801d0f9a2e745018ee90f8e3ac48868bbb1da62c9c1e2867309ee3b8c3c585c511c2207406290ed0722164c0ac8af90df2082c9394bcb85c20be43594bc7973a00743e6910d22e92a668ba8a989777166c27b867306612e765c28a8b037a00743e6924b0fee20043d187471f3620745dd8b9d15a92eee00e87cd14462e869258b2b0fed2e767c491c317422d6e075927a803b1c2c240806f003a2e145ad827d8766446c5b48b9d04fa2d025cec3dd151617245b483df15aa1d4c400874718460e1c40e8b110aa23abc844832301160ce40c1917b29450ece1ee83b296b712040378b5b16d20e245114b5b803a12040378b85152b0efc1f08a9485f70f8c1fe42478b921b247dc401d8e1612040378a8b048e2d6c5a085c9078a2da400e86d722361d2c3fb838716220c743b8848100de2a2c2e486ed078a06540de8919122e0e541f28eaf0012399419787091c0a0e7417682d907b62f7464b8bd915aa1c547a4913d1d4e1fd423681292316037417d4b5b803a12040378a8b037a0f945ad8eae933717249d0401d890201bc1238b9d1682288c54586ed0b92207c4008747109a20744cd8ad5033a0074a524b9f89d24eb25ceca23078a0e245b44b6187c6512c2204ad196c2345a543c1bd15a1091e3858247090201bc5434b91837a172490b4b6187f2340a5adc32f0dda207c94b87f695a31bb4554c5c9103e1ec49aa4a8795162d041f286ed0b92207c3fb88010ee21d1c426881d247a107ca2083db15a9)) (q (ReplayFast.packedGroup 6 0x170c775830b13a6298433089fe93a7274c36385c30cc1274e363838f1dd60b041f7819d1d0e04541c2883713da0e343bd837913a6089c19b815b0b1249549fe8ea713fa0434320850113c234d430c8d3a97bb3ae44a64bd9833e0072246c48d24292f5687e83ba8eaf40c422544c7a0ae40e20cfc19f0b0603d41c2838d098e3edc3f7894b21062a3a263c38f01ea392c0cf85830b96131c48e850f1c623cac4e489c5123e271a263ce4b0b06172c294819d1d7e0fbc9fe841f038607bc2b58e65098e2c4408644e589ca517a20fc3ef083d183e272938485eb1bcc3ab42b385660bd2244c4890c1d2f1e1ae92b68a6f170c29b4a77801629da554c587155106962be81a480f71d0403d459184da1642218c401086125261f48948892717142494b7987d650ba1ffc50107fd2b861f7942093ef14049c844eb89d64f9241ec5c9184509fe7bb892f1ce1067e13f8fb7033d13260c8888c833f0fc413f819f0796132407a81150b060fc418581951a060cac879883d036a19049fc44c984fe0454264427f81ea09fc5e3819f04fe03d472584dd0b063ddc497883d071e1904319c9f7139109fe13f81150b9618cc92c819d07de07bc75392df021918ce08a8e4b033a4ff41f78c9903dd09fe2c1815a833f067c72585830a5206542a88a5f1ef218cc6ef81b4833f03d408a8b7915c20ccc7aa83eb033e0664a25827f178f0e3c5dd44d187d6134213fc6f30b96160c294892f1676027473d827f24fe380c8054ae18b9614a45708b5a9777172453089c696f33bac07a8b78900f02bc4034b9b9d4a0d942a04b999d624d5256ac1c50b96160c2948333033a0fa4a258ad50deb1bd48234b858b96160c29491551c162f2497381c703322b568cd8ad49707072423c8f3a96ff42b497d487989c6395a41ecabd107a21e2570c3ed038a1bcc2e5852915c228e45454b79871e0e144df4b6986ae0d649964ae18b9614a40e286f30b6611e41f691f31db6160c59d900d00422b8402c8e2e96c31b449734b5b838a40ba5a5d0ad0c992cee0bc891482af05bc0ab4b379c8e4fca58dc5150b9614a423a84cf263e071c06992e31cf52c461f7819d1c624ff473581ee922f17247588ee3122e3ada57cc2d719d52bb60cf822706f52bae2e48e6e95ab38947018606956f2adc40e4ac38d823bea55bcf9307251c9e3938020955305d448a427f9cf6008413f927e95371abc76787df0b2e3c9a0eed09303ba3ac42a68b7e951750747004803966e200a2ccd3dd1c263e4c2cc87c702b2166c2048ee326f61bf22ccc0c527ba3e4c3e385990f1637ca330c3d526e1178674e866089c313842f0913894c303149438840949b16940dc8f188bc341642f04a2389c6508a50fcfe51cc5106e20d854686631bb4198427d8ce609f24eccea51ed615024e5c67b231124667348680922f05640e649138baa424247cc8f906d50e861d083a506f1243e1528c4091fb05a40b1892288ef12d425b841708ed23ee283847523b208b421c8635200523e67bf836891d3141c80148e58ad63a7ca1e47e98b861fa47ff8fce91c3145487a47ef8b16488c0ca92650fdd04160ca926507de017e3bd81ef05ce041404e805e914b19f48f0487b8a5a3f4243cc77d286d1b7627486dc90a317342838fd28f6306747aa47ad9d0e0de447082748eff09843bdc3ef24391d9e6568d190a66348a3b0c62d22c21f623abc3ed038a0ef2331ce0723be198a393c011031e29322cecea118a50c5e2fb83168abb19b4428441993c2043a205c7670efd0dce3d886fa869b28044fe840b13fd0c5e2fe8698857f13a42ae4113a612044a13ec4f70d6509ee18686731e09077e33986b082d7162c1f78ef71d7e4ff47c58e310b5639ac7bc406f8c862fd200ec01d00de077c005816b04f6207426482bf0efa3b8c758877b0ee20684487827c857f3ebc13ec38515863d8455b427b82d635a42c59223032a0e141c6926515da3d4454d416b881a0afa0adc5cd0582179a037c1df003a09f41b9881d06360d3403780c5187603ac0ad8fdd0b39056e18d87bf070a16f406287c71d6209ec61d80eb0f961f8c27b8ac3169640ac0ad868b062e2be20adc8e911ca40ac0b5868b0b1a056c5bc434d83be0dcc13e801d15aa0d347758b84869b20740d08faf07aa0d321b9c27d03be00741b984191dd616767b088a488331efc3e88783083250dc1c68af8883350dc1c288e511d22b0c02f8b4a86e72b541b9838d16210dce48b891900be0e145b4405fa1061584844808b032a3bcc786816d08d64a7c01083730202017a13ec1df04fa0afe99c881c84fb002c206427b837a074a112c55b282e0b8448941df83be00740058225159a3aa45b884c90dda06f42e4916d249a1f345ca84e304c72cec9254225801600740ef840d103a0894076830f0b1623fc47d819507d615447b0868b0dae2d549338bc9070e3abc1be8b030672098c5c5925f012205646a4827b0fbe40243e6427b882214440948f8d08324f0464b42638c8235049e08d10844b103440e81a116e20f6c80a874d1d621dcc112415b861a4c3a084c1091e5104a69c484331a62278206ed24b09c6395c3fb401d80164cf406e801d1dd609f49a28f55030e0c34a1f41098ac63caa06ec01d00162e64084881d01ba12543e640dd903a0fac00588fb02522b340ce82c1038a) (q (ReplayFast.packedGroup 6 0x53c13d8385081a28a213dc3f507860e3c0a791271eaa26944d489b3030e09ea1fac14f224e0e3c4d2852713650b9e11383ca84570fc40cf822707e21df2113d24d013a3bac3bd819d07de4ff41e681fd0c6a0b9c1138fe1227a1a6418f820b1b3208aa17ec0eb1445067e0cf8e57029e392471a831b07e20f2c0a7855107d60654345838506fa28a411183d905fa102c1fa4e5787e2067c3beceeb0795067e0cf877d1ec239261c78dca8efb067c0a7877d01ea24ca3bec14f06360e3c6e5858b032a06cc0ac81771c3e0f4c1fa877d1c364d4c53692811469067e3d8819d07de387c6ef814f071e0de44d68359265a50dc4db819f0ef9390e19b83789c6b0e1449c4e33829e03d4518406f89f601ba70fc35706f10c4e1ec80f98cea0c4c86a80f90b2a4c4a182c14f060909ee18985c507b209ec2cd80f89c171a1407294529c07190427a8bf49c031e2c77193629bfb0e145144b2b96564fca6f9c15903651c6e539871b14e137ae0b18cae9bbf162c8264dcb829e03d44d24dc7803a29da6dfc5c1262931d60a78c2d81ea289a60cc1890af640723c3c4a70f0d2ffe6168c1885330a645ff4c6d9de2151a631d2b50d0130666e98c2f088e372a14ccc250532306216fc2d705be3612093c29518d9048e63181231b42049c6174123824604946134c6398c6049c5ff4c39987231ac2998c749b13359c63782991b1136bea448c409b3b097472f404b809630226c5c63527d935d601a805100da50ac04b4d6b800a523a185c2910515047608e830a9ac302b415790e49abb019c604404b9882045c64040238096008a6adcc59047e2ffa6abcc091882048c68d4d4f843608642f691028e5b168c833416582ca27ba02ac72d00a9262ea4f898b0466306211ec005047930b66a78dcd089230b26a7c443088a30c2451c8a31ace095c60c48a384960934618430b9146318a182c30b060a24d269ac5cf21591f6630e87d8824f049c0908c6c98c3318413a406d806a480a011c02300d93006363800a823b04745ff81191801047608e8121186d2ed65f58bdf0a662ed2698c43f0a31109e21f84269a5b045408549998cca0aae15590d28f0f04fc16180e4890f140c4cc423d8bd608b2067c623057a08f2015c02b024a121c3c380ce933313dc27e89989a5724d44d3806714813496187894e865b0a441964d15861e0c3449e4d0182ee40e267fc927140e01a44ea4cf799ee03b407d899299ef253c0788aca99e319045334cef8cbe19a4074828e99cb0bfc6724ced8d8e29da672c6b70c8602e2671c6ed0b8a09ea66ec6731591334e33a86731679331e6639230999f4854663c49f1c9533062f785fd0d0132de2068aba995f170c9a987b90f661d243fe81d50b364c5213fc27f06f5329e3638a0c994b053c1f98ac89933162c85b4c978d8e2dc2648c14f26162aea644c14f129e03145644c7b82f64f6496b4c79853e336a633cd1f121e336a018c031292131860188b1e98bb38643404919896a12cc2d7891898b7386448c4c578462086401f81b698ab466450f821898a30a441e74c3b852230ea627c259232524060618315120131361a18c609887053c06180c9132130ee62991151c323962344c3fb0d1230fa614c1911e95075e44d81d6920324046384c239d5a408260dc0db0b9e267a609c159111d3036190941498170c74a0a48078a52201a5f6ca6116d90e9e921881c87470e8c1d3837897c3160c497406b97c2256c035898e97c3019c0328afc97bb11d4a214bd59c4a2f52471c0bd11c52f6636387e89777161c0ca8dc71e3a1aec1bc4b118b0e489ca044aeb818a2bfa560ce2d25412a3e36086c712aa007250dc68b0e1128463638d1093a7258c2788f96937705b419a8ff49147309c08b8c9090f703942e791809007173c4aa47ad8b921d2a32acf1f1cb517960ce8ef30f590d3636081df82f2173c93c414f829e4cea0cfcee31d71053e07a8bd90d8e077c1a6858b0fde053c8b6819f0aaf3ad46f7419f832a2afc9a48f531579053e5ec819f03be0d343f7894d029e2f721a6cbd9033e077c1c78655069a27040a78eb8869b0e3c36385c30ae606741f7924d1d0e027475f93fd1e9207bc23585ab0b5e1a2c7188b1101d615ac2f28803069a3ae43fb88010ffa1e8c3db879710f61c6c8df8a190aae228a43dca111446284a401c0d90966494425b4655871e1b1c48e8925033a0fbc1ea8aeb065e0de20efcbd9071e067c2e1838503be3aa47b0894b1ad20e3454741df8aa21a2c36385730caa3bac4df830d24a6271c934934910021ffc4e287b70fc6145c29a838d03be10244dd863b221d195649187b11239067e99c819e8c67140481143738cea0dcc41e452589e2286a0cfcbd90caa0c2c31987ef0d8e170c0cf8a611005067e31981950b861b1c3f792650b160e34911819f0cc217343638a9113a6141c23a8525157a21ec09449d3822a043c56084f10d2603c44e9851114362af24e9cca7194a40dc95f86989007198455f465597b218cc3f7858b0d8e170c1c2819f032a3d841f592231d0e1b5c5e4831b14c20e345598a8f0b9a19542838475025214945584655822a043c55a80f11915149636386410a02149420484b10cda495a319c38f13a618cc4e088031d7118ce1c78385137e2eec7bb89c50caa3d542808563125e18ca4e9c38f0d8e) (ReplayFast.packedGroup 6 0x17dc2fe8b831d0a1c9a052c5cd0b160184754892f1eee179c26e816b0c8202945a986c9021e33dc64590ab190d0296320857d0376175c2e480ef1f2a41cc3c6878f0aa6156c0c5818d20821c544b18917048e3ee420080a508e21a3c06088c51fe505ae00e857302d62abc5658ac71eda19047f587b482d700742b9926703764cfc7c78b53169e0564320945920e501be385819f00de02348b68e35081a07840a7816b196e28d47cc8a3083c3103471a916d011a1fbc5308ac880df3d840cf827f029e07845e684c900de29a45368f9914ce0244582406f87ae11440488305029e1f3440e806f14891146680814f0f9a207453e831b1c050f5e75c88010f6e2e949a941e19f6e078413f814f0e16207451a928114d9078613f814f0e16170436381e11a7628ac18d866083c31b1c13f819f00c21c2c1c685c1029e0f5c6a58a3d07b207840488a6683c319040f043d7829e0f5c68a937084ff1c2c1e6827f14ca11443f78a2c88a31c2c49e819f0e3a1c6c2288a768e3729cc92587ff0fc620043db87f709f617140df85210e36242c457809114ea11b451f850b1e16427a38ec70b10d221b449e83410b1606840cf80610b9a32442948ec912aa05dc5cd92150d8229c4204857d0c8214048e0844f0ffa1e4c37d87f10ce219bc37486e10dbe3a1438e80970ede4dda648c5cd0dda1c2c0cf806119da29dc29085730b8236fc3fb88010ffa22bc3db846d0a6a102416484dd0a22408c538427f8fde09fa5e6c58b02b50d965d28dee84ff1c2c0cf827f06ca0074228c177242a114481c43658d8e0d946448c9086cb1b1c2b9903e84ff162c2e68a8f032a3af41ab8365179a09fa71ad16d011a34025f6c67518863122566c14f0b922fb2164c4b1059212ca479c14f10e921ce479814f10e528d6566814f146936660a78a2a9a97260c0a7893a9a77253c0a78932996f2b1c0a78a2e9957263c0a7893e994b0e244d44c1d8a02408c3fe4add8afa2b725d2c159193108167bb8583122a4cb490a892f012a42a491d8204966f0e245a84a61958e3e6456642e7966e249a0dad4951a21067e0cf82e70e1629840cf82e70e1638d40da4aed81a612d2205cb1b0aa20fac2054889803a499c75542e785ce1c2c0da819f174a3bac444840d1cbd22261e1874f24a61a1433a8cb306ae10341c88889110e2b2454980c90aa20fac576931d18912e960da870b0796089c38581b505ce0f341e5819f196e10341c891651526007418f820b1fb6160c2e593571cae09d2173c70b036a2e9477582e6974b1c2c0da819f17492eae0dd885903b60f4c8614ba5a24e1df24a4c40d155e0e1c5494791881a2a4a3bec40d138506d60cf870b0efa24f43c88a7309f606d46ef89af0712296c0ce86731eaa41ac5328b690dda35646e38a751f3241dc53881a70b12142c5d28fd08f231e4414884810efa067c38581b51bbe26bc49e83890b020e4452d8a3f0786082c532906b0dda0d645b48dc719da170498a88010ffa1e543db879707fe4d4c29a81a7175630723c8c77d033e1c2c0da886b12920f323bec1b50e161df40da8ddf0e16067c3c889270f6241ac4c18b6922ca00723c8c70b036a067c6ef93fd07de3afc0ce841f20d63bdc73281c303de0d645b4810d003a49642658bd90d8e281c2808d3a836b1e44385819f036a298652d8389224e26ba0dac7910e16067c0da8e5f14c22cde1c4897694c3068424a83890fd22d442c18f77125e2d3c5a98a238c8213aa0dac70b033e288c0da91271385288e0cf9127124d06d63c8870b033e06d2420c73f0e9241049fb41b5837621042e481b51412288c3f441b58376162c0db81b502b2061c82f81d08f231e44385819f14c2068449e8a2d166e0f0c7aa874f1a2a0ca40cc867501da39bc63f8d0d195649dc293817c966f29940df83db202a529c3a68a711dc63ddc9258a7294c3067c3858791135e1c2c3c8819f14c229941e1874f0cea0d240db8a7719da05646a586fa94c3162c1a48d988f231c2c530819f0f222f6400e8b3707861d3c29383290cea4bc259bc94f142b260c1ed8b368f232f6400e8583142a1e4455d8ca51eee24bc7344a158b96160c1e186f30e9e460429380c314291e4624a8b2b16da3ddc5218b6a857f19143c882be9cff06ec55d4a618e16067c2e48e7f1386249c5308a091eee281c32085011d061d3c1e189fb1d1a14a42c18b6927e624bc13f8e470f46282c0c3908c9d1b1bb4280857d0c8206ec2e4801d194e4c549858fb90fee1ff42ad8e4724e2408a741c83d26964e3a73fc349036e00740ac93530f721ecc3a487fd1ede36fa737c1a7180d39a656385251595398e2f6914a98b714a462d4ccf881a24f42c58f77125e333a72fc389155d1fa6933801d0fd2490c4f74e59a0662b8a560d2611581395e1148b4a9c93489456d4ba1974229ca71ac2271be710345164d9994ee17046768eff10021edc6f9935285eb071417a90a10b65333e5388b858a4a29d259bc94f166e47e2511ce4b1eee141c50385251415149e3428ccf06ca331a189c515280d09ee5048a61124d08ae55d8ca5129d067e0a7819f045609ec8b683132681102e9ad8b84862714548b6814f071e0e344d289a708160f0c7aa89a9030e0c4a205c14f07e20f344d680db063e06fc1eb814701d64de21fac641225509ee115819f07e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228220dc3c500de1a1466983cd860607ca018c3c5077e01bc01883cd083627ac4ef84411241106e037841b1dd21f1c7718495249625a220dc97307e62ca21e6c3c50062120434280c901ca19e462442fd8b0a106a13dc5cf161100c613d80310b920f141df806f05fa27ac4ef89211056174c28187bf0af206f437693d51f7e0cc43e287c70f92002c36286c30cda19bc7588fa91736173c87c89e3017a02fc32093ab0812112c2a784310e290bf61e283bf00de0bf44b989690f7e3efc9ea87c70f92002c7588fa91736173c7c8834b12d90bf61e282fd1be21f243e38eb10a0615ec1df806f17b2002c5cd85cf05ea2c8419890f91f2219b405e93ab07ee0fec18783911cde06b4732906485fb0f141df806f16522f640058b9b0b9e2ce41f283fb05ea1d0c3fe8f911fde056436085491e3e10842b192c706aa0e440d68e8102222c7a17ac50100ce1e5c7d4873b05f900c613d83bf00de00c417a85c9079a114e45d87c71d623b8c58743cd80de0efc5438a0480630efc01885c90cea0f3401883fb0cea0f14123800b173601bc4ce86410cea1146181840b83e6399c68543d78696069c79c87f2879b3ba43e387c91d623b8c7d493a1103e1bec7b786c700162e6c2e7834b130900c618a80c307f60f1433a81f30d12446468485010a0630fc1e2806f1bd60e440058b9b00624c5c583827506c606d21e1d3731f7e13fc03387c91f521cec0d242fd834a0ffa17ac93104fe249213dc3c5077e01bc072868504f6002c1fd82f512de2cf459193730a063efc3e386c11d623e440ac82fd0a3e16142a38455061e06d217ec30f1a110bd633a8af7130e268413fd335274509ee1e2868501ca0efc13d86751202091c495427b93ca459459142639f3229da113d3b90fed07860dd8c2283af1bb40de8714833f067c69580691361067e0d080651a550596298814f02c605920b5c1bf14c903be832903a80a7014c71540c188522462037c0ef071e05ac077814f018201bc38589a5249a26d40cf83cb02120fb457182fd1365067e077814f00de05ac06089a50e16089a0b5c0ef071e03bc0a780c100de269477580ef00de053c48d831b01822694385819f079626b43bd83ef071a41ac4d3835916d2097c4db86c707aa36c2077c06f0e1603bc4d7929901821c2c0778a2d044e030438580ef145a05ac5b4906a82d71c2c077806f135e0304516819f19da0e4451f877b1a2a41ac12f83591a2103be38580c100de03bc1e58eeb1cbe3bac4e140ef8e16030407781e102d6098c1e1874f0cea091c00e85290b962d6c33a870b033e2b2406484930b96160c2e493571c9650cc26e815903ad098e38580ef033e03040f0816b044e337455d8ac9048e492c00e88010e8e3e440ac9039011e0e44549422b89c6172437681bd04c5078607785c90e16030428d816b03c20f0c37981090e9e221c33a8247003a2e6c58d8cb71596190421784e9247e2a6a0f0c0ef0e16089c077870b02d6030455d91651dc200720b5c0ef0e1603040378227138503be38580c100de03bc1e186f30e9e19d40f08685188603945d6816b048e00742e58b6905ea253c7a28ac883c31c2c07783c30e9e19d4037819f0456091c0f0801c848f1b1c724422b8e1603bc060806f0f62270a077c70b018201bc077816b17b200745b4906b045505ae2e4827a81df1c2c1e680c100de067c2e680ef17b200742c18ec9173609fa077c5cd0e16067c41f883b13861dec0ce82c107de01449fe86351c862294827822d012a388c2c48129229211da060c0c1071e01bc06081d91b950306037870b018226bc94c870b081a1c2c060806f127a05ac1e1874f0cea03bc49e89af1eee29c432084eb14ea081619983eb258e24ba0b5c06f01821c2c4d78a6517421c2c0608a65079a01bc0cf81e119210306037870b033e06ec06083cb040a16044448189081a0184725816b0b92131c7888457264508160dd89ef0b921fa42c185cb1d9208141238a09070e49ac4ea8801011e1d1c7ab9004848f1fa4102883b107e00242054205924e1254504816b9eee415c10240c18e161034385816b07861d3c37981bb00de067c03082470312030400e85830b96149c8c081e117d909fe04a804f00a638ba123c927018612541b9867514121b046538cc72462392c2508c4882d705ac385840c82d706ec385806f033e01840b58189018200740f0806103b206ec0c480c1003a285403081bb0312030400e8b2b159907862e585831d9214a47bb8e93012905ae49389fb092a28242e68f77140e029474640ef9c1629ca060c57521a2058c39c40a58a52160c812406f80de1c2c1e58ea9014a053c6fe80f5014b02940cf806f0e160f2c0458ea912910296037870b033e0f2c05280610182296c49e8a730d9249ac1c384fb10021ff451f87950f2e0244538857d2035030675480c1003a162c2948e4b14be03ba060c0c1132225dc816926a81df162c2948e4b0a32114c7bc40c18ae603045578c8902d232ba060c495267e2d42052c06f0e160f2c75480a5199e28b2052c06f0e160f2c0cf85cd1d52162c030892f1eee179c26e80a5129e264c655842f0afa1904226878d0f461b72052c58b1eee24bc7548e690b9a162c0308ea9125e3ddc2f384dd02d63b24294809d0b9206ec0528b4f11de2e2436480ef108207440ac91570bde) (ReplayFast.packedGroup 6 0xf141df83e5032a387c13c87bf0f920d5c4b48fb71d7a06dc005858d00c218cc5904357a7aa3edc0054279832a0f9470f83c5077e01bc4b98b290dda01bc7db8ebd036e2d042c680611b7e307459c4185832a0f94753918b083d04ce0ac81772126061400540718b92114a022c04500620efc037827914de16ec33a83571276106c005817700e24df451e813314cd106e2dd86c70df6200478a87b70bb64d4ca4d8a6686af19d41df806f14de15e42dd85030bba1f1c3c58ee30dfe1bec2cb86c70836002a13cc03104f20d5a1fac15902ee449400543578dda11443768045006201bc4a2867506ae34bc51b8191036e2234030800b00de170498a87fd0c6629fc2c68ebc86af05640bb90770015077e401800a82670c449c04045806209e40ef8031077e01141ab81330986169454783f485131724144937287eb130c2d785a507ce06440f78ea7078a0efc90d863927fa107c1ac8355248e015c1fd8f0d1aaa37fc06f8f250fd504ce099894c86af0efc0378ac5131a23b447583e7098606440f78675062a16942d89409151e163437d870916f61ffc34583f485132e643e341df83be00c413cc3c5077e486c31c8fb706b20d5c1aa800b07f642240db86c723e23a6c88c82891aa9077e0dd85c900620efc13c87bf0f8e3ac477188cb26aa0dcc4c3867503be1bea1b9c7bf0f8e3b8c4cd427980620efc0378045131a12541b98b8103bf2a3c36385cf00150116018921b06b20d547db800b07f61b1c9858d11053e339a018c3c5006201144d4806f078a295c2dd857b077e292c42e885b22ea294413c8a2708e224dc8b981df1dfe200478a85db149e514475f41df8d821b1c0ef800a88e30f140378a57077e292c2bd917514a21bb46f887bb0f921b1c0058b9b0b9e0d8e17a8a4e84f30f141df8a4b00de513452b404586c600c41df806f008a26e44d289ad0af216ec9d19175100226cc78a85dd0bb6140c27689b112363cf44da404586c600c41df827914560efc33a83e700de29bc2dd886710ca4dcc13787c70b2e1e2c77186fb0d821b1c005841b127645cc0bc83fb0089106e1df806f14de0c5433b938114d22e6c53342798dda0d8c018845100de28dc037887f10fa0f141df841b128a45cc003828704f20c0c1fd8cf2883719d41e2831503e61a1423883fb083511c60378b9b0b9e29fc320850105ea1f849c7441b80163f14508436380620efc0378363137226b40df93730f8a1dc420d44518b76114220dc3db28750d8e018834d077e01bc53793730f8a391c2dd8189078a19d4137859b0dd6483c0ed83d30e120fec8c6830305da33ca1a6c1bf18fa2cb209bc5c5121504ce9b987cb0fc61f1c77186750a061bec372938c806300c40998137078a01bc4f58579105e20b41df89df22ea27941b189bd22e64f547df834d00150d8e1e2806f13d615e41df89df08e24f3a09bc1330062106c26383c5077e2f64005852908ee22b44548aa122e60f9c481817907f6124c5cd85cf04f6036459d84210ac624642a4839103de04dc1b192dd0359124e3428b230ce6124a23bc3c517b2002c77487c91f521f1c75885c90dda3efc7c890f904de1b040ac80bd08ee0f9ca25866d0992173c9dd8549084245ca264c3fb07ce0f149199173008b41ac0ce841f1e920d5474080450a9204442f244c7806204cc1e2841b077e01bc45e8b29117e2aac8b283e722e6240c005817907ce0f1403783fb098e173c210854906b241aa263c68519a6124e6948d0d05b233f223bc673154e2e6c2e7834b1549106e0998031078a106c2bd8189203a06ec2e48ee90f8e3ac40e980a12126057c3e587e31f0a04541df83db1156229c17c80f701f60b841768861164a3ec43928b210196498428684f7050e33e220dc189037617241e283bf00de2ca45ec86ed165a002c3a68eb11dc6074c92586ff017a2cf43368b9b0b9e2ce44cf8e89167d06d69ea800a82670efc1e28031036a0fec20d847707ee19d42e48579092620d441b89c122e6240c181938113fa420434289ff1b5a360406484f705da31946da81331929124e2e493a322ea200478a85db0bba13b4a2584931f12209c4e389c52102383c93080ff1c5a47b2249c09d1392284c50c908122e511de2e4806f140a27340de86ed27421fdc3b88279073a0cbc835441b87f617240da83c5077e106c23b867526e60c0c3e393811a1a3b8c4fe86850df62e6c600441b836a0efc037841a88ef4dcc238d3d50e41114633a826e883728141b7c3db172109be9d29372836b00c413785c9078a0efc9b98bd90f8e002c7588ee3036a0fdc1fd841b06de240c33a86ff0df6166c36081d3017a51e461e868503f6188c2e7868122d217fc235441b8af60f141df8f850312407420d82f905da33cc8c68d0e883715ec7c2818905c240721b7d3730f923ea43e388cb1dc63ac455f8675103e2e6c2e786fb1ede0d2c55e41b5a6e61f1c7718eb10f8a1dc42e483c5037a3efc37690f91f221b0437f829d02b20a8c1ce832f06de0fec73791f7036909be1e2826f090219e4205c685079909be1df806f04de2e0433a8247001601bc1df8b9b16f6190433a83c507f61142137c41b037a3bd400586ed0cea207c40087471f22056413d8b9b078a0c0c03783fb04de0fdc686840b22321a048d08f2308831964384426f83fa07ec97f826f120e)) (q (ReplayFast.packedGroup 6 0x4841b985bd0bb2100449286c915be12543df85030b3627fc3e387c90b9e3ac47718d4903a61bec0ac80bd0cda3a949d589fd086310248e04401a25204821b9cedd001504860d1806513da248c1b9800b00120f9c7df93730af21b043e387c90f9607e427c8eb11f521f8c0ac89f321f2173c4ec854913e21c2420484ff0d163ec43208121089d0dce03293d513d9068e2ec870d00ca0dcc1f380090bb2067475f8f4927fa3bac8e18f891d0e06e4345843101d6027477491730f8e3ac43e78ee90f8e3ac43e287a30af610042708b4709da068c7c8946509c213142178b5888032d248ba8b5e86e7100403283e7001216f42ec819d1d7e3d249fe8eeb23863e242d5843108e6139c1b9854b0b0a10747ec93588a9703ac34585bd1cd615ac2b685dd0f8a1f1c3d18ee3226e492c500437386e627fa273c00b077e387485d447389ee13b450c44319f1202740ce8e8722e6470c08085af0b563bac89e80d328a239ac2b5858f084212e4a0886590f8245fa200c0650af220c441991730b7a3afc9fe8eeb23863e2434589ed01d627d48ba84ed13e61774a2887c5219227c21dfc5bd0bb2002c88686c9264d0dce2bc926286630ff4191895c851302f43ed907a83db199c8c6906080cb019499e412d8faa227a08ec6c102b202fe197836c80cb1ec41f38289017e0474032831d0416140c8ee87cb0fc61f443998031061e140c096868b0e1240ac37880eb2806152c27341cd8da205e41b8406589a2019408e8289017e18ac28191dd0f8e386c08a819d0ef60e4456d801d061e14a447285850ca6026c579864100ce30aa032c11d0512140c8ee87d10e661f1c7718eb1017e0f9c2de841b1fde0074360833103da0bfc075812b00ca02e208ec289017e047420f41ab841616f40d580bd298e19b437f86fb0f863dba0d5c5bd03a607342cd81590e3a1eea08ec31d07ce0472091d0f90dda1bfc05e8754823b082c28191dd0f961f8c3e887330f8e3b8c75887c50ee200c42de819d0f62512c1bc83371d020cbc08e88370f26132418785ed0d1646f481588a501d61e6c4ff411d837a43e437686ff11c60e7205fc289017e047445d87c90f961f8c3e38e1b00e22b6c00e83e71d7606741bc830f02461a2c3498709164a168c95082f51641048e7d89009164206ac591411d87ce00c43da84ea817f0a2445d87c91f521f1c7718eb10f8a140c08a83e7006216f42ec847307e61bb487c8f911fde1bfc05e80bf02b21b0433686710cde0dcc0d18391035a0dc408a819d0ef63a0412c825b024604748a784cb25421c2428f8f3f0e590dce2ec85d3105627942bc93d50d8627a44ec85cf13c64eac32084090896153c21881d685130a241b98ee90f8e386c37c841f077e100238ec6c106e110061f3820b063a00c40ce87b128960de47328e81102e0cd419b8adb0f260074368871d02f22b942008e2301520b2a1dfc20b063a0efa3c9c6070a333c8c38486650cb20b32144c37307ce00c43c987270a321ed477487c71dc6386c75885bd12d20c0c33a881f15b6232c9c0859b1ede00741449177130914660ce877b06f20cbc0de8ee90f8a1dc42bd80310dda07e428c8e05073a096c12c82d9034e309a3c9c3730f263aec3f4839112b11fa677487c71dc60e444cd81ac8f871b040ac837086e70dcc3d886f9124a15e420f820b0a311ed67908e59288d0dce75d879306e624923c9c77b07ce1c9ca56437386e624820ebc5c903ad09be2dd826e8f1f00c459a478d80623c1a3b7c06f1a3d084601882108ebb00c4628475b80624bb23a1c03105f51ce64498d6a8e4f00c491e471d80624a1238dc031201d1c560058a3480db096c036471180623c02387c03118890db6018836c86e300c41b8436b80620daa1b4c03106d10f3e01883ce87a300c41e843c780620f1a1e5c03107951afe0188d7e8d1f00c494546898ff605ea00cc019170504a62828128868f0bfc1a346778b96251a0a5d13d029514f6018853c83cf079c26c45fd80624ac22f2c03111f11786018875a8b2b165444d428580620a122ebc031241916e60188e3a8b0301bc68b455d97f61782270c5b909c1154e30186be8a4f320c83e45238b924d52198c6ed1dd21f1c75887c50ee215ec01881bd21ae3e4419880bd02b22a0a28cc03103f249d494e44eb80e2277a264c503061e04b635a86b30c7619b413a812d05a900b60168dd8898f140c27e898489270e3c4d6447788ea14244cf914301a50a26144898688e31b1c50140a787b6029a229c3fb187902ae0c880ab209206da228c10d00ae0df220dc56f02c607e21cdc3e30eee1d721aac421275507e6a098d4483bb01c44a640a7837a1bb42e981dd279e4a743e287c70e1e391c3b8835502ce0574551839b1c0a029c0fc818d0f850e4e33a83c50df63b341c9440183fe438c71143c58cea032427b905a8347068c1c94081810209d20d1c1bd03450efe37681bd0b7a3ba43e287c70ee23ac47718f9121f23fbc37f8159017a1b042ae435987de26ec732814a86af100429181d683db07b40f7856314990d5629085c10e2109e60bb827a806300c4022c06f0e1900c603783bf078a00c4022827914ae292c376857922ea29443dd81df8d821b1c0ef427984f20f141f2921b032a387c2418fb706b20d5484483fb001606b432991ad0d8e35c41228dba84f3) (ReplayFast.packedGroup 6 0xa7432b80cb0e4a0bbc16c87131f6218f456784ed00e10a360fc87c9137e2ac413ecfa90695075601883fc836b07e4561929c8353065431c908311c906360d4835f00c23fa20c5cb4513fa05761468ee881e70e4454b407b87222a42008c0111e2501c66a385de8007002c76e81b5001615bc2de80f3000607542ef87cb0fc61f1c3c5815d022a06144408071061e2a7c1e083e10de61b5c6ea8f9f031a1024558858d04fa10cc0c58ab31c1e14141d7807b08c509f60c28115156a043c0788ca0844b0c3c0c641d580063d840ae418d8f961f8c9998fb08317140c2de80c50ce609f43cd84910d161a32099c3192189000e0c6818b02662304005856f0b7a03cc2ef87d10e661f243cb80ed000640720c6c00b0ade16f407985df0f8a391c80a818b8266002c2b785bd0bbe1f1c7718185083637547f740038ab606340c585030d8e3e7c8df86e9226a18fc0014133826606d60ae800b01e615bc2de85df0f8e1f443998e1b0a0642cc030936d036d059e95f86d31c824a32099c00b01e606142b785bd0bbe1f1c7588133036a2a841f280f30a06002c2b785bd0bbe1f2c3f187c71dc63ac40c281ab1b7e2a443758a1b1f910576005856f01e605746fb816703aa113c3e38eb1107a27741e086d7268507560ae80f3001615bc2ec8df702ce075481e89ec83ab057400580f31bee0754018800b0ade03cc6fb81670f921e5c1f283fd01723bf4238864301da1ba42ad901c83ab1f1c70d8eb1107a4f5421041678f921cec3e38eb10f8a391c0dd8163031240849ba81ce82bb0fd40c2800b089e26fc6ea8884826704540c285bd109a0772079c1d5001637e4765800b026611440ea8df907261b5c1df83dd102a4dcc3e487971026154434587cb0fc622e40ae816702b215bc079895724be25e48df84fd044a3ec21dfc17f11fa32d21c9c1851dba252a0eac00b08a20e4c24181d502d20efa0eac00b214e07521dfc6d702b242243638653049e35021c9c00b03aa490400588b908a204cc36b8bc9001607546fb87c71dc63ac40dd85bd02c620c441985510d8e0e4c4ee83c10642074c37d8da7017a19b435482d105aa3774140919e83ab0efc2418133181a0f74228800b0ade06142de86d71baa116c0b485390f72386c3a487c70bba137476f859b0aa218e431a81d5216a0ff43cf94c083ab07541fd80bd0292053404591da88b706142de8a9f100a2ac21dfc45102fe04cc00581850dae375444289bf077e42d43d983c10ffa1d4c4de40f38c8603cc37443e780620ccc1ee8f3107ce1c42228c44f02650e4e0dd839281e7156c37086df21464074345830901ee03cc59986b0889f0f740188f310e22002c2b78df70f8e386c2de833307cf4e7c2f24133801606d4099844f07ce06ec36b8fb512ea120c7da8b450d8e22e4320815911a235021f3c185129a2ab40b48ff709fa0f9a227c41b03763ed486e89ec8837061476e8aac8267002c0da841b089e37dc3e48133117205640db8ebd00c216344c284c7204504ce1f286390bfa1c9c1908132889f06144a681850b7a120c2fe8abd05fe0c849c086751541106e1fa800b036a37dc3e38e1b08362b6c492441b83760f9420d442195b6277a20dc00b00623724238839323fe277a1fac00b036a061486e89c0826700c40058133036e14f48f890370ecd0f9e2418abc8737190c7b8428981d6497428686691b520b6c6c741c3880210ec7d041c18b7a16620dcc72905a9068e2ed84fd0c8a351a0c2c0572679017e0c8805e81830014008868880cb08042f981fb0c0a1b4c1b5405780ca06441f18ef928963bdc0f78b110016015c76e8f468157140ca544057830a01940c883e303de3be42d89061083e3a9c90d8e8102421144265863900ae37fc1ef8e0721e6512c77b8b1101d616ac01887431e1a0d6417f84e104b217c43cd8681015603048c988b6830b019490d8ef90b6241841f18191083e3a04090944b1dee07bc588800b21e618e402b85af1d4e44f41ef81a3067e39446fc8f470c06154c0b48185221245ec0208e1b28221f1c24390ba8347019490d8ef90b6241841f18191083e3a04090863928960f7c3a1835904be205c0db86ed07e904860c883e303de3be41ef839b1d3a45fa032d33d1dd604841c48065001204840d1841b20c21a2c22d847309c241ac2de8ee90f8e3ac426281b91df207042d281c327b23a2c7ef8e0722d20b2a0e0c4e11df2070472885a503823a7495d938b067d06e603281a30242106c00490610d16116c23984e120d615ec2e781b902b23a2c0a992e902f615042f785f722d200cc326827503f2113a0dcc0650346048420d850300124184345845b08e616f477487c71d62131403285cf00124184835855d09c20f9c0ce8e870242068c2108699080206e40e081c31ca2381c14444e1863a107a210c5f70d2e2a2c19f42898b9e15242018421004239942bd92cf1cda0a2416644c5801206741f383fb1dee3be420f913d03de3a9c8358e6503723a0419f810d02aa07442f7855325420564106864d23aa1522239cee90f8e3b8c0388b131fde492c3608b190a82173c77487c900e20bd458b445b9dd21f2c3f1800b110a213c6fc444f87222b9a20dcee90f923ea43e38ee30af625d40fc8fef2496106c4bd800b13b2173c22d44018a522b621b9c7c50eca2d92090ceeb0346))) (q (q (ReplayFast.packedGroup 6 0xe245a6429d8b7615e432180718a0601c2146c5af0b4a12cc16384b085132bbc1c489da84a3093c1284285893e2b4a13ec03318f5062e00d800f000e005c0c5427b89da140c4a04279861e03b42818c7f1eca3422137d1551cee454a03dc00300f607e62c3852903bb0654472863880f7009c1e083e1101601ea07fcbc70d76164203dc0270de60f841e0807b0006077496d80b903ee415463d803f006615448f385b724923cb40fc85510006194c3b687610b0a4a8421990c7030e137407f41f98722248a0fbc0b907c20f04099855100b607dc85492c31cc21a644a185b706ea47a495081f883ef14a4a1681f70b6e0dd447291e90b0a07e612789d683ef39b415491510a9107766068026836b190c12841ab82ee1a3c2c3833321de234c0d9836907320a148fa418d86e2029c1b641338ca61db42f5813283171d044bf41338eda3a5417e4123a142393426d40f386b619542a340a786b651ca050c4b1220212ca03dca95004f01ec05386ed0142009c0c2912904de19cc559407b80063edc05380a1004e01ec3d586ed04de4dcc3e38eb121f206f43e287711f7e1b042bc81f902b20db4197839d053a3b8c0c285bd154e048c07940a78142009c0c28abf014e06140c58aac814f061405093730f961f8c0138abf0f8e232c55084f70ce633942fe40a1814e04cc05040a78142029c013937322521f14723818d165a27ca0c6c7ab0141062e9b987c71dc649aa050c0a126e61f1c75880031826424a050c027014e06ec05087bf0f8e3b8c93587cb0fc61f14723818b13d904ce0d080030a621cd207fc0ed231d029e07f80a6817f05dc2c381b3032a14a427783e50c723a4c7218e9f045a46742f183710da202fa053c1330f56009c09992d3068221244238579014d04ce09983e5000616f43df87c50f8e1f2c72387a311961f8c0c689df09ee19cc9868a01036a03b44928321035506d62bc85bd203a21640c392a113fa4eb4171938083572f2c14482e513f906363df87cb0fc604cc3e28e4703173e1454c902082f317b42fa851882bb14342199045158104ce01393730f961f8c3e28e4713fe15ec0c4901d01d63e1446f83e52896000c17c80e105c203b45be8fb1130e2dd492e8ac10b42519a050cb4702ba27fa03dc1850f56271a013c07b001204cc05080270006173c1f2870902f225f45dd41798d1606ec28188bb1abe1f2c0ac87e3061e3a947d8818a826704cc0504171868a3362050c07b0006173c0c280a1155a1efc1c486c90f8e27040bc8d48814305c4050800282e301ec01380030b9e06144ec912915620f0c4df4133919e009a03dc00300f6225c00185290b0e09e40bb85cf12aa1b3c75280bf8d1e0f947bc863903663a4c31b876b087901ee05f807b004e17f4099857b03121c7a099c0270a0622ec27587c50fa21f2c05c8e470f461ccc3f18fc901da3cdc345813314024e244fe407b830a009c08a89c103ba2a8411d807a82bf00c494d40bf8062176401381150006276437681bd0b9e16f41f2944b1a2e140c45d8d1b0f8a1f1c28e87711d623b8c87c8f911fde1bfc05e81590d8219b49dd827b06da0cbc19b839d13c2028e1778d20804f15e405f93cf0f921f1c75880a3004e000c2e7815f02e2424c0bcc15907ca2eea0b8c5870b9e077c0bb8ea50a862614263843082bf000c2c38529035103fe7db8002819705dc75e40bf8146009c0c2894d030a000c441941f157a161c2de85db0c8213f43e387c90f2e3ea484c815902ee2ab43648d488147000c01380a18b0e15e40da4027831a009c00180bf014206ec00487bf0f8a391c81080eb1f0a0f4c3e587e30e121a2c05180f70315028e2a08e0f26b502860c680bf004e1efc3e48fa90f8e3ac43e28e470006173c2de80a1019626140519092819740840758e0f01c22622050cf8507a606243df87c90e7615e400180ff0196028207fcf850f7e1f1472390210f961f8c17c80f785c23ec2050c7bf0f8a391c3e38eb10006173c2de90930376074c81080a1017a057c46e88db01d6120407080f716ee218423a8509133e4e9c39286590fd60a449f540bf831a06ec01387bf0f8e3b8c75887c50f46000c2e785bd124a02fc00489ed0d922b7c0e881d30df6165c0ac80bd0cda0f943848ea5133e1a2c0c584bf140102fe00183e501fe02fc4fe40ff87ca20d441b87bf0f961f8c3e48fa90f2e1f143d180030b9e190427e81ab02f205c407f86dd140103fe23a850908ee03fc7e184d88357190441a883704f642642b085631c861b745008509219d06360c28027138225340c28389155a000c1f2818d0b0a3a9420a85410a260d7c1c88ad722822a420c6c18507122ab43df87c91f52000c2e785bd157a0e440518a910f7e1f1c7718eb1030a3dbc0d5881f1541032e2c28ea5082a15042898159031902fe2c28ea5082a150428986d106be2b5c1bb846108c618c49144027804e15e49e787c51c8e000c2988b2d0e41028e27e86410af20f5a013c5790006173c0c280a3004e1efc89489d9051a3efa051c5790b9e061448e8fbf1dd227640fc87c904fa2542013c6ed037a15e400185cf090216f43df89d91f7e07e413787c70d8205643368eb103a602f44cf80bf0af207e40de85bd0f7e1f1c75881d3004e1f2c3f185d30f8a0d5c3b88fbf0d861b14376826f030a38141ce81f70146) (ReplayFast.packedGroup 6 0xc400883e500ee41ac89e8f890d7901de106803100120f94384868b289601dc1e0806f0022044c06b81210b920aa437680d1157227e43c280dd16ba19041ed890d0fda349c19781590c5a42ac96381110a8d0376037803111aa1bb40de85c90bd205745b180dd16cd03461c4803100de0f041f282a90dda06f42e480090e121a2ca2580110f5a1b243fb88010ffa1ffc72387710f461edc3cb87e31eda002c0a58a170afa1904374855b00de273437681bd01a20f6c358934f03c5052e42985e902ba287443c8a2082430834018806f0295044e106803100ee01bc95280d7841a00c403b83c100de009c0ef81f681a319b40378011139a285c36e867302aa288450e8c1b001501de106803100120f04037801107ca486c31c944b0e122fec31a81a90242161c08980d701b603442e881cb0f1e18d400880310d320a74844815300ed0a7631a91e723e20d5a089c20d006200441e0921b17f606a42c3800907ca1c2431c8635024200440188321053a42240458e6528d61044089429d8c6a476c8f88142851306ec76b912e84f3272c16a42778dde411a11dc50d2455089e23a8774844706245968a670c82075490c82e32751083646c801083ef28a453189ab289a29620efd129071226b20eac4fd275906fe1c389a682f303b40788a3282cf2e74975415f8a0a2f72086d3c3214a106207fc5831c963c5c26e932480231c2c00840cb8b06032a03cc6a71b4501c603e92ae805b01e42c94011802208ec03881d5004e00441f28e6500121c2418e83fd005a067489e906b037e3be47a48e8103de3a9c19f8e5117f60aa42d78663021a132c26985530ad608342b680ff083a002c7ac878481ff17bc3268c6104ea0b3c83282c9256500b601383e5005a2ae44c08b4d061e0f6c682402d804e00b415480ff0b920e243a58227139900b61f280090e123abc5fd92430016161c4478f7902b23a2c4a986c91db200b464540858a5213bc2c380211ef202140ba8f7482ab17240b486cd294103fe0af893081730dc40a9836a80e3004403880ff037e02e443f89b902f2059a05cc01100e203fc05c831d0b760554018820b00f61f443e587330fc615e40ef417987ca0674721820b00623a04a258e65063a05e43c989610cfa187c30b837104ea00cc711812f2239077e28184c9061e1a2c81580eb223a02f49c3415587ca0024384801100e202e48358e65061e140c34585bb00220c742bc85dd0f961f8c35a819d1df20ff40f78ea702aa043426586e51b6d06fe1f2819d1d0241ac732831d09861d0c1fe913d21e63a9c2d88155067e17bc2a9864d010a2f3a07fc0b900e21dec11183c11fba1ec42a8944707be03ac345827701fe052e0b389b881ff0dcc03d40b987ca0044038819d1d0241aca258e65063a20344a280b9127603fc018820b1c860cd40bc8793237a187c30b837104ea00cc0108e230152447207fc945225224e205cc01107ca3994a2580b912361ec41c489388173203461493d107be052c2c3893f127624e46d5800a80e300441f2831d01fe01c4a0a85fd0172077c004870904f2059e1c48a6280e303fc00883e51cca0c7475781bf00e228dc53780ed061e0f6c64983af25d6059c018820b2239059e5318e510d9236c2038c1bf01fe004403883e51d5e065418e816680e30c3c28183e500121c2434590f3017217ec6788070837f0f9407f80111cca0c741e082fd021606fc51b80ed1f5906fe00883e51cca0bf418e8eaf067215441e0863901fe512c3458503061e47743e887cb0e661f8c26486b5041a09740108845236903fe008831d126603fc48d9415053903fe4a285bb00220f9418e81951d5e0cbc07f893b037e0f6c0fb8167806202fc721800b02ce22e40ac875a83ef335498340ff87ca00440ca8e811d5e2034a258e65063a0f047aa82fd06760ce449c8021010a083413a81790f2603fc30b8b2719710756605801082bf0e244c040b9946e28a48948a2a80f7140c8ee401180f602e4a0a801102be01bc01881d5004e0a220eac15f006201bc03d80b9282a0b820afc07b01724ac203dc0110e16075403d8391004e0f94385841f140a27340af92a480f71c2c0ea839109a2004438592a500220f9420f870b00f6154402d833909a21bcc17e94150782000c0fb905502f609f40858039009501ee498807b123907560ea841f00220e440ef429d927624cca26894483bf246c4d689b9243e26920eac0110e161544184868b0722246c14e89b8805b26340768ac48023004405c836d07ca0ff40ea806f05c2009c5778afb0d923b64921815900590046385841f07ca0042016c88f001500461b682ef005a18e40ef8e370abe161c00588b5032a06dc8f88d75002240dc1b8940a85df0bbc01640718af216ec03842ef8c72081c0ef8e3700e6161c693800b0b820f6c51b8933145e01a42ed86330f91077e31c94350b1a479c20781dc805b0db401680270c72190c562898d040e03b46938c871ffa476c67d82ef1a7d00b6537893b26e61f2c3f187c91f521e5c3e38e1b0af2218c321850306321adc35a86710cde19cc3458a690e12002405f81df00161f4c37492e10c8e1a4436f802c86db07e4a0a83b30aa218e48f491e706af1e7c0db434b8de639ec1dd42fd87820f84379818a85f3158483742e58d5a3472170ca3b147a44a452342a9940a)) (q (ReplayFast.packedGroup 6 0x6404285bb0022024c2c285510d1603441c481be81270f74a258019000202140088c5502be154404983fb22be4fbc72688c90266250c2db8a3a812715440088c550175006600080850022009c1ee81552896024c3df87c50f8e1f2c3d18eb11dc61f8c00c8585258e399419c85510d1603dc0ab81610d9220bc4de89e30df649a436e866d0296279c2e780d3133d03de4ee8a9f162e3e1407b8c18839719646314019802202140498001004e0f7400c4157a1263dbc56f8a9e8033512c0af801902961efc3e38eb11dc6055c0ac92690d82151c20486c922ba13dc70041578b763dbc89640199116512c2e7807721524b0c0ab8e8f122a17bc83180191c59055e2e7855121524b0c29f8fab0d31050e8b48898812700040aa8323004e0f741fe80090aa2050c2b192c71d020e841d1815700221a1401380930e8a0b644254143804e05540008085015700441ee944b02be0c8c2a883fd01563f940e085cf0286071e1298c6c82873f1c1d2903306ee096c0a141c19fca193a055c551002202ac75086e682ab00440428155035a0e1c96841ab8b3a35420afc6850b9e222c660911922b638648aa91530c0e38940e3865f07790556042802707ba00042dd80110aa205542b684bb1a8a362c8ed87c70cea3ac477186ff0b36074c05e815f046245f40a183fb2705057e2298dae82ab004462a802701760fec66d815f02aa1a148af8d1f1d42243a0afc6531a3a093c1a888c323d502ee1ee801107fa02ac05d86e7297612bc32c8c5c81770e946c583768003021400880010176048e54a80271496289c090d44d135102ee0008085002202ec061cca5149102ee061800107ca02140088027024202ec1fe82590976057a05dc1210022021400080bb004e030c1f280090e1217641fd81230ac6161496384bb1d020e8c036815701ca13cc28f8cca824700440908085000202ec01380c307ca002438481c10246052c740837902f70e8c0ab41218022021400080bb004e030c1f2812102be16140d589dd153e290c58b415f81760024384815f02aa07040a5415f801221ec44580bb0bb2057c004887b0e1214a42e78d4d04de3934a4c835516f104860088085000202ec01383e50186002438485d907f604842b18585258e3a041d1815701ca057e279851f1f4a052a0abc5290b9e28e43c78698824302ec43d81c10296173c09081558a8242a4961949902be1a62090c12120e9052e58c838913c904862ec862d022219348558d350a8e13cc28f90571995030e0008085002206b409080bb018631541188f350b0a46b46fa4121872226a2061c0010022021401380bb00220f9400487090a8a00440d683fb23a6492409986530a8205643df8e130f8e515c55340bb92420e244b34001810a16ec0088001152a17f401382ff00f61f143e387d10f96391c3d18ee30e661f8c33a93a3135a24ec515850304463cdc60f830114d61a2c9c4919680030f940428011000201ec3e587e3017604847f2814b0ac64b1c25d8bc704b20ff41e783a10672030a0a5c0111fca0f940a583fd04b252941bb8199178e287c0bd8546829700440ee83ce82430f9400487090d1614a409085630b0a05541fe81ab05fe052a0aac01102ae0f3a090c0090242004443d8daf02aa46320a5cfb114b904860088155079d044e2e78e1881770f9400487090d1616ec008814b01761614329811301a2474c1fd81aa817700442a2801101760f3a000c3e5010a0044013812103963f940008563258e12ec19c8bc704b24b6c1d080c386c24564a3e400180223f9411780270126002443d81dd25b634646208259010e461406180c9294a33ac68e8c090002061c8a2857b25560bcc80e41dd80220f94004870907f6048c83183a103ba4a542a0947c82473f942b4819906c2151c2a190a9258651ec5e385a50d32001c93b81230779077629494a51ce20e841d1840128f9072e090802707ca0024384852902aa158c2b684bb1a8a1f1c771815725b6098468e86e50ea506ae796853b1285055e1fd83a107461b9ca3e849d18790556294801110f602ac1fd8cdb1b5e310433282a51e5e347c2e786848243009c1f280090022052c05d85850241052e62a8219043608f425d4121810a026c329802707ca002438485bb002202ec2b684bb1a8a362c3e386751d623b8c37d86ff0b36074c29186c92912255c1fd82508177004443d83270157004496d86d5187a52ec1d485cf18b502162948587035202ec2c381950b7600441f280bf001221ec384868b010a289c49b85791662351452987cb25421f8c0558a4e810b021487981f8810b009c0ab83e50e1218e429485871ef218dc02e944b032a39c473584cd010a077205dc5870a5206a405d8587032a14a42dd812107ca02fc0048fd10e121a2c13d85790bba1f1c3e58ee30fc61c0466a87528243161c0ca852900220f947bc86391ce210e409083cf27a5048631c85290b0e3de402e81951ce20f9405f80090e12479c2668e6b002221ec21c944b02ae0212089c5bb126a290406ec675062a4e0205dc1f921e6009c1ee819503f23a042c390832896055c00881ab0a5200247bc86390aa221ec7388e6512a61334042c085039202ec1d093d281af15ec2bb89b080f716ec03d40d1949228ec52e8311034501ee03d9147123501de8a9915503320de2008c20d0782) (q (ReplayFast.packedGroup 6 0x17c48d2868701a1039e41f814f10490396406814f1035035e14580d18022015c00685f1016a0a6c018822081871a049dd40bf8bfe006c145805c816b203c168805681570274201840720d10206012805f80220c0c02b405d85a6464c02bc0b50186015c05a808100be2c7402e93470155017602f80b500ae2c741c489eb0d9222f445f8009029e1d3c294858707ca18e40d48f7912e6017424a8b3d1552173c5dd815902de3b640108f811651020602f8057016a053c3a780bf25ca017c05a814f0e9e1c2c45e8eeb0d922ca47f788010f6e3db40558081071227aa05fc70b1639017e05a814f01c9015e05a80c300ae02d40a7874f0002017c8e18aaa80bf02d40a7874f0002034405f8b2900620f9406b83db15a20b6c6c24057817e02d40a7874f00022ca445e88bf01ce2aac02b80b5029e1d3c00080bf1652039c55583e300be067472188bd117e27ac7538743072206b474093fd0ef639946ff825922ca1fd430381cd0155017e45e805f0e4e3f044f540e781d6035e1ed904b0e9a3ac43b98ee31f22381408e8fee81a302fc05a814f0e9e46341f280f2817f02d40a78ebb0e9d02d606880bf14ae1d3c06b80b522da52c205ac0bf14ae02d43638a51269222ca05fc0bf01ae103451380d709da13dc27e8a5314a23cf452740bf8e9e0e3c3a794b5135247743e38f611dc6292c2dd8eb91dfe02ac36080be81af039c06b933a81cf035c52b80e580021d3a06bc0d7185a2cba06bc06f126e216c385874f061e393c1f78a4b07aa52ba068c70b0002295a05fc1770b0e3e0c78f8371031a178c72d40b5815602fc2c188b3016a4934795870b0e9e053c52984df14a102d605a870b0e9e053c49b40bf98ea2cba05ac0b5017e289c061c14f165d02fe05f81150b06172c0378529032222cc21f870b0e9e190418d832916fe368a05fc70b0e9e053ca5940bb8b960bd205ac0f5165d02ae005874f029e295202cc0b50162016408540a7832a4992049cb93029e2a12042c14f150101ee463814f10bd009e44a814f10ad00662088e4c8003009c00c80010006004404983cf1496029c5248085144e04840088085144e0f940058483243618e4393865300f646b436383db1bc9029e0138001000600440498a4b0032002c7a78b15135213f42418a4e8127004475d8019004e004400080030016292465280110906293c27e8f431fed02161f180850e4e107a042c3e3066101ee81b835f11cd01de004829d0e110066000800b0006004400c83e3033a009c42d885d126e3bac525850321762c543e88a490e66015c4d481ef0e8603ac17f812b034e22e202bc359083d0066000800b0ade000c2dd8011004e24dc5138df70f8a1f1c7238e1b003226a48368a4907ce405452540198002000c0088027126e0f94757800b00ae2924199801880af22e40ac8df722520e1c52581ad24be089452740278002002c3638df70f8e3b8c3a940198b7600440138a4b144e24dc2bc901e800316ec008800100ae0f8c0ce80190dee01dc2bc841f0e4e24dc28185dd0f9202fc83589a9061e01ec52886731c124e0452992a1149d01ee2e7939b06c501de008800100321bdc018819d07c601dc39394a503da01ec34280e5189e203a03dc019000241ac05f83e300ee1c9c00886f700ae173c9cd807b0f921f1c77193a3135a24ec17a8a668033000402b85bb0022021452485790032292c3a591751002294478a906b0bb64e6c5274085800206741f1801100ee00641e78009294a41ac73281ed05f606741f1801104b244f477b8ea7067e39446608553232600e498140818b0e13bc6144077883e000200cceeb000300440428019024600640188001010a004403b8323152a009c1f2944b0126020434280bb014e4dcc3e287c70f463b8c9d18a2b14d24c34433815d14d5029e04980d712be35142d187c70f961c2477187e30d164e8c33a81d514cd024e2dd856d0b0a35143e287c70f96391c77187e3274619d44d68223145502062e78e65289600c404080bb04260d9c201841501860ddc1bc822903323c8c06984770e1238a4407408198b638642d884410d0101de00c8a95004e00c400883e5010215b42c292c7097635143e380731dc6024c03b8685017604b42d18709231a479c073880e80ef006454a80810b0a009c039856d1a8a1f1c771809307ca4b1c00885cf025a01da049c0270b7602aa040c01900622a541f2801101021a1407b80d10126168c38480a700b50346068919281ef4634079c6670e1103468fe915e814f0d7405340c386ba03ca05dc9651aa10206042800100322a541f280270b7600442e7808101ae351403980930f8e3b8c03b80ab85fe19d49d1921914cd01de00c8a95004e00c4008807681271f541b34081a73610542898ad706ee0de486d846080ef194c03991b123fa46ca00cc08500220064061800101260c8c00c8085010201dc2b68d450f8e3b8c9d181df14b101de1f280090e1200441e780770b9e1a140d58fe5231a071c4074077838201dca4c81aa810300040498019010a00441ee80ab0ac615b42c292c71a8a1f1c3e58ee30fc600242a8868b010202ec1c48a5d22ba075205dc9ab24d626ca040c33907ba3a04a2583230022173c040817b03563f945e3814281034c5c32c81cb0d02232497785f10101024e00c80850126077c13f8a588127) (ReplayFast.packedGroup 6 0x52e0018ad48287000c4524129800604a2069c00301a504ce001900c825b000ca12412b80065002091c0031e750486001878c823b000c8704113800638b2086c003042103de00191c881e7000c73d40e7800611aa072c0030c9502fe00189e080ef000c572402f80063c8a010c0030c0d005600180208027004402b80130eba1b8c00a4013802a0c8c96d83f7002a00c4009800d005e02fc045832304da42240088057032a4dac1d0841100ed00be00a808b064609b4844801100ae0d04009819526d61044958802f01820f3c1d083dd00ef01dc0a8815324fd01de001802101a61e2200ac01100ee1a1406080150e16120c000865316163d04583407781ca0f840fc84d100ee18e2072d16d002a004402b8001083e291c54e836f15f5037e2f98600802b039406f822f0022039c3bb8015040e48044c540158c8600541fc80e501ce06dc06f80f701e6359a07bc35b1d5d039e07280df045e004462b80e7114503ce1258c3081cf08bc241865281cb005407280e7011a08bc32940e7819e08bc2db8011223247c2072c0df0186347a071c0030695037e1fd801480e708bc039401980062bb200ad2b1045e00442f08015120e003400883cf0062015c000855103f200646c586d71aa9005611780110bc200541e786530eda16347a98513011a15a486340dd9592053c518405b8022457c02b403986ee08a402d402f808a00360558011001a405c2a84019806201bc88d400d80220f3c35c801100320034229805680330ad42a883a507ee4b1c01783b707ee00441d283ab0cbe1a043108e7507f60304089801906ee3f846c58e4d14723c0c75e8ad7000e128c23e8b1e803300440188018805f0fdc1d29210801b44040189105018212b425383fb002203747848f1b0d02182400680c1090200bc6838cd71a1200e46628dbb069e034201cc35101a2342a017c0c10902004402b803901be0a4c67c8293048a00bc65e8cbf06a20342017c02f069e034410486131b2d037e66f86ad19c100e601c8d6f0d5a35b201cc2931b261ab46c8400d806200240018011079e1afc01c8031018212bc03d800c81bb00441e7865901b90036808849d001a39ea06ec3f72145035e5e98fcb1765034630a802f049a110c89d860c81932b8c48281e51bf5030e00880c28183004406080c38cea015a060c0110816015a05fc01100ae029c1818011006245740f94015814e005405380bf0182004402b80c3017a0044018805722ba3bc40648cb30fae1b9a064c03100de27e44d589f309ee16541e240c1817e0044018915d014e0bfc0f940bf817e0fec053801100ae0304061c6e705661f5c0db40bf87f6029c00880570daa004402b80a701560fec06180bf074a00c477881711951030e05383fb00221b9c02b40bf874a02fa060c0a7002902fe05f82b30182030c1528c4c81870d0c6cd40c1853e184205fc627082502ae00883ce814f0044342407b85ba01ec46380a7071220ea04ec1fd04020fbc0ce837e80f70b741c2807a81030b346a88056804b17ac8b0401f800607fc8714013802601d400681b680372d5c0a78a62801b000c00780c080070094006809d0bfe17e42f8867f0036000c326808111e223d427a86410ce6007c6f34081829e17c42fc801b0006193401285ff0cfe003404e88750ce621c471f801f8a1e1c32001c0030476027200dc00d0006006c44e870c803717c401285ff0cfe003400184030036007c90a8ded01ce03941c788f51daa21ba012c003013a2f8400fc70d001b007c000801100ae00342ff85f10d0e4694012887f122219e40648c7107f600c41e780f318ca4c1446a8221074a0d1a012c003080601bc9db80be803f0044001809d080600342ff801b0be2173c00f802501bd007e00185ff0be2007a012c6811f55007e2e780c2802b0fec07b4003802a0204012814f07e2000c03786030be21b4c04e85ff080a19fc28d80ab11d2043415b82c30e0e511c0688d151b620f5443340158102000c037809d080600347d9801525fa48d4916932b04d209ac0dc4015804a000c7d9814f0be20274866887100063ecc06b8025029e003400f801b002a03449a4825481af23cc0124081810248cc2f885ff0d0e1dbc0014081800617fc2f886811f6500960128c01119a0096001806f0c0617c436985ff004a146c7d980ab0d0202041618da6804b00944048002804b17c424085ff0cfe000c30186d3013a100c06e80d70ce648b499590cd004a48d41358dbc81bb17c42ff867f000601bc30186d3002248cc6f040d791fe3e64478400380061c32068c00d003e006c00a86c704a9000e001887f0022015c33a80d7002217fc2f88681001a006c14580dd01a20c8c1fd811c81bb17fc008801b01ae17c4340828b00ae180c369809d001a101c20291a901ba355411080311bc1037606b8407080a02748d485fd246d035e00885ff0be21a040018057001a006c06b80df0b76027420184b50a0a203406e887081af004400d800d01c617fc2f8868101ae00442ff85f10d02006c00680e300ae0fec14594868007004402b80031042002c30185f10da6003400f81210062060c46a82211eda05a43d98cbb195e1ff415286fa8243004402b80031042180c2f886d30bfe1a0499b410d813a180c20285f111d20434715411d843a02fa07bc0110daa015a079c0110bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x2e60058a0d029e26da054c2e313dd028e0188bc4813306fc5e2405b9b0e049c6d0401782ee432a009c0a3064600fc1fd801100b6004c97a82ab0536319a009cd1d0022004c14982f480270c8c00980110de602a463382b10cbe475ca41800f000e005c05b82451e5a05c404c824f028a0dc4164852902f902a64cc855080b7028c01f83fb0022016c09f8dae80b7028c191803f07f60044054805b0576369474b8d1d1a361a8469040a9807e0fec0088daf00220fec1fc803f01460c8c09882ad22be4ae406f82bb274e383c06c80d31d2e0a2c07182d50172093c68e40a381a2028c1fc801129020adc23a80a9015a2664149821101864bac16e907f094a15a42b285b307620de2061c29301922b8c25280c6815303440518011290211d41fd80e90f0e12bc25680a909ae4e9c2b0856505161c0c15982a9021902a60518011290212b41fc82b707f602a497582b50236030c086c767001503a6008803f07f6457a068c0a3007e0fe41fd801101d2457c00883fb07f200fc051948105761e1c25784ad1b4a1c242d485b100120a0c1a084811a36346466d80d11a3903a6008899901d1028e38580a300220774879810d014604cc01f83fb02e300446d7865f0562070412280070c42150400590e70ecd028e008803f07f6028c6d7411b85164ff2001c5cf274e000c80140a3826604341fd80110cbe475c0b884a90b9e0a6c122800b030634743b381590016028c22188b90d8e2674625811b1915060e086813302e2128c1fd8d1a82e3043400882310de6043432f801104aa0a1c28e81c10c42091415880b7000e0fec099823114721004005823d20262ed2099c0a7021b004401f83fb18cd03a638490a304d9032612a829d0336084406440c784aa07fc10c80b3292e04cc6fd80050ad21354666400380060162051c6e51a6500fe008803f07f20fec17f938319ea51bc0b880a2818743ec2a4403f8022043400881dd04ca03a438b91bb1caa0fe41bb84bb213a030c01f8cb3018e312201fc03f06b639e2074c01101d20436191822303060ae2074c011021a14a42e780e90022077413383f907f6081c10e81b6840f14a46a641b780220ac41fd8d1f1a3a1a6c69041339bf6066c099410d87f20434851810d00220fe41368708821b004410e80b70442077400b800704ca0fe41fd8703077204340db835b082104365e3800b07f605f408686290ecd043600883f9021a081a180ce75096d075612a83ad01d3095413680e903a90bf61718a5a85f7002c5aa42f58462319a177c1131f460052171c14f05c603d451442e387e23bac08083d507de006c68b40a58b96029216ac0b905a9060e018818285c3004c206415d83fe057215fc30b0021070e88a81c2846f1a3c03d41f589d20afa0a9c74102a5073662981cc82571b44095419f9712053c53d4125977e2f4414b8be680d70454035814f033d014e23a85cd00a50196032807a823f08dc0fa406b80d633fa026c04d003d046608c811f186a049463f411f823e50a216ec255043a4fc216cc5691eea4a0c03742d5a5f20cf488342d39a0631e462042d184d604d4195415d8c5a05720c2c14f01ea26941ea94370f023c549b989b907de160202bc33300ad03be4cb81851279025612a84b680a7014c077809480a7013402942cf887e0262015c4430c1600aa166c01100890b262518498823334246238119190905be1cf837a80df05bc00a401b806201bc164801b0597004433a800d07990b260008044815702ac1e5410194b2053c5a140e796e6053c5374019808a1c1c16480fd059608740b8810103f605ec073913d008602d409c8018859707ec1658043006a1c34161820b06250b2e38380e685931c1c47b870c82e3188c163405782e2015a148c29129190b1e1488e7c81bf0a4406f42c58522464213cc27900ad0b0e4708056851b0a3402b42bda23a015a06ac0d500ad0a1614280568317062c02b40118022015a15dc29122310ae61488d4e856f0a446b542b585224122159c29110f5054e0a980568287050c02b42b185223972157c29110210ab6148873885530a4480842538522094a152c29121c90926148824885430a44797429d8522240a14dc2911e350a4e14891fc85170a44a4c428785221faa141c29129710a06148901684ff0a44658427b85223f92043c291010d09be1488ff884db0a44333425585224282128c291222109161488f08847b0a4438d423b85224ab2118c2910f7908a614891f6844b0a448fd422385224812110c291231908761488e4c84370a448c242198522491a10ac2910fa908461488e26841f19ec02b420d858e015a105c2bd00ad082610a8056840f0a4411042018572015a0fec2c500ad07e6157805683ef0aec02b41f38562015a0f6c2ad00ad0796140805683c70a0c02b41df8416015a0eec291064d07561488286839b0b5402b41cb8cfa015a0e3c20f00ad070e165805683830a4434041bf85220f420dcc291078d06b618f805683571e7424741a99876268c02b40db81b6015a0c6c01100ae151c0c64199932a00520c6c1690015060e1ee8711273e3cc20bdc0d901cd05c6105836882d3330c61c82a31992373c2998de082bf347c66d82a11a05057633280208007000c0e140d5800603520abc00322dd05560018ac080ab000c02a415380062f520a8c0031635) (ReplayFast.packedGroup 6 0x11485880e881c70a9485880e3024d056e33a9481290631220a9c04523290516008870c818707740614141808a3472099c0452705049e0228876824b0114633411b80260c92077c1ad04e902b605f8fe08037006c10540a78a1e142c6554079814e1aac03c40a79ba61aa46d0405f98de22446d140118026017c07780a70236440468680ad002246dc15282bf0cca343c351869d1cc6144c684411b802603bc053801101c7011407140a781de004c00880452706029c2538d031086336c67a847f008a346c57c804504ba0b92077c01300220114077810d9882521468140ef808a004400980e91cea0b4a074cd1f1a060a8c62040e5a0fa3ddc39b40e3a202057a06fc0ad20510116165804481b30a3c7039120807f46bc126803e81a7034c0de8e7e81a705ac516406f82ea01ba064c385019103465388a770d9629ca064c389135d031e575895a816f02dc71e40c19f9e385c0e740ab94e6138c53a40a389e214045c4407180e23aa43d882e680e3260c038881d127a021c8b2800080e303bc2c1819d02b63ca44c880711305021e4c186ed127a06f4043899715be4f5455b8fb712ed021e49e85c9130606f405187ef129e021c4bb86c907b64c1c1a28ed8814724f44c1881d0d8e15cc290858b0dda17240388def1b7e26440ac87f710021ff42e681b30e8e1edc0308535193210244a790f9115e02f423684b309ba1444811898e810f392c26e85cb127a17246b980170d82102477f80710ffa26448e08f77195501c633985c5127a492c40087fd1e2a1d1c3d080a300e200048b2881d1c963f3404340a3927a1efc4cb4071872a492c3fe88010f4202ac2e286730dda12042c58071103a392c043817712ee0e1c4ad90f3131e19dc2bf8f40810f137499692150d8210248e0848b195611bc285899280e319cc75a90768063172c29482fd010e2d4c0188e3112ee13c47bb8b51014601c455740a38b8e0314272860f02b21e642464031810e2d4c5a7842f09d20bf42e480a31dc22d4423786731e1e15fc2be8eb3081200c2051c977169e021c2928b52810f160c2e59259125e2d443398f0f0cee15fc69e4031890248540ac8e4b0b0648c42e58529258219cc17e808700622d4a043c2fd00e22abc20684e512ed01c617e848116b608ac08040318a1e496401889771e1e31da01fc24104ae305201dc213001100c60048806800300c4493870b000224c2018c14f1235006e13383248017002c5b8400d801a14a483e801b042a028a00dc00d0a5241f42b2855f003600c41338265018100c600680c900760034021852920fa07ec2d3852f0b3e00c401f8071010e09cc22b807d096e02b400a4087818e00fe018801b00760034294907d0c5207ec29681df0db600fc1398455019e499c5ed8bfd0d562fda01fc5a70a5e167c22b807d01aa12da018c01b001a14a483e862903f614b424f803103be083c36d80e5019e499c5ed8bf90d5a2fda018c00d1cea01c200dc03f0022003413d80310076010c294907d03f6169c297859f00e2006c139845700fa005405683008037003413d8031010e19d4006827b0062006c5eb403b8a52003483e85650abe096412e825b222e11a424f80d1002209ec018803a81a314a4006907d0aca157c12e825b01810326018827b0599031e00686290a5a0854043826700e2057406f40c1819211a205cc0132161028e0088f770e19021e2b285290abe0034293821500e2192429540718a522efc092842b01a1006e006821505fe010c294907d0c5207ec296852f0abe049400d8bad094202b400a807102ba2fca01dcba9003746e45e8400d814614a42af803b010e43c400680350172094411d80c1003605a40c6801d05f9030606980c7174e0d4c5d740b9859a14b429493bf21e214a40678bb51b8d003606c855f0aca119c00680c10171036616680b98abe1594233861d21e214b429485671c421b642948bb518be02e206bc01d079229da060c567049203040b781b881a72edc1a98bfc818f0a8c5d9835317b5021e2b2855f018e119c04382011789031e132821b0aca157c9a884610282030e008832a807715942af803b1f7607dc10d8466807700342b2855f00760044162826f0c3a119c04794808077441401d81fb0b52169c29685650abe030c233821f0c3a0394324825d04de07e40fe866b0b5614b438381532579030e00681fb0a5a14a42b2855f26a2354c230813d0e2e2efca4081fd0186071c36c852917a2031c93380cf870a0b8a061c5650abe4d44230813d001a52040fe8717177e07ec6a98bd1254e031c29480c2818f0b6c5d840c3860a499a006c1fb0a5214bc2b2855f018e033c006803b220a094c162826f0c3a119c962821b012200540c080ad177e030c005809881872fbc14b80d6801b033c06380c30a22169c2b2859f0abe12e411d803508ce021c071800d0e19033e06380c30a26169c2b2859f0abe00c406984b901b2119c06780d10ed1036601880e304ce0362071c62301a22efc295865f0c920aba069c031018e030c28984a701a608941338d610249037e5f38be917a1034e06184a7007600c4063851303f614bc2b2855f08ce037c09280ad01a6005206fc26501b300fc19640d3a58a3b42068cba9052a2f42064c5110e19031e061851100221c32061c5a70aca167c2af84b10966118c23082290419)) (q (ReplayFast.packedGroup 6 0x69200cceeb002201ac00180e7249a01cc46b8b6f085e1904274819d07de4ff477981ef0d1603ac92d8bc316da0bfc181801902f609e2039d3fd249a053c535868b24b629a48b6849280d7004499e4027802e194c039821a80070044001806b014232dc0a780271956026c28191dd0fa21e0ca1b8eeb14cd01ae050806b0005009e0088027081a32da050c0f50005009e00180cf0006053c01381051361018e1c68016804f0e3c001c011000632ac0138a0701ae0b8465b40278022000c655814514e202845c38063158e493401380a3171614a42e5822b16b62daa051c01114e214840508b87028a000c6558063158e4934013846f0baa2b6c3d781d70145018e0088a7101422e1c0018cab028a23bc031802701fe2e2c5958b6b07122d3c37a83330e1e0fac2a882c9039202fc98f812a81ff00440508b8714e2018c01381890376000c655814511de15d44e78b4f02120ccc07f93c707a60b243878551263e0724079821d1fda0e44104806115fa0dac0d692dc8213004453894c316d503fe00881bb0aea273c5a783eb0e2102860088a710b92000c65581450b9a145407f8cb70376044c5c5857502c604244e78409169e048425980a1017a036c144834d07a61c445b5412182c6172423a802701f60782089c01101fe32dc53881450b062cac5b5811316760482089c011028a0e245a780031956160c29485cd11de1bcc7c081510666044c1f58e7106fd042600880ff196e29c40dd85c902c63b0429b40ff8022000c655814514e23b845c5810922ca2daa051ceeb16d5000e00880a3158e29c406b8a0707122d3c0018b8b22ca03fa001c01101462b1c06b8a0707122d3c00180ff8f622daa001c011028a29c40518ac701ae281c1c48b4f07e62e1c5b08583167614a408a88ef033a0b0413b877b1d3e39c401780bf0005035e3f781448147004407f80d7171614a40768a710376076408a80a3202a076c5b581870aa205740bb40a3802229c42e480d7171603b40dd81450e9a1d447588ee30f52074c7cd81d1017a2e1c0ac932d0d821bf437d85970cda214401380a3217104861c48b4e81ff004453880ed140e40843a8872f01ae2e2c0a281d9022a392c26e8583226a03145c3892f021e05da06bc01101da29c42e180d7140e058c0f040d7802215cc53881bb139e1b1c5a780c71ec22daa063d0e92029026e0088127171901e62d5934c80d70e3c008814f13621fbc65b40278022067a00bc0110e1a0b7c0a7802700f201ac7258011004e005c16f814f00f2423c329806b0b9614a457f850f0f222c0415b816b037a0a7409b406b80222bf40358afe802f004416f814f00f22bf40138aff002e01ae7cc8b02802f004401382df029e031c03580110b960b7c0a7807915fa009c57f8673002e19dc07440178ce613d400b8a8f081247040d5406b80220b7c0a7895b00f2194c847806b0136085203cc01105be053c03c8ae9004e2bfc9358673100203a43d087b725823db458185cb26ae031c07f407980220b7c0a7802715fe01e42e580d702d60fcc718895a81af01e42e594672622048203cc01105be053c581807900220b7c0a79209004e3d840b58ed9261605640af8fa70f21009e7bb802680f327548b284d115e1009e008865305be053c8478afd004e0cac28a821b09d22c049268790804f004416f814f211e194c57e802705c6256c8b6851513aa086c109807909d21a941238b01049a035c92687070e060544549829507b605aa171c0110a020c3c2928db30a0e2c0216fc011147e03d420f8a248373081c0dc844504e50b760599496808b01145ff4079808a01e202fc04500bd016e022805a85b701146c44299808a0a6216ac0451ab50b4e0228d5c84f3011413c42bd808a0af213ec04504f90a160228284831701140c542d1808a355a025c04500950b3602284c08597011463d42c9808a16b20d4c04503510b160228f2c8543011415042bf808a42d205ac04501690ae60229488856f01149ff41cd808a073215ac04510710ace0228d4c855f01148d842ad808a35920e1c04503850aae0228f628553011462c42a5808a31ba151c04517c90a760228be2852f01145f54295808a3712149c04518d10a3e0228d76851701146354283808a326a13dc0451b8109ce0228d9e84df011468c426d808a373212dc0451af1095e0228bde84ab011464e4253808a3742128c0451bad093e0228c32849b01146ed4249808a31ca122c0451a4109060228d6280bb011402e423d808a336a040c045010108ee0228cac846301146e14225808a2f12111c0451745088602283ba843f01141dc421b808a374a10ac0451861084e0228da2842301146ee420f808a369a106c0451a45081e0228da0840301146bd41fd808a31020fcc045185d07de0228c8e83bb011467541cf808a30820e3c0451a0506fe0228c088373011461341b7808a327a0d9c0451919066e0228c36831b01141da4183808a36320c0c04519e905f60228c2482ef01146404175808a346a0b8c3eb20c505be1c68391135d05ae578814f147905a602282de82bf031c51f415d92a63d9c2b54127829e29fa009c01305a1043611281f881d3011468f40e3881a2b22057c58b00de172c7474099808a4e0c074948101321bcc25780af01c503a602280e921620432074c04501d239d485882d281d3) (q (ReplayFast.packedGroup 6 0x79401180490036068c0cb8045022e069c09c8170822f188c00180b90272144c0fb868304fe2152024c1bf0046188c0f281a3022e000402481e3008a061c001851304fe077417b82e90305061e0d1818683c7008c00d8196809339d4011c1bf03ca068c0f1819701d201140c3802304b609b405c81390d360a0c17982530e0e09ea011c0b9022a04e40f584890ef21c8c02481b703ee090c011404989121de43918049045e046a0f5c19b054a0aa434d82f304921c1c14941e383c6065a0f2c19704b2046a0f1c2670235068e0d1813283a3000c32081408347068ca4181a71dc205120d1c1a30c42074439b84290846001c24f84a909360ac400182ad053211241438e6305b507460e8849f29050746a4181d103460b4400041d1895207420eac6c7003907467188144834f02e40cb41a3895a520a0ccc1d1029e2a220cbc303038d06361118257088e0a8a0c3c1bf0282111c137418183aa0a820b8c1b7088e0a0a08cc149023200020b5c17705e206020aec191015d03961038213088609ca06cc1a7037d01162328045000502be0cb819881570fcc0e4403b8186046c00b82ff01b602bc001803b015619140c3868b0d2613f42bb81e7044e10b42dd91c7277a1f243368fa90ead02be7bb81448157000c01d81870b76068a053c1e709d202ac27680031eee061a043ce4b01c901f60e692cd038501de03e800280e310cc0014039843203640f19402800309e401c815d0712000404385510d9201c40f580c30c860c241099249041d01c613c8039001205ac0a2815d07120004043809907d6062c0ca821f1cca05c405783a6807309e40a28071043e07bc04c86f306661c3c2a883eb031606342d281e504123d5402b8e650ac615a401c80770216179c34c881d1c56029c7cc81f8841309e40f7870f0b4a15440a281eb0186190c1848d0b27f61d820f7c14504f20b24000807103de05ac104916516562072164c2791ec2021a13cc279071e000213cc14501ea1fbc13c42c38c7619049eb80028583162400141d383a6053c51940ad8e22154437a80ad1e6107264d9814f0391038e1c683910391004600880e282df00440b740998022026200dc0110035029e00880a681a7004406940c980220322055c011015502a600880a8810f00440434071802201c2018c01100610ace00882fc81cf004407340dd80220372080c01102010a4600882908127004404941658022059214ec0110ef90a260088b3684f3004469d4277802221ca138c011192d098e0088d2484bb004466e424d802233da123c01113a108d60089266843f004440c421d802220ea108c011171d08360088b50841300444c141f9802226420f7c011129d07ae008895a83cf004453a41e180222e520ecc01116a5075e0088a0a83a7004456541d180222e5a0e4c011141106f60088a64835700445b641a5802227ea0cfc01111ad061e0088a7882f70044539416b802224f20afc011135d0576008897682ab0044516413780222aea096c011155d04ae00889c2824f08d41388016801b14a4006873682471b34106408d811a000a090c4650005044e0088a6b029e2dba084c19d1fa102460488002820b3ddc00140ff9e9238c400c40b1886614342c6808d15ea5314231859f0b4e16ac30d81228107143421981550b0a020c8214055a4ee254c38180550162133a010c055025a14b420b802081d707141f48333043d028e7bb801880f3427c00140538022103201dc011000600ec2e685cb04c629ca01dc011003201e402989af032a28b400180a3007629cc3398f9914ee38bc00880a3087610b4294893d0a0219044358d1501da1adc3ee87e71c8e1e548258add14ca01841f582b305b100ee0088003127a14043208019145a21ac0768d15005f11d4283858b0176065400c80eb005e3a0408893171f7900be0088475032a2fc46d98ca31ef24da40ae90b1075e0b7402c843b005e072c06a803b00b903ae0088653065636ca051c011170a24f2029c011000624f42808a2d0342019c5118a7500a60044001864114e619cc7cc8a77014a303c9658c1080f3004400c8df2804f13a421786410afa1b7449486930f4e1e8c7d487dd08962e7c204866d058500660088003028a009c00c864100f229d427485250d2601c492d8a7327fa3b841609163062e009467686d31bd101e60088027003201e44d7814500064934038850100ce028c0298a7281771c1c38281e6814700440138019000601c42808d1500f226bc0a286410ce63e6435b8a7701761f8203cc0a30289006600c8027028a000c03c80eb002200742b885210b921bb46f786c722ca36fc0ac81650fee20047cc86410f6e28247dc85350b9a1554204877b20d6075c160833708da12c425992a30bae11fc12e821081d7051403c801d06ca006203cc1450b060fbc0ce807880a7141c02981f8804f0514051814f071e0fbc00c81450006190407580010a020c6c5fa89b30582081c10d877f004d03ae0ce814f249a07bc4da8b0d01d610bc274830d1785034632084e90435028e1f7819d0b1601e603c93fc8143077c13a407983de01e40f5409b8022000c365801d01a10066008800300d600647758d4b01ce026c3f789fb072e01ca04dc0111dd601ac073814f0fde124a039c0670a02190418786b50fce1f8439e87950f2e18cc1ff8dc70b96) (ReplayFast.packedGroup 6 0x18417c40538b16155c00e403180620752017c1950b16008401986531ad2000402992fb0c32185c30d80e924623ef40174053829e167c2948e39052e2a3c11a40338866142c84d8fd08043162c0ca800b0032008401992a11fa2007471c86c7052d00ce00c800b032a008434b8e450ca6044498b8d6924623ef40748001005f007433980f0804300442c582a31fa21214383800304360a5428084f507b600048b680dc8023190c0c6400b8032053c0058021005e00cc09b850f0032053c38785a51c9608140088e3103021c52019c053001500be010802702260fac2a887111fc23cc2010c027029e00cc01080d103b10086019802f0016008402b817f0dae015415f801c80ab053c02b823503761724054818905f6058c0608ec7017a018402c801b00a90166336867310a2083202bc0090a1e01ec0a880830cee15fc0c38f4d0005015605485510d2e1a5403d85c9029e05fc17d86d702c63b1c5e48cd100c2091c05f8143288a188c0774033805e0b84005402f80f6002c00c8027029e074c09b812d0aa21a5434b802f016245b498c809b01b900be0a7812d071204aa005c019029e0004019802f0016015409b812d0256058411d800907d605fc464905504fa0b2c2e5858302163df4025405580f6000402b80550aa2008202bc14f0152283c52181050419015600080ed003201b41c48495044a05dc00e81c90b060152010c14f02020e240d2400b805e00cc0008019029e06542c58021026e0404076806d001600242e5926d254238bc5a5800300b219040db4021805e00cc02b8001061e03b40dd858b032a01ec00c814f07d6002404c855103161a2c01080730006142c9508fd1003a1b5c11a80f109f62fda039c1bb0afa190491087dd0fc2391c3cb81db0ab646fc37480310039008601080030c8205aa02bc58b00f6000400c814f04c604b41f58009013215440c5868b0d2e015c06e85cd0a0e008400192430a02190438a8b4b0435015e935935f201100be01980010032053c017813706663d8409583eb0aa20aac345925900e6000a017c0571ec2015c00080ed006617240a7819f061e00bc0d580c509f619cc89a872b20e200c4138402f8b16065400085cd0a0e11d405d837d1c8623ec09482c3000614040174057806600040a78057034a283c52181050355015e00c800101da06ec1998205013a031406b815b00ae0564546873f1c8e2eaa06bc001002e030c1838c7f02ce30fa04ec1c91486000c1f582ab24b101b60dd933f12e2153480c40338032043c0a7824d02ed0066013803300323bac0894019804e053c01980190422051407f83f3000101960018e31000100660138033029e01940f081450b9a035c00c851126ba075c3d8818280cb009c019814501ae2d840a5811313b20062019c033028a14a42c18109003100ce0a28033033a027400c858908663b949958109297e186c29680bf20c100ce07080d70066401c0a28065249a067411b801907de1dec2c4843303e201b4a5f81070b7204745704033828a035c07080650066422c8354065833a162c4dd8ebd1f6e07a40b9806502ad03860a280190b4a496206bc14501ae03840ce814f00324a842c4801d046a05fc36b810902ca2ee2070c14f004e076406b80d18712075a013c027028902b600185170001009e01380ad01fe0342056c027015a247c00140ad804e02b4068ce09000102b601385c7015a145c237869309c619cc93d8e110f4a1e8c184878b0fba005c24586af011e20a2056c517004e120425e814f01f6138c11581370aa209741f580252522378c17682f31b2a3f846be4027815a009c8b680010a4a0412013c0ad014602b434984bd029e009c09580e1026e459400e89d9000613a429280010a2a03448b1825081c302b47bb84bd0aa202b400191630a4a000428a80d0804f02b47bb80030a4a009c00040ad815a03c400080ff01ba0b840e48adb1d8a0382078c6c70ae6053c07880dd267e3bb4063820d03923d840d540f1829e1fbc0e49165030e1ec40d540ad8d2612f40a7801d0a52172c056800109e203c4079819d056e38bc0d5842d206a4fca079c4bd003a02b40008525000613c42e585290d2609dc0a7810f01ba4f140a393f30c8606ac00b83eb0ff20b3407994671ff6061a056c277029e03fc06e82e10392061c59581ab0aa20fac01280ac8117022c000418d8586005a0c3c14f05120722018c5cb029e2a3c36480308307459408941819f32000a0b8c511000505ae0008501061e03b42be85cd0a0e11d49f8868b24421f743f38e470f2a1cc40ed91350ab202f485f844a804310cc28585891c1e4e2493b83af0d2a1a5c0104147861e1a4c4e9413f828e000209cc28b04820a7c1394085810a0842098c50b000504967bb85831a6a4bea08bc58d000502e613a81b5002d012669b8d390d3e3422011c25504a20bdc100401b8036008c14081328037065c05c8049032e006c880824501d204fc34e8174809309140cb80b90036065c098816a8047068c00d81970522011200dc1a70036008c0d18117008a0124a4141178036008c32f829a8093197c0d184a30a26000c0c68180803707f400d82b88047049400dc1e50346065c00d81a70046011416a8267002d008e26e819705fe080c011866d00360a9c3b187df03ca0aa409c819b05ee1aca00dc197037e)))) (q (q (ReplayFast.packedGroup 6 0xa6c081803c80031c1c38280470c8200cc0a285cd0096000423a90030966159421c86210092305c0e1805f0011012e05a8095004900060a280d1008e00cc000805b09d2042c1c78018800305142e680330096070c00484b308f20002025c1cb028a173438280330096037c000c00123ca02ea025c0470066126c024852900f600dc903813e80930eb46774047820a0512019c0b1008e00cc078801a806702c433a803301d2185c15d8c16808f011c0584033816200cc023c0a5003500ce05883030cea00cc02384ad0c8236e2023c0b106060394019c03300aa012409040338162046c019404385820182012c0250969010631682690ca100f60a9813908860aba017c43b0132135a012c009039900160128005028a02b40988171001a0e3c016c1c91c120062014c693021500960a2800500b2449a00fceeb003900160a28009003e0014142804f0ce603a43108427007a01f2002c025003e00a4283804f0ce603a4310867f239a4b240f68427006e00b43208041006e001c002802f00ce042406b8d2d1eea11ea017c17d049e08541758261039d00b600b86510c8a01a410a4029804a007c013c5250215009600f8409015602a4027810b085e1a4c70a401f89ba0024204801f015602a40128427010600f401b80410b96160c0d482ff0136005c32280270ce6380499840278c8a0214706869301ba07d40d781c8804b0024310861b01d219cc04280270136005c0128645284d009e0e680810d4602747f08126803f002400f802708b200dc81384270b96188431280e90ce600a40e480c10706011c028823d0282047c0ee402992aa0b140264027803e02fc18d82d3004e03a43398277039238cc0c880d7116201cc8f18d8302ae012a013c2d30c42197433f84270106196c0028007007a010429485cb0b66012c99691230d8206bc0e281c9003a1714330401f80120a1405e8009093e128402e82850a0e1204067801f071e00ba00fc34103fe162c0168f0d01da007c00a804b02ba027c135825f021e06dc0fb819b036646ac0148759019900260138009019100be2928018801b013c704810a8013051401780270c52010c736800d012e01ec3208217093e128424b80d51ebe013436480d10b9a00242d9806f032604946a0406f83f601bc07b80b70096099405a40d58c8218a48548c170281025e082802f804e39b43148043084e05140489126804f009c83e802f0e320512044c3ed003900be0ef802e801f003c04b402783be009c017c0ef002d009e0a280270c52010c0ef80d1020a01ec04481931119009e0888629008603f40ef814501fe044c0b88027000600bc0ef8017045a07ec997890901aa00541058e52822718a4021834900f504462e68144814f02ac0a2400b8016029a01dc00b007500ae005802a821f002c0bc410d801633b2066c00b0199042e00581e68213002c0af410780160552081c62103810406160858300f503fe8a6810481fb045c2c3807a8193002c06482b280b7054c73a805a81e711d47e981cb096600dc03d40c5858201c406240f180aa00ca018c017017a00c2073c5e702ea14041604027804e000a070c6510c5e18b480140dba29a305c15d809a809312ac024404f801605ea026c00b0565012606d81448067005c018c0330062013c040804d073608bc3ec92f30092472c68786ab1a85013e184803119e60384674839b045e0bac3af8d0e809b00c40708c05180e0b5c60140358aa20072018c031037e00ce070823f03b900c601880e1006624b46744033847208cc66b403181c200cc0188bbd04722f02019c22f073645340194031845e0e6c086803526a21874018804f01da01349798118809f0e6c11782cf009e039a018c39b26a208bc08680350062046402680ed01df002c0b740ed82da063c0d840e7a2161942070c39b1b3a0e6c318822f0612335c12591f1180d015e038805700c1036e16081710bcd03661c58016815f170483c400181560002010d48301d1007600581bd071e008400e80f5015d0086010806b0fde039a06bc037008206ba050c09b01410006058800081a302ac10b40af801606f204bc097015d031e038806c818b000c7398060818701c426b40c1822a51fa044c115011102fe08a8d30817b04540614001829a000205dc1490001015e02b800080ab0154000408d811a0002058c0db000102ae28a80008153143c00040a58276000204ec13d0001026e0d680008133040c000409781fa000203ac075000101fe03f8000811f04d40004089887e025a041c43f084501ee21f842880e710fc212400388d2000a036c46100050186231800280b3115c00140578a1a000a02ac08f0005014e04480028067117c001403188ba000a017c4370005009e21a8002804306940a789ac803b366409b401983ae053c4da4011843a053c411400b828a002c00c8027029e00440e9801d03ae00c41708032803b002c00c802703a60f6c0a793c716560782008c02f0022002c010801d0b96160c725805324b224bc28786c10002029476c80d90155008600c814f0041014e2e58583215a49644978d12805f00440058019029e00bc00e8021a2ca1b1c0104033818e0002017c5cb24b20742010c12b018e0a740004011801606542c58011004200cc001857d005e0a8c7bc842d00623fbc400879500a64c640008501089a) (ReplayFast.packedGroup 5 0x4c405480050c820c3c91886b70d821f7c7718efe8017001c08486730016042c014930d01f603bc1c487a31c22005c02687dd06064d9400c400f8262179c2d080c2800f00ec01c800703420004007809b00b2005a007c03b061a071a003c03d00d600ec0008049009603d40278ddf000e326403f80750116005400b816d07020132003c0070322003a00cc0550141004603881310065002609880788003033c01880010012051407a80cb1e1a1fbc38a8e091f32074c048813100a100260048001070a006c0264009800205143f79281009d000e310865d007e01e2000c38f0022007431d81450072190432182c1002e00240168089003200ac000813100e2000c03b805305dd00b61c78184803b0e3c18d8037007a19cc35b87df1dc600b400c926b009a0074004402d871e0c6c5fa803c80030004016400d8002003202cc00101c50086000802080a30004062404f80020372025c001012501260008276808f0004a22404580024b22020c001025d00fe00091cc807b00040e4403b8002013a01cc001290604ca01bc001007213ec01b87cd09ba140c02780930636039c2d285b50d8e19840114039800213ec01b87cd009a1b5c09140378002137428184fb1c96024a004cdcb0211000600080470a0200240ba4033858201b200ec0eb003900be1ca80d28057062c00e4027872a477a012ca5f0039008e387801c80373d8400e40198de60072004c14502e200042838027000203d429280a303a50006053804700020094004861701b5002601280090002011c00c8029021600ec274809b05763694128401980120004023801b09fa13a40cc80d1014600640e983d9031203e404d80d8803700940048001008e00ac04d82bb00363694047825f004500ae00b8645043500960008025002e0e3401d40258266026a004c001008e00cc004802504d6038430b861b096900960048001008e00cc01584b50c360092015c0090002011c30b802581c2006c04d4009828a00042e6803308ea12cc4288621001200bc043924f058e026c00b91e7007d002601b81010bcd000600080a3028900060198047000200f4015813f001200e400e4009804a072c37990a30012010414681f30441002601281cb21460024020c0b90c5a305a01cc39500720af400481b9008a0c340b48d9d020e0f6c147402b806600f401281cb0002011c02481c300120a343f282210e120074020804b020e0f6c0728293052a08c4015827a8097002418680e4809300cc01e81450176173402380330166392c07991e4807b00cc023801b007a12d40e6804b209e18a42e7807a807b00f40e182290c82017a01ec65f1cea)) (q (ReplayFast.packedGroup 3 0x496c005808d224d003e002800f058204c403885e70b3e16947bc80230191003e00380050ce6007c08380090d1613d47cc93ad1b8e1f9c29485831c961cc401280a913ee0422002c007000a371c2b985bf0a42002433986ed021a3e6477f80af05821fdc204801502161a540988071001e031c02180270026010402380b4802b001c6ac891300ca3d240174005800e002434585cb000a042c006925b00c9002600393fd006a041c004810b08de00542e5800d123e019200ac0070b8a19cc6e3810d0a4225aa004c035000a001c2e2867327fa041c01a8dc7021a14847cc896b08da0022002c0070ce600842e28e4b09ba) (q (ReplayFast.packedGroup 2 0x343c349800a8007001c0068045028a13d427184dd0016000c007400b800a002c07a81d2801f0b0402b801100aa3a5a006c005000e19cc1868d0d0013001401c80090136018a005c005000200e400582b50136107a005c007000a0f4c671808880130004002c145000e00243458005003e041c007810b001a) (ReplayFast.packedGroup 1 0x28001000a0024001830d028a001c0548d08800f001c002867300120c3468680451b4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32700 : (runProg 6 (evenMask 217) (s32700,get4 s32700 0) p32700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u107 (R u91 Z3044 91) 107) 127)
  have good : Claims4 f s32700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5005,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6739 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2517 113)⟩,⟨⟨Z179,Z4204,Z179,Z179⟩,⟨Z1077,(R Z5165 u78 78),Z1077,Z1077⟩,⟨Z1943,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1943,Z1943⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z331,Z4572,Z331,Z331⟩,⟨(R u23 Z1204 23),Z5375,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u56 Z2068 56),(R (R Z7330 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z509,Z4833,Z509,Z509⟩,⟨(R u28 Z1424 28),Z5727,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7574,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5037,Z934,Z934⟩,⟨Z1775,(R Z6797 u30 30),Z1775,Z1775⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z1982,(R Z7143 u30 30),Z1982,Z1982⟩,(R u56 Z2846 56)⟩,⟨⟨Z365,Z4736,Z365,Z365⟩,⟨Z1241,Z5455,Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3351⟩,⟨⟨Z565,Z4878,Z565,Z565⟩,⟨Z1494,Z5838,Z1494,Z1494⟩,⟨(R u109 Z2315 109),(R Z7654 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z998 28),(R Z5079 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1841,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1841,Z1841⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z258,Z4425,Z258,Z258⟩,⟨Z1136,Z5261,Z1136,Z1136⟩,⟨Z2018,Z7227,Z2018,Z2018⟩,Z2946⟩,⟨⟨Z398,(R Z4761 u78 78),Z398,Z398⟩,⟨Z1307,Z5494,Z1307,Z1307⟩,⟨Z2202,(R (R Z7390 u16 16) u80 80),Z2202,Z2202⟩,Z3452⟩,⟨⟨(R u109 Z657 109),Z4926,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1547,(R (R Z6246 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7769 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4140 u78 78),Z141,Z141⟩,⟨Z1022,(R Z5121 u78 78),Z1022,Z1022⟩,⟨Z1884,Z6971,Z1884,Z1884⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z295 u78 78),Z4528,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1156 23),Z5320,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2051,(R (R Z7302 u16 16) u80 80),Z2051,Z2051⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z471,Z4792,Z471,Z471⟩,⟨Z1350,Z5626,Z1350,Z1350⟩,⟨(R u107 Z2228 107),Z7440,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3521⟩,⟨⟨(R Z749 u16 16),Z4956,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1602 127),(R Z6578 u30 30),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7792 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z5013,Z907,Z907⟩,⟨Z1731,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1731,Z1731⟩,Z2522⟩,⟨⟨Z183,Z4216,Z183,Z183⟩,⟨(R Z1090 u87 87),(R Z5173 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1962,(R (R Z7065 u16 16) u80 80),Z1962,Z1962⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z344,Z4604,Z344,Z344⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5391,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2079,(R (R Z7337 u16 16) u80 80),Z2079,Z2079⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u43 Z519 43),Z4852,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5754,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2273 107),(R Z7600 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),(R Z5060 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1781,Z6823,Z1781,Z1781⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z5216,Z1122,Z1122⟩,⟨Z1986,(R (R Z7173 u16 16) u80 80),Z1986,Z1986⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z377 u16 16),Z4742,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5459,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7373 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3392⟩,⟨⟨(R Z587 u16 16),(R Z4906 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1500,(R Z6066 u30 30),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z7661,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4091,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R Z5089 u78 78),Z1002,Z1002⟩,⟨Z1856,(R (R Z6928 u16 16) u80 80),Z1856,Z1856⟩,Z2664⟩,⟨⟨Z267,Z4432,Z267,Z267⟩,⟨Z1141,Z5269,Z1141,Z1141⟩,⟨Z2029,(R Z7261 u30 30),Z2029,Z2029⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z403 u80 80),Z4769,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,Z5601,Z1315,Z1315⟩,⟨Z2206,Z7399,Z2206,Z2206⟩,Z3458⟩,⟨⟨(R u109 Z664 109),Z4930,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1567 u126 126),(R (R Z6265 u16 16) u80 80),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7774 u30 30),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3760⟩⟩,⟨⟨⟨Z160,(R Z4149 u78 78),Z160,Z160⟩,⟨Z1031,(R Z5140 u78 78),Z1031,Z1031⟩,⟨Z1888,(R Z7001 u30 30),Z1888,Z1888⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z299 u78 78),Z4532,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1160 23),Z5342,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2055 56),(R (R Z7308 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z478,Z4802,Z478,Z478⟩,⟨(R Z1354 u92 92),Z5638,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7457 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3560⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4960,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u91 Z1610 91),(R Z6590 u30 30),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2505 49),Z7835,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5021,Z923,Z923⟩,⟨Z1755,(R (R Z6775 u16 16) u80 80),Z1755,Z1755⟩,(R u49 Z2529 49)⟩,⟨⟨Z187,Z4261,Z187,Z187⟩,⟨Z1095,Z5197,Z1095,Z1095⟩,⟨Z1967,(R Z7109 u30 30),Z1967,Z1967⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R Z351 u87 87),Z4632,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1214 56),Z5403,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2086,(R (R Z7341 u16 16) u80 80),Z2086,Z2086⟩,Z3321⟩,⟨⟨(R u107 Z545 107),Z4860,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5762,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u45 Z2299 45),Z7612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5065 u78 78),Z990,Z990⟩,⟨(R u43 Z1792 43),(R Z6851 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z231 65),Z4332,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,Z5238,Z1128,Z1128⟩,⟨Z1990,(R (R Z7182 u16 16) u80 80),Z1990,Z1990⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z382,Z4746,Z382,Z382⟩,⟨(R Z1278 u27 27),Z5467,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2155,(R (R Z7379 u16 16) u80 80),Z2155,Z2155⟩,Z3397⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4912 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1509,Z6162,Z1509,Z1509⟩,⟨(R u109 Z2327 109),Z7665,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1006 28),(R Z5094 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1867,Z6935,Z1867,Z1867⟩,(R Z2677 u120 120)⟩,⟨⟨Z276,Z4447,Z276,Z276⟩,⟨Z1145,Z5279,Z1145,Z1145⟩,⟨Z2038,Z7288,Z2038,Z2038⟩,Z2992⟩,⟨⟨(R u65 Z437 65),Z4775,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1322 28),Z5609,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2217 43),(R Z7414 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3464⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4939,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6458 u30 30),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7779 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3764⟩⟩,⟨⟨⟨Z166,(R Z4156 u78 78),Z166,Z166⟩,⟨Z1038,(R Z5148 u78 78),Z1038,Z1038⟩,⟨(R u45 Z1904 45),(R Z7005 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨(R u23 Z310 23),Z4556,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1164 23),Z5363,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2059 56),(R (R Z7317 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z495,Z4807,Z495,Z495⟩,⟨(R Z1359 u92 92),Z5711,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2244 43),Z7481,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3589⟩,⟨⟨(R Z776 u111 111),Z4982,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1625,Z6654,Z1625,Z1625⟩,(R u113 Z2509 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z5029,Z930,Z930⟩,⟨Z1770,(R Z6784 u30 30),Z1770,Z1770⟩,(R u113 Z2550 113)⟩,⟨⟨Z191,Z4280,Z191,Z191⟩,⟨Z1101,Z5201,Z1101,Z1101⟩,⟨Z1972,(R Z7137 u30 30),Z1972,Z1972⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z356,Z4676,Z356,Z356⟩,⟨(R u56 Z1220 56),Z5435,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2098 u120 120),(R (R (R Z7363 u16 16) u30 30) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3326⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4868,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1489 u30 30),Z5774,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2310 45),Z7628,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4081,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z994 28),(R Z5073 u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u107 Z1827 107),(R Z6908 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2626 u123 123)⟩,⟨⟨(R u65 Z239 65),Z4344,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1132,Z5242,Z1132,Z1132⟩,⟨Z1994,(R Z7193 u30 30),Z1994,Z1994⟩,(R u49 Z2902 49)⟩,⟨⟨Z389,(R Z4755 u78 78),Z389,Z389⟩,⟨(R u91 Z1292 91),Z5476,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2178,(R (R Z7385 u16 16) u80 80),Z2178,Z2178⟩,Z3433⟩,⟨⟨Z618,(R Z4916 u78 78),Z618,Z618⟩,⟨Z1515,Z6226,Z1515,Z1515⟩,⟨(R u45 Z2331 45),Z7678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4128 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,(R Z5116 u78 78),Z1016,Z1016⟩,⟨Z1879,(R Z6950 u30 30),Z1879,Z1879⟩,(R u113 Z2708 113)⟩,⟨⟨Z286,Z4516,Z286,Z286⟩,⟨(R u23 Z1150 23),Z5316,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2046 u111 111),(R (R Z7296 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2996 u124 124)⟩,⟨⟨Z459,Z4788,Z459,Z459⟩,⟨Z1340,Z5617,Z1340,Z1340⟩,⟨(R u43 Z2223 43),(R Z7425 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3491⟩,⟨⟨Z724,Z4946,Z724,Z724⟩,⟨(R u23 Z1580 23),Z6485,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,(R Z7787 u30 30),Z2435,Z2435⟩,Z3774⟩⟩,⟨⟨⟨Z175,(R Z4166 u78 78),Z175,Z175⟩,⟨(R u23 Z1044 23),(R Z5152 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1925 109),(R (R Z7053 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u62 Z2754 62)⟩,⟨⟨Z318,Z4565,Z318,Z318⟩,⟨(R u23 Z1168 23),Z5367,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2064,(R (R Z7326 u16 16) u80 80),Z2064,Z2064⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z505,Z4829,Z505,Z505⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5719,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7532 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4986,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1660 128),Z6682,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2513 113),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5006,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6765 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨Z180,Z4210,Z180,Z180⟩,⟨Z1078,(R Z5166 u78 78),Z1078,Z1078⟩,⟨Z1949,(R (R Z7060 u16 16) u80 80),Z1949,Z1949⟩,(R Z2783 u120 120)⟩,⟨⟨Z333,Z4592,Z333,Z333⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5376,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2069 56),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z510 u78 78),Z4849,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1425 28),Z5732,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2269 107),Z7576,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4050 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5042,Z936,Z936⟩,⟨Z1778,Z6801,Z1778,Z1778⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z200 1),Z4296,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z5212,Z1111,Z1111⟩,⟨Z1983,Z7158,Z1983,Z1983⟩,(R u56 Z2847 56)⟩,⟨⟨Z366,Z4738,Z366,Z366⟩,⟨Z1244,Z5456,Z1244,Z1244⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3359⟩,⟨⟨(R u28 Z568 28),Z4889,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1495,(R Z5994 u30 30),Z1495,Z1495⟩,⟨(R u109 Z2316 109),(R Z7655 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R Z5080 u78 78),Z999,Z999⟩,⟨Z1849,(R (R Z6924 u16 16) u80 80),Z1849,Z1849⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z261,Z4428,Z261,Z261⟩,⟨Z1137,Z5262,Z1137,Z1137⟩,⟨Z2020,(R Z7229 u30 30),Z2020,Z2020⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R Z400 u80 80),(R Z4762 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u28 Z1309 28),Z5598,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2203,(R (R Z7392 u16 16) u80 80),Z2203,Z2203⟩,Z3454⟩,⟨⟨(R u109 Z659 109),Z4927,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1550,(R (R (R Z6257 u16 16) u30 30) u80 80),Z1550,Z1550⟩,⟨(R u45 Z2336 45),(R Z7770 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3756⟩⟩,⟨⟨⟨Z146,(R Z4145 u78 78),Z146,Z146⟩,⟨Z1025,(R Z5122 u78 78),Z1025,Z1025⟩,⟨Z1885,(R Z6973 u30 30),Z1885,Z1885⟩,(R u113 Z2719 113)⟩,⟨⟨Z296,Z4529,Z296,Z296⟩,⟨(R u23 Z1157 23),Z5321,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u56 Z2052 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z472,Z4793,Z472,Z472⟩,⟨Z1351,Z5627,Z1351,Z1351⟩,⟨(R u107 Z2230 107),(R Z7454 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3528⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨(R u91 Z1604 91),(R Z6581 u30 30),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7804,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5014,Z920,Z920⟩,⟨Z1742,(R (R Z6771 u16 16) u80 80),Z1742,Z1742⟩,(R u49 Z2525 49)⟩,⟨⟨Z184,Z4236,Z184,Z184⟩,⟨(R Z1091 u87 87),(R Z5178 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1964,(R (R Z7066 u16 16) u80 80),Z1964,Z1964⟩,Z2787⟩,⟨⟨(R Z347 u87 87),Z4624,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1209 23),Z5392,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2080,(R (R Z7338 u16 16) u80 80),Z2080,Z2080⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u43 Z525 43),Z4853,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1430 28),Z5755,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2275 107),(R Z7601 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4061,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z5062 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1782,Z6824,Z1782,Z1782⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z225 65),Z4327,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,Z5217,Z1124,Z1124⟩,⟨Z1987,(R (R Z7176 u16 16) u80 80),Z1987,Z1987⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z378 u16 16),Z4743,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5464,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7374 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3393⟩,⟨⟨Z606,(R Z4908 u78 78),Z606,Z606⟩,⟨Z1501,Z6085,Z1501,Z1501⟩,⟨(R u109 Z2324 109),Z7662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1003 28),(R Z5091 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1858,(R (R Z6930 u16 16) u80 80),Z1858,Z1858⟩,Z2670⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨Z1142,Z5270,Z1142,Z1142⟩,⟨Z2032,(R Z7263 u30 30),Z2032,Z2032⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z404 u80 80),Z4771,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1316,Z5602,Z1316,Z1316⟩,⟨(R u43 Z2210 43),(R Z7402 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3460⟩,⟨⟨(R Z665 u78 78),Z4931,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z6277 u16 16) u80 80),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 Z2356 109),(R Z7776 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3761⟩⟩,⟨⟨⟨Z161,(R Z4150 u78 78),Z161,Z161⟩,⟨Z1034,(R Z5141 u78 78),Z1034,Z1034⟩,⟨Z1889,(R Z7002 u30 30),Z1889,Z1889⟩,Z2731⟩,⟨⟨Z300,Z4534,Z300,Z300⟩,⟨(R u23 Z1161 23),Z5343,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2056,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2056,Z2056⟩,Z3105⟩,⟨⟨Z483,Z4803,Z483,Z483⟩,⟨(R Z1355 u92 92),Z5708,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z7459 u30 30),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3581⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4961,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 (R u91 Z1611 91) 127),(R Z6594 u30 30),(R u127 (R u91 Z1611 91) 127),(R u127 (R u91 Z1611 91) 127)⟩,⟨(R u113 Z2506 113),Z7844,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5022,Z924,Z924⟩,⟨Z1756,(R (R Z6777 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2530 49)⟩,⟨⟨Z188,Z4263,Z188,Z188⟩,⟨Z1096,Z5198,Z1096,Z1096⟩,⟨Z1968,Z7110,Z1968,Z1968⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z352 u87 87),Z4652,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1216 56),Z5432,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2088,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2088,Z2088⟩,Z3322⟩,⟨⟨(R u107 Z547 107),Z4861,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R Z1434 u27 27) 28),Z5763,(R u28 (R Z1434 u27 27) 28),(R u28 (R Z1434 u27 27) 28)⟩,⟨(R u45 Z2300 45),Z7613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z991 28),(R Z5066 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u107 Z1815 107),(R Z6853 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨Z1991,(R (R Z7184 u16 16) u80 80),Z1991,Z1991⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z383,(R Z4751 u78 78),Z383,Z383⟩,⟨(R u91 Z1281 91),Z5468,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2175,(R (R Z7381 u16 16) u80 80),Z2175,Z2175⟩,Z3399⟩,⟨⟨(R Z615 u92 92),(R Z4913 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1510,Z6186,Z1510,Z1510⟩,⟨(R (R u109 Z2328 109) u111 111),Z7673,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1007 28),(R Z5095 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1870,(R Z6937 u30 30),Z1870,Z1870⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z277,Z4448,Z277,Z277⟩,⟨Z1146,Z5286,Z1146,Z1146⟩,⟨Z2041,(R (R Z7293 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),Z4778,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1323 28),Z5610,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2218 43),Z7419,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3465⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4941,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1572,Z6466,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7782 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3765⟩⟩,⟨⟨⟨Z167,(R Z4158 u78 78),Z167,Z167⟩,⟨(R Z1040 u92 92),(R Z5149 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1913,(R Z7006 u30 30),Z1913,Z1913⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨(R u23 Z314 23),Z4558,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1165 23),Z5364,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2060,(R (R Z7320 u16 16) u80 80),Z2060,Z2060⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z499,Z4808,Z499,Z499⟩,⟨(R u91 Z1397 91),Z5712,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7484,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4983,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u28 Z1630 28),Z6658,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u113 Z2510 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4012,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,Z5030,Z931,Z931⟩,⟨Z1771,Z6788,Z1771,Z1771⟩,(R u113 Z2551 113)⟩,⟨⟨Z192,Z4284,Z192,Z192⟩,⟨Z1102,Z5202,Z1102,Z1102⟩,⟨Z1975,(R Z7138 u30 30),Z1975,Z1975⟩,(R u56 Z2841 56)⟩,⟨⟨Z357,(R Z4733 u78 78),Z357,Z357⟩,⟨(R u56 Z1221 56),Z5437,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2099 u120 120),(R (R (R Z7364 u16 16) u30 30) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3327⟩,⟨⟨(R u107 Z556 107),Z4870,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1490 u30 30),Z5790,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2311 45),Z7639,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5075 u78 78),Z995,Z995⟩,⟨(R u107 Z1828 107),(R (R Z6917 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628⟩,⟨⟨Z244,Z4348,Z244,Z244⟩,⟨Z1133,Z5258,Z1133,Z1133⟩,⟨Z1995,Z7200,Z1995,Z1995⟩,(R u113 Z2928 113)⟩,⟨⟨Z391,(R Z4757 u78 78),Z391,Z391⟩,⟨(R u91 Z1293 91),Z5482,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2197,(R (R Z7386 u16 16) u80 80),Z2197,Z2197⟩,Z3434⟩,⟨⟨(R u45 Z622 45),Z4921,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1516,(R (R Z6234 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7680,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R Z5117 u78 78),Z1018,Z1018⟩,⟨Z1880,Z6959,Z1880,Z1880⟩,(R u113 Z2712 113)⟩,⟨⟨Z289,Z4517,Z289,Z289⟩,⟨(R u23 Z1151 23),Z5317,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2048 u111 111),(R (R (R Z7298 u16 16) u30 30) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2997 u126 126)⟩,⟨⟨Z460,Z4789,Z460,Z460⟩,⟨Z1341,Z5619,Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z7429,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3495⟩,⟨⟨(R Z746 u16 16),Z4947,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1586 23),Z6486,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2456 u64 64),(R Z7788 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3823⟩⟩,⟨⟨⟨Z176,(R Z4168 u78 78),Z176,Z176⟩,⟨(R u23 Z1056 23),(R Z5158 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1930 109),(R (R Z7054 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2770⟩,⟨⟨(R u23 Z320 23),Z4566,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1171 23),Z5368,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u56 Z2065 56),(R (R Z7327 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4830,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5720,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2249 43),(R Z7533 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5002,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1666 128),Z6690,(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u113 Z2514 113),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,Z5007,Z905,Z905⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6766 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113)⟩,⟨⟨Z181,Z4212,Z181,Z181⟩,⟨Z1088,(R Z5167 u78 78),Z1088,Z1088⟩,⟨Z1953,(R (R Z7062 u16 16) u80 80),Z1953,Z1953⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z335,Z4596,Z335,Z335⟩,⟨(R u23 Z1206 23),Z5384,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2076,(R (R Z7335 u16 16) u80 80),Z2076,Z2076⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z511 u78 78),Z4850,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5738,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2270 107),(R Z7597 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u27 27),(R Z5057 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1779,(R Z6809 u30 30),Z1779,Z1779⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z201 1),Z4319,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨Z1984,Z7160,Z1984,Z1984⟩,(R u56 Z2850 56)⟩,⟨⟨Z369,Z4740,Z369,Z369⟩,⟨(R (R Z1249 u87 87) u120 120),Z5457,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7370 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3375⟩,⟨⟨(R u28 Z573 28),(R Z4904 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1497,Z6006,Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R Z7656 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3682⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,⟨(R u28 Z1000 28),(R Z5082 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1850,(R (R Z6925 u16 16) u80 80),Z1850,Z1850⟩,(R u56 Z2647 56)⟩,⟨⟨Z262,Z4429,Z262,Z262⟩,⟨Z1138,Z5263,Z1138,Z1138⟩,⟨Z2021,Z7236,Z2021,Z2021⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R Z401 u80 80),(R Z4763 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u28 Z1310 28),Z5599,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2204,(R (R Z7393 u16 16) u80 80),Z2204,Z2204⟩,Z3455⟩,⟨⟨(R u109 Z660 109),Z4928,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1556,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1556,Z1556⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7771 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3758⟩⟩,⟨⟨⟨Z158,(R Z4146 u78 78),Z158,Z158⟩,⟨Z1027,(R Z5138 u78 78),Z1027,Z1027⟩,⟨Z1886,Z6978,Z1886,Z1886⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z297 u78 78),Z4530,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1158 23),Z5322,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2053,(R (R Z7304 u16 16) u80 80),Z2053,Z2053⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z475,Z4794,Z475,Z475⟩,⟨Z1352,Z5632,Z1352,Z1352⟩,⟨(R u107 Z2232 107),(R Z7455 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3536⟩,⟨⟨Z761,Z4958,Z761,Z761⟩,⟨(R u127 (R u91 Z1605 91) 127),(R Z6582 u30 30),(R u127 (R u91 Z1605 91) 127),(R u127 (R u91 Z1605 91) 127)⟩,⟨(R u128 Z2478 128),Z7810,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨Z1745,(R (R Z6773 u16 16) u80 80),Z1745,Z1745⟩,(R u49 Z2526 49)⟩,⟨⟨Z185,Z4254,Z185,Z185⟩,⟨Z1093,Z5193,Z1093,Z1093⟩,⟨Z1965,(R Z7073 u30 30),Z1965,Z1965⟩,(R u56 Z2790 56)⟩,⟨⟨(R Z349 u87 87),Z4626,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5397,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2082,(R (R Z7339 u16 16) u80 80),Z2082,Z2082⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u43 Z530 43),Z4854,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5756,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2277 107),(R Z7602 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u87 87),(R Z5063 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(R Z6849 u30 30),Z1784,Z1784⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z226 65),Z4328,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,Z5236,Z1125,Z1125⟩,⟨Z1988,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1988,Z1988⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z379 u16 16),Z4744,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u120 120),Z5465,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7375 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3394⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4910 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1506,Z6086,Z1506,Z1506⟩,⟨(R u109 Z2325 109),Z7663,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1004 28),(R Z5092 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1862,Z6933,Z1862,Z1862⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z272,Z4444,Z272,Z272⟩,⟨Z1143,Z5271,Z1143,Z1143⟩,⟨Z2034,Z7270,Z2034,Z2034⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z405 u80 80),Z4773,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1317,Z5603,Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z7406,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3462⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4932,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z6286 u16 16) u80 80),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2357 109),(R Z7777 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3762⟩⟩,⟨⟨⟨Z164,(R Z4151 u78 78),Z164,Z164⟩,⟨(R Z1036 u92 92),(R Z5142 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1890,(R Z7003 u30 30),Z1890,Z1890⟩,Z2734⟩,⟨⟨(R u23 Z308 23),Z4536,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1162 23),Z5346,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u56 Z2057 56),(R (R Z7312 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z488,Z4804,Z488,Z488⟩,⟨(R Z1356 u92 92),Z5709,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2242,Z7468,Z2242,Z2242⟩,Z3585⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4980,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u127 Z1614 127),Z6605,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2507 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5023,Z926,Z926⟩,⟨Z1768,Z6779,Z1768,Z1768⟩,(R u49 Z2532 49)⟩,⟨⟨Z189,Z4274,Z189,Z189⟩,⟨Z1098,Z5199,Z1098,Z1098⟩,⟨Z1969,Z7114,Z1969,Z1969⟩,(R u127 Z2827 127)⟩,⟨⟨Z353,Z4656,Z353,Z353⟩,⟨(R u56 Z1217 56),Z5433,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2090,(R (R Z7345 u16 16) u80 80),Z2090,Z2090⟩,Z3323⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4862,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1466,Z5768,Z1466,Z1466⟩,⟨(R u45 Z2301 45),Z7619,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z5067 u78 78),Z992,Z992⟩,⟨(R u107 Z1818 107),(R (R Z6885 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),Z4336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,Z5240,Z1130,Z1130⟩,⟨Z1992,(R (R Z7186 u16 16) u80 80),Z1992,Z1992⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z385,(R Z4752 u78 78),Z385,Z385⟩,⟨(R u91 Z1283 91),Z5473,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2176,(R (R Z7383 u16 16) u80 80),Z2176,Z2176⟩,Z3412⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4914 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1513,(R Z6198 u30 30),Z1513,Z1513⟩,⟨Z2329,Z7674,Z2329,Z2329⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4124 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z5096 u78 78),Z1008,Z1008⟩,⟨Z1875,Z6942,Z1875,Z1875⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z283,Z4452,Z283,Z283⟩,⟨Z1147,Z5298,Z1147,Z1147⟩,⟨(R Z2043 u111 111),(R (R Z7294 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),Z4784,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,Z5611,Z1338,Z1338⟩,⟨(R u43 Z2220 43),Z7421,(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z3467⟩,⟨⟨(R Z696 u30 30),Z4942,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u23 Z1574 23),Z6470,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7783 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3769⟩⟩,⟨⟨⟨Z172,(R Z4160 u78 78),Z172,Z172⟩,⟨(R Z1041 u92 92),(R Z5150 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1918 109),(R Z7007 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z315,Z4560,Z315,Z315⟩,⟨(R u23 Z1166 23),Z5365,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2061 56),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3150 109)⟩,⟨⟨Z500,Z4827,Z500,Z500⟩,⟨(R u91 Z1400 91),Z5717,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u43 Z2246 43),Z7507,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4984,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6662,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2511 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5031,Z932,Z932⟩,⟨Z1772,Z6791,Z1772,Z1772⟩,(R u113 Z2552 113)⟩,⟨⟨Z193,Z4288,Z193,Z193⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨Z1979,(R Z7139 u30 30),Z1979,Z1979⟩,(R u56 Z2843 56)⟩,⟨⟨Z359,Z4734,Z359,Z359⟩,⟨Z1238,Z5438,Z1238,Z1238⟩,⟨(R Z2100 u120 120),(R (R (R Z7365 u16 16) u30 30) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3328⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4871,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1491 u30 30),Z5796,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2312 45),(R Z7652 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R Z5077 u78 78),Z996,Z996⟩,⟨Z1833,(R (R Z6919 u16 16) u80 80),Z1833,Z1833⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨Z1134,Z5259,Z1134,Z1134⟩,⟨Z1996,Z7222,Z1996,Z1996⟩,(R u113 Z2937 113)⟩,⟨⟨Z392,(R Z4758 u78 78),Z392,Z392⟩,⟨(R u91 Z1296 91),Z5483,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2200,(R (R Z7388 u16 16) u80 80),Z2200,Z2200⟩,Z3437⟩,⟨⟨(R u45 Z628 45),Z4922,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R (R Z6238 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u45 Z2333 45),Z7683,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R Z5118 u78 78),Z1019,Z1019⟩,⟨Z1882,(R Z6962 u30 30),Z1882,Z1882⟩,(R u113 Z2713 113)⟩,⟨⟨Z292,Z4519,Z292,Z292⟩,⟨(R u23 Z1152 23),Z5318,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,(R (R Z7299 u16 16) u80 80),Z2049,Z2049⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z466,Z4790,Z466,Z466⟩,⟨Z1342,Z5620,Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z7430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3496⟩,⟨⟨(R Z747 u16 16),Z4953,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1599 91),Z6487,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R Z2457 u16 16),(R Z7789 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3826⟩⟩,⟨⟨⟨Z177,(R Z4170 u78 78),Z177,Z177⟩,⟨Z1067,(R Z5159 u78 78),Z1067,Z1067⟩,⟨(R u109 Z1931 109),(R (R Z7055 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2779⟩,⟨⟨Z328,Z4567,Z328,Z328⟩,⟨(R u23 Z1173 23),Z5373,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2066 56),(R (R Z7328 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4831,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5725,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7553,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5003,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6694,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R u113 Z2515 113),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3973,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z5012,Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6767 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2521 113)⟩,⟨⟨Z182,Z4214,Z182,Z182⟩,⟨(R Z1089 u87 87),(R Z5172 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1956,(R (R Z7063 u16 16) u80 80),Z1956,Z1956⟩,(R Z2785 u126 126)⟩,⟨⟨Z341,Z4600,Z341,Z341⟩,⟨(R u23 Z1207 23),Z5385,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2077,(R (R Z7336 u16 16) u80 80),Z2077,Z2077⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z512,Z4851,Z512,Z512⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5753,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2272 107),(R Z7599 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),(R Z5058 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1780,(R Z6820 u30 30),Z1780,Z1780⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z213 1),Z4325,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1121 u30 30),Z5214,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1985,Z7161,Z1985,Z1985⟩,(R u56 Z2852 56)⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨(R (R Z1250 u87 87) u120 120),Z5458,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7372 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3378⟩,⟨⟨(R u28 Z579 28),(R Z4905 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1498,Z6034,Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R Z7658 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3683⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,⟨Z1001,(R Z5083 u78 78),Z1001,Z1001⟩,⟨Z1853,(R (R Z6926 u16 16) u80 80),Z1853,Z1853⟩,(R u60 Z2648 60)⟩,⟨⟨Z263,Z4430,Z263,Z263⟩,⟨Z1140,Z5268,Z1140,Z1140⟩,⟨Z2028,Z7244,Z2028,Z2028⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z402,Z4768,Z402,Z402⟩,⟨(R u28 Z1311 28),Z5600,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2205,(R (R Z7395 u16 16) u80 80),Z2205,Z2205⟩,Z3456⟩,⟨⟨(R u109 Z663 109),Z4929,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1566 u78 78),(R (R Z6262 u16 16) u80 80),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2338 45),(R Z7773 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3759⟩⟩,⟨⟨⟨Z159,(R Z4148 u78 78),Z159,Z159⟩,⟨Z1028,(R Z5139 u78 78),Z1028,Z1028⟩,⟨Z1887,Z6988,Z1887,Z1887⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z298 u78 78),Z4531,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1159 23),Z5341,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2054,(R (R Z7305 u16 16) u80 80),Z2054,Z2054⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z477,Z4800,Z477,Z477⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z7456 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3540⟩,⟨⟨Z764,Z4959,Z764,Z764⟩,⟨(R u127 Z1608 127),(R Z6586 u30 30),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7833,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3986,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5016,Z922,Z922⟩,⟨Z1754,(R (R Z6774 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2528 49)⟩,⟨⟨Z186,Z4256,Z186,Z186⟩,⟨(R Z1094 u87 87),Z5195,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1966,(R Z7086 u30 30),Z1966,Z1966⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z350 u87 87),Z4628,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5398,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2084,(R (R Z7340 u16 16) u80 80),Z2084,Z2084⟩,Z3317⟩,⟨⟨(R u107 Z542 107),Z4859,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5761,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R Z2294 u124 124),Z7606,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5064 u78 78),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z6850 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z227 65),Z4330,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5237,Z1127,Z1127⟩,⟨Z1989,(R (R Z7180 u16 16) u80 80),Z1989,Z1989⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z380,Z4745,Z380,Z380⟩,⟨Z1254,Z5466,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7377 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3395⟩,⟨⟨(R Z613 u80 80),(R Z4911 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1507,Z6094,Z1507,Z1507⟩,⟨(R u109 Z2326 109),Z7664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5093 u78 78),Z1005,Z1005⟩,⟨Z1863,Z6934,Z1863,Z1863⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z273,Z4445,Z273,Z273⟩,⟨Z1144,Z5278,Z1144,Z1144⟩,⟨Z2035,Z7281,Z2035,Z2035⟩,Z2982⟩,⟨⟨(R u1 Z414 1),Z4774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1321 28),Z5608,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u43 Z2216 43),Z7411,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3463⟩,⟨⟨(R Z693 u16 16),Z4937,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6401,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2360 109),(R Z7778 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨(R Z1037 u92 92),(R Z5143 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z1892 45),(R Z7004 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z309,Z4554,Z309,Z309⟩,⟨(R u23 Z1163 23),Z5347,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2058,(R (R Z7315 u16 16) u80 80),Z2058,Z2058⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z489,Z4805,Z489,Z489⟩,⟨(R Z1357 u92 92),Z5710,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2243 43),Z7469,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3587⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4981,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u127 (R u91 Z1617 91) 127),Z6638,(R u127 (R u91 Z1617 91) 127),(R u127 (R u91 Z1617 91) 127)⟩,(R u113 Z2508 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z5024,Z927,Z927⟩,⟨Z1769,Z6781,Z1769,Z1769⟩,(R u113 Z2549 113)⟩,⟨⟨Z190,Z4276,Z190,Z190⟩,⟨Z1099,Z5200,Z1099,Z1099⟩,⟨Z1970,Z7116,Z1970,Z1970⟩,(R u127 Z2830 127)⟩,⟨⟨Z354,Z4674,Z354,Z354⟩,⟨(R u56 Z1219 56),Z5434,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2093,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2093,Z2093⟩,Z3325⟩,⟨⟨(R u107 Z551 107),Z4863,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5769,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z7625,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R Z5068 u78 78),Z993,Z993⟩,⟨(R u107 Z1819 107),(R Z6892 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z237 65),Z4340,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,Z5241,Z1131,Z1131⟩,⟨Z1993,Z7190,Z1993,Z1993⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z386,(R Z4753 u78 78),Z386,Z386⟩,⟨(R u91 Z1284 91),Z5475,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2177,(R (R Z7384 u16 16) u80 80),Z2177,Z2177⟩,Z3418⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4915 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1514,Z6218,Z1514,Z1514⟩,⟨(R u45 Z2330 45),Z7676,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1009 28),(R Z5097 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1876,Z6944,Z1876,Z1876⟩,(R u49 Z2688 49)⟩,⟨⟨Z285,Z4514,Z285,Z285⟩,⟨(R u23 Z1149 23),Z5314,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2044 u111 111),(R (R Z7295 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z455,Z4786,Z455,Z455⟩,⟨Z1339,Z5612,Z1339,Z1339⟩,⟨(R u43 Z2222 43),Z7423,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3488⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4943,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1575,Z6478,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7784 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3773⟩⟩,⟨⟨⟨Z173,(R Z4164 u78 78),Z173,Z173⟩,⟨Z1042,(R Z5151 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z7027,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u23 Z317 23),Z4564,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1167 23),Z5366,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2063 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z501,Z4828,Z501,Z501⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5718,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u43 Z2247 43),(R Z7531 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4985,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 Z1655 128),Z6666,(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u113 Z2512 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z5036,Z933,Z933⟩,⟨Z1774,Z6794,Z1774,Z1774⟩,(R u113 Z2553 113)⟩,⟨⟨Z194,Z4292,Z194,Z194⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨Z1981,(R Z7140 u30 30),Z1981,Z1981⟩,(R u56 Z2844 56)⟩,⟨⟨Z363,Z4735,Z363,Z363⟩,⟨Z1239,Z5454,Z1239,Z1239⟩,⟨(R Z2101 u120 120),(R (R (R Z7366 u16 16) u30 30) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3337⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4877,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1493,Z5823,Z1493,Z1493⟩,⟨(R u109 Z2314 109),(R Z7653 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z997 28),(R Z5078 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1837,(R (R Z6920 u16 16) u80 80),Z1837,Z1837⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z249,Z4352,Z249,Z249⟩,⟨Z1135,Z5260,Z1135,Z1135⟩,⟨Z2017,Z7225,Z2017,Z2017⟩,(R Z2942 u123 123)⟩,⟨⟨Z395,(R Z4759 u78 78),Z395,Z395⟩,⟨Z1305,Z5489,Z1305,Z1305⟩,⟨Z2201,(R (R Z7389 u16 16) u80 80),Z2201,Z2201⟩,Z3451⟩,⟨⟨(R u45 Z634 45),Z4924,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1546,(R (R Z6242 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u45 Z2334 45),Z7728,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4138 u78 78),Z139,Z139⟩,⟨Z1021,(R Z5120 u78 78),Z1021,Z1021⟩,⟨Z1883,Z6967,Z1883,Z1883⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z294 u78 78),Z4524,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1153 23),Z5319,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2050,(R (R Z7301 u16 16) u80 80),Z2050,Z2050⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z470,Z4791,Z470,Z470⟩,⟨Z1343,Z5625,Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z7432,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3498⟩,⟨⟨(R Z748 u16 16),Z4955,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1601,(R Z6574 u30 30),Z1601,Z1601⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7791 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨Z178,(R Z4172 u78 78),Z178,Z178⟩,⟨Z1076,(R Z5160 u78 78),Z1076,Z1076⟩,⟨Z1939,(R (R Z7056 u16 16) u80 80),Z1939,Z1939⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z330,Z4568,Z330,Z330⟩,⟨Z1201,Z5374,Z1201,Z1201⟩,⟨Z2067,(R (R Z7329 u16 16) u80 80),Z2067,Z2067⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R Z508 u78 78),Z4832,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5726,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2251 43),(R Z7569 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5004,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6722 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2516 113),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32700 ok32700)
