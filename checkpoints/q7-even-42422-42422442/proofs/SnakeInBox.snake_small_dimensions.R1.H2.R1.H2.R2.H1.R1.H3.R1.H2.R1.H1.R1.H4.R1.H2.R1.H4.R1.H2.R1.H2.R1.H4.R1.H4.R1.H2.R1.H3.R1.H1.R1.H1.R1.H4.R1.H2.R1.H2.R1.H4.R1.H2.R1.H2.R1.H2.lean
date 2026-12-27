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
private def s30489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 1035920284480454790) (lf 1144014369366392860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 950373881993625642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257863)) (node (node (lf 92919001325703) (lf 837756396002107422) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707655931444491223180) (lf 7379535385880762466334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 1098975075229401096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449944145)) (node (node (lf 3422724115) (lf 1144024269602144328) (lf 3422724115) (lf 3422724115)) (node (lf 7986405427) (lf 7600896322462261133356) (lf 7986405427) (lf 7986405427)) (node (lf 974871) (lf 882802293517877262) (lf 974871) (lf 974871)) (lf 17114816703)) (node (node (lf 12550660251) (lf 7084387477402337886232) (lf 12550660251) (lf 12550660251)) (node (lf 4362592287) (lf 9371810782835944980538) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 7674701312056231444522) (lf 15101305045) (lf 15101305045)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 1008916274136809500) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 134154580000884) (lf 128107668906181) (lf 128107668906181)) (lf 128108608430249)) (node (node (lf 9597722763) (lf 864785697394393132) (lf 9597722763) (lf 9597722763)) (node (lf 1360147564766478350) (lf 6862963506918730334248) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 5436465225) (lf 7674485122781442850828) (lf 5436465225) (lf 5436465225)) (lf 2007157)) (node (node (lf 83418980840616371454885892) (lf 810731499300290584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362526745) (lf 6863008549512073887796) (lf 4362526745) (lf 4362526745)) (node (lf 6510288981) (lf 792723704303091732) (lf 6510288981) (lf 6510288981)) (lf 3285391)) (node (node (lf 10671546511) (lf 756691601501437980) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117047) (lf 9371864829330008408128) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 1062953977476120638) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 918841536568459288) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 7084306415907579953182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772246155) (lf 6272523563778688778248) (lf 15772246155) (lf 15772246155)) (lf 16846250155)) (node (node (lf 81000834017453136196747268) (lf 837769597188259894) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213631667) (lf 7084387486198430908456) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 8781415867995595816972) (lf 123709085573321) (lf 123709085573321)) (lf 8523800631)) (node (node (lf 3691192343) (lf 7822131139562495524888) (lf 3691192343) (lf 3691192343)) (node (lf 3959840811) (lf 7822284277342989189172) (lf 3959840811) (lf 3959840811)) (node (lf 761931) (lf 882802294994272292) (lf 761931) (lf 761931)) (lf 3391763)) (node (node (lf 352291) (lf 864783491727163420) (lf 352291) (lf 352291)) (node (lf 565315) (lf 950352988990685192) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8560226096787239862322) (lf 1990887) (lf 1990887)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 107214866432028) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 6862999530218191224862) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 792723703497785352) (lf 114912724033677) (lf 114912724033677)) (lf 130307430383788)) (node (node (lf 113810124955783) (lf 954865381221548067) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557072917) (lf 6862999537914772619308) (lf 3557072917) (lf 3557072917)) (node (lf 64327135043605) (lf 792723703900438542) (lf 64327135043605) (lf 64327135043605)) (lf 17114816747)) (node (node (lf 1677910025) (lf 7527046284777389129752) (lf 1677910025) (lf 1677910025)) (node (lf 532539) (lf 7379562420672666271798) (lf 532539) (lf 532539)) (node (lf 1728667) (lf 1044931881714122790) (lf 1728667) (lf 1728667)) (lf 3490079)) (node (node (lf 125906229469349) (lf 819754091852234780) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 1004417075643023374) (lf 117111747289221) (lf 117111747289221)) (lf 6778560549) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 927843783054671900) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 1098994318964588586) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015)) (node (node (lf 110511187370117) (lf 878307491057238046) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228210727) (lf 9371783745845017919518) (lf 4228210727) (lf 4228210727)) (node (lf 131405532717199) (lf 8560145008904202862600) (lf 131405532717199) (lf 131405532717199)) (lf 202317522337872)) (node (node (lf 12013707411) (lf 1144026468625399884) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322675) (lf 7379562415175108132908) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 1071953477867782158) (lf 1777863) (lf 1777863)) (lf 9408965512754617893054)) (node (node (lf 1946378261) (lf 7822257240352062128152) (lf 1946378261) (lf 1946378261)) (node (lf 34638576148511) (lf 9371864826031473524794) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 8707800044979138199594) (lf 794719) (lf 794719)) (lf 3277107))) (node (node (node (lf 872488965) (lf 89620398440472) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 1008918473160097820) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 1044951124778221630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108541313192)) (node (node (lf 10403045515) (lf 1144008874291871788) (lf 10403045515) (lf 10403045515)) (node (lf 12886352040) (lf 6715425583125804515368) (lf 12886352040) (lf 12886352040)) (node (lf 663631) (lf 792714907673067532) (lf 663631) (lf 663631)) (lf 7852433461)) (node (node (lf 117110136283283) (lf 900803493189877784) (lf 117110136283283) (lf 117110136283283)) (node (lf 450585) (lf 8264961099116549947444) (lf 450585) (lf 450585)) (node (lf 6510288969) (lf 801737500627714068) (lf 6510288969) (lf 6510288969)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 837756396002066460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 8265096213702441074752) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 1062957276011003972) (lf 843877) (lf 843877)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 1144021517937393688) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022219) (lf 8264898036627138740254) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162629) (lf 8559919828922833928200) (lf 59928820162629) (lf 59928820162629)) (lf 893035)) (node (node (lf 112159649513604) (lf 918841538581725238) (lf 112159649513604) (lf 112159649513604)) (node (lf 8929061901273753084066) (lf 9371783751342576058408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123159329751240) (lf 1062946278478807052) (lf 123159329751240) (lf 123159329751240)) (lf 17114783927)) (node (node (lf 10268893331) (lf 6862945483724127797272) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 7822338320538517733428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 1071953479344177188) (lf 1007691) (lf 1007691)) (lf 3375385)) (node (node (lf 1400995) (lf 1008898681950502940) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 950340894631034892) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8707800055974254477374) (lf 1925315) (lf 1925315)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 112161125400604) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 7600869293167915466782) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7674593206973476683784) (lf 130305886822541) (lf 130305886822541)) (lf 909391)) (node (node (lf 113260302033034) (lf 1144021520219095098) (lf 113260302033034) (lf 113260302033034)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 8781388847497343172622) (lf 134704738771141) (lf 134704738771141)) (lf 1144052310303654074)) (node (node (lf 10268893321) (lf 6715425574329711493144) (lf 10268893321) (lf 10268893321)) (node (lf 483357) (lf 8265006136212335362102) (lf 483357) (lf 483357)) (node (lf 9224371956932425629850) (lf 7674701309857208188966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227941)) (node (node (lf 8412526040113757855906) (lf 918833285130780700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 1062965520469164052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 900825483422728220) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877828) (lf 116012436815952) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841)) (node (node (lf 900803497552822404) (lf 954870333990141982) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600043) (lf 7822284265248361283614) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297806) (lf 8781587002582412951560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8255332403)) (node (node (lf 1220629) (lf 1008922875703066708) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 9371810775139363586092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023635) (lf 8560226076996030562318) (lf 2023635) (lf 2023635)) (lf 17047486656)) (node (node (lf 1302559) (lf 7527136356769936703512) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9371954898024021098554) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 8781695107665167712298) (lf 1843423) (lf 1843423)) (lf 3277113))) (node (node (node (lf 1409392645) (lf 774702701744513048) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 1144027563506122780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443753096) (lf 1098994320709419076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960491)) (node (node (lf 13624500363) (lf 878301994975412276) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 9371756729744811786280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 9002749775282748817420) (lf 6510223437) (lf 6510223437)) (lf 134706416615604)) (node (node (lf 117110136283269) (lf 1008889885857382424) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362412057) (lf 7527109350565335220276) (lf 4362412057) (lf 4362412057)) (node (lf 5973286937) (lf 1098975076034707476) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 15101075609) (lf 927828389891653660) (lf 15101075609) (lf 15101075609)) (node (lf 1144019871287689374) (lf 9371900862525073948744) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 942147) (lf 1071971072335528016) (lf 942147) (lf 942147)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 107213926793244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 6862963501421172195358) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827885064449117683724) (lf 6272532570977943535624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315497005)) (node (node (lf 112161729912964) (lf 954870335600754742) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 7822284270745919422504) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 7674728317161321299980) (lf 679955) (lf 679955)) (lf 1693418338862825560)) (node (node (lf 10671546515) (lf 7600815246673852039192) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 9371900851529957670964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 7674701308757696561188) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 88255274414894044227608610) (lf 837764092583575580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 950357387305697292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8707908152260916215888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 116561319460892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 6863008537417445982238) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 7674611221371986198536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696983758)) (node (node (lf 5435940877) (lf 918839888039215168) (lf 5435940877) (lf 5435940877)) (node (lf 99517749035156) (lf 7379517379178834346028) (lf 99517749035156) (lf 99517749035156)) (node (lf 9003002018649834406036) (lf 8707610878401625505806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 8264952076524132401176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434221) (lf 7822347328837284118582) (lf 434221) (lf 434221)) (node (lf 794717) (lf 8781695105466144456742) (lf 794717) (lf 794717)) (lf 3162407)) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 122607359000612) (lf 1630279) (lf 1630279)) (lf 16443547845) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1008911876090232860) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 129756533489772) (lf 110514274869385) (lf 110514274869385)) (lf 860233)) (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 7449403407) (lf 8265096195010743402526) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412365) (lf 6124958620587021942796) (lf 53331750412365) (lf 53331750412365)) (lf 16443662515)) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9371864818334892130348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 8707908115977032499214) (lf 2023623) (lf 2023623)) (lf 3195139)) (node (node (lf 10551960982613777367054) (lf 7822320290746845429784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405495) (lf 9371846814931498893376) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 936846590839750706) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 878301993096364056) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915957384) (lf 6346436652957855711262) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772262603) (lf 1098994321514725456) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 1946263557) (lf 927848737702264884) (lf 1946263557) (lf 1946263557)) (node (lf 133602945179827) (lf 7527091329569755938856) (lf 133602945179827) (lf 133602945179827)) (node (lf 663625) (lf 792727002301153292) (lf 663625) (lf 663625)) (lf 134705476960436)) (node (node (lf 954862087049461892) (lf 6641539518842936737816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056562061215858712) (lf 9371783757939645825076) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 14564368537) (lf 9003056024455457079316) (lf 14564368537) (lf 14564368537)) (lf 3440913)) (node (node (lf 15033958558) (lf 774711497837576220) (lf 15033958558) (lf 15033958558)) (node (lf 12953575601) (lf 9371900865823608832078) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 1099005864239333480) (lf 1990885) (lf 1990885)) (lf 3359055))) (node (node (node (lf 1543626759) (lf 100060054863900) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 7822194193255813709854) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8559928836122088685576) (lf 112713566560397) (lf 112713566560397)) (lf 130307833233580)) (node (node (lf 5301854223) (lf 878307492936286266) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412501) (lf 8265060171711282511912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 8707908114877520871436) (lf 1728659) (lf 1728659)) (lf 1007723)) (node (node (lf 12282159239) (lf 6641602569237720039448) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 7600896327959819272246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 9002947946860493013028) (lf 2056415) (lf 2056415)) (lf 3359007)) (node (node (lf 99517413531813) (lf 927836086473162780) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 950352989393338382) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 9003074071839315427408) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 2751668233) (lf 810737553727979550) (lf 2751668233) (lf 2751668233)) (node (lf 130304007577741) (lf 7600878300367170224158) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 936845488643768328) (lf 1695823) (lf 1695823)) (lf 139654017630414)) (node (node (lf 149538950201356) (lf 954870336271843392) (lf 149538950201356) (lf 149538950201356)) (node (lf 134152566636692) (lf 9371765739143089799212) (lf 134152566636692) (lf 134152566636692)) (node (lf 974937) (lf 8560054940210190172174) (lf 974937) (lf 974937)) (lf 14093884494345342271550)) (node (node (lf 3959660571) (lf 7527091320773662916632) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 7527136375461634375738) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1044931881982558250) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 127005875314855) (lf 918834384642424860) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 122607359049770) (lf 13490512007) (lf 13490512007)) (lf 7047274535) (lf 3506545))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 864793387331960860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 1044951123436044330) (lf 1646665) (lf 1646665)) (lf 15638257831)) (node (node (lf 110511187370119) (lf 837756396606275614) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907596) (lf 7527109338470707314718) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644899552838074382) (lf 7674647250169005228040) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315726417)) (node (node (lf 82814444134824463330082835) (lf 954875282128011340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228309031) (lf 7822257251347178405932) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038938879508502) (lf 936845489046421518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783983)) (node (node (lf 12550627475) (lf 7379535382582227583000) (lf 12550627475) (lf 12550627475)) (node (lf 8523358271) (lf 7822320309438543102010) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 7674728333653995716650) (lf 15101305037) (lf 15101305037)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 1144024264971190300) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 950367285460631602) (lf 128106595131529) (lf 128106595131529)) (lf 128108474212521)) (node (node (lf 10403029131) (lf 878307491996762156) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 7084324435803647606824) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465225) (lf 8559928838321111941132) (lf 5436465225) (lf 5436465225)) (lf 958549)) (node (node (lf 83418980840616371656237060) (lf 819738698689249304) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532535) (lf 7084369478396991160372) (lf 532535) (lf 532535)) (node (lf 5973385289) (lf 7674584206371291693076) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 12819095695) (lf 774706000279355420) (lf 12819095695) (lf 12819095695)) (node (lf 140200686117023) (lf 7822347334334842257472) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 1098982774495150142) (lf 1843421) (lf 1843421)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 927848735823216664) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 7379454321087469649950) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 792710509358055432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15772246187)) (node (node (lf 112711552835723) (lf 878304194132918326) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945163411) (lf 7379535391378320605224) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556937) (lf 882802293383659532) (lf 123709085556937) (lf 123709085556937)) (lf 17114783987)) (node (node (lf 2080563219) (lf 6346436649659320827928) (lf 2080563219) (lf 2080563219)) (node (lf 105015911276715) (lf 9371810779537410097204) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 936845490522816548) (lf 1007709) (lf 1007709)) (lf 3178773)) (node (node (lf 417827) (lf 900812289282998300) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 116010289004552) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7674728344649111994430) (lf 1892547) (lf 1892547)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 105564055535644) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 7084360459103108497438) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 7674584199774221926408) (lf 130306155323533) (lf 130306155323533)) (lf 1957999)) (node (node (lf 86871016292486) (lf 954865381221621818) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852171301) (lf 7084360466799689891884) (lf 7852171301) (lf 7852171301)) (node (lf 102762974726248130400632900) (lf 6567779558648170446862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816699)) (node (node (lf 1677893641) (lf 7822194189957278826520) (lf 1677893641) (lf 1677893641)) (node (lf 483381) (lf 7527136373262611120182) (lf 483381) (lf 483381)) (node (lf 2056395) (lf 1062946280223637542) (lf 2056395) (lf 2056395)) (lf 3522847)) (node (node (lf 99517413499013) (lf 837768490630152220) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 950352989795991572) (lf 125907840311429) (lf 125907840311429)) (lf 15906709733) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 954865381221548060) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 116010423550002) (lf 44535120437257) (lf 44535120437257)) (lf 16577781927)) (node (node (lf 110512261111941) (lf 900827138461597726) (lf 110512261111941) (lf 110512261111941)) (node (lf 2886000655) (lf 7379562407478526738462) (lf 2886000655) (lf 2886000655)) (node (lf 131405532684431) (lf 7674728314962298044424) (lf 131405532684431) (lf 131405532684431)) (lf 202317388120144)) (node (node (lf 12013723795) (lf 954876383787122766) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 1098975075632054286) (lf 2023641) (lf 2023641)) (lf 17114603713)) (node (node (lf 1946378253) (lf 8264979098121896673304) (lf 1946378253) (lf 1946378253)) (node (lf 4228341791) (lf 7822347331036307374138) (lf 4228341791) (lf 4228341791)) (node (lf 778319) (lf 8781587021274110623786) (lf 778319) (lf 778319)) (lf 3309875))) (node (node (node (lf 1409359877) (lf 107212584484888) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 1144026463994478620) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 1044957721847988286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108407095464)) (node (node (lf 11476787339) (lf 1144021519279570988) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7084360464600666636328) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 6272631652368769122316) (lf 5436448841) (lf 5436448841)) (lf 134706483601589)) (node (node (lf 99516071190661) (lf 918817891967795224) (lf 99516071190661) (lf 99516071190661)) (node (lf 532533) (lf 9371765743541136310324) (lf 532533) (lf 532533)) (node (lf 794713) (lf 936845489449074708) (lf 794713) (lf 794713)) (lf 3293449)) (node (node (lf 12953313433) (lf 864777994168942620) (lf 12953313433) (lf 12953313433)) (node (lf 140200551833759) (lf 9371900858127027437632) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 1071964475265761348) (lf 876645) (lf 876645)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 9371702681051725103134) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 8707493781512778776584) (lf 59928551661581) (lf 59928551661581)) (lf 893005)) (node (node (lf 918828891447050372) (lf 927848737836482614) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 7379562412976084877352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 1071953477733564428) (lf 123159329734856) (lf 123159329734856)) (lf 16577781943)) (node (node (lf 10671562903) (lf 7084306412609045069848) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610987) (lf 9371864822732938641460) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 1098975077108449316) (lf 614427) (lf 614427)) (lf 3408153)) (node (node (lf 1466531) (lf 1144006672784883740) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 950352989259120652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8781587032269226901566) (lf 1925283) (lf 1925283)) (lf 3473749))) (node (node (node (lf 13355835527) (lf 112163272884252) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292621) (lf 7822230222052832739358) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 8781397851398063046664) (lf 130306960629901) (lf 130306960629901)) (lf 8523735119)) (node (node (lf 113260302033030) (lf 900825483422728227) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702322573477) (lf 9371756731943835041836) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 792724803412082702) (lf 134704470204565) (lf 134704470204565)) (lf 1007725)) (node (node (lf 10268876937) (lf 6862999526919656341528) (lf 10268876937) (lf 10268876937)) (node (lf 532533) (lf 9371810780636921724982) (lf 532533) (lf 532533)) (node (lf 1810525) (lf 8707800042780114944038) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 8412490009117514285188) (lf 927840484519739420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1098994317488193556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 918839882200645660) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 122609506582608) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 860263)) (node (node (lf 900812293645844612) (lf 1008913529518686238) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449436175) (lf 9371810767442782191646) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125265038) (lf 9002947931467330224136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111830139851395719213236274)) (node (node (lf 46731190509587) (lf 1008922877850550356) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 8265042159511796252716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728663) (lf 8707800029585975410702) (lf 1728663) (lf 1728663)) (lf 1835200)) (node (node (lf 10551960965571011592206) (lf 7600923333064909127704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 7527172407557188288576) (lf 8523341879) (lf 8523341879)) (node (lf 1827023) (lf 8781713122063677227050) (lf 1827023) (lf 1827023)) (lf 3178813))) (node (node (node (lf 2483134469) (lf 774708756306296856) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 1008922871206674460) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 1044951125986181200) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 837768490630152227) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 6863008542915004121128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 663629) (lf 792724803277864972) (lf 663629) (lf 663629)) (lf 134706416484532)) (node (node (lf 810731505810817156) (lf 1143997876691763224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532521) (lf 7600896326860307644468) (lf 532521) (lf 532521)) (node (lf 729113) (lf 8560226080294565445652) (lf 729113) (lf 729113)) (lf 3326221)) (node (node (lf 12886196376) (lf 954849988058529820) (lf 12886196376) (lf 12886196376)) (node (lf 1144019871287656606) (lf 8265069198701746569292) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 1098992670099800144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440973))) (node (node (node (lf 1105927) (lf 98966985670684) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 7084324430306089467934) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 792711608869699592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307900154029)) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 8265006128515753967656) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 8560226075896518934540) (lf 1745107) (lf 1745107)) (lf 2056315)) (node (node (lf 12282159251) (lf 7822176175558769311768) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 7084387493895012302902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 7674728330355460833316) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 864785690750451740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 950367282910494732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8781695128555888640080) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 1122313) (lf 123158389325852) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 7084369466302363254814) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 8560054936911655288840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654017663206)) (node (node (lf 5435940873) (lf 918841539252813888) (lf 5435940873) (lf 5435940873)) (node (lf 134152566751396) (lf 7527091331768779194412) (lf 134152566751396) (lf 134152566751396)) (node (lf 9002984002601856041108) (lf 8781397854696597929998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 9371756720948718764056) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 8265096208204882935862) (lf 434205) (lf 434205)) (node (lf 6510321693) (lf 8781713119864653971494) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 3691323431) (lf 837769590141796380) (lf 3691323431) (lf 3691323431)) (node (lf 5302198343) (lf 950352991003951142) (lf 5302198343) (lf 5302198343)) (lf 16443547813) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 1144019866924613660) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147913) (lf 129757338796140) (lf 128106595147913) (lf 128106595147913)) (lf 860201)) (node (node (lf 1006739467) (lf 900827139132686376) (lf 1006739467) (lf 1006739467)) (node (lf 7449600015) (lf 9371900839435329765406) (lf 7449600015) (lf 7449600015)) (node (lf 5436465229) (lf 6272532573176966791180) (lf 5436465229) (lf 5436465229)) (lf 16577880243)) (node (node (lf 46731190509573) (lf 711652306021744664) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421721) (lf 8265096202707324796972) (lf 3691421721) (lf 3691421721)) (node (lf 1630359) (lf 8781695092272004923406) (lf 1630359) (lf 1630359)) (lf 3219847)) (node (node (lf 10671579287) (lf 7822338305145354944536) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 7600977398250670227520) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 1098976177425383474) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 878304192119652376) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915941000) (lf 6641584558137745408030) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980235) (lf 1062977069569114216) (lf 13758980235) (lf 13758980235)) (lf 16846282987)) (node (node (lf 3020136461) (lf 954862082686615587) (lf 3020136461) (lf 3020136461)) (node (lf 102816485367955) (lf 7822239234749645635624) (lf 102816485367955) (lf 102816485367955)) (node (lf 794705) (lf 7674611223571009454092) (lf 794705) (lf 794705)) (lf 2023543)) (node (node (lf 954862087250813060) (lf 6715326495137909162008) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 7379562419573154644020) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 792724804888477732) (lf 15101272265) (lf 15101272265)) (lf 3457297)) (node (node (lf 15033958552) (lf 810740295393411100) (lf 15033958552) (lf 15033958552)) (node (lf 12953575601) (lf 9371954912317672259668) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1071986465498316908) (lf 1876163) (lf 1876163)) (lf 3408207))) (node (node (node (lf 2617368583) (lf 107214597963804) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 8264916051025648255006) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871693) (lf 8707502788712033533960) (lf 130305886871693) (lf 130305886871693)) (lf 1067481769849749676)) (node (node (lf 647183) (lf 900827140340645946) (lf 647183) (lf 647183)) (node (lf 434213) (lf 8265096200508301541416) (lf 434213) (lf 434213)) (node (lf 1744981) (lf 8781695091172493295628) (lf 1744981) (lf 1744981)) (lf 1007675)) (node (node (lf 6715326495144419672198) (lf 6715389545532692463640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227823600260169882) (lf 7822257256844736544822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 792727004045983782) (lf 1826971) (lf 1826971)) (lf 3408159)) (node (node (lf 95119098552453) (lf 954857684640038940) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 116010289053710) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 9003083079038570184784) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 4899151881) (lf 878300893987373086) (lf 4899151881) (lf 4899151881)) (node (lf 130303739076749) (lf 7822239229252087496734) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1044931879700856840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 149538950201352) (lf 1008913531800387648) (lf 149538950201352) (lf 149538950201352)) (node (lf 1499191) (lf 7084387488397454164012) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 8707628892800135020558) (lf 729111) (lf 729111)) (lf 115457101795695841518534718)) (node (node (lf 3959676955) (lf 7600878297068635340824) (lf 3959676955) (lf 3959676955)) (node (lf 4362592315) (lf 7600923351756606799930) (lf 4362592315) (lf 4362592315)) (node (lf 761933) (lf 1062946280492073002) (lf 761933) (lf 761933)) (lf 3359023)) (node (node (lf 127005875298439) (lf 927841584031383580) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (lf 7449927719) (lf 3539313))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 900822184887795740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1062965521945559082) (lf 57729259987013) (lf 57729259987013)) (lf 16577847527)) (node (node (lf 110512261111943) (lf 878304192522305566) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 7822257243650597011486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 7231979435594699227144) (lf 131405666967695) (lf 131405666967695)) (lf 1657385143260479568)) (node (node (lf 10134659219) (lf 954875284275494988) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 1044931880103510030) (lf 1777875) (lf 1777875)) (lf 17114783935)) (node (node (lf 12550627467) (lf 7527109335172172431384) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 8265042167208377647162) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 8560172049193664806954) (lf 14832804045) (lf 14832804045)) (lf 3195187))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 927853678659469340) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906121) (lf 1062965522482430002) (lf 128107668906121) (lf 128107668906121)) (lf 128108541542600)) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 11879678120) (lf 8264916056523206393896) (lf 11879678120) (lf 11879678120)) (node (lf 6510223439) (lf 8707502790911056789516) (lf 6510223439) (lf 6510223439)) (lf 958517)) (node (node (lf 99516071190675) (lf 837753097467166744) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691323417) (lf 7527091336166825705524) (lf 3691323417) (lf 3691323417)) (node (lf 729173) (lf 9002749779680795328532) (lf 729173) (lf 729173)) (lf 3326211)) (node (node (lf 105014032031887) (lf 810734797835190300) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911309471) (lf 8265069192104676802624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843417) (lf 936856486444400708) (lf 1843417) (lf 1843417)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 954870333587488792) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 7527028273677414498334) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7010393326728413020168) (lf 1679437) (lf 1679437)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 864791194952532022) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213598867) (lf 7822257249148155150376) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322191048) (lf 936845488912203788) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16577880247)) (node (node (lf 2080563207) (lf 6641584554839210524696) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276699) (lf 8265042163909842763828) (lf 105015911276699) (lf 105015911276699)) (node (lf 761883) (lf 1044931881579905060) (lf 761883) (lf 761883)) (lf 3227925)) (node (node (lf 1351843) (lf 918826688060915740) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 950373879711924232) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 8560172060188781084734) (lf 1892515) (lf 1892515)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 107215269134364) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 7379508364282998194206) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 6272640657369000624136) (lf 130306960629957) (lf 130306960629957)) (lf 8523735119)) (node (node (lf 927828394254614662) (lf 954870335869190202) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 7527082324569524437036) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 7674584203072756809742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 10330573011789929414664) (lf 8264916047727113371672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959791645) (lf 7600923349557583544374) (lf 3959791645) (lf 3959791645)) (node (lf 1663131) (lf 1071953479478394918) (lf 1663131) (lf 1663131)) (lf 3178789)) (node (node (lf 125906229502117) (lf 864790088797028380) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 116010289102868) (lf 125908377182341) (lf 125908377182341)) (lf 16443580645) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1008908577555300380) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 116011228856382) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959)) (node (node (lf 110512261243017) (lf 918841536971112478) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449436199) (lf 7527136360068471586846) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297862) (lf 8560226073697495678984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1990771)) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 7600923344060025405484) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 7674701296663068655630) (lf 1777815) (lf 1777815)) (lf 2080992)) (node (node (lf 1946329101) (lf 9371783742546483036184) (lf 1946329101) (lf 1946329101)) (node (lf 8523341883) (lf 8265096210403906191418) (lf 8523341883) (lf 8523341883)) (node (lf 1040479) (lf 9002947950159027896362) (lf 1040479) (lf 1040479)) (lf 3178809))) (node (node (node (lf 2483101701) (lf 878288798956634136) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 954876376337989660) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1098994320306765886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 13624270987) (lf 819754091852234787) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 7379508369780556333096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436448841) (lf 792723703766220812) (lf 5436448841) (lf 5436448841)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 927825091356753944) (lf 117108257235077) (lf 117108257235077)) (node (lf 434217) (lf 7084387492795500675124) (lf 434217) (lf 434217)) (node (lf 6510288921) (lf 1044931880506163220) (lf 6510288921) (lf 6510288921)) (lf 3178765)) (node (node (lf 15100797081) (lf 900806791724777500) (lf 15100797081) (lf 15100797081)) (node (lf 864796144299327646) (lf 7600977402648716738632) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 1044949474571255888) (lf 942183) (lf 942183)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 107213658325020) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 6641602572536254922782) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 8781280757807751200776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 892973)) (node (node (lf 112161729912970) (lf 954863182198259747) (lf 112161729912970) (lf 112161729912970)) (node (lf 8929061900174174208146) (lf 7527136365566029725736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 1098975075497836556) (lf 1728595) (lf 1728595)) (lf 1144050111280365750)) (node (node (lf 10268893319) (lf 7379454317788934766616) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 9371873829932193398836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 7674647265562168016932) (lf 1007643) (lf 1007643)) (lf 3424537)) (node (node (lf 1351717) (lf 810742494416699420) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 116010289037324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 9002947961154144174142) (lf 1990851) (lf 1990851)) (lf 3490133))) (node (node (node (lf 11208417415) (lf 113262784528412) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 8264952079822667284510) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 792727002032717832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773485263)) (node (node (lf 927828394254614662) (lf 900825489529700416) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 6863008545114027376684) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 7674593210272011567118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958573)) (node (node (lf 14563877013) (lf 7084360455804573614104) (lf 14563877013) (lf 14563877013)) (node (lf 532525) (lf 7822320307239519846454) (lf 532525) (lf 532525)) (node (lf 6510321749) (lf 9002947947960004640806) (lf 6510321749) (lf 6510321749)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 954862082686615580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 950352990869733412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 927847081589604380) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527527676485861384) (lf 127557510234216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 860261)) (node (node (lf 900812294652502150) (lf 1144021518340046878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4228177935) (lf 7822338308443889827870) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092016033906830) (lf 8781695088973470040072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691)) (node (node (lf 29139004497941) (lf 1144030862041055267) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 7600977387255553949740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827015) (lf 8781587005880947834894) (lf 1827015) (lf 1827015)) (lf 3162371)) (node (node (lf 10551960982613777399830) (lf 7822284261949826400280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 7600959383852160712768) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 9003074050948594499626) (lf 2089183) (lf 2089183)) (lf 3244349))) (node (node (node (lf 4630618117) (lf 774702703288090648) (lf 4630618117) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 1144030862041055260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 1062965524495695952) (lf 5302231115) (lf 5302231115)) (lf 16846266603)) (node (node (lf 1155085) (lf 837768497676632116) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 7084369471799921393704) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223433) (lf 8560036924712169029644) (lf 6510223433) (lf 6510223433)) (lf 1103514964915290292)) (node (node (lf 954846693886673028) (lf 6198817661073102192664) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532505) (lf 7822257255745224917044) (lf 532505) (lf 532505)) (node (lf 15101272277) (lf 8707800032884510294036) (lf 15101272277) (lf 15101272277)) (lf 3375377)) (node (node (lf 15033680024) (lf 1008893184392282140) (lf 15033680024) (lf 15033680024)) (node (lf 1581121) (lf 8265096220299510841420) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1062977067220303976) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 107214463729692) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 7010402333927667777544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307497500845)) (node (node (lf 122891) (lf 1144021519950659638) (lf 122891) (lf 122891)) (node (lf 3557187621) (lf 9371810772940340330536) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 8707800028486463782924) (lf 1728707) (lf 1728707)) (lf 1040507)) (node (node (lf 10671546503) (lf 8264898033328603856920) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 7379535399074901999670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 8707800041680603316260) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 88255274414891845003001860) (lf 900814488306286620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1062965519932293132) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 9003056057440805912656) (lf 7047258181) (lf 7047258181)) (lf 3391835))) (node (node (node (lf 1677795335) (lf 139651063988252) (lf 1677795335) (lf 1677795335)) (node (lf 97318390243469) (lf 7379517371482252951582) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 8781415865796572561416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407344877774)) (node (node (lf 5435924489) (lf 927848738507571264) (lf 5435924489) (lf 5435924489)) (node (lf 134152566751380) (lf 7822239236948668891180) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002017000365523092) (lf 792727002435371022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902398014)) (node (node (lf 2080612379) (lf 6863008534118911098904) (lf 2080612379) (lf 2080612379)) (node (lf 368669) (lf 9371900852629469298742) (lf 368669) (lf 368669)) (node (lf 6241820749) (lf 882802295396925482) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 88859811120682653817520134) (lf 864791188308672540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 116010289250342) (lf 13893181639) (lf 13893181639)) (lf 15369543845) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 927851479636181020) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 130856045117550) (lf 128107132035269) (lf 128107132035269)) (lf 7047028777)) (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 1360147563424301070) (lf 6641602578033813061672) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 5436465229) (lf 792711609138135052) (lf 5436465229) (lf 5436465229)) (lf 16846315699)) (node (node (lf 46732801187861) (lf 756688302966538264) (lf 46732801187861) (lf 46732801187861)) (node (lf 450613) (lf 9371900847131911159852) (lf 450613) (lf 450613)) (node (lf 2023575) (lf 8781713106670514438158) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 10671579279) (lf 8265096191712208519192) (lf 10671579279) (lf 10671579279)) (node (lf 140200686117051) (lf 7822338327135587500096) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 936853187909517374) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 6715371534432717832222) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 1099008065611399276) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 5167620109) (lf 954862082686738484) (lf 5167620109) (lf 5167620109)) (node (lf 133603213615283) (lf 8264961092519480180776) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858317001) (lf 8560054939110678544396) (lf 114912858317001) (lf 114912858317001)) (lf 1040503)) (node (node (lf 1237015) (lf 6862900447727854010392) (lf 1237015) (lf 1237015)) (node (lf 4228341811) (lf 7527136372163099492404) (lf 4228341811) (lf 4228341811)) (node (lf 15101272217) (lf 792727003911766052) (lf 15101272217) (lf 15101272217)) (lf 3490065)) (node (node (lf 303139) (lf 819747494782369820) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 116007872749580) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1099008063262589036) (lf 1876131) (lf 1876131)) (lf 3440975))) (node (node (node (lf 4764852231) (lf 102258473984028) (lf 4764852231) (lf 4764852231)) (node (lf 7315234859) (lf 9371720695450234617886) (lf 7315234859) (lf 7315234859)) (node (lf 121510062301381) (lf 8781289765007005958152) (lf 121510062301381) (lf 121510062301381)) (lf 130307833036972)) (node (node (lf 5301854223) (lf 918841538850160698) (lf 5301854223) (lf 5301854223)) (node (lf 434197) (lf 9371954888128416448552) (lf 434197) (lf 434197)) (node (lf 48933972254741) (lf 8781713105571002810380) (lf 48933972254741) (lf 48933972254741)) (lf 8523833403)) (node (node (lf 1253401) (lf 6862963498122637312024) (lf 1253401) (lf 1253401)) (node (lf 4362559533) (lf 8264979114614571089974) (lf 4362559533) (lf 4362559533)) (node (lf 1728715) (lf 855780697364217894) (lf 1728715) (lf 1728715)) (lf 3440927)) (node (node (lf 125905692598437) (lf 1008900880973791260) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 950363984509779982) (lf 125907571875973) (lf 125907571875973)) (lf 7852564549) (lf 3408225))) (node (node (node (lf 4899282953) (lf 819744752982736926) (lf 4899282953) (lf 4899282953)) (node (lf 792728653582860428) (lf 8264961087021922041886) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 1062946278210371592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976937)) (node (node (lf 149538950184968) (lf 927851487487967304) (lf 149538950184968) (lf 149538950184968)) (node (lf 4228309043) (lf 7379535393577343860780) (lf 4228309043) (lf 4228309043)) (node (lf 974919) (lf 8781415869095107444750) (lf 974919) (lf 974919)) (lf 17114816759)) (node (node (lf 10671579283) (lf 7822239225953552613400) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 7822284280641524072506) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241755165) (lf 1071953479746830378) (lf 6241755165) (lf 6241755165)) (lf 3408175)) (node (node (lf 819747502366670982) (lf 954863182198259740) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 950363986388828202) (lf 13893165191) (lf 13893165191)) (lf 16040927463) (lf 3359091))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 918836583665713180) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1071972721200316458) (lf 40136939708425) (lf 40136939708425)) (lf 16040911047)) (node (node (lf 92919001325701) (lf 864780749256523806) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693858444) (lf 8264979101420431556638) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113813078204559) (lf 7674701293364533772296) (lf 113813078204559) (lf 113813078204559)) (lf 202317522370640)) (node (node (lf 10403094675) (lf 1008918479804039244) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 9371783753541599313964) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827033) (lf 1062946278613024782) (lf 1827033) (lf 1827033)) (lf 17114718399)) (node (node (lf 837756402512576650) (lf 7600896311467144855576) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 7822338323837052616762) (lf 4228341815) (lf 4228341815)) (node (lf 123160135106764) (lf 8560226092389193351210) (lf 123160135106764) (lf 123160135106764)) (lf 3227955))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 954875276826345500) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 950373883335802942) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542568)) (node (node (lf 13624254603) (lf 918841537910636588) (lf 13624254603) (lf 13624254603)) (node (lf 12886352044) (lf 9371720700947792756776) (lf 12886352044) (lf 12886352044)) (node (lf 6510223439) (lf 8781289767206029213708) (lf 6510223439) (lf 6510223439)) (lf 7852433461)) (node (node (lf 117108257235091) (lf 864774695634042904) (lf 117108257235091) (lf 117108257235091)) (node (lf 450601) (lf 7822239241346715402292) (lf 450601) (lf 450601)) (node (lf 5973385241) (lf 792727002838024212) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 105014031999119) (lf 819741997224149020) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 9371873836529263165504) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843409) (lf 1044942877501489220) (lf 1843409) (lf 1843409)) (lf 3408201))) (node (node (node (lf 11074117765) (lf 1008913529116033048) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 7822176178857304195102) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710789) (lf 7674476113383164837896) (lf 59928551710789) (lf 59928551710789)) (lf 1941613)) (node (node (lf 94567463469188) (lf 878307492667850806) (lf 94567463469188) (lf 94567463469188)) (node (lf 6863008549520194945170) (lf 8264979106917989695528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159329751244) (lf 1044931879969292300) (lf 123159329751244) (lf 123159329751244)) (lf 17114783975)) (node (node (lf 3691241495) (lf 6715371531134182948888) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610995) (lf 9371846808334429126708) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007699) (lf 1062946280089419812) (lf 1007699) (lf 1007699)) (lf 3277077)) (node (node (lf 1368227) (lf 954855485616750620) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560226103384309628990) (lf 1990891) (lf 1990891)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 109964249595932) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 7527082316872943042590) (lf 7315234829) (lf 7315234829)) (node (lf 121509793800333) (lf 792724803009429512) (lf 121509793800333) (lf 121509793800333)) (lf 1040495)) (node (node (lf 113259295359110) (lf 1008913531397734458) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852171285) (lf 7822230229749414133804) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 8707601871202370748430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250171)) (node (node (lf 10268893333) (lf 9371720692151699734552) (lf 10268893333) (lf 10268893333)) (node (lf 483373) (lf 7822284278442500816950) (lf 483373) (lf 483373)) (node (lf 2056347) (lf 1098975077242667046) (lf 2056347) (lf 2056347)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 900818886352863260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 950367283447365652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241477) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1144016568389681180) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 116011631509572) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902)) (node (node (lf 756688309476966532) (lf 927848736225869854) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228210703) (lf 7600923336363444011038) (lf 4228210703) (lf 4228210703)) (node (lf 8191291231262545068174) (lf 8707800026287440527368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 1144027568137027662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 7822284272944942678060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728711) (lf 7674728318260832927758) (lf 1728711) (lf 1728711)) (lf 2080960)) (node (node (lf 10478164980977407000588) (lf 7379562404179991855128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 9371900854828492554298) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 8707908131370195288106) (lf 778271) (lf 778271)) (lf 3211577))) (node (node (node (lf 4630585349) (lf 878294296514854936) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 1008919572671741980) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 1062965523690389572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763)) (node (node (lf 11476885643) (lf 819754092724666420) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 8264952085320225423400) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223437) (lf 8707601870102859120652) (lf 6510223437) (lf 6510223437)) (lf 134706416615636)) (node (node (lf 117110136316053) (lf 954846689523630104) (lf 117110136316053) (lf 117110136316053)) (node (lf 434201) (lf 7379535397975390371892) (lf 434201) (lf 434201)) (node (lf 729161) (lf 1062946279015677972) (lf 729161) (lf 729161)) (lf 3244301)) (node (node (lf 15101075615) (lf 918821190502694940) (lf 15101075615) (lf 15101075615)) (node (lf 1144019871287689398) (lf 8265060189303468556360) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 942187) (lf 1062963873080770640) (lf 942187) (lf 942187)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 94568939094044) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 6715389548831227346974) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 6124958618387998687240) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315497005)) (node (node (lf 918828891447050372) (lf 954863182198366262) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 7674701295563557027852) (lf 696403) (lf 696403)) (lf 958569)) (node (node (lf 12282175639) (lf 7527028270378879615000) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 8265096207105371308084) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 9002812838871671652388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490073)) (node (node (lf 88253503491431971867082756) (lf 819749693805658140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 122607358803980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707800059272789360708) (lf 1990819) (lf 1990819)) (lf 3539285))) (node (node (node (lf 13356032135) (lf 116559171977244) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 9371756724247253647390) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 7231889363602151653384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773452495)) (node (node (lf 1006739465) (lf 900827140743299136) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 7084369473998944649260) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 8560036925811680657422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711434936395595868)) (node (node (lf 14563877001) (lf 7822230218754297856024) (lf 14563877001) (lf 14563877001)) (node (lf 532509) (lf 7822338321638029361206) (lf 532509) (lf 532509)) (node (lf 6510321741) (lf 8707908129171172032550) (lf 6510321741) (lf 6510321741)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 116010289233956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 954868679756480540) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 127558315540584) (lf 128106595147973) (lf 128106595147973)) (lf 7047258185)) (node (node (lf 900812294652502148) (lf 774711505823563816) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449600039) (lf 7822347315643144585246) (lf 7449600039) (lf 7449600039)) (node (lf 1712209) (lf 8781713103371979554824) (lf 1712209) (lf 1712209)) (lf 16846332147)) (node (node (lf 46731190542357) (lf 1144030862041055299) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 8265060173910305767468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826967) (lf 9002947934765865107470) (lf 1826967) (lf 1826967)) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 9371810764144247308312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 7822320312737077985344) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 855781797546934322) (lf 1826975) (lf 1826975)) (lf 3277117))) (node (node (node (lf 2483200005) (lf 878300893584719896) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1144037459110920220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 1071972723750453328) (lf 13893214411) (lf 13893214411)) (lf 15906726091)) (node (node (lf 1946263563) (lf 864790095440904244) (lf 1946263563) (lf 1946263563)) (node (lf 100617462112403) (lf 7379517376979811090472) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510223433) (lf 8781397853597086302220) (lf 6510223433) (lf 6510223433)) (lf 1103514964915290292)) (node (node (lf 954862087250813074) (lf 6346391613663047041048) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 335897) (lf 8264979113515059462196) (lf 335897) (lf 335897)) (node (lf 14564368585) (lf 9002947938064399990804) (lf 14564368585) (lf 14564368585)) (lf 3408145)) (node (node (lf 123158188507288) (lf 1144001175226662940) (lf 123158188507288) (lf 123158188507288)) (node (lf 532543) (lf 9371900864724097204300) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1071984266475061352) (lf 1925349) (lf 1925349)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 100066497314844) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 7527046288075924013086) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 7674485120582419595272) (lf 130305886871749) (lf 130305886871749)) (lf 130307833233612)) (node (node (lf 253967) (lf 864793393975787578) (lf 253967) (lf 253967)) (node (lf 3557187605) (lf 8265042157312772997160) (lf 3557187605) (lf 3557187605)) (node (lf 1990867) (lf 8781587004781436207116) (lf 1990867) (lf 1990867)) (lf 1007731)) (node (node (lf 12282224791) (lf 9371702677753190219800) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998013082) (lf 7527109351664846848054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 8781587017975575740452) (lf 1810587) (lf 1810587)) (lf 3522845)) (node (node (lf 88255274414894044026257412) (lf 918828887084204060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 1098994316951322636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 8781713142954398154832) (lf 7047258149) (lf 7047258149)) (lf 3440987))) (node (node (node (lf 4899020805) (lf 878294296917508126) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577765) (lf 7527091324072197799966) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 882802293115224072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139654017663182)) (node (node (lf 1225023080049508360) (lf 954868685058244672) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1098977826827436180) (lf 8264961094718503436332) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 7674611224670521081870) (lf 729159) (lf 729159)) (lf 14093884496544365527102)) (node (node (lf 1946378259) (lf 7084369463003828371480) (lf 1946378259) (lf 1946378259)) (node (lf 11658630516849915559964) (lf 7379562422871689527354) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 761941) (lf 936845490925469738) (lf 761941) (lf 761941)) (lf 3244331)) (node (node (lf 100616656707719) (lf 900819985864507420) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 116010289283114) (lf 15503794375) (lf 15503794375)) (lf 1892455) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 954873077803057180) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 130856850423918) (lf 114912455598217) (lf 114912455598217)) (lf 7047028777)) (node (node (lf 2885804043) (lf 1008913530189774888) (lf 2885804043) (lf 2885804043)) (node (lf 1360147564766511118) (lf 6715389554328785485864) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 53331750412361) (lf 7010402336126691033100) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056519836713138)) (node (node (lf 83417800140907063963435012) (lf 774702701744455704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362526761) (lf 9371954890327439704108) (lf 4362526761) (lf 4362526761)) (node (lf 9076798002143725928598) (lf 9003083042754686468110) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3252619)) (node (node (lf 12819095707) (lf 9371900836136794882072) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 8265060184905422045248) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1044939578966605886) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 878307490654584856) (lf 10000343173) (lf 10000343173)) (node (lf 3959791659) (lf 6862945487022662680606) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 6124949611188743929864) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 5167751181) (lf 1008913530995081268) (lf 5167751181) (lf 5167751181)) (node (lf 102816619585683) (lf 9371765736944066543656) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 8707628891700623392780) (lf 123709085573325) (lf 123709085573325)) (lf 974903)) (node (node (lf 2080579607) (lf 7084261376612771282968) (lf 2080579607) (lf 2080579607)) (node (lf 4228341803) (lf 7600923348458071916596) (lf 4228341803) (lf 4228341803)) (node (lf 14564270233) (lf 8707628904894762926116) (lf 14564270233) (lf 14564270233)) (lf 3522833)) (node (node (lf 319523) (lf 837761893560287260) (lf 319523) (lf 319523)) (node (lf 1581233) (lf 14161412191) (lf 1581233) (lf 1581233)) (node (lf 1925351) (lf 1099009162774216814) (lf 1925351) (lf 1925351)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 102265520603164) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 6715425577628246376478) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 7674512142180183867400) (lf 130306155323589) (lf 130306155323589)) (lf 1067481769849749676)) (node (node (lf 113810124955787) (lf 927848738104918074) (lf 113810124955787) (lf 113810124955787)) (node (lf 958517) (lf 6715425585324827770924) (lf 958517) (lf 958517)) (node (lf 51132995510293) (lf 9003074034455920082956) (lf 51132995510293) (lf 51132995510293)) (lf 17114816755)) (node (node (lf 1677910037) (lf 7084324427007554584600) (lf 1677910037) (lf 1677910037)) (node (lf 4362559517) (lf 9371783759039157452854) (lf 4362559517) (lf 4362559517)) (node (lf 2056403) (lf 936845490657034278) (lf 2056403) (lf 2056403)) (lf 3473695)) (node (node (lf 99517145063557) (lf 1144008871808172060) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 936826793389326350) (lf 125908377247941) (lf 125908377247941)) (lf 7852564517) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 878301993499017246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693907620) (lf 7084387480700872769566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 1071953477465128968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449976913)) (node (node (lf 1204243) (lf 1008916280780783688) (lf 1204243) (lf 1204243)) (node (lf 3691405351) (lf 7527109346167288709164) (lf 3691405351) (lf 3691405351)) (node (lf 581655) (lf 855780695753605134) (lf 581655) (lf 581655)) (lf 17114816751)) (node (node (lf 10671579275) (lf 9371765728147973521432) (lf 10671579275) (lf 10671579275)) (node (lf 4362592311) (lf 8265006138411358617658) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 1098975077511102506) (lf 761885) (lf 761885)) (lf 3457327)) (node (node (lf 1035927981128999074) (lf 1008906378532012060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503777927) (lf 950367284923760682) (lf 15503777927) (lf 15503777927)) (lf 16577798375) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p30489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69c10e87171926071438d80471cd91c6e72d8e57034e087458c8717192639cc2f786cf191a1c6630186268e2f069c10e8e5b18be395c0e285f303d607a4005804705d6311c641818d02020cf417e83b7055a1e0c38b879306ee099c12d8c8f18e210c631c824e852b040415641a79cae31a40d38431052a31c22d8c7210f110a560e28c87052e0a547254431834e321c1448c68834f31a40df8e5b18be395c7378c8f034e31c412e8431004e011c0278c47191611c40c6809d0bb2112c5728e5f0182320c396810105fe0d0438b8783055910c67318c931cde323c0d38c7104ba18bc2f98c69037e396c62f8e57038a07bc1758c8302020bfc1a082ad0f0e1c7c3bb8b150481069e7318c931cde17cc63481bf1cb6317c72b81c5114a07ac0f7820704560bac6468c8302020bfc0d380990156029462b8c4700b600c421887730e361c643c280070b620ac20d3cc5f190604040df8bc5178e093c12585c90c8618fc19d834919220ab43c2871b0ee610c414c805318ae0094087851b034e123407648a5991e07140058047009e093c6238c8b08e218fc2258267114a3242737cc691cc6324c2f98e571cdd39c61e1804f0bea0faa732c3c3009e17d41f64e6398d239947318e5b1cae2c640e285e903d6011c7388e73988e317c0c68e73191539c672b8b19191617a47388c83038a07a40f58047188e177473a8c71013a096c72f84450cb618cc1468c909cef20343ba4e758c721962739cc8f08e2112c13389d69ce306fc72d8c5f1cae040434782ff05621e0c38b879d1cca2c6464583c10bba00e427083cf0d9e100c3148c8c9cb7395c0e2804b1cb6323c2f781eb03de0bbc7328c929cdf1964319863919220a346384e6d83d617a47314e658456398e3678c8c9cc30804009824e9cb739840258e57038a07bc23bc5e90be639bc646447188ee154c2384e57838a095413b827504d2323c6238c710c5e027472b8e5b191617d473181ed043a08ac1518c69191a399462f8e6d027213ac737c6cf192539b60e080ff0212320c1a082ff04821ddc3ff82d30f0e0ab2735c43b08e539a629f842e9ccb0f0c62382550222063401882dd1cca11141f583ef0a6e10bc28d8e1305160a2462b8c871ccf068c0d94e65813a18bc0e080c10e5a1c5c3ba824106c22792731ce5b191617d413b8c8f04ea311c1348c711cae18bc12a82d11cc2317c7318c8305d63972398c7d90e61398e018818d078602740e08341020209043ba87170e5a1d0c0608121088a136c1f74e6185de397272dc275188e09a4638809d04ee323c31781c104aa176422580351cb6397c641834104821dd438b872d018206343768c5f05de324a72fc03507820ba41758c5f1926063427080c107a21cbc3cfc7ff0f3d396e13a8c4704ee323c1348c711cae071472d81ed0be639763768c929cb709d4623803504ee323c22585d9078209a46388255038a08741158c69191a17e472d87170f3a18641e64e5b991e311c22585d907920f0404e862f03821dd43f4828b048216cc62b828d06760d043468c9119060b3400a801b0212039c62f8489031a0b7423889e89caf027431781c104aa07140068027009e078c0258c8b18be0f042ec844b031a0304396872f0e2e1c7c3ba879f04820f4419d834109c2320c6498e558d320b32729c04b18be011c623802700160f040e285b70ba617bc2f98c8f1926112c27083d10f3e1c7c397824f18e2027412f818d01812c660e2804f0bea07aa58ac289190e0274623827507720a9a452c8a5051a0a646388c57162a02ac1254b158c7e32443218bc70492394c72b8c69052e321c1a18c8305fe2bcc1d38e55163201ac335848d162939663ff87689caf18fc3218e53192218e464785bf114a01a41008c79044a19f46464e55874a038a729cc91178e315c248829b162a321c33580dd16320ea452b4e518bb600dc0eb4e4f8c8602c41284e4d8516315a725cc571922392605586618c7e093a32ec65d0b6e1982723c7351c8b20743ac4e438bfa37aa075c5e70c4903a6074801301d5390634c82eb0d692eb625c84b309522eb271fc33306460cd44a34e3d864e0cdc4bb4e3b895618646e84e39847208c42f486249c6f02c42b44e358d3238ce2f286ae9c6302b42b44e2f815618e41294e2d8c6619ea3d5c8090c571fdc3d546298c5616d43144e2b8b22134c29a851e9c53164425f8437091d389e06485830371108621084170a3d389631f86749c4719041274e218c7a19c270fc6e70dca174270ecdef0352386e0bf80249c330fdc1fc8204886317e40fa442b886214242154e17878613ac2f883ee8c7b18f431d85689c2b10f42b4863b0929384e29f81709c231f74707c8150f8d1f260bf80b28eab063c3e488070ea938362b9818f0b36382e3a98e09902a1f72703c435089d381621f84948f8307140e382368e4f1c9c3e04e03836226aa700c7071bf537fe09781709bfb164c1fa8437097a123a6fdc59109820fd42494df987ea1644260848e9bef319c1088c7a8cf318fc12946778cf216fc33b4df58b1e05ec36e81971be71bd46f8c7610fca20921a9c6430ad10d461a9856706a137be0a8817d035137b633680e69bd717943124de98b1214842b6859c9bcf051c0ca4de58b1212ec29685a09bc7028c05385689bc304241654ddf837a074a6eec0450191) (ReplayFast.packedGroup 6 0x311c01981d70ed61fb43a3812102ba072c19d836901ff0ebc62f8247023e03fc16743af83961dc2147c699051e324404c8c71034e318c0de825505b609b464785db04d6311c01981d70ed21ffc3ca8767101e1e3c090815d03960ddc0c68c5f077e042417682cb165a0bec1a18339190e082410b829b18d232347458c56851f026463881a718c606f412a82db04da323c2ed826b188e00cc0eb87690ffe1e5431f86ed19261a64147833b0686321c1db8377031a317c1df82ed0c962cf4238830d8be21ac2183c6cf0d110a3e34c809918e2072c129801b0e360b3c176824681330264634828d19220a3c15181a7013231a4757828b18ae08f45e28bc70e0e0fbc31982850142068c1d880e3068a0024713863c851f02642fd8c688133069c63181cb01320c1c10b8c8d0c063a2c2748c57051e321a183c1a718c60b6c090815d04aa399c3b3880f0f1e0c1c0e58e9103fe01a430483ae81330954186860901320ebe648829318ad0c36090815d040e09540d38c6305b6399c3b3880f0f1e0c1c3b2880d0eea0a8c0e581bd040a01a462b809f051e321c1498c91075e0cec120862d0f250c1e0d38c6305b60bec1828339076e321a090c1cb1c9a31a473c8069060e04846388255178a2f1c74882a301320814182830b061a321c1488e7f192102660348e911cb6069c63182db1cce1d9440687750b8207e43048c910c620a44643809900363aaa04cc1cb034e318c0de82cf0676090404c8eaa9d23072c10081fd0c120c147494e8b8c06089472f4e5b8396069c6318207042e396c1004e7f8cea122c28f85a50e2539e67268c69060e04846388c57051e0a4c6438c910c121e4a733c1a718c606f473c4e4d824231c47578e671c9939e60e88e91039e176c6498e79191d399e1dc8e6687df39fc11b83ee9ca302b42438c8b81c61e8e033851e8f2f1fb43cb477182120bb472a4307824231c41838c690512321c1468c910f460a2c62b83b90ee20e940d9477183461dc41d847a3824231c41838c69051a32441448c870bf60a8c1458c5703460ecc3b8c66d01d117ee1448c8707df0eec1544307834e318c1838c4705b609e464785db024231c412a81bd07de075c728802718be04243768c9305da04ca274c1cb060a07fa1f7c62d04aa069c63181bd0eca20343ba84e904820cec1f744e98b7e072c04c809f18ae01a4100820505460c146438291192237b438743ef8c5a069c63181bd04820cfc2748c86860f18b40908c7104aa069c63181bd006602741838c8f0c66324416d83ef0eca20343ba824105220cec1468c8718d213a61828e9487df09540d38c63037a075c0e785d7041232347458c68860f04840d380b50c8e0a12164c58109e1048612a81cb034e318c0de826d04d6323c62382db0bb600cc0eb876b0fda1d1c3d18ead18be06341838247059e0b2400d80ff05f2094c09085b709b61aba183c6991cb9091e1358c4718be06340d38c63037a09541368c8f0bb600cc16d81d70ed21ffc39781cb178a2f1c2fd800b003e0264123871b01820be4222844b191617c41f783eb0ba213a436583f7085e147c30185fd060e31a46488297190d17ee1358c47034e318c0de825504da323c2ed803305b6075c3b2880d0ee2072c5e382530cf2190464885fb190e3a84634830d0e120efc3874ea183963a822fdc2fb034e318c0de830518d208242fd81f50532014c7558c56884310843124ead84da323c75682ed1cb93ab6084825504da323c1358c470f46072c72a8e5c8f47069c63181bd0bb600cc16d81d70eda1f643d187690ffe1e5419d8343190e0edc1bb86ed031a324c62f82ed021204cc09b804d1d593ac6055824e9d5f0a246434ead9916136c1e0844b07a13aae0d180e29d5315a46f18459019d3a9e3ec87a29d4b116c23585689d47042402281329d430a2414b8c710cf2324274fc4670ad13a761fc80249d3702740604e998b8216e43134e97878213841e74e95839616fc2e38205002a0b3a749cc910522321a73cc5eb034e318c013803b006e00cc6458c5f188e0f0c2758e789d2306f42ef82e503a13a3e29b851e9d1b013427581389d17180c0d38c63037a075c0e785d3040e189a70bc04d1c2d3a2631986589d0f06140c180249d0b01a41024e838b8e19ca38ac715000d069e0d38c789d03060c1aa4e7f8bfa1e4a73ec5ef0cb139ee1e18e7988d20fba73ac3c10bba13841e84e7388ca115c2b44783901a1e0a1d7c707075d39be2b184729cdb01ac28f4e6387860fba730c06f0a3d397e03482009cb7180c6464e578916147a729c80d0ee1392e0e2804f0bea07b258ac5fd0c4d22961e2806b0916181c20047938e0e19ca3c4c6570f0b18d431b85688e4318cc33941fb8ba200940fd85d1004a1b2c38fc159062d1c6e00d824305991c5e0e285f30d3207bc00682ca88ef1a6435841a79cb6317c16e8e57038a069c10e872118e21c5c643847703d600240fe830519060d0472b81a70e4231c410e8717190e071423b81eb001208043048c910c6207f41828c83008e311c04e82fb0e36396c62f82950f0e1c7c12d877704811c5e0d3871b0e2d1c8610e81c50e4207ac2da85b71cc11c6e10e871b1cae07140e081c318e2320c39081eb0b6a16dc0ff82b504991c86004800b040216fc127471b9cae2c6464581c503d2394c0f347179cae)) (q (ReplayFast.packedGroup 6 0x94a126c1c9049909460e48250849f072412744918b261242246c5930919124e2c98492892b164c24a47098b2a1c22641c09919050b360e582cc859f072c16742cb83960b2a163c1cb058d37860e58de09e2f0e9478b4ecb8d863b2a2fdc1c90bf53a2e0e38e8a9c9f07247274def8b2e37ba0d4c59703513d7e1fb851e9ebb064c2a5847c9eb710dc2394f59807a023a7abc5e50d5e17043134f558b260fd428f4f5387263b927a8c3a502ae0c4a7a7c433016a11ca7a6c2b515f53d2e2708c209e931844213481982ea3b3a3dbc7e50f6d1f363e688189e8f01cc07e4e958b123a527a2cf1f12be0cdc44b4f038a6615fc7814f438a7a1c4a78fcf1f06d22bea78fc8970e1e0dcc78f4759903a1d64774459d8b1216724a1c1751dd1206e09f894290270e5c55247c78d7a1b542c684cf0a4a1a8c36888011006207440a881b0f8e204c37984e30dde19941e486470c962c345858f41886e3cfe2c184bf08d93cf62c7813f03293b6625a86888f53071476c479b900e1ea23abc79b0ead3cee40e858d10361bd23c3c7ff0f0d3ce63ed881d10363cde36e838d1d2716347494e679cce13ec27c8aa49c3705f470d44e5899e139279ac7ef0d113cce07d87a9100e1ce2798c3f308253cbe3dc87349e1f15f47874f2d838a0bca78dc2f31e360bd2391c0070fb21c8a795c57302ea3b462c78ed09e530614330c1c90cc13c9e0c2843b0ad13c9605e8af29e470ad41794de78b1e0e546f34f21899e04442734f1f864e2b8c78eceff15dd3c6e02581ea9e2b1aec35f851f029e2bba774c58f1dd11f363f287cc8e7f1e6c39f47b9903a1ee2784c5fd0ce13b5601e80c69c93163435e8e48886307242184e498cce1a2437c8df79d5e1fba6f9c4cf0a4a0474353857909cd13b626984ec9ab702f424e80f89927134c6494aa78092031a3fac7f70fe92a8e6ad8ceb052635921f1c3e300a12a86193889693731b244dc8ec8953b358410d8df69473208c3bfc7f70efd250e36d86bd153d13c626984f086230c444094897912e250c553870b154526e637183a70302392478b4943912e1af455181b1035e26e44a18a39027e05d454e8aa10dba2a7e1c78aa4953b225c55189b9035e28e40ba81b1128604fc35e8a9f0daa0cbc54e82b51e2a2a962c68df2954726e41b78aa28ec3163406b81970ec21f944128ed4912f26e478d8713153e2a9455383a10d92165444b86e30e123c7454e82b51e113c761b989b8954b26e45528f1b86d22a82552ca9f154a26e41b98a9d0a561af477282b51e293c0e26781171e053c66098812900493c5e2cb8157030206a278ac37906a22a7c44b83971472165c0ab818106aa06a40558e229e2718642094f118a3614641894f0f817a063a786c4370ad13b962c485710daa3b92785c5771df10c4640a8802861f0c3c28e83109df31b5435e84cf0a4a1a8c77c4edd9dba1b426f9cdf303293c2618983110c1205641004f078aaa155c1aa4f05899e3c0e35184e69e0312140744eff856a0e9c7264efd8a723b1a77dc3a71d593be627387c70f9a20543f28803103e206436886f31def19f43774ef59c1e200a3e8c81d0fa2140a778c6c30d8e1742777c54d1d413bb641187bf8fee1efa54fca9f13723bbc7788a3902ea3bac7764ef38c9602f42294ef183560ca44a14eef953e0c8c5514eed954a3b3c3858aa69d9f163c1ca8ece9dd705d42c7852b0ae616743ed881d0eb23ba61c88de69dcf14ac2b9859c9dcb1bd4759859c9c9339241ab44f1825e13c2771c58d072e3a4a770c4d70ad13b7e6f180249dbb13f42094edb8daa3a8276cc5e903d13b3e36a8ecf1bcd3b5e29484b70b353b5633386f89d2b15cc74a4ed38cce1a22164c4d305913b4674a813f0fce06543b1c79b0ec51d36403874c9d9f37c47504eb59d6a1d62766c6e10dbe1742765c4d70dbe1a7a764c5950dc60ea43844ec789a616142784ec589a613c2276c3d309d93b0e2f186589d83134c27647e38fca1f8a75fc109058d3af60aa809787f2147a04ac0950012025a75dc58f01ae066275cc2b506a13ade15a83549ccf16347334eb5903a1f6a733c59d0fb620743ac881b1ccd39e673c87c69d671f6c757c81d10353ab615a83129d5703bc0c74ea18b1a1b041ca86f49d2b14b42ce4e938cce1bda748c3f5085d3a1640a88128f4f1f1c40a87a69cff133c29084e71c2237a273cc815103d1d2e3e388150e95399e0ca85010de9382670488129cbb1f943b04753902a1d4a72dc07301f5202e3f187e5101539360a78e278d920c4a220c185088215a20e9c03b03a5324e2c283d309dd323e21f8df898c702943304c5f8c1a182c28f4bc78c7e19ca3c7c5c70b96043416647758b9616fc03182008e9f1f943a74771814a031a3b4c5f109d61ae238dc5e30c4d18c62f286268bf718e4052827304a1026604c8c7889d3180c74244219d4a09f21f7c6090ce503460578568819b033400580d081330efc04c82a6861318e412643058bc60a3e30182250c4d091e2f3842081ff072c1828603044a07fa04cc09918e209b464780ff1cb904862ff869b06121c1436640ff8d32069c63181bd04aa0b6c04c8c7104da323c2ed826b188e00cc0eb876b0fda1d1c090815d0396091c14783b706de321c1a180fe848f1a640d38c63037a095416d809918e209b464785db04d6) (ReplayFast.packedGroup 6 0x3d142bf858f1e2a01cc0468b09097218647d287c71f661d743de8b1107960da45858afb20223bfc3688aef1002051c3e8858b07e237fc25f8b0c9e2b2c3c4af87130a7a16440b8900b027a144c78a85a71ecb1a8c292895f0e26274c2bf81ad14a605d406b81930eb61d7470787b109c61b441e48f649c17382c2ce50218d2e1ac280fc0a1018d40763718708a03718046f5501987ea123280bc54908a53fae3d8879b1cfd11363258feb089940563f1859ea02715942394f8d8be20fb276ecf8d09cd162e1f9858a8c3f01f430f8edc9bff13fc1f98193161a034c6ff501192be1af435f8f1d1621403e323868aa01b0b0434f500b8a12146c0b84fa58f361ec47d246b981ae0fcc35c50098bea398a803c2f11c6a0be2802c4ff08f90e261c4817b1ecd400e3329001890211fc27f8fff8a96064a7fec3f5098d3fee319865a9ff3018c1194faf80f63eba7efc1751fbd113e1e4844e9fef17f433a4ee780f63b9a7fac04907d53fce34e8de08f9b1f343774ff1901e08ea7cdc13f01b205943a68f9a9fdf0fcc06c8fef1f351d2e3a584e69fdf1e6c2094fed88a63fae2a486ee81ef035c07b4fe98aee046435484e69fcf055c36483ab0625105629886a109ea0f2436784149fcb010c0484fe38d920eac3844fe18b4e06ea7efc0d703253df60bd8f7c9fbb1b547e9c6bd1fa5162e06c858a9fb702447ecc01502653f5e3df875e812f019c04b4f218d423c827eac6d50de53f4e33286f29fa3010c01e8470954f11b40508aa69f9f01140634fcd887217427e5c6c505721a7a7a4c5490de53bbe1e48f489bcf39147578eef1bcd3f260c082b51e2e0d541a886e71d613f1e36a8fc58d7a1bca7e1c34f0ad13f0606b8397033237c437a495f92be06ca7dfc18103513ef601f80909e9b2c2c2598fbc92bf274c4af870f06520cbc5778ae302ae0eac36483691e9a0c4a7dec9d31616033432e80bd0c9633527ddc01b02653ee601e846e9f6f17946f58fb58b821aba7d9c4150f4f1e9c2714f8382a63e0a7d8c0ab0cc13e6e3ae87bd0b153a861ca8f9b1d413b9e30c841508260f2427f84fd02ca1b440888ee69f5f14b430c8415082613fc27e816509c21b427d6c6470d0d3eae36e8e92891318f424484429f5310ec2374ee58d7a3b927d3c3f308f93e963518fa38c323b727d0c50d03513e7e2f586589f3b10e42b4480582b220127cdc8251cba06627c7cf8f0f891d562bf81170eaa3c0a7ccc13f02ea064a7cbce450fb616727cac6d50ddd3e4e2b686a31bd238442714f918ae616740ba87db1f1f39140c94f8d9c1e1f742ce4f8b89023bb437b4f8988f61a14393c7270ff105460a880249f0f1af47b84f858c961a1a203ce0f0a06101c2724f83856e043a7c0c5f107d53dfe21b848c8d7319a424046b38d7216e43594f7d8dba0e245524f7b8a9611f27bcc56d0d46166c70884e69eef18f433a4f758132069c1794f739cba20947b8c6670df13dbe2f383ea9ecb184430c842b16113d7629981171e061d2e3a581648e3f07dc38f4e7f9cfe1b42409c6bd0daa204a773c6a109e93af602785f503dd39fe27e84109c7b10d423d4e1d8c2208ea70ac5731ec9383615a830e9c0701341f54dff886e123a6fac66707261be240ec6d51dc5206e1fa8426902b1a84377480f807e010c277480d82b2201e032851e900b054c01247ff8b0a0f4c276847108de17ac21c86588b17162c7ae47fd8b2e38723fbc5891c191fb60bd881a8fd715b473f47e98b2638523f2c38f1be9074e2f081d28fb3162477347d78b2e3af2184c1c906110a561998e3c8387070c14a47d58a7237fa3e9c1ad1c05065e2c781968b4316242d042b183860ac2157c1c3055d0ace0e182b2855b070c1564241838209021e6c3c107990f3e1e083ce87a30f041e841d1837a07420ebc1bd03ad11f62c5847c89cf133c27344e3899e138a2cfc5890b3d1bd62c686f48327163c0c941998b1e066237bc58d0ded1bce2c686f28df7163437d44838b16120a240c58b090111ee2c5847a88ff162c23f41d5837a07520e7c1bd039d1cf63f2873c8f5b1f943d6471d8ffe1c723a2c7ff0e891d9e40787668f6b1fdc3da473b8fee1cea281c8070a051ec640388048e4b20543924103902a040a3d2c8150f611a4e40e86928ef720743bd47998f321e92395c7d90e551e463f687908e8f1fb43a345b3901a16ca38ac80d0e291a4e3fe86928b671fa42d947418fd616ca2a7c7d70a9d1c963ea854e8a071f4c28141038e82040a003c725000d1c7638e80069edb1af454fc6dd02f62a7a7b5c5f903eb06fc0fa4ed78b123b5a7b4c5e50d613d9e0a381958b1e06527b2c52d0b3716242cd44ed8a6e161427646f98b1a1be275fc1cb1d7d39d601c8e7489d3071c2744eb183923ac272fc1c71cbd318e0e48c629c5f07247174e418be6390272ac1cb1ca91c5e17587169c33071c70c4f638c123892711c1c91c4538162c98e048cf3072433c41ef838a07ba0f6c1c503d90f9e1e183e687db0f0c1f6469f89ae1a7a087c4d9021d07a60e281e883d707140f541e7838a079a101c1c7040508160e38204849707241254201838e08020ffc1c703fd07f60e381fc89eb134c27a44ef89a613ba279c4d309e5110e1e3844287d30f0c1f44f61814637721f5c3c307d5123e2c9848e88030f1420042538392))) (q (q (ReplayFast.packedGroup 6 0x436600480150269435e46088c31de1226e308801900220f0c047842d0c32226a86ac16b011d434e2f781ea9e4b3c944e750d18e7e1f9a867c0bd01f943362f981e8a197011c0f350c99bc63f3a863c63f0499431604080248427084c69d50c38452079a860cde32112031a85fc5ef03d142f623f85410b3542ee2b7859aa17315bc257859aa16f038406f8024a16b0124859c0a1019142c605280c8a15f012c27a50ad8096013c27750ab8b86172433a50a98b7a003c2e781330d623b12813c5b70ce9379e10286c70c121c221cac1470d7e14ac1ca90271bce1672853c7f50d0d2b96326864b15c9429682687dca147072c0e48351116942862a4847aa12f14d42c090950d32378484b509f8d3242762f586b0a13714d42c090939d82424c7625099830206d284bc6b10be213ba84acec51d820424849c04d026542462aa855706ad423e62f8204a11b37bc84681a90ffa15941fe848ea11b146c0aa848f087e0092845c4930922146c2b281a8992714dc6495089808a01242774ff386ae3fcc1a8504b808e412a843c0a101cd421637780bf202d420e3768452a103158c236507f8a1a146c216507d8be210b276ec56d1db91dbe3b783cc9de702e4779507b807a032283cc43508fd41de06b80f8a0eb060c1654141828204fc52f50738d3a0b2a0a8c15502a12666292852f133141c60a0813f134d41be35f86bd140141b6717827ca0d705d479e4f9b87e63e6a834c6e10e11419e72c872ea0cb09f47178286a0c71a943518b4ea0c3418412b826119714186656825b1a79417e082815aa0bb333412d8d7ea0b7012c82cc5f303dd415e30c8e48a0a714ac8294f9b80f63e6a82aceb30b35414e29285331339414630085ff0a3d413e2b684e6a09b1e942294e119c22166a825c5ef04f607ba824c2a31c45411e1aa8e2306a140f6005824ea07309cc21850278a8a150c5524f8f85460a1a79dc2450ba13c7e25d859e9e2b40f42134f0b87320ad47834ef9828e409a708cf3b0fb504ee7088df2826f04ec00681369d9f12c405e87f69027180c10247cf827e05d440945b38b1616cc3e78963035e296409f870b20562c72755c0d70fc91f3e2c58f150b663b3c2bc81af0f9e24dc2c7870b12ce3be41b9811112b20ef4755836912b93aae15a903906a20bd417880af208d1f3e2c58f150b6606bc08b8f1f0b1b163478547578b1a045c2bc8ef88e9704fc0ba8527022e15e43a584e70f8a1f3c72287571d56064a78fc58b0eaa1c2c52e4ecf835e3c7c4ad893702ea3b3c38589669e3f06bc3aa8329149d1d5609f81750eaa3c0c7ae80ef1f1d3bce05e80b7079a1e640034b0b808e031a573c0ab004920ce04280248b672c2c78a858b1bfe16cc4b18a5910660cbc573883106d22c0a419c96306522bd22d9c58b0b6620cc4b28a5b065e2ba4418883586d22c12419cde90fb61f743ef8eaf0f623a142bc9049106624dc3518f1f06d2259c4dc895c90630e7c7e445b38b661a4e82189648b6737a43ef87b10fba3a1470787a50fb63abc2bc84cf209620c441a893712b61a8c7c98f1f0d7e0da427389670da212ec4ae811b07461b8c30c86150c2606041aa82ab0d26152436b86d90b661e7477946938dde1a4c32586490e81412e6f487dd2093383c7814ef39de60f32823c5f30d5e171c12750458eb21f6a794c2b50dc63d3436483511e521c2273ec6391cf9410e1948af6a0830e5c7334de79bce1f6a81fc0631eb140f60218e62a0770f1c2b4503987320ad41aa82f505e21b9481bc5f30d5d40d603e80faa0670f2423750318fce1cfc07d4ebb872e3aea817c56d0b353c562c58f15123e06bc4d1902d0e16277a816c13f20571b547d7c6bd1f813c564ee891f1e2a2c2c4ed89d50ada12d42cd87df0f621e6c3a68faea053035c07d4f538d823d4a7d7c4bb1f5d409e1c88ebaa04b190c058824ea047058c6404ead8a1a142c1cc8eaca0230e2c0cb5005808e07ba7ffc085011600927d9c6210c4617427bec6330ba13c564ed8f15123d1d063a08ea707993c5678a89dc9ecb188c1ea84269e9b0ad47a2c6e306a93c7e36a86bd0dde1b4433e86f29e2b37a43f3873f0fba3a1425d8f150aee2c2c38686a31ef2058c42781b51372274436d86ef0c9603ec4eb80d301b637f44ec4f1d81b23ffc23f4f158652273a77ac54b08a537fe0c881b4962303640c94b0f82f60e2c79e4b0d83d600241004b0b9616258c2968b1a9617149c29089649613075c3b7c7990edd2bee337866d0ba12bbe0ba819495c710443d5c7ab0da1294e200851e93a7051c7be495f89c6228e77a86d0914340140c947bd81ae065a2c5c70f0e26162c2c0895f13a614f43de8ae309dd1ffe2f28deb0f8f170435847bd8e26228c450895f0b2214f42c585810b4e3d344e98f1f0ffe2c24297861909722bbc35081ad14a6035c1e48feb0f7a1f1a3ffc4d3011a324c1e987ff025a10a421580c707ee188c7668de295df1c4c2c0895f13a614f47628ae3825e1f1e1b98ae28f7b257c38989d3035a294c0ba875d03260da40a38f1d15f5162e4af8b0f0b1604440b5871312be274c2bf81ad14a605d429286a309ce1f3c3ab818f017a2c2c707880306e62b8c1b48afb20221b442c78ef90c322c445848eff09862bbc0a38f648b17257c38989d3035a294c0ba8b0f0a4a0dcc57186a3099e) (ReplayFast.packedGroup 6 0x48361fc8e8ea41707140e4827c88ab08ec7d991f488a311442a084549d571af475551f5847608c43018dea957747d419b8329157548260ec8f8e8427186c1094f6f883a3dba903c10906a93c162928f04a40b17b431b8656a407480c4b983291655480e197831d12fd48062f781eca3ff00ec2f083cf1d4e1db40de837103a947f631c8656a3f7178c31291f98b7e195a8fbc63904a547d64a9832712f947ce285850d062547c634b86e8a3df0fe4042842ca3db16dc2e386b088fb036423e51eba3a642728f4c6970dd216dc81051e78b6e171c35751e58be609d489b51e386522dca8e4d1c912e20cb44aa51e1861e0c5c0a982cca10b08cc842823a9cc717c40248e62a3bf474c8e251dd827e2c428edc5070ad1476619b898aa3af1a648dc51d58bd617b427a51d38b72171c32b51d187f210ba85dc4992175473e2f781eea39b090c1ab51cb8be607b28e4c32f066e2aba8e3ce451df147162f586aea3870ff424a51c18b260fd47474ff99ff208ea8dfc07b16a938461c68e10a37b078c14351bba2b607647fccff901213eae10d80fa871f0e3c7d546518d4619427fec42d1ffa10aa8d9c0d30929463e7428e0f0af6149435184e32366463a8dcc5f30d6146de248849507ea132a834c5eb21e241a432b51b58b2a1b8c71b8356a367111c37751b18bd6439a842c0630409194674287a50af6194484251afa0421ac41608354a35b071417851ab8a9a065a8d4c4b30cd241e43938f84a0f319a483c51a78012002c0714e918a76130474850178d420be269acdd91a6a13846e745438a86405a8d2c6cb07f638aa8d1cfb3106714ec26083f5084e10bc0218832a3433a4c2a68f3ca33f391475781970a9a3a4a3dbc4b3017e193c22a868b0f6e1fe2188c3110ddd46766a382571af5466e35286a31681339e673825719f546660ec8230a32f0f1426a851e898b0ff426251958576043a654cccd09c232a2087c149021d464e6a082631b5101c61fc8070a323179c731518f899e15d4392518d90de21c4012518b90b6215c01242198c3208623d3c52f0af60f2c35187a708211f3629287cca3130be41788699059d21f643e887f0049461e6fb8686a2a3407436486c305953e263258619095610d41f98f88929b186c30c894ca23b071c88e50d78d92435a750c1471d41196e31c865aa1ab179458a4f93807e43526fac6c11be93d362908f9289a30e9c7a6410389a2040a861c5f122a140fe111903e8f9310fc3e440cf814a033a7f4c041218526662998998849702ac12541d38a4e3fa20dec1bd03a5461634d85c70b8219d434e8708a2ab14d48aa505b85de416a8c1c6dd06fa3a4a8c0ced7096a1f848bfc7f50d15456615a81e103be4562747c4d31d1d45f624f83f308f512262b480ad09113bee3648efaa2f7053c04687d4a2f3019420c8400a293452417c47b5896211543da902ea2ef01ec07d51758b8616ec31348a78c9619344534f3f87860f1c79f51738a6a16047605171878617342dd853909de3b0409786b0a2df1ba42b447cd8d461f3244fc89f22d302348b4516d8ce612528b5c22903d545a61e183c50a7e10b237ac38f0dea06562808194a2cf07341318cae86930d242b450e7a1ce09fa8b2c59509aa0f148afc6c922bd1ed63da87e0841b14fc214420b841a31ec6a2820b1ac1458e1158f1aa2c308ac89c515f829e147a8aec157062d196e136865aa2b70764151823aa2b30c3c0fb81f91d0e387c1aa515783b20bca3e6c5770f9a139a7c2c4b31f0945562c084eea2a702ec05e8a56a2a313ac1f6514f8c9a1a1a7bcc52b1ef145362a1854d1da1452e17c85eb22930bc434c86ae97e32fc412b8bf898372fc41318c1a9cf701242f68e7aa28f1a8c5684b0d8c0608742f48b0ca28b0ba41aa5143839607241ac5039814a40e28a0c6450ba144fe031808ea1a7011c869513d8b6e07aa89dc0a5049544e62f49137808e07aa89ac60303fd44ce34782b2a2632f3c1308bf0a25f17a4116912d808207aa895c72b0ed91e563ca8787055d080e0318202a25318240ff512780d207f2892c3971701448e2ad85591d6d44860318200a23f018c301820087270e4c5258391157d0e4e1cb83931479274e36089d2a23b080400c85d09ccf1b54733511b87160e3454951198446018c88bc6090401445602b81f4a22716542c8870ca2230ed40dc510f86760ec2886c7770bb639640e8510b8ca61742784c5930b2a18fc78443b1877a0ec2884c0ab0cf10ece1de83b2a20f05d42b9818ea20b14ac2d0502f8a4240ba881c3691581440602f80e4a1ff164c2ca8676a1fb182472f50fb8066073a148cda31afe0a446df50f985e613ac17850f780de01a424750f58c7209b47584ddf8066377a879c699059542ce01e90b2a1e318cc32b47c981be1f22877c4230bce010c1f645298a52127c2cd50ed8a521682875c0691bcd43a629786191fd5439e1268253014a0a1a872c6390bde09c432d4ad78c36186456b40cf84de011c06750e38c32219a870c8d3064e227a853c25304f931862958c610b41319e3fa87e098c3429c3f04aad8806189210cc61b1385084e30c8aac841b084c10c820d18cd084e1098c60a1bf352c1308ccca1bb351412b8d789a7f331c1308d44997f0be408482ce995f32bc12d82611a7d32be65f8257195d436e005801b0269)) (q (ReplayFast.packedGroup 6 0x405680a8df49d6318e4758438987123ad49475037a06e0bd2997c5730b39484618785c10d8a4842996c159062546063dc8e4520013dee3af91810f7e13dc24047c38b3e16842a087c288fb3dec3ed847ca657005c00e80e2a09f1484827410f8306043a97fc52125fd4036362900ca40b115c902520f8c86483a8acc1c522b1226e1e2889aa183134c86050a9804242a230fc52f0c3d3e962918fa49fd714bc7f54dcb8872191237ac17b1d5e391436e86f4832b0e5c33381949b93372c6e4867d1b8d3f5e07c80b525e911f606c84a70dee16842a2854109ee065c7eb847c8f8713ec3e151ab872e3b8c06b91aaa65315142cf4bdd8702035c5ee47c381b21f0c23f4f1d81b2129c37b859f06f21f6c3848e450f72198c78e50ed844a0aa2799cf3308251be625b90ec8def129c2cf8f7b0fb506563ed8e451d5e1bdc37c854d03294c9e2f986b6a4030a0c900827ca64b3be475a859ea647012c0f7532189b2135c165531f8b2a1b8c81d847308de17b4770531d87f6123a8e1c437238545361cb914ca02b4054412531b8cc64ba2945c019003e0f14071848e9ef71ee472280d90332065c27f8f7aa4b3023498c51a1a4b225b418e8976a29b453409f852b0d7a468494553198a7e41fc0b8531783b20bc27cbcf9720214c5621d80b2a62714fc7aa503b89aa40ea988d14b05094c3e0b58238a06f40dc1784f47816a3d1a986c6070ce94c2e30c8684a613135c35a410f857e043a8d6c1cb23594c1e0418e12a60b10dc2485303866a25d2980c7470f414bfe2b684e29e1b01cc0b848a18b263c322a4c4a701b21ee4722854d0a92228297ec3e109dd400e06c9002853f035c1cb8667053d4bee04a862904154be664983af09d94bde1df823aa5e3076413f4f1da5e2129c78e500181b240027d1c07b1f454bd621b84bd25d211cc3318faca5e7035c3349000a5e313fc24052ef81ae45da976c64d0d153bde77b86d0a5d71a8c3684ed187163b42808c17b20214ba621b84bd2031471e8e387daa5cf129c2b7859b0fb639143dc92e49dc3174470f8ee0a5cb10d4971c0d9114146063af8e450f7e1f6c85e501181ae4042705c6192301228e2b98e0b220d139e45184e69dbf144c0a68edea5c30fec28f413b827637a296fd0510c4d4ac695887daa5bb0e2c5a952db831a114296ccec509ea14dc73852d787c213d296ac5b905994b4e1948ab4a5a30424967c04b0271430e02690c2a59b0cd449052cb86460cd44914ed98c323b628cac12523294b2608887f6a58f0c8c19589e0a58b14fc0968050a587072c0e38318a583319c34452bf83c609f2038c1f700e14af630d8688a5772bec38452b9839607241a85045a08a4a1a95bc397032d4ad62f685eb1d814ace02281348f871f0c3b18192a5230e9c94852b18f7241e2227c435089d4abe2df8658a55b2084955c7b10da139e67c38e791e094aa62e586588f4701ac3d14fcb8d563f2a768c5711da14a9e2198472a54b017c01252a38d4615d2950c333064626f2226c57b089946560c19194a27b011c052826f227a093a927d24f032d4a7e3758724a53b1ab41ef84f4a537090c1ac52998de21c3a94bc91f03b22472393c6690e4d4a562f081d6a4bb1aec92e5293a1120322028c3db101e42248568050a5230ad4268835103923a1a945c7db25162a92947c52b250d3c162bb8f04a51b0f7c8b9528b8a8a1672944c6b30ac6155481083df0bd611b2943c5710b391c9e344872709014a1633a901c861b13bc1868ec4a5070c8c4f05281876a1c3a2bac4ab0ae949fe191832b066a25a293ec5990e251fee345873f0ff549ee30d8619159549e61e592788aeb15d41e586190c5549e6292857509c549de0a6920ca4c7498c2b45275827a384a7afc6cb1ebd49ce06b8397233d41f629f808d03b2402c8a482f9200e41f28d9c433236549c64078170a4df1b241d3901ca4db16540a786c91d1e1064709462b8a5e18aa935c14f02e149a60a79267811a384a932c0b504f9257e292895e9cff044417c47cb8ff21eb4208462b89c61f2c707862b100639fa931c6e3236a110e1ab86430885381e24e8e06a4c30e147c3525f856a455a92ec66320390b2629a82c8a4b714ec1fa84c108513a761e28e9ca46f1a9491b4fed8f4a3a147f65259865e0ca459152578e6a03e278ac4c107ea14ec78a8e90a4ab17b42f18426a4a7186459d52518c2208da927ce4701f149362f18624a4971b1c384524982b248328d0ce451d5e468283cc49b01ba41e2358c5bd0b9e1ac2923c04723951f1e2da87c6a48b16ec2e686b0a48708141fd8609092947e62da91f8a483170c2e686cd232d45be2e685c9078e45ba91fc5bb0b86189291ed0510c4948ee11884e9047548e62e18200a46f1a8c5a8516d8b860f142e483c722d948d62de85c5038e07143128232a4670c9c5945231814248aa917c0d71a1548b60a78316a457017c0715229883e107411d9009809e40221f3c3e907ce39c402185e70475153e281854ea44f0ca45ae52258b6e16fc3135223809607b2836c1d920da4822910c04b239d487e0ec82f8997f32fc179521d8142038a90dc109059948667fc80850475485e1fe851ea42b04fc7e052138d2a1ac42da86cc80db07f40ff806d18bd3e0629a82c91f024552908c20100da0c4a327c64f017e3322907c0b104a5) (ReplayFast.packedGroup 6 0x1f3c3ec890ca7831f3c486852b02224f02a07c52b27811f3e43681b1108606bc385888f0f9e243aa06c58122e14fd629c93f4a81721b446fc36911bd4d561169354a08305d482051978b2e055c8cb54098abe156428f5407a22a166a868d0d1096d50163348ba68a6304fc29854038536342aa00c6c90e214ffe8e990e6a5d7148c30c92eaa67b002499e4f1b9e5a3c6a9fed047049e171c1654e39a30a0b2a409c231102608ea393c2051c710fce1f98726a7f704f47df536789664d9a7b8ceaf1ee13a76217842b07ae3a72850c3f3094219948508fc4a56f4adc3b188271ee1415e25c838320ad4fe62b2846ca7ef0cd42c553f5825e13ca794c39d1e514fce06b8f90890712a424153f18e16162a9f7c0bd20ed120e1c28482a7db1ebc22944838cca1f0c06c8482a7d7199c7e34df58ec6209c6fa53e982ea1d463a88f0ea7cf42b482c4fef8d421d2a298c53100f63fba730c1c7038a08ca529ce6114a54d9e0ba80d727cd0d4e1a9835aa2c71a649b34fdba2c60bca2eac03f1fb500be01785d4a7cf02f492753e587420c5a9f1c1930fb64f8627d859aa19b007c01181872075079e86690af03cd42f62968079094e036c07d87350e761ee43f090bc834b069405493dfa68203a27b7c4611edd3aa60248ea8a7bb14e47604e9780723a5a158c10105614c062c290ae9ceb39d401c84e126014f6e00980c6a2670404899516b808245aa9ecc5c70d6d4f5e05f80bb12554f5612a865ca7a709540665301a602048a9e8c40301214f3e58c84f2a79b04bc16447c38ec6209c3af87bf01b219943e153cba56e37c477151ab903e1d6c8d553c980d2039a857c04f215d1ce60a8851e882712e481480d70e6a1ce4722879b082606629e3c6c9062d4f169398735205112061f984a309013e2e3358f8aa2fb302c17f8bf49e931bb461045298a5219ac3ed87b91d5e3d248be53c3822e13929e0c6a31db94efe0c085689f870d347e153bd8daa4852028c13100a14eee01e80912773004c06453b78b0612fc23753b58af2045c0c74fa789463e9a703c57d017a381a20ac0db01f5058620a811102ca1b3c0b053b3810e05c295bc0d7256d4ec688a859e8ea34b943a8539383b24e4a3dec3810f793c3609e8f0ca75f17cc1a882eb08ed4b7e2f492dea44717cc91153338396071c18745d58baa4cca925c1810dc60ea41ab45ad8b5a07d2687cd1118ae10346874d839b061034638512983fe44a492553ad8bc6195a77ac58507a611b23fbc0bd1dea1fda577c3971dc637c45774f23a2b23c8a9d5ce4f0c72034412853a9814603229d3c017003a039a9d2c1cb03920d6a9d1c4d705991c9e06d8726815b02b407353a187020dfc1bd8a70a5773b3495d539f8c5236e28afc59522bd4e760a68806a73708446b353998e0a147a957c5b5255d4e5e8f38f9ea61b147c31e930c9dbf052476f5395897218646d64b0980762c241e647a984561ea29c9c2a322b608cc9c8c0631bcd473604180891ddb009474391cc9c7b12a48c04dcf891603a26aac1a301d1354e6e78d550bb2354a6e7c5e10bb6373a379c6651dda3f7227ec66509521b547c287ef0f723abc71e84fd0de5461e33391869da305ec768538f8d7a3dc2772c52b1dc93e767ce85d0a71b12fc982538b80de08029c4c23d05014e1e26b851ea70b1c1c60653838b02203c7c0538183ca1954140937f8186031401251d5a5721b8c36483570e3e3a1a3a0c3c10e813fd68ea84f51d8a11a429b8ff4a6fb1c1c33b514189aa135c2ae855f22814dee2f383eca6f318bc12053778bd21c62657c0130016023a655ccaf04ce097465541d58bae0752158c2ff05614dd610481d4a16b42d48598428a6e7055c994856703514dc629f8e9d004a020c214536f80be421a9b6c1570d923f8c18b866f1cbd182e15a8e0d0626182c72f525781b2460492b52e58f7239140ba92e4a6d7040408f53699ffa132a9b3c2ed1bc14d96778843d09294d8e00a801b01cd4d86371870ca6bf041c0c3456d8ada15bc2b98a26a6bb192c522535b90f60c7443f51078ae6441c3a987dd0b3d4d662958f90a14b10d424c864b214a167a9abc541222b434407c42b19ca61e0c88a85ad05612cae35e86bf1655202e29586191dae202c3685355808217a40f65353965207cc557535189b2134c09c4eed9dda1202911c2ef24454d3e0558252a69b017c048933d8016039a99dd33d26754d2e1d4818124c71b8c2ca9262882713ec27f8412a69306043718ec91f620d5a9a3cde721d605540d441618a6213fc0b0841289e314e427840518a6e01428c1c1b10b653c661cc9159056a0d4418782f105e607e40fb8f190d5a1aac12485d0a2b30e648ac4d4f85a60b6c6a74eb3a20a3acc8c153459dfe06ca9a1c6390c6a0d5a9a0c48d09224cfe1fe80e28cc319840098200a67b098c1308cc8a677351c1338cac94a7317c5294fd78c82093240dc4bd10353cbe6fe80d31fad15062b784b10b3d11ee3f787f90f721f8c2cf85a10a8213dc23d4d5b886a127406d847f1e5e356a99cc10702654c2626993089ee30e0c7b85177897245da99bc08d1d2112de25b9176a6531b2438447c3890211fc27e8f488df7129c8c087db26521f0a241c199032e13fc280854b0a9a120c77686faa66b03640ba81930ebe1cec6ad5333881a0f32998c271239d)))) (q (q (q (ReplayFast.packedGroup 6 0x16442d190cc82bf057c20280ed08fa1c2c47384a50a5615c42cd87df0f621f7474287db1c8a21840ba84990df64b942a48b1111ba14046a7884b1ded126638588e710c2129429585710b361f6c722849888fb057c46c80ed080a14a447384a708f914a646c8191036613541e2853d090623a48af8323118512667bd883a81db057c24c858d11ce14a441d80ed066a06bc46c458d893214a42c685a111a60ca442345a1a07603b22c6c0ed003e00646f980ed0a5216340d7867a8b1b0cd419188388a5303b40d6849901da14a40d588fb003e00641918df311a514a6076849902be06b4473449f8222163224cc0ed24fa06ac0af85a11076126419488c28933101424c815f0b42236c24f883b10c238543ed87b90a521af4416452982be168441d84050932236c24f88611c2a1f6c3dc85730a5220b641688e88b43166400f80190736039c7df851d0b4121f676082ef09dd21de17482eb09e916862e485c3250a1c3224cc8770b421a8424c852b080a0f0c0088023003e006481d887d0a6e13b4760856b094e166c3ee87a50652462c4648435017a420a43ec49910ee168481d86a310f921de2d0852b080a21dc351884490ef129c35084ed105621042b88435217602f43ee86ed2099168624c852b080a0f0c1e288770a6e222c444903b094e20e42d086bf0fbe1f9c3d8873f0da2184421680730829222629b839b0302165c20283c30022008c00f8019207622344448c9309de15ac194918b119202f4852488982220bb4177835106aa1b8c920813d111214ac00f8e9506521f7c46a83370f621d3435e889902ca1b4482480731c39223629b84db080614ac1e180110046007c00c84ed09e63b0406485550ad645142ce87dd0f4a0ca48c588c91c0e02f4658833723fd222e1e18011004604cc92284f290ef126443b888b207621f2445c52b110a40ec444c32910b521f619488d090ef12642dd882b0022008c09a83b506e620dc81d8839064e20bc8a481d906ea16ca24cc52b02be101441d849910fa21dc4724885822e3b7243ec5c90b7614dc4308e9506521f6c4618eaf232e435c7ee88e890ef45bc76e449982be101424c815f10971a8c47244998d4220ec1e1853709da3b0443088dd0ad63a5421a84990fba1e949b99082905b101400f801901ce036c47a88ca903f0e0c772467b907e0ca419a88c689370ad481b40ed909603b42e4815f110a170c386849b105a19d40088023003e0064937832910f9126e076871302be2214386839d080a224c252852b0ae6166c3ef87b1215649bc80e86bb0cf6186424d888a8cf714ac1e1935b0da21a8435193f51121126e308861b22d221da076c15f110a101400885c90046007c2e18019093622241918335065621f4416887b1dfe2254076867b0cd6036c2d384a91a29126e4468891109615fc20285c90b861c2c44a86710cca126ca06882d0a660f0c8b986a10b020f1c35e86d51fba207c4108e850f621bbc36886470c3211b4261888a911b212c38588950eae06c4416449b911a212c008801f0936032405e85a719ad4f060ba8196a6e7218405e88dca56f0efc66551818e1623ca23ec38108f945be08b88609ef704fc0ba8b1091eb198c24048b98ae605d425380d91ef646049f1415f91720cec20280110b9a008c00f85bb0032057c2cc852b06d212942b8859b0fb63abc47a836706c621d442888550b2a45bc36492b7195645948c686af0a7e1a8c91f90e30992375295bc36310aa0d9c42880110b9a008c2dd882b256e1abc09a82f9066e076442652b790560cec1b3885106c621548b792b7066e213295bc59903b20a8c00883c5036a055c747923f1ff145be00885cd0046007c2dd801923160c9c42681d9197e4624357812f065220aa7b6c53f07860f142138429011a45d20afd2b711720cec0088023003e00640af8369231a1c2c2c0859109aa008c00f916f035e061a0afd37302be0da4415415f91720da49e0870b10ea057c7b681af10954f062c6870b10e94dce0d888b8a56f0da443951678d46244a45cc3611171384629f915e9a9f16148b84cab89aa0f1429c915e921f1af436e852b1c21243635188f891eb1b747e948dfa2aa416c8b948cb87564dca45cc36910c922763348d14911f16640dd486da2ce32aa421c2df1a9d10164368843080a0cd447a486d90da22e448786bd113a223c0ba8405256e23d244ec89d035a243245cc3c509aa2274486853d22be232c202832311e9227643688df080a23d443687d90fb63abc45c888f113a40ee00f80191be7039c78b48b9880a23d419192611196243c77f832b1171242e29c84ee91fb165c0c0903a913b0c8c46547cf832a37a2202d40b078617342dd87cf121a1624295886d28221f6c3ee87df1c1e1ec4a09890b0d5e133c35193c11be63c0c97f88b910860bd40d582b5111e232c35f8327028e1b443e8889d0c22101492c88fca82721b4a0983731171504ea05941510860ca4a098ead11955056a0594110fb6391443681ab22e2223c78581751dd2232aa09d4130d42502ca0887df0e9a1ec43e7890d0a560f0c2e4801f06520cdc465889d07323c2c15a84ef06a2093c088941502ca01cc8ad86110da21af448790ab24dd5056a05832911960e6400f8019027a04fc44780e71f7d504ea0583c327ea210c19488cb1e163ab4760541190da) (ReplayFast.packedGroup 6 0x2fec3cb84d709b21d9c2fb8be305f60634167833b06ee0c8408f8bf7000a10fc0608bd9088a112c14c8c05180e47e43c945f7839a082400080030eca394c1f4876b0f2209842ef8bfb016a134c3b38be3031a34946f9805b876a2fdc21f8bd900b60a6415381f5180e0a142fb87938c661e4a6f9c1cd0672057498885b29a4b135c4e6909d05091d9e26984d9007e0bb409c45df83e215842af84d309b2144428982ab05fe0c541ac87670bbe2f8a3b3c4d9022206348c489e08bbf00fc68f43e98bbe0002013c001004e2f2c3b385df09ae134c8778c0307d2300434186cf180a471460443e989a6107c1f48f8d08be32ce60487738dda30123b3c0010086177e5e085db81de2f640eac43f17ed009e3b6872b0412134c02481d51802009c60190ef26f62f04201802d00ae01fc2d6c76302ba16a66598be283ab01242698f6f08c2300c73186cf1811009e2698e7b0d063012001c0030412134c0ea4001841207c426985110a260c5c2d680010ee61d9c01381d58bc2176c2ef8bff180a302473d8bcb21f600de12a9396804f00043b987670a22144c0f883170b5a000e9ba8027005a00dc5e08d2517c50006288851303e20c5c2d68bfd0606082426980030f061d940008f6b03ea300c2d49375007600b45ff90ef1781000610484d30002015c9ba81d51782178460190ef17fd16b616882d526422fea001cbfd0606144428981f1062e08242b0855f09ae136416d8357059e2fec19e82ad055e000c2d641d1877e07c42b0855f09ae1364288851303a210fc1ab831717fa0b3c1db830317f60cf45a941d185b6176c1048df303a1381e383870e9bff00f426a84d901424a926f9c7651ca615742878bd900b60a647b58c0706062ff438386771ac3123c69dc5a70e21349626984d91a3f05ac09a4cb984c6095c6024cb389a613649594cb197ca058c5e14ca98a0a476a158c2b10e51319e633826704ba32e2633ccc904b635ea382c255054d10fe1dc843f0e1d12363338f84887f0ee40d181b90b4e168c0d9853d1aaa1c14246843e975f05d45d0c6d527952c469408ba0891b164c2ae8e50834b12340d28486887f1c1c0d2843e953b17ac984443f9aaa1c0424387070346169c246855d087d24662da85b70ce5242600c801f01c5241e75a9010920312cc25d8bae890f164c28784870ad123ee00a801b01c510fe47d843f01c523ee033806b0b4a23ea47fc2dd05b60b7c69248fb8b264e6247ac02d039e44ac03f45ab8b5609021a5c44b03790d261a5834891d3042409a48e59952330a46ec1811e89236e2b8852b20aa3f1a46ac6a324f1121605084852791234e1d49348837b00ec0de48858a422212468c14f278d232629393c2918f14d49c148c384e239f216cc2d9226522fe3198ec29173177474b48b18d2a3da2420c3c7108101c60ac8070913f45b4076489984ea458244ac27b21a5224e79f80ec912314bc7d1488d854646ea0fdd33303f522261e08ef290eb12a497944e78a4a139a426c0092431212e06d91a88f6b15bc3da43e7a4520f9a423c12f24d921160c291b490834a2c0764071810a01c2416c68918ce40ba413c4b126ad1f0e4b9811713e11dbe372900c8ec7058c03f47338c5e02743ce87991cee1ccc1208369018106f62f0876f03791d462c292fc8def2a74108820f18f51bce379820904223512379cd3b042e358233dc5b727b119c66598ccb05323272294cd631b760a646834405880610020c7c6a31521057e2bc80b90236063a076c15f24fa03b40af8405093306440d944058932057c202836f11f5101620280ed0932057c0c885cd003e16ec00c940d0d5e03941b788f90d4603642d384a91a2d057e0af85290e1916362e485cd003e170c2dd83991c1a3c2c15a917106a21abc88e8549856a455c127415f893219c43ec87db1c8a15cc0af86e30b1a03b40ba84050a920dcc78e8b110d92051c45845498fb21f7c3d887dd1d0a1f6c72285730a561b8c0ba8eff11724b9c78e8b110a921aec0a388c91dee353c35188d08ce314a42c680ed093205d40af840506e622fc77f88d30d7e051c58893350eba241c3d88d4f1226459c29292eb0da20c9c47f8611113d16860ec90068b1b14a46ff80ec8a5317342dd85a107861abc8aa8111281a03b40c884050b92007c2e1801901ca1c2c338852901b212a444e4529893203b40ba8405092e1634261867b1202212429785288cf7036437987c309fe2c422c6c497093203b40ba84050cf604fc58893e90ec6163448488271f8d19ee0ba87511081168620280ed0932168435180190322007c07285c90b861c2c0d886710cf61d2c424467b8d4603643328d1e8b430f0c8b9817509521c2c0d88919108a1f0c8ee4499893216844394499880a1264076886b0a564ac485d449981da06442d081b50b42353c24c8019003e008c008918d0d4617342dd86af10e615c40768191080a039437b86fb077e500a2d0c49901da101438588750daa3f4c41188250f7e397425490028b1b1994484452989463e6a24cc86524fa057c07680110b9a008c00f85bb003221cc24c88510656215419a8323066620ac8c5884d281a0ad40ec84a78d5e0bca24cc19104aa0f0c1e385c90b76168c2d38659093211b4326923f10ce38ec43544999eda06ca23ec0bb01f1057e076815f032217242e686e90e1a)) (q (ReplayFast.packedGroup 6 0x247ec411d83f20c5a08ac11d022a265225bc00b1f750fa625b836907d1162662f831887d312dc2d686e307d20dcc59643e9896e15fc37185630da61554398870b166e16242958745035629840ba932f0fba1f9c7078e850e7e0fa459a86a3209e138c8c786ef031a0f24598864708da125c83b43e98dc606ac53081750a564cbc3ed8e450ee61b7c2aa83e924361d923b9c37907423d9c59047658a561b8c0d58a61265e05d43ed8e451c9a3ba459047458dc61cc43858b370a5612dc2aa896b1d2a1f743ef8e0f0f621e6c3a68f03166a1d1453087650a6e2cbc25a8ee68ecb1b8c36f8555061a0ca490d876316411d163718731096e1c2c59b896b1d2a1f747078f03166a1f6c72286df0ac615540ba813f1e7a4d641bc80d30dfe1d94186832924362c8478887448ecb04fc9ac80d31d2a1f6c72286e30ac614243a2c4951ef62cca398c373096f1b8c3a289e3096e0c744f944b78eca1b8c3a289e30e6212dc49286df0aaa0e84726921b07d21acc3b98a0524d20cb44df47738d4a186416e8d388ecb1b8c3a289e30e6212dc492886110be1b7c18e89f307422344726860324363b342f485e511fd1d161b1874513de1d943b3c907251d1d96398876503560d8c4d24765896e0d8c49047458e161cc62d689e50dc60d8c50144b78b5a12dc19789e50e1627ba08cc119142d12de2d686e3096e280c1b189e4896f1b8c19789e3096e3b444d244b78e8a0e8419787310dbe1b8c2b3855502ae06a494780d30fce1cfc3b1921b061a14dc25b89e68ec7055c1d08e268e631cc43a2c32f06522782398c32f13da1a8c42a88530dc6278c1d086c90ae21b7c37086d3066e47844dd81f91d9a0d9c4e682a303ba439c323928f1c121bba395c5e70bca3b022edd0d10bb517e648387d88bb715cc76b45ad8dc616a619582e0899339143de44858a6a0c321f4c53906190ee6034908e8697077413e827f0caa0322170c36f06c2278a158c4d927450a9e16f82dd0fd5099628885130625084626b84d30d5d07d619d8e2e839f073c61d41d597d230f42708c2e839f1b3c61e41cd8392135c26a86390bde17420dfc6331f3d058e10f912081831d149b5409b89ae134c719405b983a0a345fa4053880618a2000c00117ed00ae269850f0a0a10b421784612011009e26984d9259d00060008bed09ae13640298bc1004e09d45e5802b0546076402d82cd0bb6099202dc053178200045f6802704ea2f2c2b0855f0bb60d5a015c00117da009c13b8c05039e014c5e0800117da009c13a8bcb04aa144c282922317c605c416e818d02c6248494b820f04362fcc0ea8c02804f014c5e0800117da144c282802720b62f8c01591e5179606340b8816300b62472015c053178200045f6802720b62f8c0158207043a08ac5f98c0300ae17e404d8bff081a1d8c3948e5303ea0bec17f871717f5026e02b800117da416c5f1802b09a6399475e840305a20bac3b182b117f5009e0008bed1812026c060800117da012c60481eb0bd2009a04dc05317c600045f685130a0a05c404d80c18456009a04dc0531782058c0008bed09a62c645ff84e112a6016e107821b17e62c34601405380022fb402d805300022fb40208229018210fc5fe8be3038a37fc5e585610abe14442898357031a026c8e582eb17f60c4c17e833d13e5026e000809b17d903060008bed00a6017c1148f9280a700045f6822900a6488c60480c1225e009a060c00117da08a402992230137302413b877280a72f640008bed008208a40e285610aba135426984d90a22144c5f181cd04aa09d413b8bcb0166301404d8031031a0094029806317e606fc65991cb05d60c545fd82ff020226f442c871d04221cbc60180c121de112c5ff41cf8dda30220e6c00117da016e8b5912f0be6016a016c4030129000e2fe8002800300045fb400389ae13542f18f7c80030efc17082a7180e15742878001076e2ff421f87071ac100060008bf3054e301c30481c709ae135400186330ba2178c2f5805a800700045f982a7180e44645e08215005a000c0e68cb9180a073c2c5876d050a1cac8768c030d0630042428bd900aa18642d688f485c718cc33a42e180022fcc1538c0722322f0410a802d0c12000c0e685610abe135c26c86770cea1c1c3198bfd06ae32e41db81cf0ed61e441df82650b160b3c14282fb067205740b185a8854f0a9c16ac3bf05510a9e1df866300022fcc2ae850f0446089460186810cfa300460282d5092a0a9a16ac55f0a2210fc2d387090e210a9e28785050b4e131c264845f085909965fe83b70a22144c5fd8313067a0bf45a941d59d1603bc5ec41d1a1b2080208fc5a70e25016e60480278d9e300a001c2d105c20b8c16a8be318122fec0018c03042e016c5e584d91d1a1d9c5ff80271781016e0229350804f2a74602800318061034132834a8007135c7b4400185b600040ea8bf700b600040018bcb07720a9c12a8279180a07440138c0280b72f6414c8c0700022f040798c0117ee0ee43838d3a804f0ee42fb400380061dac3c887651ca6000410481cd016a0fa413080271812047c17d805b09a60ce4367815d180616cc1de827d0bef08bc15445df807e23a208fc3e9039a009c26c84d70bbe2fec16582f9007e134c68f4027839a0004001876d0e62009c5ff803b07d21dac3a382610bbe) (ReplayFast.packedGroup 6 0xdcc53545d39d5e4faa2c6c47d07324ccc0a782fb11760b4477f82b51d5a4654706826506a20c4c8918c5f0d8a126c2c681110256065448b89150a56035c4519359017202ec05b8143028a2c743918243048a1db43c580250ba20ab403485d303ca075c67148bb88fa06541b983990ae622f445d8b510fb249bc46880d709761f6c33181f126b24ec4630877b0286051405c80bb016e0a7438e877726f111f60d58a95119e2a6c0d586e3073a29ec947831d0fce1f84535873f0fea12ec1938a4708fa2a5c5c3837514b12e1e15181d92726401c308816b0d124664409866309d2470a23ec0db0cd203ec23e868900e629645c1c61122b5233e77588cd8fb21f843fa87e70e7e1f7c3d8852b119a233c2b9815d01ae12ec7c880fb276214040a18145005202dc38a872916ea186430d807e96eb1a2c37686d0952b06ac0ca8a9514f5207e06292be8bb7166440f85db141606ec497852d12064a1c3ed8eaf27d628d43b182b515eb0cbc4f6496f866a2df22edc88f15ea207c1af896f16ea2e1c2ed8b8f1d2a1f843fa87e70e7e12ec5c180d31ab6351423e8079016a2c0c56282a320d92e0e25d839f02ae232c0d4866302fe31848a792bd0cf2191c5818ac5077e4bc22edce950fb63abc7e38ee50cc619ac14d8b8b25d2176c5c14b8792de15b25bac96f15ea0d7c5428e950fc21fd43ed8e45027e14b47c880d31e563dec14d8b8b1bfa3b645c1496f95ea207c2cc890312de3c5c069815716e22d6c364926f0cc6492c9f2823d1d2a1f6c3bd81f105392dc63788b6d8b321c325adc32f16a12bd62cc81bb103e26242cc890312a625be15a87630e19254e1b9896e920716640da481f86be207c93e890312a60ca45ad49539206254c29692870fc21fd43ed8e4513fa2e1c5ba839d0dc62aec5b68a7b030223749a38b6f06ea2bd25b6c52d027e3cac7c88b7105363b645b64b718a5a04fc7c88f7b01a637f45b84b878a5a4a1c3ed8eaf13fa3f1c77286630cd60a6c5b885db25d22db24b1c4bb229d254e1948903925e2624481836f1329240e4be890309760e6c0c0892f0ae625f480a899f0dc623749a3832712a62dbc1ba896296df0a8c0ec9393200e177c1184903925e16644a0817520a6411240fc81f0652240a190c32113f92d262898fbe964f1bc43884aef86522dd254ac573144f12ec80a4905865227f2481c32f164d207e4be831d12dd15b64c4832f16690e1679c8de486bf3bdc1c28b9d15de2edc1af881f17690e165a48aef176e1b541c2835f176a15b4513890512060ad48208a951ea21b1424d899b90620e6475c82431bba0e6415a826522463ab4706818102ae3c5c1aa8c5f1cbe387c79185eb24110e165b78323173a0e1454a81ab0652266a1c2c35f176a0e14577c35f15de06d45c38b4996920dcc5134b8795de2a547798b8706be2ed494787db1c8a3bfc513894316dd2bbe5778ef7970e3bce1b48a2695df2bbc4cd81ab173a0c8c77b8b6e95df06041978b4909a20ca45b7435f86be2a540d6899b035e3bca1afc35f173a2bbc0d8899a95df04fc1af8b9d0e162edc36a8aef144d3c2e09f8fae9de70cd45ce43959ee21f6a1c2c395176d0d7e7798385176e0c8c5b7835f1def3bfc1958b48870b3bdc1c28a949def06b4779c33513350e161c286bd144e035c7b993c086bf2e1c1af8a269dd312e406b92ef1c8f391c7cc4ee7850e3b9c13e4215842a31ea773d2b523f93b7689d933a90fb39c443e4ed1a15a3fc25e0c5810a6a1ffc3958bc09d7714d48f592b517813a5e3348f88890f160c45040ad80d6143c2b4848701593a360d18d089d173a2c42f836f11ad3a2e1b0836910c50b1e1708e8a8233165c16582c726421a749df4115822a04644934e8b965a0da44f24e839aee095c6a14e7d8d2a1b32731c2571ae902ce2a98557016534f67318d4704ba34f2731c2632339394e15d8e8084a302941284e51a07a07aa010d14d125d003e0078021026a46b2694c39717752fe616e82d31a512f3e5e7825b17f11a7e2e786c5004a0b0c34f4e3f802a002409c4e33a00a385496a4e2fa7ce3b02713c10d030d387614d8d069c2b006c00680c69c0705ac01f8132962b16d47da4627873a189c58a86c7203937ce2f486269be30e844684d978716065a6b0c073219d356e25d90311bc9351625d91151bc934e66f88eba9a4b08f414e4d1f89da0bb46494cb9a38e4a3a0ffc1ff061d32ce706926f056a07fe30481fe987b12ec3454c3b8cd2356a604c6d5028e3f02603c0df1c0930162e08e82980749cc33387ef0d0d06560ca87d898030d44839835683ff07fc10086c9265907b62dc81ec832f035c0bd81971d6a44125ffc14d260d085610a8d4497fb036c7c54bfb97f628fc1b489a097f72fec5fe8ac71dd626fa5fecbfd06d227225fec38917f726f41b48ab297ef3bfc3864bf389c21bba5f6c7350e7639143f093e103252f8e30c84b90d112f6609b88e905e509361279025049a06142b44bcba7422f2c1c3839114fd2f2e96e8a72978345cc70182c891bb0ea446e4b0d85d6472a181c5d9006a0f3217fc30305fe365a54ec0ab01cd24b64968e3f129524b671f92d2920f17bc13b916b08be09dc7328b19045610ba42cc66912591e4e2c288a08f231ab47624773a12604da3b2c8ff2436210a3a2c53521251cc605a93888b5b))) (q (q (ReplayFast.packedGroup 6 0x1fc0d589b280ff062c03f835f0c9612cc0cb89fd071e28d48c38eda871f062c0cb89fd00fe0d7c2bd870b09ee28ca0cbc18b032e01fc1af84b30c960e3c6018a34871f01fc1af84b303161c2c9378a330cc631820cbc18b1416062c03f835f032e28d41c788230fea12320cbc07f06be12cc0c5838b032e1c2c519454187320ad424d83898d8a0c4a0c5c56d004206ac03f835f017a12c42a087e70e7e062c83b87228317062c010807f06be15b42a087dd1d0a1e9425880bd035615f436e8a7b0c960c9c1ba852b0a86114c5238a590dde152c0ec83888dbb15b403f835f031600842a087db1c8a3be4466418b831600842b6859917ed1b6e04688128bb742c413f456d8ada008403f835f035606c454c84c916e515b62b68021035606c445e8a988adb062c010870b1dfe1ca20ffc66711b5062e0c581ab0041062e0c5807f06be15f401080bd06d22a1425980d720ee2fb40d88b8c804300840d7807f06be07fc25989b30c96008460186f48ad700249dc41ff804206bc0ff4549817a15f421a92e527d907fe010854912822ebc0ff454980fe0d7c010870b0a922a6c33386d51f0a1fbc7578fc48a9312cc05e84e981ae391c83b44c987224d9a18dc5c50b9619d20ffc70b133d062e0ba81791509008618d892f120a062c010831b00fe24bc2648af480430c6c4978905063624bc4d98a3300fe161c0c581ff004228d20ffc86f10e201fc0ff8af4870b46dc263431b870a254c1c284e900fe0d7c2be831b1d2a1f743f087a51d0a1fd405e84b10c96150c34586cf0ddd0c6e5a7831b16e50e263508e7f1d9d0e160c5838509d21c341ba83890736060437188dd268e2dbc55d44e980fe062c1c284e91e2e034c1af84f9817a209a274c07f03160e1439884c982ae3c5c1cd8831056a182c95c8f5122ae076436286af05e216ec4cd438592060e1223ec5630aca0d521c4c3b50b650e1627c899d153201fc2c3818b027e05d44898911065e2d3c45d81ff87320ad41328eb90d9249bc7948efb108a18fc0ff88050a92456483482f1008a3e3a14dc4af0c960a6a0c5c18b14160e141b189ec870b062c505892f070a241436d892f00fe0d7c2bd90530e1a0e8436484af0c9642e43ee87e106ce3a143fa89db0dde1a841c4815706260adc19b89c703b20be409a803f17061a2a1c4d05300fe0d7c85c87db1c8a24bc58789b283170e241b4807f06be0e144c48e950fba414c0c583751606192c2578e850f4a15ec05e8ecf066e150c0888ac50dde076480b429b85361a1a1c4c3690ad9062e2bd854b02f2262474a84af0c961f743d2818b08a50e1636e8b8c86fb3b4c6fb8fc680ff13a40d8837d00fe2414497407f888a01fc274837d035e06c41c4856b07090e26274837d0e1613a40d88baf0bb50df627481b1088a01fc3858389125e28d4816837c871313a426481af03621cd41c481750e1606c45d0847c8e6b0e6475c823d1c1a07c415a8f110e1606bc0d88735119e199c7e388230efe0a7406980db1c522a5a467c1b1035e1c2c1cc8e0d1d720ad47888baf0e6b08f40f8899f15363ba406b8bb11f32130c3af877f053a198c3348f7f1771132626484e9141606bc5428baf0e162e3a274c44500fe28cc3948735088a01fc51981ab153213a445ecbaf177513a6222807f09922e3439a8a3303562a641ce86e31dfe2dcc1c880d706ea2c6c1938adb27260a8c2d08cff02d613a48cc48bb97761af436a8d2915491cd6386844500fe26742648b8d036a060439884d123c51cc6519872986e62d3a1c4c38914d51bd63858a34899313240d886f487e718641f944c989921c2c37ac44500fe1b761b48a328bb72bbc4cf456b865229ea27cd1e31339132626483691469132638681af09920da449744c986d21fb44d9438f871e28d21c4c32f12810e164ce81af12810df651981af136501fe1af807f0bb60df44fe84c9070a0df44fe81ab071226ca27bc4bb26490e16497890506fb0df41b08a1686fb0df43b389b286fb1bd425d815706fa15c41d086c910de21c419d8de50fb61f7c3f3877b0f621e6c39f836713b60d8c4f693e5062607c415b82b9066e271c151871f03b213dc5168385143e22443768e0a89ef12ec33480db18c203e414e86470e610e166fe92e915f644249c0437d946a1b741c28a1706fa3cdc4128eaf0fc612ec2b59287145a13dc5fe438589f20e1437ac1ab125d0e161c28a3489f328d44d986f50fb64a1c27d84f9153d1be62aa856308dd0c1e25d83068bb70da403f447d96b6267a03fc5db00fe11f22b5c4bb0e6a1f6c3f786f91e3e287c2b58f2e88fb282c23e8729142e166419589ed1dfe2c9c51a472988fa06ac1cc89b30a5612ec06b92870fb61f9c3f0877b24e61cfc3fa8a3520ee49bc46880b50cc607c48a78687257a0a744ed8647138e08f4151828288fb27f423e84c98646285a23ec9fd035632e44d940b99df23ad4943407f88fa176c2cc871300fe06ac542407f82ea01fc2648b7c80ff238c470857302ba14ac94787df0fce1f843d8873f0fea035c1ba84bb26b22c0c9d880fb0a02050c0a280b9016e01cc38a872900fe2cd45ba86110c36456c562407f8d4a0cb4405807e88fb11f493e48a3818a46f23c5c087046113263ec84c90fb5163624a80ec88fb0d7c2ed847d035616343c58eff16e22a6a3c5c1ab0e47) (ReplayFast.packedGroup 6 0x1864209486b86de21aa434c8f106de21a27dac36f135126b6545836f13593c4e2978f129f4b0cbc59e4fa3896612e45c943e3818a0f8a251c61909453e7659e831d16c53e6e0ba8a7e9f2727c419789329f1b199ca0247a38ac21e8a7c5c23b046207e454f4f7b86de3dea7c4c36f258d3df61b792ca9ef70c8c4914f71876a3dc24e9c91b13a624927b9c7f30d1524b607a8c9c852b0a544964f7186de126448d4c6580fe285a14cc293053231927b7c6a312bd335e65d8ca701ea345265dc0f301de335a64dcf6f197603cc64d4f6f81de03d467b4f6d84e22c621f7c63307dd3a3e0ad8e8e9ed738540c34a1f878a0f1c50f4f6984424dda7b3c6952371198630486609ecb00249ed4f5184aa093a7a7c3d301d53d16052826f16153cfe19489709e7b09d4802480780c2201a79cc255018d3cde2ab93f89cdf15547374115822a25b279ac55720253a7e22c8e9e9e5f18ec3394c8b8e72322a480c4b912013c8e21b90f69e4301a48434f1f812e421a77bc63f1fed3bce0b781690a3d3ba62c2872a8e73165c39c4edb82a206a25ddcbbb047539b6020913e81cb039476d8e6c9dbf1a8c0104edb80ce03921f5c40307d53a6e12c8e9a9bbf3a6c8338dde9d3700cc74d4ed380d22a7275ac5ef04ee45aa4e1c91d00f6270a756c0db142939fe73f8a03070e27d21c6c38d06f60e0c5074e7f86f60dfc4f94d298cce34a2320c641269d252e4c7807d1295397e06b80db151d391e1948b629a6f18644d64d298cd228c2068c639241e0344129438d94060e3450d4d178d46285a392c64b151910d621a872499c7199c4994c618c9628a2601c64b173d2c5e326864b162d2ff62dc85c70cb12df6840847108da157486447bb8d462df2392c58f0e4a1d6c3dd92e297ef0dbc05e8a8c97db04cc99c9206977700f47fc4bb9843a21b25dbc5391d7a4f9c9ee46378c6e40622c4c4d30b112ed603d807915952ec60ce8df8975705740d94b419c3e2d025d4c36f0362162a365c0bd15990476365811c974701242364b9d8d421a8c278807e971f198c9944917856a245a5c6ce3d09523cd25c5c0bd0a852e1e066858521811316269920d098a147a5c1c58509e12a563708555195614e40978a9496e73b1c73846658262161496b44a1894218643324b7186464c0a5b7c3b509311ca6334872896cf12e47d243f389520fca5adcfb309863ffc74e4b519a2e345458a91e70ce9199633286890fde1ee475790a0969f159480c444f889e45525a0cf3b06ad2cd624e93e8964f1b249f24b1d893a4b9258dc3a11c990d6e371835a8607112c18142118bd60842587c2eb23ad23262bc88c8942f008450b4a598a7229620b0c52f02c123de95c91cc88ab23dc22a4b03874e4752448c4b911211dbe28b8ede8c170e64305453187564db2251c4a30a611d162c08535050e09fc05292928b13378c94943538dca3f2a0a9c5810a6a164426990950e8a1dbc946818302a60d4c365858895eb061421d8ee095df378c2374adb9d7a237a244c1810dc63c5c244926e87b31ab41ec9172958b1ab49464abb85d20b2254fc72b0c492a6e0988750821f049c0874a998eb61eec8004a97890e0ff4743466b856a3d42240c66b09012a563c885d09523164c36592e0950b1d447434a7b9de23b222c6c3c5078e1632535c41901250d4e70f83530ba129660968750948f0d4483a8356946b4d8c6f7463d8f1e18f2519ce1f1f3928b626992b50f11287e24780ec93670f6427946f58c961bd24cfc7850cb126760c69406922b24541794265856a3ae418791f304ca091462f911c933704ac0f182f0931315840d4497d85322a8a4b7c9110629254e00d80c892832384238847307aa3f32497c4bf086e43dc10083fb0c123dfa48bc1d922ae245679082f0922712fc7bf49118a3e317c9c5490582ca034c9fd48f7838e071411848e382b22014743929a91c3195488548db82564eca35cc4a10d7123463318870919f160c25f8f5a919b055c77d48bd844a22ee36483ab22b921c676483a90a3a3efa1adc3a903020d6a2a4c49d0a9121be13f92470505209e631933a8ec308ac15447238b821c8a39acafb01d11cc603984128e53036c25482a101f61a240f8807324a11c8e2e386748deb12bc343456d8afe4a7a240c0db090101fe1b7807e88ff05d40c5c3970ec101fe0c5807f004211fc0d68a9088ff00840ba847f17422eaa23fc02100fe062c29e859111f223dc2b68b670d7e250c264875d0ebe0d7c3d887bf0e761fd42c18375064e162c568831d16821bd45cb808d098641f423f81671746065c99b925b0b82135c36182468deb14bc30c86dd89722dd22b6c02100fe15b477f8373168115b61b48b7c8a9709f4122845489d3169c695448d833a15a203fc48d00fe13a4191897c89d30cd4246447f8cd212a406d868708fe03e43238f4e891b008403f8b67065226520cbd2e907ea3d9457d407f804249f4010929906de1234010899517522eac03f835f017a12cc1b98b41056a23742748a9080ff1b2401088f700fe2a440ab85a7030226e42688197026e1acc5a0919b022a34da246c02106d225bc4c4438f86260c5c04c8227044636b20cbc58311f223dc25c84a9172e2e8c29d83f525d237f47aa80df01c2136426b802515f6031492a8f5a83170084389407f832206cc010c18b0042)) (q (ReplayFast.packedGroup 6 0x23744a287931f0a2c921d7c8371d2a1f747078f03004205545b683071d920d2c36188dd1bc20c342c2887101a60ca427c8b2486971f6c3bd830716da49bc78b866301a622ec92581f11a490c1e41b832f106e0554183832912a10c3628586c306190c1e5b6815507d220dc7f18663060e22141df876311360d2c2e3855702fe4ce41d78f610cf242bc13e45c7877e0d2c0be8e550f1d0d2e1f483bf0746055c36492c31fc606a445d90fd00d244244b485c7059a006c00680231bda0d2c2e845c78b8e474c8c2828321ce037c02380c88f1f155c0be878f25b24ffc166489b82aa20dc5b684bb07d23f8c3318307110a0efc3b18e950fc21fd42c2889b075e042409990af018a3eb4143489b82aa20dc5b684bb07d23f8c3318307110a05542c2859716da0fa47f187630c7a0efc1d181570d924b0c41b89690cea1e4c0b9817d02fe395433c889a92d317043378a350599226e2c284f507860f84012871f0a5a4804725889b04fd22161ba836915c10c1e74a87e10fea0084183888492bb0cbc41b495b80f2356a4acc243180120de1b988368f27134c3c94945946a38e241bc7d90fc21fd43f3873f0fbe1ec425d895b030225ac0aa895d07d20e6c9a393a5106e25a41ba852b0d7e0c9c4ac89450546492c1ee824303b62dd476d861101a6396c11c496b92b625749378f170cc6034c92588bb047a07c43ec89618fb61dec14e495d86e605544b987d90ba61f6a4adc37302aa0da44b5495186d22c824a7c37312e525369fe8c0092930dbc1b48980920b0dbc88148d186de0da45bb48c186de0da45a9415582aa223a44dc0b525923fd241dcfd7218e3f8a41cc3a51f9120be1b78e4687130ae41c446e1963221da335c1df05f119067de881282ab256c25d8b6d220a1f9c3f0873f0fea190415181d902aa23341ee44c5a496091446e82bd1f66076417c85a10d5a390c53d43dda07623447a3415596da0e8c4ad83dd0c820a8c25d91050fba0da433581d90a5a1f843fa87e70e7e1f7c3a68e0f0b3240ec7a38def0cc646242c681111e060ca403f88c1026219a45ac8155219e05945ab813d23861ff20aac3a3211623042c681d90546165c03991bf22b6204c1188e1925d214dc311815526ca1312335c1d9097644143f087f50fce1cfc25d8f470cc64ca446586e101a64d3c9328d448ccb1ab409882f88c830f744ad8b6d074619049258243097644143ee8e0f1e0601fc3ef874d066e20b446e87e10fea1f9c39f866500f619ac06984f906522ae468f8ab68cd7060495c8fbf10e214343318f850d12226c1948edb15362ae2332c52d097603f46ad818d120919061b483dd16da0efc320833706522aca320c4bb220a1f7470785970d92055c45d83371e0601fc26989110a6e18a404a8ac30c3201ec63d43dd92b62db41ee836905460e8c32081d9054612ec88287e10fea1f9c39f87df0f620e8c7a3903b0cc621c44ba86bf0a5619a44c38b750c2208cc42693930ac6490a320c1d9097644143f087f50fce1cfc36481570cd64ccc18982b9023a0da441d904f207a16dc33190e71196238406984f913090f76295857306d22db425d895b220a1f9c39f87e10fea19047b588dd057a492c12183a325721f7c3d88665128e1afc5ba8611129a0f7405e818d129e503c68f807e87bb20bc0c093b101fa034c06d807303523b6c438895120fe0f7457d46658a56237415d86e3097644143f087f50fbe1ec41d1861b064e4af434588390cc619a4325870910e225ec4bc851d0d76038457386650da119061d186c902ae3bec4a4861b257a1a2c33186470e12232c1df80d301f202d4320828292b72db41b4895b0fb21f7c3f087f50fba383c1ba8f0300fe25841df84d306ea165c1948aed03021b8c92590250ad21614066865d1e4a2574579496187461b2479481570626258433186690e122c042aa91c11ffe2bf24b0ced91f0a2bf468f8afe92bb192c664495b8fb20e8c4ae8831077e14ac92586e3030212ec1b78375208216cc269895b0d7e1f843fa87e70e7e1f7c3d88597268e40942b48b750b0a18444b08d610471413e2e8904d9d9a4ca431f863304fd3dae4ba832712913aee0518f6a943f287c8464e6da4fe468257ac21f1cd9152e905854a952f007457a4733878a2a5a0cbc4bd032d1a7e2c08eba834b0694248425f84be1cca244c597091118f6158863c8a2b173434f40ad8a2a02b2483c907201112162c08484a0930dbc950504583c60be4022827ca083225c193895a92bb0dd44ae503d89763d1a305c1570c163c5a818c39b03b20a8c409923b206140ee0698e5b24753d1e34486870c22191c11d8f47050d07f689381fd206305547df4aa7886e12f46fe8aa71eb5405e19a8924a02b0ca45b05013975e2a1a806cb6906de27fa549c9b706de2a4a6d4c36f141d32ce6978da909c236f21adc1cb03920d6c46b4ae783922b9c3fe482d874e32ca252c4a50cd220b2800c12f20012e0e35086a317060082332c6a10d46199401050039ffe27524d9c537136540062c2929c9fff12e403d87b10f361d340b088909fef192c7f8c0d71a0d3f767ee89c300fa24a27eec15d00f2270a08ac4db06de045c08a44fd936213f44db417b82f6280a7dccfe51f713f660328e289f9b203c6498fc781223f1603080651c553f06293811702c93eee19189ce91e3) (q (ReplayFast.packedGroup 6 0x14e4269812b0d5a0654043808102d202346f3923d04662c3c783835522e23a1a0cac12b0dc6165426987d50a3a053480e8813161e0d44783863f049904ae371812f0a724fd417c8ec702560f0c7388bff011a379c0ca8238828b0be40a282f488032544003812f251e1f9c39f85390801092631486270b6a0922200c4bb01ae40a47869358841f083c6b3429b88d24ea2132d2b91dd909263138631136507ee2fe901c832b394c95c80251d0e0d541ab82bd04923eca0b1c27d050e091432b415f85d22dcc279409789a6105c04b8e8e828b0ba49e74129856a0c3c0948019247104a675c824504860ad41a9813b05e20bcc09881290d5a07ea09dceb90486448c95c81e303ca2014132411388da40e423740f786d203dc08985c70289044e2e380f702262a0c94787dd0f4a3a141ba8a5102be058c5384103817a12c43d285730276040a0b1c0070b8e15cc257864b064e28fc194893d025e487c3508b8b0ddd057e07b85c7251e1f6c757800712a2050c9f58a8881ef0da407b8113251e1f9c39f815f09764fba0afc373166103de1b48195000e14e40ba857301ee4a3c3ee8753096202f4787864b02773a143d28543102a04ea07bc0f70226100207bc369000e0654097853924d601cc089815f251e1f9c39f84b1017a03da0afc00702be050e097853924d6053c269859519561b241d08df1101a0e2462f820102c645ec17c86ad028506561b481950fb21f6c722829b128625d2200c7d90fb639144a18b56832b06545b686c9000e1f643ed87b90536192c83c898701ae14ac2b98f91027a4704705898285371f643f087f5032a1f6c7228f2b05363e6219cc5b70b7e41320cac113130a14b409f93f282bf06545c4413b8f4a044427983c925b5044e089833902be04ec1b983e9000e16142b987d90fce1f8439f87f5080213dc590440189761b241d08f1d26522ccc33190771db202d497a8b2e82270dcc19c815f0276044a19cc5f902bf04ec2e38369028b0dcc530413b800e16144a8853909e204bc2778d4f0d42324c1e4836902762db43ec87df000e134c29c9001025e161427886ab1926050c27783c90d4215cc25d90e909ee2d520a1c595235a0e84364915f1be249ac406860d2576100209dc5c715021f6425d86191fd61f7a08dc98d103225d2089c1951671040e2b987f681fb076415180b797fe1b6a02ad2c10b39001e010813b000d00be0898102800f03f45b68055004214842b9859d0fba1d4c0ba815f06ea1f843fa87e70e7e1f7c3d887db0ef6046c4a884bb0672035c27b902920ee3e4405b8501028a050c22988af0d4622b47a680070da21e64017445389760cec9378df10cc607c414e86870d124de43bb879f005e3d3207ec0210a4215cc02a811b0b3a1f843fa87dd0f4a25442e3887b09760dd45268453073a1b8ca078f4d094a0f24532853f0c3e0fd407e8a671bfa12f447d88f70851187e2e3857314d2036c4ce44538236171c01085210ae616743ed8eaf27d629ba20acf5314b9046e08d857309ee046c02a895116da3bfc20a8021097640bc3f3873f0a42035c814940f1f2201cc0889274882b00841ba86e3073a1054a07811112ba1a8c25d902f0fce1cfc3ef87b10a42035c7c884a50a022adc7d586d0882b12ec817839d094a2bc208dc0210a4215cc2e3805516da16743f087f50fbe1ec43ee87a512a23bfc1ce9195082a187c29f811b08a60fd407e940f0d463d3435f832702220f24368907d0c22206c52244538dc60e748ca852101da23dca0786a31e9a1afc08883c908a61b4208dc5210ae616743ef87b10236503c3518f4d0d7e1bd608883c9111d187e1ba80210a4215cc2e3859d0fbe1ec4371839d0c3e13e4a07832702222574521461f94aa13e635f92ea882b0dd429085730b3a1f843fa87e70e7e1f743d286e30b8e21fc527940f1e9a04441e4841514f2129453a853f07ea23dc07e8429097a29da252c7e10fea1f7c3d892eb24ba3b6220ac4bb07e610542528a7500e6114e3089318867312ec29085730b3a1f743d280bd0c96150c29085730b3a1f7474280bd0c961ed45f98ece8237171c1ba8897064e293a07ec4bb0ae602f432586f509f2114c33191b280ab0ce408d80551166008429085730b3a1f9c39f87df0f62035c07e8f908673008429085730b3a1f6c7229011023701540108369113503f62808145028612ec3518f4d25d61b4483b86151111015602a80210ae614842ce87dd1c1e1f9c39f84bb20ee063478240d5a3ce1abc72091b080ab008429085730b3a1f7c3d889510b8e0dd41b48a51281e044402a8a710d7e0c9c9758a3f20fa2a0202ac0210b8e254429085730b3a0da4a0781130236044435187e70e7e1f7c3cd87b106de06340a782fb09762204441815d01fa4ec4039805501aa384c38a8a810f1a187c19c4969944e292a4aec5a1272525462e38902928b2c54100489b8b8e04ec530488f8da2184492c47cf8f9e0082442c5390faa236c862466b85da2ffa095c12b0cd520de3c983fd1c350f8e32a8fd107c51e3e1e492588ec7072c79645db8bb60a1a33cced7096a187496045c782aa49f2253c6290a7e4b7a1d7c67d1b610d2e0e585bd038a173c25343078b822c5465f41558356223c4ae883702aa2db41f483071d2a1f843fa834b0fba383c7818021075e198c19481810746) (ReplayFast.packedGroup 6 0x24841b18924827726941b189a880ab0cdc09d81ed035e06c402a81d10de20da44b541d1827607b40d880550b3e0da44c6413b866e0742094c2b5025204ec0108fef05e507460f6854300aa0e6425781b10e16126c0d785a71082074443d449b8732226c42482b502523834257849b027643644a282f28b3f1c2c0f64573825200820e8c13b056a04a470682f303a240da2a1c1ed00aa1c2c0d881af066e0c9c49d8baf12fd0e1e031877515ea32bc7ac90a68573299c45d41ed8e1a0efc02a81ed02aa0ae40d5838706d247621c3c3a30356165c84c924b11ba182c4bc86e32572394c9a38245057a43841c384d30a86189c5a08ef10dee1bcc764809503c6181c29b8c8b1db5150e0f286ad0cca4bec37984ed0bc6176a1c3c0210d460e1c31386af273636e21c3c1e50de6401c2f192b3050d0ae60aa81ab2391086e08884e683db0efc1c38055043607b41b48a2a83db086c1c381ed036a015458d88af02860ae401080d50d463084296853f0c521b6a10dc1ed036a0e1c3868df11dfe49bc12486090d66445c8908e3f17fe418c3148c81043636e21c3c05503da001c2a181b4849314e4269852c83db1c3402a81ed0491083e1c3820f150d092607b83271271083e1c3839116b907b61df8249073a1b8c89481b500aa07b40108007073a1b8c89490e1232a0c9c30d86a3041e07940f1862704ca1bdc02f8a7d01ae3412107c6f3200e3d5c0b5820f190109261df839d0dc644a40da805503da001c4c341ed8a72134c1ce92b90dc616540f6815f025e1ab412486f70de6078c9d78b0f048a3c1c1aa91711d0e3bc49ce41ed873a25e429c81ed07fe2614379416f8d82249202ac57302de015433c83bd0b3d1b064998eab1235167e0d881af066e24cc48d859f01ae1af411e87e51d72249233cc57303620cdc19689208ae70154386416f80aa05bc0d781b10ae628dc491457392a61b04192857282df05bc02a88e30ae21e6c50089230cce42f46f2895b0cf227ec3f080d313ee1fd46fe878c8f371c544a9478d9f0a27e20b7c1ab00aa05ba38ac571144d05be38a852b0f361e3202ac70b13060e840b781b5077e015419b893080ab3f9c9998951056e4a3c3f087f50ae214ac19b861b097630f441580550c8e192c33188591256232c45190b692a30fa45c7895094cf49bc87e8f1682df260c53383bf163605bc0a182b9004203543518a65984214b429f8219273d05be6f88b1b03560e841f482b1265214b433190fd0a1205bc5324a679be206ac77f926f077e198c87e911700de018c532ca6501ae25444da4a6598a62f6c196807d1c22279a4c1c70b13060c9c19b8922930706ac4c1832713fe4a3c2b8852b0976186c06b87e70fc2015439f87f50cc619a481a868b13f627dc32592e913f128b61b48a2c90f72ebc43d41d1962a074251ccbaf157d28de50086d520e23ebc4d349b7940228dc65c89b6945b2ebc5644a2ba0262e424ceca0f1dca28324a7c52b0ae2253a4c5d01113e5261e19692328f371e6c94787db1d5e0c9c40e8a0086fb199c1be49859dd2189a4c1c327134d25ee3718e8706ad25e61ce86e307bd13f627e89ae92eb1b5455249738d7a1a8c9568f86870f0e1c1c58a7c91c7238c4e4493d83c6002c29a858112e5046e08d893c92e72a6c1f2496b931a2ebc49e495992363fdc4954953864a24ca4a8c5710a56186c4a7c4bb00a924e61b48b5c91ef489c4c548e393fe0c9449848b3941a0d8c4f748af86e60da459b48ad8aca155c237827b08d9227e4f7832f1261226e4a78932911f2d1c9518b4a910705d41978ba1156122064e5902d134121fe48e8957175e24d243dc3731271167e2cf89328ad715ac0b147f7830a1fda437cb4d10962d2a40ad4090ac20d52406c64b14551fde00d89588f6b2d341f98b468f4b0054165479b8e2a27223cccadd14922af440c89c88f1b26dc7a989a68bf300fc5f643df803e17e20f6c53907be07b22fcc0130016006c13243ff87ca0ffc2fc4751865224c238ac32713fd1b6e30d8db88c3f0c7451d459f92360a7e40e8a39053d15ce604891a85370c74491406da12a3a0484940658b7e03dc00389510a72100426985730b320a6c35083df07fe019408884eb22c60d4423e824307ca044c24b859f220e1f7405a8e85050e0dcc32385eb0dde1b4c1aa855b00da2db431386f309ee2aa21f2d2931dcd019629c83df07fe4ae426984ef0786187c12183e519261d4436d814d02e201943868595061a147a36dc025012605240b8461f87be0d44437827d21e64224234895287ff1614783909121e6090c00680c90bb617ac0b143df9c96488c8e584ef001a43cc783429ba57214e4269829b048609140f685f927ba3b1402683e5024e059c5b683c3004a0f7c2ca8ef10a3e40741ff83fd0ce917e629c85851e0e0f94279812d1bc2474c2ed43e58bf20f9402481628bf303242ed85ed02c507b629c8e4b27ba13cc783812d03da378214dd0910a724f747628e4b009a3fcc13e829b04fd16fe00389510b32150a2cec909113d150e29c84d30e1a14b60a785950d9224446f84521a75228b2258d2b903ba076c5878f672042238c18944af8582484222acb0f0d32115210ac61b0429114e402811c82bf4654097853909e24fd417c82f50aaa0f0c0f1815f17fe09920cac1430dc60e742ca812f235a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c0da810f010f32ac29c802522be021c096900a82771c34032815d115e01940ae813b03d907fe1198231275a41ec14341ed86e63cfc594413b83560154151839d12f201940ae813b0d6607b48318da283db0dcc594839114d9057602a82a301ee001c2e3839d12f206d409dc5392572134c1f48595027607740ed815d03f607b42ab818322e20994040814d047201bc0ff851e82bb14e4269821b02ba18840f6421ba57216542ab818322e2099493b81ff8d863bc41228a4683db0d540f68357048a4ae42ca8ef1203a07fc30486071de608e20ffc35706aa4ae45a08e25058a09940a6921683f7165491e86250a3a07ea0aec35502ba07b601185cd059505761ab824506aa4ae42ca85d11de20b1493b8264827714e41f4859507fe161409d815d04664e4411d415d8a72134c3ff872b247a059c762413b811a13b411d8813116249da095c2f902120bca094c3291249040e3b38a0f072e2672032c70d00ca01540818129035604ec439893103a204aa09dc05500ca040c09482a30ae204ec0ec928f0fce1f8439f87f50a5605720e8c3a102ae0e240ec811d26661b2438f82a30672413c87386550bd6178c17c823b007e1ff4859906482bb12ec81e86631196034c83280b5280d04ee03283a107d24ca402a8129020622ec0f886c90e3e12ec331857102ae06449998055054614ac2cd87db0fce1f843bd873f0fea04ec7a381db065e21544f187fd01a60a7419f82a08253019408188bb03e23c5c466926f249606ac0698663047a04a444f412b865e27ba094c961251d040e0da805500ca0e84364871f054639340948103136a283406b838b19fe23ec90e812b03b24192095c9ef1caa1a946d14103825201941d08e4d00aa04ac1d08e4d029e0a8c081412b85620e841f493290cc612ec0ae813b0df6365c4a78a090c3228141fa8e10825301941d08e4d029e4ccc02a86c90e3e0a8c77d8979057e038c09489b510e627bc06b802503b60b6c670412980aa01941d086c90e3e25e41518e4d057e49bc6f893330cc612ec88287e70fc21cfc3fa903d0d12076c110802522d2438a081c1430712008406a940f0222487a032c70d00ca040c4ff81ab0ea1040e2b8805500ca0e8c15184bb0206215c42d852b0b361f9c3f0873f0fea04a44f9836313c2076481e903b0cc619a46f789fb23120444a078021026204ac28d83fd0ff904ae70284950aca3b6a094c2a30356248c1ee81d9065e2782081c0650746040c0d5805505461afc18e8129016e076425d85710a56166c3f087f50fce1cfc3ef87b10d7e40f481d86631bde16348c48b75026218441948e61109a421442c802507f6301a094c3291241040e02a8065054606ac94787e70fc21cfc3fa84bb040e095418e832912424a5c1ee406580ca26dc08189b50e2a269a081c065136e0e5c36a8e93104a1f8c72e928f1df227fa032c065036a015408189b5134e15c429584bb0d7e0c742cd89a50fbe1f8405b87b10fea04bc07e8d3716e9040e02a82a3020627fc10788b30d7e076405b812f243e03f451091f50c321cc205bc0210aee02da081d28f0fb6391477c898a816f07641518021060e1a8c842861104361682032c055073a1b8c03289b5134e14ac94784bb0d7e0c743ef87e1134a1ec43fa93930c222dd2032c055054606d43718979073a019405b89ff0722035c67f90eb24560c748cc89ee816f134c371839d0b2a0154151852b251e1f7c3d8810327260764095812f0c2202dc35086d1203647d435d8ef282074a3c3f3873f0fb61ee4722853909a64ae437185951df2035c42d89e1097621d4352907701f627ec05a8073020647b422a8bf906aa059c0968e8707fa147c3618f670a95040e6d98d0b05a63c0447d91511b35019602a82a30dc625e41ce80210d4601944ff839101ae33fc6d190eb24564664359406580421a8c3f5811112ba4a3c3ed8e451df20a9c4f0405580aa019408181d10e1606bc0d8859d10fe04a45168369147d04a61cc812914960cbc3ab8573147504a61cc84af0252220a0e8c103035e01540d8891d0e162202081c70d03a20154081815500ca0ae40f641d18206019402a81d10b7e29245d78adc83a301540328103036a074407b81ed86d22b1a0e8ceff0492001c1b98aae8207015408189c9097607440ff89ca83a301540d5891d00ca055c1cf859709761b245938fe705720efc4df836313760e241c381d109a6244429b89c30c52086463d41d1804203547bc86a32045040e02a89a1139212ec88287db1d5e040c40e89ca82070efc0da80551342272425d91050fb639140819011137d040e02a80651dfe09244dd80210d661a9c532406580aa07440d7810303da019451c8a3c80cb0ca403241ed8e16074602a806502ba06d4081815506522af2081c06500aa0ca44de406580aa01940d881af128e247449a870b1032255a032c05503a207b402a857f00ca28f4524810312d107b60d5815512a9040e032857f00aa06d45fd8a3d14920e7400387d90c3e14ac35f85390fba04bc0af86a11016290c649935d02062912032c57f00aa06440ba80650f320e4c73384f7157d01961df805503222fec371839d225225e40da8065157a0e4406b84c919fe357456c837301c64d4c17f8b831b4619ac3148ad71b3d074602a891d137a27240d5857109ee268209dc13b0356) (ReplayFast.packedGroup 6 0x46e0ec82a305f204ac86d8bd9256641148fb920881fb019402a82a30e1606c40d783bd01f9042e006806500aa1c2c1cc81af2572168c2d3810b056a383492f8eb90b3a4c5c0fc81f70486046c90491df0bd6044c02681fe82374ae40228ddd03fe17c4089410b80aa0a8c006806503620e640d7870b01fb1acc01080fd06e607ec3ab875514dd03f67c986d501fa0cbc78589a481fb248448d86a9072e368a05bc9a51242279c25189ea801b01940d78065001a06c438580b706d2046c1948b5f175e29c205bc0b71246274c49940b7865228044d387ed13e5025e4218ebf11fd01b62c0853500da002c1f2408b865e05ba030c4d30b22324c27684b723da47a49af82530842439a006c06501aa003402a81d90546018404585350b0224f44468a9f0bfe180c7e38230811701540ec82a30116456c4268bbb1f7a452c904408b83b2168486c864080c301540ec82a30a7601842c0893d00da130c2768c9307a60ef48b1811280db16042c887450a423b9a030c05503b20a8c030915b011642142da8b1517b24522030c1d905461c2c2d090d91026188429d85910836022c5ec8135013639f4082851e801b0ef4030806500aa0a8c03680d50b46169c00681dd03b6025c84b81d108fa0d44810826f04e22fb42398f80812f0154151806501aa01b403085a30b4e00342d2870b035e167491a80211cca0a6c1b98097111e1d5c43d409783b61fdc2c888ad02264c8404b8015180209bc1388470812f0094048810b02bd0036842823b109a3fe45dd85b50b823f94006816280c301b403281af01aa015438586110ffe01841bc80b703ba18942ff86010262008414d8373012d02de030806d0ffe184403281af01aa1c2c09d8583016e14d40a040b786f2008409b88ff012f03f405b406180da1ffc3088065035e035402a82a30e1616443fb85a50b46169c0a08021026e0a6c03081dd1cca18942fe815d08fa0d4408993df268209c404b8bad05421bb469a415d8c4a170499082cb021648f2089c47d02260d42030c0550546018409d41418b22134c84d82c90e5648f400a905e80c304dc030413b80aa0a8c8fd815d1f1e00249dd881280c3164409d85c10bfe1804301823121de0034048801500c20b2c40a9050801b003401e82cb08fa11ba09dd24d0c4a03ac2dc83e308da07b43d2847c816f15dc3e192371656139a036c3bd00d9025e1b9886f1f0e209472e887b065241ac52f406d80aa0a8c04b80650a7601b42c08ed101aa425c2698e610e1606bc2ce85910fee11f41a885a702e63a1c07183551bf21b94242811120be423c119823904e201cc77a80b706e621bc1b9887b028214cc0b285d30e9102de4ac84fd043614cc838816501ae02dc8cf8748812f0ef402a813b03b6077401082a300da3984032870b035e167429d80d50b4e0a6c1b98173054e0fdc2178073012e05040fdc87b113505ce04291d08277035409b86b300420154151806d1cc201940d7870b0466421411d884d11fe01cc04581fb077a1c2c0d7859d0a7616443fb802509b2317c09e80979eba21ec901406d877a015403280d50276188c31082a30e1606bc2ce853b0b0242a470f820f03b6425c3088591054e01b423e835106aa2fb42d3801507f21a849098271178e05cc8aa8c931c56025c80c813d0542099427e906f12ea02da150c21b04cb0dcc437887b165614cc36885d31001086e27e8397016d083e2c0805505461c2c0d7859d0a760ef43fb820f07ca16b4649413b80aa0a8411681db038a035401086230c421844032870b035e167414d837304ca04ec1de82a707f2086a153c7f703fd099638581af0b3a14ec1bc87f70b4e09940ffce1f1d0e07fc012429b83f60cbc14d42a180ca0154151870b01aa008409b86b311fe188c30882a1010a0fe42b5821b8a76130c10d42a185461c2c0d7859d077a083a132c3f9043710a41e4857716563dba107c6230c424ae470f88130116099474381ff86aa0b145a041fb9f262694490906f277907b6048872683a314d4269859121360b2400a81050baa057e847823882bb47ec2ed413b80424024292925b12e621ba098d09b0592041471540fd933225ca06ac1b100c902de4068ff080cb019402a813b026203dc05b80d50e1a07441b488e681ab01941b480b70356019409880f711ed02de0328131016e0da407b8a2a816f04c402a813b03b20a8c05b83a1266606d46f88143029e39340fc838901aa487c0b6816b22ca456c82783390bc6439a05bc1b500ca04c407b813b00aa03f41b4812f16ba1afc05b40fd841e0764151921f01fa47d41b48073150e23c45c2413182760574386839b257206ac0c0805503b20a8c92589790dc6237426893932062091415e934703fe057c2c2879311fa13147d98131269a3b6a0afc5df0b410576386813b00ca01541ce86e3036a3bfc0ae8021000e4e4c30885a1022215fc3518f0509ce1f1428086bf1c8a3f7c53e415d9dfe1b8c1ce84d30a7204bc0af939301fa1ab40fd413b8e1a019409d80f7115d04ee09d83a107d21b24384866300ca0154151897902ba07b40d581571e2e492c45d80d31da608f40f8837312e20a743be87811c1e1cf47819177004247045a241ed82ba0e8499986c90e3e06d472680e3057e021c359837314da418c917408789a6021a0aec3a126661b2438f80070b8e)) (q (ReplayFast.packedGroup 6 0x29544d183bd0b4e044c52b864b0199044e1978a4d0b020da41e984ed192629441768112819b268c32e8a57019a454c2598cd483a3074438581d38b160dbc9fb891e83a3186425c81d106fa259a0e8c15d0b023ffc41093eb14ba06bc2c5836f13bd05962c08ffe82bb05742c5870b02ba162c0d881d102ca05742c581d3115622a44b3832f15d60da419b8b071e32225a0e9cbaf03a305742c589df0daa1af40d89215123d05960ae858b036205940bf817503a22e8457c41d182fe059440c832912cd05fe4e78329123d05969f8815d86de05740b289df02df3eec0c883b506de4d1419589cc82cb0dbc0b1415d86de05740b1c36113a1057693083350666225c41187bf06560644815813d028e0dbc29a85810b22134c4278f7110a227344e79195025e45ec3ea8353110a1e4446389d50902061451991a513b10556010858b06de276a056c0ad015201ac0714153973e0dbc514411b916e0dbc429410b83923cea081c1031b5a36d433f8db68207040c34186811b75040e1d78dae81b7096c69384e11ae903566d38d2d09c236e205bc539023501be06a806f016e00341da81ab0b65035605b80d501b601bc01080070205036e1cf81570d924b0c00689b881ab01bc003802101aa37a43f087f506ce12ec8a78667141d035605b81ab00de0084003800d106237a43ee87e11c1e1fd406a84bb0cce453a05bc06f001a0ed405b85b300de001c00680b71346036c4ef83a11c9a008408589cd056a054a085d40f022237a41b1832d13a2225c93484a513a9036e03787ce816f16640da80b700de0084003800d01b63ca4081c6a31bd21f843fa87dd1d0a383c2b887eb25fe00e41b3885d0c9a12ec3778c3d0ca2382c36b86d90c2618543a040db829e01bc01086a300de008405b80070b321fac0888541020502de0378021016e37a43f087f501b60e841f481552651036e03780211bd2001c06d40b782ba0e841f493290cc6042c037800700421a8c6f487e10fea1fac088926906e2279c32680b682bb01bc01080071bd21f6c1b889a524e627c2085c00d054a16640da800d02ba01bc010800702160e841f48e4d1be24ca4158866102c642fc7198c6682c716540af90610cba3aec752415d80de0084003800d1bd21f843fa810b24de0556331896282170dc4351810a82a715c400680f713a2268c2958f9682070d9c08189a8828702ac8128e230ad102ce99d87711a7901be2b8800d00de05540ab80b31062054c4e8852b0976166c3ef815d02861b247f3891f02c6275c325884b1c1627648e089d482c7161497c900282bb00342b8890f13bd054e006806f016620c40ab815316da2c9c41d815d0cba03345dc8c6682bb02cc0378b6d1fce050c006883102aa161497c928f0fbe0d9c4928fff1409054e006806f016620c40aa8b6d077e3f9c0a9865d019a20ec63341538b0a4be4370815c816701bc0aa800d016627340d58152816701bc1cf800d02c605945b686c907d23f9c38f932910760efc006839f02ae04742cb80b302de19740668c6682df16143c9863d0ce902ce0bf817d059a39545fe85150166011c633416580de0e7c999800d13722db20b1c06f073e058c5b683e92652055c1cf800d164e0efc7f390fd1bde0b342dc8bfd03d2057a0b1c06f05722db20afcedd1a79057631482191a7e44ec86e4153865e247a0a0cebd1c5d02ce4138d3c80df01bc48140879db2279a037c1410a72053c2b8800d16da16541d081430d920fa45c393290cc601bc4d1852b1e3a4a1c4ec87e123821fd476c89d480df0e849948df10d9214e40a784d301ee054c7aa8f630492043c6f884d30a72457c03783a12666021c6e780b31089054e07b810f07424ca46f884d30a72457c03793330d92050c2ca814f001a294c452852d010e06143c983bf06e619745268ae51fe105062b88b6d0742050c1f493290cc612ec295859b0fc21fd48a7413b8c9a382a098c64f13d1046e0969270821715c40858e09251d042e4f889cd0c9a3e5207ec58527b9036e01087dd1c1e1f6c75780d50daa3b8c4d281d31235035649981d313e1034636f8fca816f12d4985408b81ae036c4d8406d8c6237cc17c40659bea3be2030d32b12121cd202ac5c90671003602a806103b20a8c032800d01a224f403683bd158a07642c0853509a6164415181b10b4e022c05b8ff9153e48f40fc81590122466205bc4ed07a60bb41878f110852089c213408b89a60be464991f51ff202440ac923c80c301940d783bd00ca03442c085350e16167406a90a901fa134c00680550546169c08584b70b5a4d7c071806103ba076c0998805021204741878f110626087c11086c5085e17443f48131011602da030c5810a6a01b403085d51f15042e03280550546169c06885350e16167406a80fd001a121416486c5180a1a641878f110216076c10f8221085e3e04489811b02630dcc1b487b5175e298208dcbf9016d042e16485810a6a01b40308fcd23e903f603280d1001a01541518399257206c42d380fd096e16b4085806d03ba076c22981fe82174ae42c0815323da13ac94481130bf2115207ed2b90a6a121416485b90d8a12c48d7871f150a01b2068c065035e03f4032834b0e1601540ec810b001a1644151859d01aa168c1de811b162a479c8f890e72296477c10888e121b603441c4881f1009) (ReplayFast.packedGroup 6 0x95446944d184aa3f5a262c255204912f612a9058896f09547cf44b584aa411a258d07d000d12be12a91ce894b0954910430984aa0c22251c255225d126e12a9138892b09547d8448d84aa407a242c2551fd1092e12a824a8903095482d445584aa3c6a229c25518c5114612a8b1888430954727441584aa1c5a200c653000d09ee13d800684ef09dc00341db83b6001a0f1c1e3000d07be12a81ee84df09bc003427584ea001a13cc279000d09ce1398006818b0314003427184e2001a134c269000d09b6136800684d709ac0034245848a001a061c0c3000d07660ec800683d709540f542a584aa0a921ffc2550cbd0a1e143800685030a0400343e58caa001a0eec1dd000d07960f2800684fb09f400343e384aa1962121c243000d0f763d98450878f055c7af43af801a001c27983ae818f3d9406382bf014a0d5a1e2c00104ae2fba1e1ccc704b635e21d0c3a11b690ebe1d1802081b7036c82e43a39966099c47240db81b623921d0c25d1af1042e31f828280230044085439f802225020ffc01103fd0e760088836873700449bf4399802242da1c9c01111090e1e0088c8a8707004439c437d80223b6a1b2c011152d0d4e0088b5a8673004447041978022065a0a8c01102a10c66008876e86270044581431180224562187c01126e10c1e0088ee085ff004494842cd802220ca162c01123450afe0088e86854f00447d942a380222bea150c0111de10a7e0088ecc8537004470f428580221ff2141c0110ba10096008802484ff1b5435e86a306224baa0f6c1ed1b6909962de92a8849f00444bd42499b6a099c663421b8e0e24620afc00d02be001a10cc2db05be3562108c64b16c5083e546836f135d07ee58b8c61001a0dbc60141f78022145c28980671d0e38c401241e987d21c320e9cc0f1e962f920e8c585213a13d20b7c00d2275055625484b309762eca09dc36f10bd046e36481c703960eac0ab83188047008c08d81c503961ac442140ed839207149059061000d032e13f8d3d000d008e006800706e2032c01188b50736428a065c01d002e21e407180d7001a001c2e581c9038a16f432c864d19cd008e006800706ca214a00fc5b5204d00662aa908080230064008801f281a1c4a00fc5bb0046172432b801900220f0c00f813b0a6a45548b9888b1bba0bb417781d101ee094c19a88f310ca192c25980bd0366335446e8d3a804700442c28d4f003203b42c983c709aa0f1409d89131c521c3c0d986ff091900660b7800d03ed004600881fb01960dbc09d85cd0b761abc07685c9078a195c10781551226074c13982790e0e492c0f48da306f62182008c1fb027603b41e180111126006491f917524b608b411785da8033032c09d889306de16ec0768f1510ce04ec449821101960dbc0088023003e00640f485752319084643580ca83f7032c1b6800683ef04ec2e485bb0cb2224a065c0cb1dbe2434065c1f703f6083c06588f2841f04ec07685c9078a170c339891283f704ec2e685bb0d5e03b42e483c503f6074c449815512261c2c32c90390e0e09e49258da31afe0cfc46c41fb83ee460409d41f78b7611142e486570276173435780ed0786032c0fb864b24b63c548ba822f1b79032e2dd85c90cae17343578011003e003400388a7049e365412d80cb19bd07de47c92a311dd04ee09d871283d30044011801f00321a8c8c6413b83d221cc00685c90b7619640f480070022007c0b780c70ae203b41e18471097a04ec433416f801a007c00880cb0b9216ec32c83bf02dd07b63678dbc83d300341ba800683a703b42e683c50b76244c0308e2883a320fc1b7882a832b1024644416f849e058e633815d8506001a0aac0ed07860f1c9db411386de0e044d240f7850a21b400340cd819a0e0489240cd95120e0c53f40078226001c07b8373019a2ba207bc00702260dbc2c585c700de03dc527831d149903de089836f0b1601bc00380f706e62b7a07bceeb0225001e0b1815d000e1a4c003811301ee171c7758329126d03de08985c702ba293c1b784010b15001e0b1815d02260dbc2c5800715ee171c2008a4e800f001c1b48112800f044c0b1800702aa03dc0b78195154103de1b7858b01ee2c120cac11306de162c0b181ab032a074452d8819163d07461b7858b0a56100420a4007822615fc35f836f0b16058c26d85250d46001c0d58a5b02ea0c9c44b875910021f1427c86d11e0a138c589861102221e3a0b7c36f077e162a0aec15d02c7044c066c36f01990576089815d06de162c037883482bb044c1b7858b00de03341b7858b07323ae411e8f291062296c14f8b1e8227044c4ee815d139e01bc0dc858b06c205bc4e8415d82262774295815d0172268a0aec15d0227044c066c0cd2306162a089c1630226268c0b7c32b139a20e47dd411381ae0e041b089d102de277c93986d51d420dac3e289cf139a0ad45d080cd022614945b78e790666151448a853d029e044444b8171206e087c362831482df0d840b789d082ff084461c415d82ba27740e8817f0b16074c1b0883913a1074e0ae89dd02fe3eec2c541d182ba27344ee817f0656162a0bfc1ab00de05fa0aec36f0b8e162c0d5896502ba0cbc574415d8b8e0dbc2c581ab12ca0da458288312085044e0aa80cd82ba044c4d18ba90199044e0d680cd83a607440ae81af126e))) (q (q (ReplayFast.packedGroup 6 0x2fa23aac02708c612140ec800d09a61d541af8765055230623b2c76508961bb461847658dda2f5a3aac027090a076400682a903a51ad66188bd7006a0c0c225825f03a609a4000448586ea1ad40ea848504ce2f5a35ac4d309e70db450b448583aa099c173cbc909c22f4a013c4d709a64c9c35a8485004e134c5f28bcd03a63084173818d13d912162878505090a10b4279822b0ea1121611484850ea3003415446b58a1e141435a889904ea121421646b5a096118c26b84d327a61d440ee86b50935021e19580868ea3412c923849b9e923062231c7550aba143c2a8850508c611d424d842d1d6a1d6446180008937126c2c6c22b0549126e2f787590002073431c86210b19118e3aa875108c61d9424d822b1e8a1b823b2c75108c6011c3aa81c509b2143c282842d0ece1b84052876500491d9e11482a48ecb47bc89e476380021d6612d8bcc8eaf130c38947558ea2130c00687128ea3157428785510a0a11b42378429084e128c13d4749810e25b2184c30900191d169ea800c817f02ec05f8a288e830efc39fc00d21be1b3c69f473984c2350a39ac27d001a42bc027804b0dd7036c0104615895e1852369c12f121507a61df800d04fa1bac0f493d508c63a0c25b86350bb61ccc0df83c517e2162c01b8c931bd64374106c6810e6907a61df800d078a09f45f886eb0c8e1ccc148873927a611a407e8021041a3ce46f186d303d20be408887cc841b0efc006827d27a6118c234803d008a402c17c88ff0e7e0834314924d0c061e2a39fc3bf001a437498c92f704251ce614881b4868f1ccc2cd4291801a1bac1df827d27aa11a48b9834721ba15041de80210d460a421a3c347001a0efc13e873327aa118c0d884691d06176c38583c517e21844340823b177614ec40d85d50146388439acd7d076b095c6a44347801a0efc13e93d508c606c42349173076a43742e985710e424acc7ac82f90856084a1a2c347068a3a92399c46b27a91c8616888431d4623fa375c3bf0195197e21b865e8923123c24883fb0ce5197e24793050c0e1c822a4ccfd19f21a0467b439d8b0a4c141ce8f7e88f712ec25c8375144110d625d84a9145d0e761ce80ac886313640838e72876b00342ed871a872b17bc02581ea85c3021c4f242b18c721caa14ec43100164cc20f8c57d02ea1524375843482270dd44f7408786de0b8404389a501ae044c940859503e21b241d3926f053a2dbc2d285a7029e0ac425c84a913ce27ac8e08f5513da1acc3518c2c8563309c6868dcf0a3d0a76043911083e30dbc94140879f120dbc04389f10d7a0cd449081ad13de12ec1ca9104810f0dbc39989ef0976021c78b924b047a0fa47f1866301a644143ed877b053a07c445d408786de197c1da836f0e6a11ec4f589ef097606ec1f48fe30cc61b240ab91050fc21fd47f3808705624c4a23dc36f13de12ec1da81bb0e6a0fa47f1866308f211ec95e89bb1fce1c8c90d9269010d1cd61b783b50c821ccc4f784bb1d6627c2399c36f0cbf06b496640978256025a12cc2591bbd13de27b934487770eec703417781e6197a017c177005d1cc601d92948d5b071c356410b8392042a007c00f004513de27b800c8e573d44006427da0c209f238bc76300451c568d68022893b072c34c8282886b127421a43538a760d4a068c0d115291bee287873289fb1d8c27e4287a6760a1a378cb9500f6264a372cb9506de287236bc6d714351b86000825d18311b6e03f8a0a8db31aac1b78fdc8cd710dc2c1866a8daf0dbc1b98b428d8b14bc57146c185d21292358c36b13810d2e1a580228d572ed44a5465d97de098c60c463d86e628420d3c2c3034e197c62945c78a36402c05b86548b5f16bc6d742c38c7a197204bc765012e0b0c42145af84c6350a25ac6ab2799092e05584b504950ab62e389c0800b39dc3c182ad055e00142d782408d5b028403480248d530afc1ac46a7898a15a2349cc15182e15a2085c5fd021519e65b485c713e919ae3338fb90121199e02f8fd88ccb30a4615851e8cc30a7c38443c78b2e0f1a32fc0f1188518f6079863c8cbb24b468140cd819a0dec88d42059e4608121ffc7850bda0ffa32cc36f13e5195609380248ca70dbc49946519292249a320c9e306de2cb231ecd0301de3312318cb7f06de2832313c5ef07c518966de8db30d0636e212ac37504a9184e2f786128c3f183c14146158a2a11b212ac36d06ce280a063c255018d094612a82508c270954744426584aa09920f3c2552195050e12a8142802309540f340078022001a1cfc39f000d050612a81408167095405941ff83fe001a305c8ad000d17e6832800680ab0154003439b8736001a0a2c25502890f7e1ef8006801b003400345f184aa2a9a2efc2551299176e12a92ae8bab095476a45d384aa3d922e8c2552259173612a91368b93095458b45c384aa2ff22dfc25516f916ee12a93228b6709545db45ad84aa3f3a2d0c25515b5167e4cd80068b3b245c00343398672001a2cdc255133d10c612a84308b1b0954728458b84aa43222bac25511bd15ce12a8b0a849b0954126457184aa38522b5c2552755155612a8ec2837f09540df454b8b42001a2a1c2551d61150612a88be8a6709547fd452d84aa45aa290c2551d51145612a8ebc89fb09547ed44f784aa3ca2279c2550f5113ae12a900489ab) (ReplayFast.packedGroup 6 0x1741f98b3e80bb06b4531853509a6017425f8a5900c62cec25c807902d605a4333915501822c8c5488f4f24a60b841ba802305c234cc0c682c719a6043c1cd407980ba14d452c81ad14c601e4060926b1645030617085350b02134c011859110320da45a1864107d20c3437d84871c52147c0c181f680f3017429a8a59097e008c269859102ce1c3c1f482c70df6147c381839c80c7324c1e9816b24b5017617085350b02164459e84b3017a192c02e84c107ea4b140318cd5019242d4647406389a64ad43c490f1169d017659e864b0966494c34f8bc10b4e374202dc3270cf101661568ad2806b07841f4402b979a09845f740278c7e18cc065400586c60dcc501400380be0092000c0050006134c80481c5006a114426b80270672013c7b68e7b001a15842af84d90a2200040318609004a4ba498a870f1aaa1c22000c005006a01e401384510ac23db4000800d0abe1444289802b06b20c5402e402b8a22134c0029009038a00d422884d7004e0ce400184230a1e183c7b6800d0ac2157c26c85130e1e1c1c0154003806a00140138f6d0002134c80481c508a2135c19c845f00f2143c282842f0006180c02d4027804e00d403c809b093500ae18b8357059d009e002803508a2009c13784d32012071426c839b001a17d42b08513005637fc03180831bfa047c02c4027800a00d4228800d09a6009a03cc00508a21d4202cc50f0a2201e201ac00509a640242878505018200d41158229020100d60918005009e134c80481c50aba13642a8815d0312016401a8239083e021423980a5004900d601a81898182001426985f509ae06220aec0c1000a134c2fa84d702ba06260ec86b7010e466c610415d800a230c02c40c1877e00340028123009e134c80481c50aba13642a88059018208e420f8085004a02944618472818303043268c188247134c00290090a1e141410e8221043e00ac217845f024600e4006412389a60014804850f0a0a088410f8100806b001422880c1045600d460c411f83664df40d441018eae10ba067c3bf0e09030628784d30a0a0014483845100b218840e6405989a600043708e7b0eb1009e804855d0aa2009a01ac00508a2191c02784d3201217d40e284d709b214143708035179a11840528c11004a05cc08580298cfe3072013c75708e50016013800505de01647a480590052030406780008183009c00282e901820bec02c802903ca0bbc16884631842302c60c868f068209ec1578bcd0b6202743bc82410c5a195a060c0590052040400080c104f63062080c0590052033e1388c188183118c013800505d200a40ec8059018208f40ae850f0a0a44d421691f904050306006855f0ac208f41ac805d981645f41a088c113e501660138029006307643a84029804e001417482ef0a1e1414018805d085a3ad40148267004e001417782e90062016402ec5e909f90166013800505de073a014c0290c9a2f52018c029000a00c41ca8039806a2f32018c5110a0a009c018850f085a00a43ac800108c6078410f8bcd006a048c0e6403584ce3062018c02700521d64000800505d2012c23185610aba135c26984d90a1e141425185e9021610a409a811f03620e141de824a8053118c9e94005804e118c2b0855f0a1e14442898505005217cc1758005085a384c0188035019e22642e6800106b21b8460582210e8a32c41a0831516e2260201ac03108c600d45e6875904ce00048728c18806b14142878005085a08ac1528031801a144c0028e130a0a143c7f08428800b009c01482eb05a215842af80311d6a2f946078c0b007200d40ec827104f600041ac8bcd068206340024035805200c475a85f308c6143c28885d10946087c5fa8533183a183c0e6828d000100c601485f3006214b460c86e104ce033c5e64031804e00a417582d108c6100c00681d9006a000413480cf17ca303c6058c19179a0634018844b0606271450987a106621d1c9b540358806009c01481d905d60b4423181c50ac2157c26681c1047a0d6401a91e51bfe2f945df8c0f181630645ed810100720f041a085d9013e4de43bb87870f3e1c740e182b3079e0f3402e805906021a4426f84dd088e153c0c48004806b157c2b0823d06b200341688403006a2f445de8bc917a62f541a08039000a0dbc0c48b790892111c03984cd219e15b439b4005801a001201ac5610abe08f41ac800d05a2027401a8be7185e308c0c680310c5e0d041208a03137e1ddc19880c0806b15842af823d06b20034168803503aa1d945f48c250682001650189bf06620c7c9b580050e85075601a844b04be0c0a091c5330c1d00a60148123184100a6014846327a609d2091c02908c64f4c13d86ed1831033e23180ce80f3183c8a04029804e100c19081d505ce2f0c5e68c2105a2134c0148be5181e22e40c687a1142e0b643a38a0b02460d740ec8079138d0b9e0ea84d30042141428783210ec210b20eac5050a1e0c8421685e908c6100c0ea82e708c614142878321085a17a40e9822b0cb612143a841d583a62f5c32d84850d6a075232dc65b04ee096c0004321804e100c3aa8eb50ece074c2698a170642282c1ae81d90666271a190ceb505b30cec2698a1705a22f346108be5181e22e4018879d0f421e0c3a382d90246302c15a83208ecf1d5475a81d309a601fa3b2cbd5031a)) (q (ReplayFast.packedGroup 6 0x44c03781fa82270dc408941fb817207440b18011069e0ef40068515082a0ebc285850d0a721c3438484951f7e06d20a0c0b9069e003428a804b0b7612040848bed0b7217a470180fd02da378403781fb1ffa4da423d8dae802300341de80b91e0e16cc008804b26c22fb2008c14123e614dc008851509ea12f43e3800900821c9a0e8c00d0a2a1d1425285c303a10bbe006802105cf39041d1425d98fa09746364221844231f216ccdaf04ce3312163c2671b410ade683825d19e90ace21b931c820b04143b9411983960462158c333066e249a157cac106de26fa156c07f0af2139a14ec4230c51016e3ca837680b3412402d80588523017c9b78a9d02c50a061d4837c84a7094c1508ec884c3091413088dc84ff1c0c6e78f430a3d09a61df85f684c7100c86142618bca127212fc25b035a1c4a12dc1bb0dc616540d981812496168c35383a90a26144426a8fbe82f714440bd4005858e16a4002424b8a72422418c40fd826603f409c4003807a0284001423d8b4e357a10fc43f1a29043669782631a410356006810d0b42160406a810f835e00341df85a7077a043a086c1b1026e00840d780d5001a0efc2d385a3077a1acc086810f83d200ac115810f03df18e41f1410d801a07bc275810d11861cd206ac00d01aa16842f785f3077e169c2d181b1004204dc08640d5847a17ac3a285e30bda4a342c1800d00460efc2d285a700560ef40d781b1108607a40108137043e08ac23785710baa4bdc74e80d4847b00341df85a70056168c1de80cb042708ac08740d58426035211cc9c1064e27d20cac195190e370c2068dc6832b0654642840f1b890656205819483db1b3c0f6867d1b7d08ae23e84208443099c62141d384ba35da0dfc3a104ba1a0c6bb40b9801a0dd41b380b882df327412d8cf4825335dc12d8cc482330bdc011410d8a2a0e8c023857327a6029c30a40a385d24b42022c045021a00ac08c80470396028c01285d30019011608c800d00561d1402286c108d63fd423485ef077e00840e99113068d04661de874502de11941df800d0056230c5e786270ec61e14022905d025206fc08c82b7056a114422f870d035e061c0548221045a1b3c1e14221877e069a0dfc00d0c4e184c31a9328825300ac08c83bf001a05bc027874508be115c23282e9008a072c31386130b86176c4618635179e1d8c094810d059e061415f8181037e1c2c80e850b1d8e39945ff81b4837f00ac00683bf0ec62f3c38686cd0b4a201c9ef81a682df00ac3a2811902be0ba40068045077e008446180da82bf161443b41198e8a00ac0068045095e4c042528515077e1bac14e800c808b120434c82eb264e14540e8402b877e0034015804504fa0a1c08bc639096d011600693d300561a641df800d008a032c60d865d014a04641a7834d1ea210e408b4119877e01140b780ca822f16dc2b485850d5d01160158699077e00342f5846b008a17ec5f883c50ae20b3c2cd85fb03d206bc00681bf077a159c994870c808b0034022822b030207a2022c02b077a00349a184b68057057c3a283bf001a00ac2698585077a04642cb811704fa11a47fa80450b163b0424685671f41045e08c83bd02be1d140158585001a08ac1108ec10a1a045a08cc02b02be07a408c8221801a08ac3a2858509a60efc2348457226215a41a78308823307a400682390056057c3a285851d82141c00681e90c72134c126402b82be0efc006802b0c7240e42aa873e822f150c0d4402b804200ac110815f0e8a0efc00681e904fa11ac22d87210ae24acc17c811900de27bc4b881171a42095c693402b82be1d141df800d005611ac13e8639035715543a0402b877e00340d5827d005608e61a784d08057057c0d583bf04fa18e40069131005609320d5c15f207206ac0f4422b8ace156c2b08557069a15aa110c00d02be1d142c185a7052218e41f185ed0562087e0528fa8830736f41318d4a82bf0efc065815f06860d341a78287014a00342d683bf001a197460d82870306154c29084f5004200341df864d1965060e17c88ff001a0efc32e8c1b0ad2168c0c183bf01960a1c052800d0ae2177a0c1c00d00de044a0afc3bf02bd05ee28784d70c3d04a673983fe817305ec3858a0d00de27cc29580b9135206ac094417b82f628342958a0f00de3d4c4f9417b843e160c2c88a0f001a05ec2698221140a324c27683d3098612042df81af03d2170c0c1856a84431af4006852f0942186425c8a0925da088495587f2843f0efc10f422183621a8449286a513c60efc10f84bf09da281433584b900f63dd210fc00d0e8a281c9e9864e82f700840068a0f0d7a1b542bb86a30c9a09fc3778a0510223abc7e98fd5263628220bcc17b02f23e6a0bdc17b135504b60968654843b378c0e0828084070a8438441e5865607920c4c32b03110796197892683ab01fc4fe41cf89a606043c98488839b0dd41b882e0838700940e0c0af1c6d062618e89f4830718d4374415d838a07240654123888615a208fc51d0a1617542d68170821f0a1c0598ba327a5040639c8cc4819312a44d8407989522d92031c4a909722e5202ec2e100ba2cfc03184a901822cf403c81ad14c503062c092c509a6008c2c884c319260f4c276812702d610ac18785e50876408457740798afa02f459a8b1d02221ebc22740639676) (ReplayFast.packedGroup 6 0xee401782370122203c632832925462642031c00d005e4d34031809907e61bc2069c00d005e14bc0698611153e31942bb86a30da2257c40083cb0f723e9c08b8487269a018c3788098822f0034509882f1321044e193809481b7003493e402f801a00bc08980db1359044e006802f06de0c8c4fb81910176288c1b0832b140a13dc17040bf9a724e3a05dc00d253100ae287855d184e00ac60840b9897e22842878c27182210fc714402f801a1c3c006802f151601d44c7832f167602e45bb88cd202902e60068369142101d60d68038805f003401c8113005e2e5c03a8117173214d42c084d3142216444768369023e2ddc5c98eff232a1b8c54d8f2716c20094193814d07262b2a03ac00d01722cea017c00d01ae28440ba88eb0af202fc4c7813f0a4e3e643a5875b0eba1d4c707874d276a23247e080bb0bba0b7c5da807511122cec0ec802f0556245205fc00d0072045c5cc8525142215e426d83730d462cec08f8b9306d22ddc77f837516c20c9c4a1839115961d6c3af81d91c1e1cec3bf87f51e0a138c3948111079202fc098d14b1e81047e0068a110992234477f8b60822f1af4006847f1421036e0c88039066a00341b78929035a26b205fc00d0dc902c600681ba812b0034389800d25320034058836f022e2b2c06d8acd012a4a8c5684095801a036c058836f0d960254006858101620dbc08b8acb01b62b3408f80bf1555047e32584ab0da62e741e490e907b9025600685350b0202c41b780db0d962b5408b862924f6164436c8095189216243718904822f0034058836f023e0034058836f01b62b3456a81170b0204c43698847156a06b42648a40826300340588905001a02c41b78ad5022e16040288591024a1b2492482fe824b003414a4117801a02c41b78ad502820034058836f15a2133c56a91470a76036c566857d035a29041b481f115822b3c260815481b70034058836f15aa045c29d84c30afe0494098807f228e05140d68a4101b60556006858f0a4a133c1b78eff156a1afc0a389430eb61d7470787b10a06138c36883f11ddd0516006836f02830da4560882d052904c600680b106de049464984ed06d204bc1768ac111ba06ca092c00d06de047e1b98aaa822f0034154800d01620dbc93d86291596003425c83f31b5a12fc56740b181b6043c08b89a1057202c208bc00d1382044c0588eff065626ea089c00d0931043e006870e8163003405883231381036e00682af120a0d844e040d5801a12a450a40c7850e094406540bf86e6003435840b9801a0dac31e40b1801a26f41b78ab4815f00340e640a7829204940b8404b801a1c42022c00d037100e60068712806f00341d6402b887e123a010c8431bc223fa008ce2501ed0036006801100560efc1de802101aa168c2d3810f035e0bcc2f5821303d10086006801100560ef405c870d06a21b8c46e8355036a02bc010811f08a61c22010c011005602e400683bf077a0d441438639022e06aa008c00d008a11440088021112a15cc9e980a70b06169c23640218022003402284510aea008401c80bf08a2058c1ca803701b500e600881b1001a0114228857511860a94010800d08a200e41d1804b21b607ac2db80b0807300342f991e703d6002c0584011808a004400684510172031c098811311860efc1de870d00723c1c46e8845036a1b4c7a885b723ce1152089c0b9077a0d42063c0b9038a00340238f450ba60ef4127870c817f003402282a48023003406a81e7002102c63958162808b0ef4022406f81564f7a022c0b900de0c440f080bf0162011c0e2800d091a3d142e9857127a6031c1a8855f0ab20a6c0228113077e06c40d785a70b4a056c15990510cee040a089c0bf0e1901be058800d01aa13ac2dc8f450ae20d44165806f022502fe0588047038a003437180c681630efc0e2800d016216543858131017200441a88f0708fa237437181df118606d41aa8e530072061415f8141029a1f540a280bf08ea39945ff841d0be212040aa8e2503da092205fc497002205343ea83bf09960f9c29f8ffd0c2200841df800d017e37a43f087f525d905160e2847305b240241878900816302e41df80b102c601141a840b18e1a035418885a30b4a169c0d883bf001a230c0e880b108e605b40a240b181aa071400685630c8608ac0588e53057a0bac1d78ec51cca0d4c8044145801a0efc461814483a300341df870d0b4e230c06a83110b4606c4174847d08e605140b6d3d7065202ec32789f882ab05b4987816718bd05163268cc8817f172405f8cc8828302040da413181720efc0228163069e0034008803905d20af40e2870d0b2a04c431f824d0282161417785f508ba0a8c16c8375086905061df804502c60034098870d0072165431f80b9069e093400882bd038a161c0a081450546131a0a2c2eb05d226cc2654141877e01140b1800d098a125400880b905d60ba415e81c505b20554151848f03c214240a24131877a02e41df804502c60d3c386800d00220bac15a81d1028243ac09882c704ce38720e8ccc90dda33320a0c00d02620b1c13382971ac504c600692b704ce36ea008c3bf00220dc4006401180220084006851503a2058c1ba83bd0262050417341d18a2a129446186270cf6036a098c0b9001a0ef4783847d08ea04c2008c011001a07441de81630282)))) (q (q (q (ReplayFast.packedGroup 6 0x41da08ec3f5098214ec2ca8dfd25d21c0c8d388fb0cda19bc08e40dd8cd22e3203cc10d06de184430c861b005e02541ff822b01ba03a403c8c3b04fe19a408fc1750b1e38f454c87ef24ae02d408f43ffa66e06ca1f3c3e7188a03c462a43e781e603d464f43e39a1a333c0778c8687bb1654363851e84970b7416d8d228387134c28b824b0292070c07b40018946000401785610abe303c60884090d250f3e664867f19950ade0e980f3056d0f362ae816508d904b615f878502590f2e6c18409081e31ba1e1cd871b0a102c6394331885600bc1e183cb066231e21e5c409081e31da1e1c42b005e36b463d840b1b4d0f0674190dd0812398c6a043bf8a26262210ac4a9096608541b7829686b733446238cd308560efa0e9c1d31b5d0d4e3d58f30854f403c4674291898200ba048c05f00820244000853b06a60a9c14880a9033a44021a9c1a103650a460d9805f008202442c18001011e2bd42c888bb052217bc2cd81d906790a4602f8041012214ec00082a7011e08a414842a79eaa1c0c974423b8a7e00ba096c283053604b20ffd2b903fd06d629a81b4842b12cc2548a24836b16442c08588830708ec10a8094821b269c1b781b4810f08cc04340b3850e02cc15381832326032c14380a5007245cc2d6810d09c20dd427942a786a6032c14380a527a616b42c282a686a7032c14380a523ce3d42059c049016506560ca815a866f0dd40db43319b4a10346d642bb9a520dbc198421384260dbc51742a7a2aa242c058425b8ae616ba0b9c5a70071048e1b781b3000e02c429d85950676096c37188dd0752492c0c0835b05760af41ef8245058a0d4c15385a70b4605cc0918a9d169106e6103833706e60c9c0dc836903f620b40f343bf881a00ba1dece69005d0ee6748802e810b021401743af84ee11c21d6c4d907050e961fa802e87470ccc04a43a18c22186499b802e873b14ec0174235846a0dbc4d8425f825e49aa105c92b06de082a126ca3106de0932006c00d04bd096e006825a819b003406642b1801a0ac202cc00d00b105e6006817883cb00340f24189801a062211cc00d04710e56006874880f3003403c405d801a01721c9c00d1d590e3e006867885c30034170438d801a1b5a1c3c00d0c61083e006820e870b00343204363801a194212ac00d04a90846006821082a700340a9435b801a0d6a1aec00d20190d560068948869f00345494115801a04521a6c00d1f390d1e0068fa4867b00347364331801a3e32190c00d1f450c7e0068868862b00343dd4311801a1c92187c00d17ed0c360068e5e8613003473f4303801a0e320c7c00d031d0c060068e8a800b003400242ff801a2f2a17dc00d1a750bbe0068b1085cf00347a142cb801a5002163c00d23350ae60068862855f003444341b3801a06ca155c00d10790aa60068b6a854b00344624297801a2e6a14ac00d167909fe0068b6284cf003450a4251801a2cfa126c00d174d09260068992846b0034547422b801a2d92109c00d1749082e006899083f700344bb41f1801a265a0f6c00d140507ae0068b5283d300345bc41e7801a26020f0c00d11ad077e0068a1883bb00344fa41d1801a284a0e7c00d124d07360068a1a8377003459141b9801a25b20dbc00d135506d60068a728363003453f41af801a298a0d5c00d127d06960068b808323082c11a8094825b0af43544127824e1614096839b1cd505b600681b682bb057423480ec82cb134c0008e6482c31a5c34e82f482b710ac01741198b7a07142e786af023105560068a0906de2dea0a2c6c902ae3d520a1c08d005d050610f8db0827f055c3048316823f160c2d3868717be191c953856c81430fd46fe853b0b061644337866d0e061bfc08e80a101523d6c243925509ae0a8a08ec387061e135c1ea828281d706041d28eb681c310dc056d019005d021e379809480df03441f44035886e12fc29e8117029e001c0438035023a03ac9268f40806b003421b814f0b2a30cc6d68d1122be2a4413f870511f601bc05683fd053e0f941cd803501ed021e0068629055236b2031c00d1755001e006802f00c6021c00383f31429001e0068063010e01d44938039000e00bc25c807b01c2284c2c18437097e19ac06981178e0e1c040d240e1801a018c043802f097201d449380390c32192c951868b142e05943f940d3990e0cf4641408786d2001a031c361000f003401780db000e18c403181ad130201ec25c861906522d4c0ab83ab0d92169c1c783370129018e006800701b618c41b781ad202d001e01c81ad000e3df44668086800f00340038ec90cc606b401780d300c6249a069c00d000e06b4069802f1d92198c30c84b90d121fcc3d887f90e7a0fcc4c9866f03021b8c07080730d56045c632837309f225b44668976822f00340d683a903021b8c29a8581039e1e4c54f8e6d268e21f411b40e1801a12e45b390cf132a1e4c4c840d3805e001c764866300c701ec25c86190d121fe43f9874f0f5a1ec45b3889118ca16040b04007801a1b240d68295001a0ea428e8fbf0d8e1b2435d85110a1606b446e924b03021b8c2ca802f0b46169c2b4843301a6018c24380e1000e2d8c10884ad0c3238ec87a8dac800f0034371818111ba06b428585110d761b2436383a90a3a3efc2d185a70b2a15a421980d30d86492c0a1800703ba) (ReplayFast.packedGroup 6 0x6961ed802e832f107c017419387a600ba0c6c3d7005d05d620c802e828b105c017413f8c4200ba09dc3d5005d04de311802e8263106c0174123884a00ba08fc423005d020e041802e81130224017411d8a6e00ba08dc3f9005d045e1fb802e822b008c141411384fe0dbc4fc40df83d20dbc50340c183ce0dbc49240bd8cb207aa050cfb503610236115836f13f501fe32981f080e336a40d2405d85560dbc414405582760782028d0ff1eed00de2e58054806b0b4c6a6400d801a0144022400d86d2003200dc61b0119003602881b3006a001401a801b00ba2ebc06b81750a7a00340a7802300a20dbc1c686c9074e0fa41ba926f07be198c03880a1005e13048e08f5500fe1acc1638037096630e2050c1750a5e18645f187ef0fe639143d881930a024bac36881bb00fd01c608e802f0c32102202ec05106de0dcc0d7403580a20dbc01a81b1036601c40064035801a017401a80719dfe043a01ac05d01ae006c2bf800d06de07845d781a5006a07a405e84b30c9641dc39b8fed03760c5201ac6c90a7a053c2c184bf086e045c18b8389125e065c1d0802f097200d202ec0510365006e00d836f02aa0dcc128800d00a2006c11a817509ee2e841264051821e0174028801b001a23340fd405d801a017401c84d30a6a043c003c145000d0176006803900ba018e087806182ae1b2408d80070a760fd4748925b028a50242f384d705463f8a02ec05d00a200340308f83007206b40ab8715021e1b2400383ab117614ec1fa81a915ea502406f9007059a14c2030c00d007206b401f88e91fce043a02ec039014215945d84051801a00e403a8051021e055c1b786c9000e470429d807f058e04dc3598145022a2faa028c01b06de01d4124832f04a1006e01c8c3b021e006c23c800d06de19a4028814f035a0c3407484a906d20dcc08f81b11df606ba028c4790b22006c2c1866906ea0034364836f0366046c00383ab0b4e14ec254836900ba04fc712924b00a1017608d86c91fc630dc46585630dbe0f1c78f833908e5014651a801f0e4604fc14182e3073e10e41cd8ef50e3e1f5c357831505aa308200dc10f003600de351800d06de00dc10783730e960da414a820b1dfe07a201bc00d06de06b41b48061119a07a200dc47906de01fc2698581021e006c9a5836903d1006e23c807f021e0fcc017858109a60c7c006836f01d2083c06e83690c3607a404a83a700e2498c15f8051258a0182006c00d036600dc031800d00720174017807f0a4a15e435f801b064e02544a1875b0eba383c3d886a31e0a1bd4271401b80fe0c741b781af00360d3c19380950372127c258401b86de01fc29285790d7e063c00d820f061e0c44259884b046a3fb440183270da202361d0809480370dbc15784c300360dbc0c7823501d20c3433484a916a1017601c8063006e01fc18e86bf001a0dbc30c832707e60254046805d07220dd40d7823525460764107818f01820ab41e48111026102361f9803700fe018c006803907664a8c04689430eba1ec427c408d846a083c2c18437097e045a02ec3f309721864201807f0a4a1afc02e8235011a4a8c107408d8d4612fc6e68fb71b8d017625c8579099e163c0ba814701ae250c209924f0eb61d740c68406806f00dc017806300ba003404689430eba1d7c3d887f50a5e186435f86dc811b0dbc0d5405d80721604031836f00ba1b4c091405d806e01741e4802f001a00e4031836f064218640dd8feb0eba1ecc40b844d1286083a02ec03700720034031805d079200bc04682c90d42030625c86bf0c320fcc87486c50eba1fcc1f88be30cc6244c4a18234811b0dbc097812280bb00e42c0836f0da60dcc02e40378072160401b83d3011a1b4c060408d801a06ca030c36f068e082a01bc113021e003403080370dc60de403180390a6a16041b78375036a4d9c4a1831f0ebe0ca439d877f0fea082c962808d069a029c0ec812f24ce1ca40fb8e01052d06ee2c0836f173a1a9402e41138226018a030c039021e0034031806105fe0e4437181b586de0c4410785350b020c3c0da884b096608d42608cd5256a43c431b865680c300e4087800d03760f640d9812f096a07cc99580e900c2130480c8563087a080a0f9c1f31bf61c5415141f386de0c3410a85a71a1906ee01c806306de0cf4091c31d00b900360dd800d0143001c087400d821e00e40d6812300c60c741b7824905560e541aa8039001a0282091c063063a00e425481ad072a0d541d4812303fa025416a81f3047907ee1b4815483770ca4031401185c600420d5c329035506e61b7833681431b8c1d488dd2496394c1ef82bd048a0b14092406386de018c1c781ad021e07ec19781bb06d207ac09181b9012901e6261802e80c706cc1088063021a0dbc15280db06ba01e406e8baf26ce08ac154827f0982006e08e92e90016006c0504211805e018c086817506de035c06d84b926ce4f04927835d04fe1d7c05a87bf0fea01e435c82a70455018e086817506de0de41cb82ff05521b8c01c807900c600bc1ba83f309720f7c115840904fe084405e83fe881312e406b852f0b0612fc21b93410cc62f8c3f787f91c8a1eb439e819320ee13fc05a90330821018e031803906de04341cb82a900f20bfc3718379054a07ec1ba83df01ba08ac08e827f042202f425983ff8ff6)) (q (ReplayFast.packedGroup 6 0x3752082c00d0b6a020428a820903b60b8413f81b50c0a181c01c85910b06147c0828ec7036209640f2410582ce041213fc133007107e61d6802482670e7429a81b0824f0034170827f0c49020600682e111fe003410480af05c2008402688430047008c08481330272049c0408236804317040fc802084ff1bb41728d4684cb00342cb80e901162f82130cd151a2219f46894259828607c212bc00d03c9085e11d8539036108260068095065a0b820fec0790161012e03c804a805330440148c18811301e41ce83a500aa233c918802e8107022404141f78262457a0f7c51b02d200ba036cc111b5a414403641ed894e00ba080c101118604a20bbc4371eb60f942378043036105be1cc80548107020c012412d829a07f2079c497097207dc00680f102ee0b540678259040e09ac13a80f302de09a4112812d03da33cc674805705b623d419a80d483db19fc67d828d19e104b613f8c5c81e703c40bb80cf04d6096416a80f3025a07b40f7867f0d020a4c6c741ef992e1a0c64a41ed844a0a6463a828b18d505de078817701e604b463f867f18fa40e41498c6c82ef125c25c81f701e212cc0b78d090cfe341c81c85e319ea0a345518f690e3233841038257037a0824680416f81e205bc33f86811a0a096468c416f81e2346c3418d0904b23472096c0f1092e12e40fb84b3095205bc0bb81ef020636dc81c82091b5604b444a8d49041a085c0de412d9b56307460f803d040e021413082650bb607b4399820d0bde04b412a426184f606f46a4420988d208520f7c2d5019e088c12c826b03de1a0c6b8828b1b2107be6b9828b1b2505de13484b9096605dc01e81ef014a3ce408f8dab04de35240de8207223e08246b241ef9afa032c7b481ee82ef047c81c82591b5635f40bb827b1a9206f4103911f03df0a2c6b2417789460ed20b7c0f1092e19fc340816f207205dc12c81ef044e25f212cc0cf04f107be81c81ee82ef40e416a817703df0a4c6bc4177a072447c4be416f82de0b54081911f0a5105be0b78103044e14a20b7c0cf044608bc1358d6f0516363a078c4b9096609840bb816f01e207bc33f868104b233641348cc884b3096416a8cc70bc61c643384259840e0964663811f026e08b4661827d052a32b212cc0cf044609b41178cb5051632f20f7c0f119960b540678223045e32dc66d8683051633741368cc082df125c006826102ee12cc0b78ca71a120b540678229040e08bc6748d1b0d06175c68e825904da15220b7c26102ee19fc340816f1a3209a4683416f8d02125c25c826102ee12cc14082d51a0a178c38c8ceb052e07bc0b74297823e340414b8ce111860a3467a4297841206f2140c2070502341408f822d026e340413e8ce1052b07bc0de4281819e088c136822f0a920a346774261892e03d407982c319ae0b54067867f0d023294651826d044a326c1468c9882ef0a0433f8681052a03c40bb8c4b18920b54067826d044a09841458c3e852b1a0433f8c5318b6316416a80cf04da0894130828d189d0a0662680f118b909fe33f8c5a84c331040788c5084bf00ac6418bc5068215a49078c7084a70d841b48393113a099a128c3e707c5093e02281b3073a402c017424d9a1a36041458d68847b181c2024211836207c608b802e83db0db41b8825083bf0cec2fc41d18dfe1c0c0dc87a306ad062e00681de82ab032c234827c8223046c403802e81f7003412c40df801a0dda06dc00d03a1036600682e081a3003415840c18c72155205ec35100550286006830880e330445e680f117b5015621b81f0805700340f6833501b2037c0aa821100560c8c05e402b8182036c1c3811100e2006c06c80df0a7a062c32584b300aa08f40d68663001a028434281ed01ae1fbc3fc83810656391439e802b070a066407d915f09fe01cc1d287a704561b6a02ac6c90182053c25980db070e015429e855f07d250241f883a50f4e2a4406886da847b03040a780db070e0444038801b01b2037c29e818b0c9612cc9948379001a07b4345802b06561fc43fc915f070a383c3d683f1074a235478986db00e61f520c5c0db0b4e0e1a0aac84b02a9036606d838701b201e425f83f302a9036611e80c101b60e1c08880710b0606b405080d907e6055421b84b90c32015429e800d03da0cac1c08385082600ac039915f014e095411583fd07361b6c23785770d460f2431540d98182036c1c381ad01420444038818b02aa0364254824d049e00341c081ec849f06b40748d0c849b02840aa80d909521c1c074889c8317030406d8387035a028429e83a50036244c3838703001a07b41918381017a053c8af8665181a48b411282d48223030406d8387022202f403281ad0141044610881110142030406d81ad070d044606081110666025482b81428223030406d838707021af429e926b0222120c0aa801b06560e1411586db0a4a49cc724905703161f1424b83a50a8a13941e481aa847b08f405e4249900e29ac28f423d8646084211ac2db1a8508ae29c825e842300340f641fd8236147a0fdc117035d07de1d2849283e704740c984ee83e30e9424740b98b0602e20f5c1c904a507a6687815a83cf060414041e184c2492a0dfc647037d06ee373844083734ae412741b58aa20f32049c403012506c620183ec805f10bc01741af884e00ba0d5c429005d) (ReplayFast.packedGroup 6 0x32441468c68813b2ab41ce81b3013a1c54097834a813b0a5c14184d70472090c2cf812d053501de0b981ed088a18042fe8f7f05aa022c074813f194233dc6728077041202740eb420380ae09b40dec2af021d04160b984451a8606f46d2405782e611c400980f70336179c7378f35054a015c01c810f119e3bdc101822b05e6041202bc17308e2004c02b80d90ed2092a02bc2d102e60594238801301ee0b54112820704d2065c0cd85e71cde3cd41528039021e233c77b820303d608ac074808b05e2345462b8ce519da098c09c8057066a23d20d7c39d035d074619d825e8057074401541bb837600aa066c33b01990b5e7e1802a818f0cec06342d3868a00aa075c0eb005507860f0802a859f3c9c0154179867605e204bc33b012d0b3619d836284ab0cec12a41b9837200aa0ffc1ff00550b2e1ef802a81430cec05041dd86760772164c59d00550b1e1b2802a858b1bec01542c190e200aa15fc33b0601001619d8004857b0cec17f42b986764d3a15ac33b22110ac61a4802a855f492c01542ad862600aa155cfbf00550aa698f802a854f4ae401542a5a28600aa14ec84500550a6e15f802a85033bfc01542779d9200aa12bc29b0055061e19d8186830b061401542498dc600aa0c0c181005509161ab802a84870d640154239857a00aa115c3430055085e160802a84270ad40154017802e0a5c40342018c2e03ea0f7c39d007107b600983ae83370914015410b803e1c8c2fe810b05c6066c23841e78dfe3cba0e2c5510aba11ba0e1c39d035506965ec809282cb0594238419b802603da0cbc243005506260c6815a82fb304460a868118390596009828682c3201c9e841598ad20c1c38083b0829b054c07082128297372419f8d891b0e19f46c5414981de334a0a2c2a10cc101b60ac806d0a3d04e633481b6823b05340d281c2822b0e041bf810c8047054401140a7815200540be80e281470efc28f819b0ad1024e47f82f901b1013e350804e811302ac03cc05f01cd013e30c90e91ee500c606d884b036d004e00980d90062095a025c13f03e100c60188038804300840258472806300c400980d90d4a01e430c85a7097217d402781b1042e05940448769161e1f1c5568d3305ae3702044c4b90b223bf46ea816720a22ab203cc01301b200c42fa804f042e392c0c9814300f21acc087808924d60622044c3e90b06164402785f502ca04e4051810708623b2c2b48021009710e408a4031802617d402783eb01b2085c0b28031028a043c8af8188806340240098e4b0bea013c10b83eb007200c470b8581028603640b281c50d4a164406c800506d6036c32585a7005e046c25982bf0f123762018c14302e2169c0f740138026402401885f5009e0fac08e81d92226059401c804b074608e40a7896f00db1b24087406b91ba00aa02cc2a10e061912025c2eb1575004e009803183b20a62009c04f0096004c2fa821703b2444c0b2803102960924165805880630114009c04b00e600c42fa804f002600ac0ec809500d606c404984b90c3a13c47e286670d421aec297835306c206da035c04b006217d402782170026444c0b281c5032e05d408f81ad03de3bcc0b5806d00d6058419c82831cde18ec13a810280db0f74087406ba226071403582f50d360ce414184390ad211cc0618e2680d7076404a9113038a1a5419c82830872186c2398275066601b4044800c809700c42fa804f042e004c0ec803900d6012c03c81f1005e046c0ec80950402071405386f70736009413b8e6a809702542fa804f036208ac025406b80a617d4027821700d649ac88981650326129c74c8149059e40da035d11302ca059c253404b866608e2018c5830071004e0ec82d500260714027919502ca444c1408031004a05340ec85f5042e07b40358245053a079c096811b0542129c025802e853b02540e2804f004a17d410b911302ca201c14e82a105f507b604a9195038a013c0128461053a05342fa804f042e444c0b281e7023607b2035c1d9012a004c0e2804f232a05948898281006200940a685f5042e058c22f829d034e079c03581ec853b020c14e81fd897218746d64031830a030c1218e7302c5004e018801305020764889804f0bea05940e281e703fa02c42c181331e4e06cc0c08151114215a422c81a701ce01ac96f802e83cf025403e861d00a631ea009c1d905aa07640168197009e023c02f8055002607140d981e7057619dc0798db08533034404a42978542043a14ac4bb0952084a149d04904710a06371810e82db08ec1ce816c84ff179423b41d78e5e1cb472c8e770b56075a06ac15b07960f0a006c00d01a9016e006805a831300340c44239801a08e2064c00d0191099e006839284b3003473a408b801a022a114c00d1a2d08260068e9a83cb003467141dd801a0c0a0edc00d10b1073e00687d2839b003415c41b7801a099a093c00d03b903f600681ce815f00340e64081801a06da033c0d304a20cfc64d40218f8e0082011c06701c50086006808100323cdc23881db05c202bc0628021024e0014137835905be0b74698810901f90086006808108e202bc06282e103b608242da8f3d004200341708843004623fa040c08103b717f4082c00d05c200140c4926f021d020600682090b6a020428a81db05c209fc0828103045207c425c86190d4a))) (q (q (ReplayFast.packedGroup 6 0xa40318204805316442da813318bd0066001817302860ef2000c0cf000605cc01480010206006425c845303a500660b980030002040c0148453005205cc00180010206006402484670dc200ac01a867726fa0a7479c4035809205cc2468054805705cc0008003037e08fc6bd401982e6000c000810300323cdc0158367048a1c1c087402b800205cc001810308a600a2000c029207200a40b9800308d20cc401e846b0bb600041e08bf1078a3a0c86e820d006a0e9471686ff005500d60018173035e00e2000c02902e6000c2348331007a116c23586272226000431a802b9bc63ce2014c00302e600a408182d902c60db425c849500aa0032014c173020212e4014861304fa125402a803a805312e40b9805680130d840064003807200d40148003001209540b9853d006e12e400680e100aa0e9415a81ab0026055416a802b000900de01a80030052160c0d68179039e18440b9838b01ae404406e924f0ebe06dc05a87f5201e3d6a01ac361000500ae0878137222600a411d8003001209540b980e1074a1c0c0d581930696152c1518167270d00a614c810f0072444c001825502e60afc0028361059a0764015813f026e0e7414f81b30052003402a80e1074a06843819387054500a609f80030012095401a8029117a018499480370ce900d60b9870701c204e413381408057000c1b082cd021e00240b984b900f631e4112802a801300241178047097205cc02982e7182208b401a80d9222600e42c1816b02d2401c8288f4f0da5014e00183610012089c087802b836622ec01540478012089c0a18033821e06cc45d802d9efa00ae07e80298652049a004c09501a20024014809b00a6043c0fb8292805309a488980030e2e014c08f813100563bcc2ff8039021e37cc912871b0b061bf401480c7043900ae0b984d9038a020c12a80c280531c5c041809702560362004c12305ce00b2001c0290bfa000c0238033097205cc87f800900aa007c33a82e30636042c33b800d052a095c21c80c5055e160c0d98319019211b49be870317ba091a004c029000601ac08781850302038c004802921fe000c01984b90e0e01141ce802a80d7043c1248707048900a60198003097205cc07080f3037a03a2001c047006612e425484bb02e611140e4819b032e000c02d802901c203cc073807901d2002408d814d073a06b40d585e703260a5c0d2809b070500a602380030052016e0b9801304e211c2014c033097217f40238e25074a10dc0cd86730006065c0e48173005206040f0805b0552024c0c68583007e06ac11d80b0805312e40b9805501c601a402f802904da233c0224029850e08c438d4003808e065c0cd81c9006612e40b980c504d609cc1378003005217f43398e251e1201541d2802300b6038c03482310e06435424d816d0a3d016e0238033097205cc02d816e805312e425484bb02e61114070802901e6053407380e90b220e7408d8069035a01b41188124800700cc25c8173000603849b780f28007011c137819b039200cc25c81730bfa19cc7128055000648c402dc06b03c2042404940478066011c02d80cf014a03042b980b280b7011c06084b902e611c40c990ef019e05cc1438221034e03d424a83ce808f12e40b9804700b603dc2c68162808f05cc03b80cf0196011c251825d091a0ada03bc1730972016e2a0805781c200ee1b6800c806705cc01980cf1826304401d8e8303a604a4023846b0c4e06ec79c403b8066033c0b980c105b202940198173019e096a019c173006600ec13c826b00b6015c2f285e700323cdc12280ff043601dc3768d8d1ada0a346ed40779b1235ac1468dd680af00cc02d803b04ea00d406c826b04f2031405a861102e6015c03b8d890d161fe439e828f1ad60a2c07c407782e61bb46c68173051e35b41448dcd051a043c3838dda80af026c02b405b806600ec13a803501b209ac13c82f105e6179405e911302e6043c01c83bb055e09246e5824305aa027479b8263027d015e0e5911305da38d408780390b0a07cc29a82af049206cc556831920a100d6168817305b6086413f8034807705cc01d8235007600cc0b9827b002609bc30585e90032090c168817305be11dc6d9403b806603140b980d9007609ec009826f0c16076400c8243161a36cc3768dae807700cc308805700b6032c32380d9222605cc2228c111a86369434585e10e6200ec58487f10ed61db470787971d4e037c1e883b70aee148c6ce82d31229016e0b9844504e6354c6a18daf1b4a1bb4398803b161236cc3b685e51d4e2ab41e884db1629015e01980d9222605cc23384590bce0554608805a806718440b980570c8e178c03b80e501b2444c090827d025a3044662868b00661fc4707812f1b4a119422b805b85ae0ac46cc82f321f2367417e86af076e1a3402d412f82e611142f0873116121dac3b687971d4e037c1e883b70aee148c6ce822b1229048606c8173088a09c4009860b03c6076437c8243012a2c34174821302be34ac6d28db309c2096419281d481cb01dc02b817305a20b6c09682710026182c9aa81c50df2091412181a7034601142c88583090e04842d282cf01c904b60b98d4280ef015c0b981ed00ee0b440b982db0432427c01a40778406011402b826d222610042f180d9021e0924182809d0bfa01dc134817318e2) (ReplayFast.packedGroup 6 0x92c06c82f10d321c54005911300120004001844507ca100419c826d02f60a5c77983fb01d2022c6888ce519ee0804650400f800605cc0fe400b8072003c2c190ff0016006400a84b900460024000801300221824001801f046e0b5200fc0030321005600f8019000605cc0ad81930029007e00c800302e6062400c800b001e007c391858321fe12e4011804d07c21abc00090ff0b06002c00c84b90046004c007801f0e46008425c8019001600240b98025058631e2010c4b90012000c0b9802105ee026430c814900690096000826d09720064005800f0cee00240b9937d006a019c157808a80470024000800302e611c437c846f03d20d6c2b280ef03a20cc404c826d04850066007801f0e4600640208043007e455435780928033003c33b90ff0012000c0b9801909a614d438188070046064c23881fb05c5008e11e80228033003c00f831b0cee43fc0048001000605cc00c8471038a100417182a10c0e06bc011cef30b4a058200cc00b001e007c18d86770b0643fc0048001002604cc0d8801102ea18149be86ff0032008c014800902e61364012808505aa01c2011c00f0e4619dc00f86af0016160c87f8009000205cc21d82cb08e600a42b0931504da4e14610838b06f6063a00cc3bf014610ec1c1400b801e19dc00f87230b0600240b980e9035a4cf400c807900be4f4421d846f03261abc0054019801e4cf400480e90346068400f8677000200640098133002a0044269860707b900660048001000605cc2388331032a09b400c4015801e007c004800100260054008401982e6000c157833f01a90056001817302660842005c0e9035a01e4048800b0349003e2c18009000205cc21b846f00260054011801903be10fc007401982e6160c004843708de000446780430cce0f243238055097205dc9e8816b009e3bf2007c0230b0605cc004843708de000446783e5002a010c09986670026100487f848b03be07d416a8207001e19cc0ee85c50c0a005c01380190f9206ca007c48b0b0605cc004843708de000446783e502661bfc381803b01c6009c0d6819d0f26003a01dc00107ca007405482a309ae39ca011c5830012233c00a866702e610dc23780430002008c245801321fe000c01d8707087e0fbc043403b8b0605cc004843708de000446783e5008604cc3338401054e0a5c013819705961f242af80299de606ca013c1f901c5008e000840107ca43fc0b982b30cbe0b1c38381fe802b0054337810e802f00240018173088a12e46e38ccf1b0208046a840158002002446784010ce60054136817303ce005c0d98061055e028401183bb04a1008e21b8583000605cc245819d195200a405c40178002002446784010ce6005413682d502e6160c21b846f0026000c3838017046e1f0410283391c9a0c2c1c48004802f00040018173054e02f419c8217040a08da00ac00102e600242c1843708de004c001818280130004001817300120054198801303050056004800302e64e5401c8583002a00040018173073a005c009827b036a182c0fd8f4100a1005e01c839d002a002400080c3018a000c0b9802700464dbc24581af02ba04ec14b80168047002400a8027000605cc02a86750c12021a00bc593004637fc72b4015802a05cc0048003020611a4000833102fa444c200827b07ca031405885a5002e4f4404780e1040e4dbc0798104802b00e40b980090006040c2348331035a48c49c680f30116340a004c01502e600e400481ad000209e4061803700563dfa01bc00302e603a404580f304c100ae99f938c802b05cc01c8009035a0004062801526fa10fc38384371c520acc2488f2f221e172c1624015807200240d6801501d20b54045802b006a046c00c4035800605cc25c86191a2100ae00080c50072160c0048015063605cc29e86770dfe0c6438181ad0b2209e4001839b09b2147c98686071e6e041c2029179049d005601c8173001206b400082750186000c21b801505aa038c91890f7046d0056000803902e609ac06180c51c520acc1fe8015037224640ff4015807205cc02a84b91c52146428d8009035a0004135801522320c5c15e824c802b00e40b98e290a1e146c1598583001206b429e80010186079c4508187020e05c2004c0390b2200040628173002a06cc0048e29271a015415985090a36146428784b902c200ac50f82ab01a601ec02e402b833e1c1c7978486801300040b981b3002a09ac13c8275000600ac004803506c200341338260806b05cc00082af05aa03cc15d8207043e355c6c58dd704ce027c324836b221a0902004c02b000206cc00a826b04f2030c062800905560a9c0a8402b83664df400a83bf0cc600e42c8800104d609e406180c5000605cc18d8677003e0544142837d0aca159c79b83c9026601641c1811107e212e430c8be30a5e1f2a014c4b9005d00260b980030012052a00ac001002a00a413a80c300060b5403c8236802b00e40008279018603140b98f41002a16d42e283fb026600ac7bf84d90c0a0e0c0d940158002031400a84d909a600ac09a8118802b0054015843f057e0a9a015c001018a0e640d940158072000413c8f410b22030c00a80a701c63a7c21f81e7000205cc13582790006038425c814b037900a601c800104f2030c0628173038e40fc79080690d5a008c7a080e309b2)) (q (ReplayFast.packedGroup 5 0x1bbc3ea86a303a9000e001836100120cac19180d90502005a001c019002a000c1b083a300120db400886d506d6036403291ab279602fc9e280171c1e151409e84fb00e60b243ea800a803300e40d68009866a006403f800903ca3e146fb938e801f17b4902800f0159006619a836104920dac06c81b301d63dea000c0010061005e0008112802b0004107401180020bba007c00121e100360008e16801700041af40098002082a002c00101b5000e00084b30006082c19a80da8007000425c84b30976054c10a849700020e741d280db06660c8c04a8113028649ac195814f038600bc70b80d911b64f348c840018012000400181730016001416a817d02ca03b41f28401001e12e407880e103de03a400682950b2e0d842c181a1052e147c0888117058e039a007c1730016001416a8db1001e4c1468181390576007c045400f800a0b540b9800b002203840078094802300040b98009000a0b540b2840101da0f940058db1052e03a409c82bb06c209da002c207000a004401c817300163dfc1fd850f01c24c1421b8593001200042c188cf035a11bc1f284010056004c00e80a901560b1c2438159002e0a7c0664011800a0044103801500ea03a200ac00b02e6009400a804505821c3200ac173001603cc13280090002000c2228583035a008c00a808b002632846818d1119ca09b42eb80fb0a9100160088207001600240018173000a02c42c885830366169400c80e102b600bc09d850f0236008407b8e6f08e6070421c80e703d603cc13082bb19763242010c011001602c40d98173040e001400c80e1004e000c2d2802f0a1e146c0ad813b03e2160c2c8800908ae15a4010870103460aec0798cd71921009e005817303020674012c0f304a5008600084010366159c0d493a7028a043a00cc173001602c40d98009000212e400c88cf260a3dfc1f28401033a068c28783fb090e008406982b900f6005c1bd80fc80430a9c12b40198c3212e4005800302e6374c646807b03b5004600880050032088c019401980160024000800302e60594076817d04fa0f94200911301620a5c2c181b30b4a201c00c808901e6340c6d882670576007e1b082c0803300240008173086e03840bb846f07c24f42002c00b001200040b9801303da016c30581d90df2071406c800501620dac12281b3090e04e41338e8c802300240008173028612e401c816b002207b40ec84e905ba0362008c00b028600e40b981ad002a05ac38a816905ce444c25c80010006092c04980d905e21a6419c801102fa317c1194011840e050c01c81ad002a088c0084015801600244678036802305ac04981730972) (q (ReplayFast.packedGroup 4 0x36000859901610006002864b000a002c000818b0ade382a000c005001618642978009029e12ac05d80af0b2a07340e7800d07e2143c9518c650b0202dc007800107fa035c799868b00e601f43f785c7012a39140e090110559003e364870100de1834916400d800a00240a7800b017602bc3648e2b25463192005c005017602bc00486c90c9600e41ce800b001e053c8af8e2b096608a400682910001003e002800b00720e7405d80af0c9600243648595096606cc0ab8e2b0a3e08a42d3800d82fe30d2005c3a5000100260168039035a00e40938009000a15ec32586bf07e202040a3858f001a06dc1d2852f0c320ca495180fd18ca1604007800a801b11e400040098002001401c80090b02192c09380bb015e1afc0e684b3001a14bc30c832901fa003c368917f101100362c081b3001a003e35086a509e20362006c00500360a4425985810a6a15ec325829302860ee40e1804b026e0f24007829f0f6e3764009800d023a05c2004c005007215ec09386bf18ca08a4951839d052206cc00d895f079200240d5400b8da2200440187d11d0a151c377400982860a4a002c0050007043c191800900720d840d6836b01b20a0408a80030af6192c259810d01ae212c046801b0d161fbc3f887f91c8a3a1439e87bd033240a42a6813d00e6) (ReplayFast.packedGroup 1 0x6001405d80af0012002c000800d03164a8c63284d30a6a3a5c0db80070365)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30489 : (runProg 6 (evenMask 217) (s30489,get4 s30489 0) p30489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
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
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h62 h64 h72 h78 h80 h87 h120 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u87 87),(R Z5137 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,(R u113 Z2604 113)⟩,⟨⟨Z175,Z4209,Z175,Z175⟩,⟨Z1144,Z5259,Z1144,Z1144⟩,⟨Z2021,(R Z6827 u24 24),Z2021,Z2021⟩,(R u56 Z2846 56)⟩,⟨⟨(R u1 Z414 1),Z4620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1364 28),Z5457,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u43 Z2224 43),(R Z7111 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u109 Z660 109),Z5002,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1580 23),Z5716,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2356 109),Z7606,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z5160 u78 78),Z1019,Z1019⟩,⟨Z1877,(R Z6486 u24 24),Z1877,Z1877⟩,Z2664⟩,⟨⟨(R u65 Z221 65),Z4330,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5316,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u56 Z2055 56),Z6895,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2946⟩,⟨⟨Z484,(R Z4908 u78 78),Z484,Z484⟩,⟨(R u28 Z1419 28),Z5587,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2243 43),(R Z7190 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3324⟩,⟨⟨(R u80 Z755 80),(R Z5057 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1605,Z5767,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7663 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,Z5198,Z1067,Z1067⟩,⟨(R u109 Z1936 109),Z6718,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z272,Z4470,Z272,Z272⟩,⟨Z1293,Z5363,Z1293,Z1293⟩,⟨Z2080,Z6968,Z2080,Z2080⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z522 43),Z4931,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1471 30),Z5611,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2299 45),(R Z7427 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3403⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5078 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5978,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z7718,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4148 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1112 30),Z5236,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1982,(R Z6781 u24 24),Z1982,Z1982⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z344,Z4529,Z344,Z344⟩,⟨(R u28 Z1321 28),Z5432,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2175,(R Z7070 u24 24),Z2175,Z2175⟩,(R u109 Z3145 109)⟩,⟨⟨(R u28 Z573 28),Z4958,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5663,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u109 Z2324 109),(R Z7507 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩,⟨⟨Z924,(R Z5115 u78 78),Z924,Z924⟩,⟨Z1775,Z6148,Z1775,Z1775⟩,(R u49 Z2532 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),(R Z5141 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1849,Z6442,Z1849,Z1849⟩,(R u113 Z2614 113)⟩,⟨⟨Z182,Z4216,Z182,Z182⟩,⟨(R u23 Z1159 23),Z5267,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2038,Z6858,Z2038,Z2038⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5464,Z1399,Z1399⟩,⟨(R u107 Z2228 107),(R Z7115 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3263⟩,⟨⟨(R u30 Z677 30),Z5006,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1584,Z5731,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7619,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4050 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z5167 u78 78),Z1027,Z1027⟩,⟨Z1885,Z6610,Z1885,Z1885⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u65 Z231 65),Z4366,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z5340,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6905 u24 24),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u62 Z2965 62)⟩,⟨⟨Z495,(R Z4912 u78 78),Z495,Z495⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5593,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2247 43),(R Z7227 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3351⟩,⟨⟨Z776,(R Z5062 u78 78),Z776,Z776⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R Z7669 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5203,Z1088,Z1088⟩,⟨Z1955,Z6726,Z1955,Z1955⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4484,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1302,Z5372,Z1302,Z1302⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6978 u24 24),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z542 107),Z4941,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1506,Z5626,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R Z7431 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z6034,Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z7804,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,Z5240,Z1122,Z1122⟩,⟨Z1988,Z6800,Z1988,Z1988⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4552,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2195,Z7079,Z2195,Z2195⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 Z596 80),Z4979,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5667,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u109 Z2328 109),Z7540,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3491⟩,⟨⟨Z931,(R Z5119 u78 78),Z931,Z931⟩,⟨Z1779,Z6218,Z1779,Z1779⟩,(R u113 Z2552 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z998 28),(R Z5148 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1858,(R Z6470 u24 24),Z1858,Z1858⟩,Z2628⟩,⟨⟨(R Z189 u72 72),Z4232,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1163 23),Z5271,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2046,Z6871,Z2046,Z2046⟩,(R u49 Z2911 49)⟩,⟨⟨Z459,Z4674,Z459,Z459⟩,⟨(R Z1408 u92 92),Z5472,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2233 107),Z7158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z724,Z5013,Z724,Z724⟩,⟨(R u23 Z1589 23),Z5746,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7624,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4061,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u92 92),(R Z5177 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1889,Z6646,Z1889,Z1889⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z239 65),Z4424,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1278,Z5351,Z1278,Z1278⟩,⟨(R u8 Z2064 8),Z6944,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z505,(R Z4916 u78 78),Z505,Z505⟩,⟨(R u28 Z1430 28),Z5600,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2251 43),(R Z7236 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨(R u80 Z822 80),(R Z5066 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1622 u87 87),Z5806,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2502 49),(R Z7675 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R Z4132 u78 78),Z87,Z87⟩,⟨Z1093,Z5211,Z1093,Z1093⟩,⟨Z1966,Z6735,Z1966,Z1966⟩,(R u62 Z2754 62)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4492,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7016,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4945,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),Z5642,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),Z7462,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨Z905,(R Z5091 u78 78),Z905,Z905⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z7833,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩,⟨⟨⟨Z139,(R Z4168 u78 78),Z139,Z139⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨Z1992,Z6812,Z1992,Z1992⟩,(R Z2834 u120 120)⟩,⟨⟨(R u8 Z357 8),Z4558,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5445,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2204,Z7091,Z2204,Z2204⟩,Z3211⟩,⟨⟨(R Z615 u92 92),Z4986,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5687,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7558,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3498⟩,⟨⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨Z1784,(R Z6304 u24 24),Z1784,Z1784⟩,(R u113 Z2556 113),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z5152 u78 78),Z1005,Z1005⟩,⟨Z1867,(R Z6478 u24 24),Z1867,Z1867⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z194,Z4268,Z194,Z194⟩,⟨(R u23 Z1167 23),Z5298,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2051,Z6887,Z2051,Z2051⟩,(R u113 Z2928 113)⟩,⟨⟨Z475,Z4692,Z475,Z475⟩,⟨Z1412,Z5487,Z1412,Z1412⟩,⟨(R u107 Z2238 107),Z7163,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3319⟩,⟨⟨(R Z749 u16 16),Z5023,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1599,Z5760,Z1599,Z1599⟩,⟨Z2435,(R Z7637 u24 24),Z2435,Z2435⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u92 92),Z5193,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1924 109),Z6666,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z258 8),Z4444,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1284,Z5355,Z1284,Z1284⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z6959 u24 24),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z510 u78 78),Z4924,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1434 28),Z5607,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2272 107),Z7285,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3394⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5073 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u80 Z1659 80),Z5842,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2508 113),(R Z7680 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4143 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,Z5216,Z1101,Z1101⟩,⟨Z1976,Z6743,Z1976,Z1976⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u8 Z309 8),Z4516,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1317,Z5392,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7027,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u107 Z558 107),Z4953,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1517 u94 94),Z5656,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),Z7477,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩,⟨⟨Z920,(R Z5095 u78 78),Z920,Z920⟩,⟨Z1771,Z6118,Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7838,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4202,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1137,Z5251,Z1137,Z1137⟩,⟨Z1996,(R Z6823 u24 24),Z1996,Z1996⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4568,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5453,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2213 43),Z7102,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z628 45),Z4994,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,Z5709,Z1572,Z1572⟩,⟨(R u45 Z2336 45),(R Z7573 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3522⟩,⟨⟨Z971,(R Z5130 u78 78),Z971,Z971⟩,⟨(R u107 Z1819 107),(R Z6404 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2579 49),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z5138 u78 78),Z986,Z986⟩,⟨Z1837,Z6430,Z1837,Z1837⟩,(R u113 Z2605 113)⟩,⟨⟨Z176,Z4211,Z176,Z176⟩,⟨(R Z1145 u94 94),Z5260,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2022,Z6833,Z2022,Z2022⟩,(R u56 Z2852 56)⟩,⟨⟨Z429,Z4626,Z429,Z429⟩,⟨(R u28 Z1365 28),Z5458,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2225 43),(R Z7112 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u109 Z663 109),Z5003,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1581 23),Z5719,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2357 109),Z7612,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,(R Z5164 u78 78),Z1021,Z1021⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,Z2670⟩,⟨⟨(R u65 Z225 65),Z4332,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,Z5317,Z1238,Z1238⟩,⟨(R u8 Z2056 8),Z6896,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z485,(R Z4909 u78 78),Z485,Z485⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5588,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u43 Z2244 43),Z7196,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R u80 Z758 80),(R Z5058 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1608,Z5768,Z1608,Z1608⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7665 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5199,Z1076,Z1076⟩,⟨Z1939,(R Z6719 u24 24),Z1939,Z1939⟩,(R u113 Z2726 113)⟩,⟨⟨Z283,Z4472,Z283,Z283⟩,⟨Z1296,Z5364,Z1296,Z1296⟩,⟨Z2086,(R Z6975 u24 24),Z2086,Z2086⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z525 43),Z4937,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1503,Z5616,Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z7428 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5079 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5982 u24 24),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z7797,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1113 30),Z5237,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1985,Z6787,Z1985,Z1985⟩,Z2787⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4531,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u28 Z1322 28),Z5433,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2176,Z7071,Z2176,Z2176⟩,(R u109 Z3147 109)⟩,⟨⟨(R u28 Z579 28),Z4960,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5664,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 Z2325 109),(R Z7508 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩,⟨⟨Z926,(R Z5116 u78 78),Z926,Z926⟩,⟨Z1776,Z6182,Z1776,Z1776⟩,(R u113 Z2549 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z5142 u78 78),Z992,Z992⟩,⟨Z1850,(R Z6450 u24 24),Z1850,Z1850⟩,(R u113 Z2616 113)⟩,⟨⟨Z183,Z4220,Z183,Z183⟩,⟨(R u23 Z1160 23),Z5268,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2041,Z6863,Z2041,Z2041⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5465,Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R Z7116 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u30 Z679 30),Z5007,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u23 Z1586 23),Z5732,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7620,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R Z5171 u78 78),Z1028,Z1028⟩,⟨Z1886,Z6612,Z1886,Z1886⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u65 Z232 65),Z4368,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5342,Z1254,Z1254⟩,⟨(R u56 Z2061 56),Z6933,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2982⟩,⟨⟨Z499,(R Z4913 u78 78),Z499,Z499⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5597,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7232 u24 24),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3357⟩,⟨⟨(R u80 Z809 80),(R Z5063 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1617,Z5778,Z1617,Z1617⟩,⟨(R u49 Z2491 49),(R Z7670 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),Z5207,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,Z6727,Z1962,Z1962⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨(R Z296 u72 72),Z4488,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1304,Z5373,Z1304,Z1304⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6979 u24 24),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z545 107),Z4942,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1507,Z5631,Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z7432 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,Z6050,Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z7805,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1124,Z5241,Z1124,Z1124⟩,⟨Z1989,Z6803,Z1989,Z1989⟩,(R u23 Z2807 23)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4553,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1342,Z5442,Z1342,Z1342⟩,⟨Z2201,(R Z7083 u24 24),Z2201,Z2201⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u80 Z602 80),Z4980,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5671,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨Z2329,Z7553,Z2329,Z2329⟩,Z3493⟩,⟨⟨Z932,(R Z5120 u78 78),Z932,Z932⟩,⟨Z1780,Z6226,Z1780,Z1780⟩,(R u113 Z2553 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5149 u78 78),Z999,Z999⟩,⟨Z1862,(R Z6472 u24 24),Z1862,Z1862⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z190 u72 72),Z4236,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1164 23),Z5276,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2047,Z6872,Z2047,Z2047⟩,Z2916⟩,⟨⟨Z466,Z4676,Z466,Z466⟩,⟨(R Z1409 u92 92),Z5476,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2234 107),Z7159,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R Z746 u16 16),Z5014,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1590 23),Z5753,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7627,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u92 92),(R Z5178 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1890,Z6654,Z1890,Z1890⟩,(R u113 Z2708 113)⟩,⟨⟨Z244,Z4425,Z244,Z244⟩,⟨Z1279,Z5352,Z1279,Z1279⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6947 u24 24),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z506 u78 78),(R Z4920 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5601,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7278,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3380⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R Z5067 u78 78),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R Z1623 u87 87),Z5818,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2505 49),(R Z7676 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R Z4138 u78 78),Z88,Z88⟩,⟨(R Z1094 u87 87),Z5212,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1967,(R Z6736 u24 24),Z1967,Z1967⟩,Z2770⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨(R u30 (R u28 Z1308 28) 30),Z5377,(R u30 (R u28 Z1308 28) 30),(R u30 (R u28 Z1308 28) 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7022,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105⟩,⟨⟨(R u107 Z554 107),Z4946,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1514 u94 94),Z5653,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),Z7468,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨Z906,(R Z5092 u78 78),Z906,Z906⟩,⟨Z1768,Z6074,Z1768,Z1768⟩,⟨Z2522,Z7834,Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R Z4172 u78 78),Z141,Z141⟩,⟨Z1131,Z5248,Z1131,Z1131⟩,⟨Z1993,Z6813,Z1993,Z1993⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u8 Z360 8),Z4560,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5446,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2205,Z7092,Z2205,Z2205⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,Z4990,Z618,Z618⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5693,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u45 Z2333 45),Z7561,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3500⟩,⟨⟨(R u23 Z941 23),(R Z5127 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1789 43),Z6350,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1009 28),(R Z5156 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1873,(R Z6480 u24 24),Z1873,Z1873⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u1 Z195 1),Z4280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1168 23),Z5302,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2052 56),Z6888,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u113 Z2934 113)⟩,⟨⟨Z477,(R Z4904 u78 78),Z477,Z477⟩,⟨(R u28 Z1416 28),Z5494,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2239 107),Z7164,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3320⟩,⟨⟨(R u80 Z751 80),Z5030,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1601,Z5761,Z1601,Z1601⟩,⟨(R Z2457 u16 16),(R Z7641 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u92 92),Z5195,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1925 109),Z6674,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u8 Z261 8),Z4445,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1286,Z5357,Z1286,Z1286⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6965,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,Z2999⟩,⟨⟨(R Z511 u78 78),Z4925,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1466,Z5608,Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z7399 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3395⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),(R Z5075 u78 78),(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R u128 Z1660 128),Z5856,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2509 113),(R Z7682 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4144 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1103 30),Z5217,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1979,Z6744,Z1979,Z1979⟩,(R Z2783 u120 120)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4520,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u30 (R u28 Z1318 28) 30),Z5403,(R u30 (R u28 Z1318 28) 30),(R u30 (R u28 Z1318 28) 30)⟩,⟨Z2155,Z7028,Z2155,Z2155⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z559,Z4954,Z559,Z559⟩,⟨Z1518,Z5657,Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R Z7489 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩,⟨⟨Z921,(R Z5096 u78 78),Z921,Z921⟩,⟨Z1772,(R Z6122 u24 24),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7840,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4204,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨Z2017,(R Z6824 u24 24),Z2017,Z2017⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4572,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z7103,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3237⟩,⟨⟨(R u45 Z634 45),Z4995,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1574 23),Z5710,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7574 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3536⟩,⟨⟨Z982,(R Z5131 u78 78),Z982,Z982⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2588 49),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z988 u87 87),(R Z5139 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1840,Z6434,Z1840,Z1840⟩,(R u113 Z2612 113)⟩,⟨⟨Z177,Z4212,Z177,Z177⟩,⟨(R Z1146 u94 94),Z5262,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,Z6856,Z2032,Z2032⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,Z5459,Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R Z7113 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u109 Z664 109),Z5004,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1582,Z5720,Z1582,Z1582⟩,⟨(R u109 Z2360 109),Z7613,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1022,(R Z5165 u78 78),Z1022,Z1022⟩,⟨Z1883,Z6518,Z1883,Z1883⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z226 65),Z4338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z5322,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2057 56),Z6897,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z488,(R Z4910 u78 78),Z488,Z488⟩,⟨(R u28 Z1421 28),Z5590,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7200,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3327⟩,⟨⟨Z764,(R Z5060 u78 78),Z764,Z764⟩,⟨Z1610,Z5769,Z1610,Z1610⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7667 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5200,Z1077,Z1077⟩,⟨Z1943,Z6723,Z1943,Z1943⟩,Z2731⟩,⟨⟨Z292,Z4474,Z292,Z292⟩,⟨Z1299,Z5367,Z1299,Z1299⟩,⟨(R Z2096 u120 120),(R Z6976 u24 24),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z530 43),Z4939,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1504,Z5620,Z1504,Z1504⟩,⟨(R u45 Z2301 45),(R Z7429 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6006,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z7798,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1986,Z6793,Z1986,Z1986⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z348 u72 72),Z4532,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u30 Z1325 30),Z5435,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2177,Z7076,Z2177,Z2177⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z587 u16 16),Z4961,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1527 30),Z5665,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2326 109),(R Z7509 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3488⟩,⟨⟨Z927,(R Z5117 u78 78),Z927,Z927⟩,⟨Z1777,(R Z6186 u24 24),Z1777,Z1777⟩,(R u113 Z2550 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5143 u78 78),Z993,Z993⟩,⟨Z1853,(R Z6462 u24 24),Z1853,Z1853⟩,(R u113 Z2617 113)⟩,⟨⟨Z187,Z4224,Z187,Z187⟩,⟨(R u23 Z1161 23),Z5269,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2043,Z6869,Z2043,Z2043⟩,Z2893⟩,⟨⟨(R u65 Z449 65),Z4656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨(R u107 Z2230 107),Z7146,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u30 Z688 30),Z5011,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u23 Z1587 23),Z5738,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7621,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R Z5172 u78 78),Z1031,Z1031⟩,⟨Z1887,Z6622,Z1887,Z1887⟩,Z2681⟩,⟨⟨(R u65 Z233 65),Z4421,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1275,Z5343,Z1275,Z1275⟩,⟨(R u8 Z2062 8),(R Z6934 u24 24),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2992⟩,⟨⟨Z500,(R Z4914 u78 78),Z500,Z500⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5598,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u43 Z2249 43),(R Z7233 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3372⟩,⟨⟨(R u80 Z810 80),(R Z5064 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1619 u87 87),Z5789,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),(R Z7673 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4128 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),Z5209,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1964,Z6728,Z1964,Z1964⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4489,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1305,Z5374,Z1305,Z1305⟩,⟨Z2102,(R Z6980 u24 24),Z2102,Z2102⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z547 107),Z4943,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1509,Z5637,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z7438,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3434⟩,⟨⟨Z883,(R Z5089 u78 78),Z883,Z883⟩,⟨Z1754,(R Z6054 u24 24),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7806,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4164 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,Z5242,Z1125,Z1125⟩,⟨Z1990,(R Z6806 u24 24),Z1990,Z1990⟩,Z2827⟩,⟨⟨(R Z352 u87 87),Z4554,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨Z2202,Z7089,Z2202,Z2202⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u80 Z604 80),Z4981,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z5674,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u45 Z2330 45),Z7555,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3495⟩,⟨⟨Z933,(R Z5121 u78 78),Z933,Z933⟩,⟨Z1781,Z6298,Z1781,Z1781⟩,(R u113 Z2554 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1003 28),(R Z5150 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1863,(R Z6474 u24 24),Z1863,Z1863⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R Z192 u72 72),Z4252,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1165 23),Z5286,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2048,Z6875,Z2048,Z2048⟩,(R u113 Z2921 113)⟩,⟨⟨Z471,Z4689,Z471,Z471⟩,⟨(R Z1410 u92 92),Z5481,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2235 107),Z7160,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3317⟩,⟨⟨(R Z747 u16 16),Z5015,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1591,Z5754,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7628,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5182 u78 78),Z1038,Z1038⟩,⟨(R u45 Z1892 45),Z6658,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,Z4426,Z247,Z247⟩,⟨Z1281,Z5353,Z1281,Z1281⟩,⟨(R u56 Z2066 56),Z6954,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z507 u78 78),Z4921,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5602,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2269 107),Z7279,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3392⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),(R Z5068 u78 78),(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1625,Z5823,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z7678 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4140 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨Z1969,Z6740,Z1969,Z1969⟩,Z2779⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4512,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u28 Z1309 28),Z5381,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7023,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z556 107),Z4947,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1515 u94 94),Z5654,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),Z7475,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨Z907,(R Z5093 u78 78),Z907,Z907⟩,⟨Z1769,Z6086,Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z7835,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4188 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1133,Z5249,Z1133,Z1133⟩,⟨Z1994,Z6815,Z1994,Z1994⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u8 Z366 8),Z4564,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5448,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2206,(R Z7095 u24 24),Z2206,Z2206⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z622 45),Z4991,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5697,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u45 Z2334 45),(R Z7571 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3517⟩,⟨⟨Z960,(R Z5128 u78 78),Z960,Z960⟩,⟨(R u107 Z1815 107),(R Z6354 u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2558 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R Z5158 u78 78),Z1016,Z1016⟩,⟨Z1875,(R Z6482 u24 24),Z1875,Z1875⟩,(R u56 Z2647 56)⟩,⟨⟨(R u1 Z200 1),Z4288,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5314,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u8 Z2053 8),(R Z6889 u24 24),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u113 Z2937 113)⟩,⟨⟨Z478,(R Z4905 u78 78),Z478,Z478⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5498,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z2240 107),Z7167,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R u80 Z752 80),Z5042,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1602,Z5762,Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7661 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5196,Z1042,Z1042⟩,⟨(R u109 Z1930 109),Z6694,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u8 Z262 8),Z4447,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1287,Z5358,Z1287,Z1287⟩,⟨Z2076,Z6966,Z2076,Z2076⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨(R u30 Z1467 30),Z5609,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2275 107),(R Z7411 u24 24),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5076 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5879,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2510 113),(R Z7683 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4145 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1104 30),Z5221,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1980,Z6745,Z1980,Z1980⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u23 Z320 23),Z4524,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 (R u28 Z1319 28) 30),Z5411,(R u30 (R u28 Z1319 28) 30),(R u30 (R u28 Z1319 28) 30)⟩,⟨Z2170,Z7031,Z2170,Z2170⟩,(R u45 Z3121 45)⟩,⟨⟨Z565,Z4955,Z565,Z565⟩,⟨(R u30 Z1521 30),Z5658,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2322 109),(R Z7504 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩,⟨⟨Z922,(R Z5097 u78 78),Z922,Z922⟩,⟨Z1773,Z6138,Z1773,Z1773⟩,(R u49 Z2530 49),Z3759⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4206,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1142 u94 94),Z5253,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,(R Z6825 u24 24),Z2018,Z2018⟩,(R u56 Z2841 56)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4596,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u28 Z1361 28),Z5455,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2222 43),Z7104,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u109 Z657 109),Z4996,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,Z5711,Z1576,Z1576⟩,⟨(R u45 Z2338 45),(R Z7575 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3538⟩,⟨⟨(R Z983 u87 87),(R Z5132 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),Z6418,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2602 113),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5140 u78 78),Z989,Z989⟩,⟨Z1841,Z6438,Z1841,Z1841⟩,(R u113 Z2613 113)⟩,⟨⟨Z181,Z4214,Z181,Z181⟩,⟨(R Z1147 u94 94),Z5263,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2035,Z6857,Z2035,Z2035⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4632,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,Z5463,Z1398,Z1398⟩,⟨(R u107 Z2227 107),(R Z7114 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z665 u78 78),Z5005,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1583 23),Z5726,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7618,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3557⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1025,(R Z5166 u78 78),Z1025,Z1025⟩,⟨Z1884,Z6606,Z1884,Z1884⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),Z5326,(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u8 Z2058 8),Z6898,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u60 Z2962 60)⟩,⟨⟨Z489,(R Z4911 u78 78),Z489,Z489⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5592,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2246 43),(R Z7215 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩,⟨⟨Z767,(R Z5061 u78 78),Z767,Z767⟩,⟨Z1611,Z5773,Z1611,Z1611⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7668 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z5202,Z1078,Z1078⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,Z2734⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4476,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1301,Z5368,Z1301,Z1301⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6977 u24 24),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z531 43),Z4940,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1505,Z5624,Z1505,Z1505⟩,⟨(R u45 Z2307 45),(R Z7430 u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5082 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6008,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z7803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1115 30),Z5239,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1987,(R Z6794 u24 24),Z1987,Z1987⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4536,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u30 Z1326 30),Z5437,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,Z7078,Z2178,Z2178⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z592 80),Z4965,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z5666,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u109 Z2327 109),(R Z7510 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3489⟩,⟨⟨Z930,(R Z5118 u78 78),Z930,Z930⟩,⟨Z1778,Z6206,Z1778,Z1778⟩,(R u113 Z2551 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z997 28),(R Z5147 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1856,(R Z6466 u24 24),Z1856,Z1856⟩,Z2626⟩,⟨⟨(R Z188 u72 72),Z4228,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1162 23),Z5270,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2044,Z6870,Z2044,Z2044⟩,(R u49 Z2902 49)⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨(R Z1407 u92 92),Z5467,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2232 107),Z7152,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R Z693 u16 16),Z5012,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,Z5742,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7623,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R Z5173 u78 78),Z1034,Z1034⟩,⟨Z1888,Z6638,Z1888,Z1888⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z237 65),Z4423,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1276,Z5347,Z1276,Z1276⟩,⟨(R u56 Z2063 56),Z6942,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z501,(R Z4915 u78 78),Z501,Z501⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5599,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7234 u24 24),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3375⟩,⟨⟨(R u80 Z813 80),(R Z5065 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1620 u87 87),Z5791,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2499 49),(R Z7674 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),Z5210,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1965,Z6734,Z1965,Z1965⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z298 u78 78),Z4491,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1306,Z5375,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7010,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u107 Z548 107),Z4944,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1510,Z5638,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z7442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3437⟩,⟨⟨Z904,(R Z5090 u78 78),Z904,Z904⟩,⟨Z1755,(R Z6056 u24 24),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z7819,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4166 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,Z5246,Z1127,Z1127⟩,⟨Z1991,Z6811,Z1991,Z1991⟩,Z2830⟩,⟨⟨(R u8 Z354 8),Z4556,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,Z5444,Z1353,Z1353⟩,⟨Z2203,Z7090,Z2203,Z2203⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u80 Z609 80),Z4985,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5681,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u45 Z2331 45),Z7557,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3496⟩,⟨⟨Z934,(R Z5122 u78 78),Z934,Z934⟩,⟨Z1782,(R Z6302 u24 24),Z1782,Z1782⟩,(R u113 Z2555 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1004 28),(R Z5151 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1866,(R Z6476 u24 24),Z1866,Z1866⟩,(R u56 Z2640 56)⟩,⟨⟨(R Z193 u72 72),Z4254,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1166 23),Z5292,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2049,Z6878,Z2049,Z2049⟩,(R u113 Z2924 113)⟩,⟨⟨Z472,Z4691,Z472,Z472⟩,⟨(R Z1411 u92 92),Z5483,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2237 107),Z7161,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3318⟩,⟨⟨(R Z748 u16 16),Z5020,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1592 23),Z5755,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7635 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),(R Z5186 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1918 109),Z6662,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z249 8),Z4430,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1283,Z5354,Z1283,Z1283⟩,⟨(R u8 Z2067 8),Z6956,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z508 u78 78),Z4922,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5603,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2270 107),Z7281,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3393⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5072 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u30 (R u28 Z1626 28) 30),Z5827,(R u30 (R u28 Z1626 28) 30),(R u30 (R u28 Z1626 28) 30)⟩,⟨(R u113 Z2507 113),(R Z7679 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4142 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1100 30),Z5214,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1975,Z6742,Z1975,Z1975⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4514,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u30 Z1313 30),Z5385,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7024,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u107 Z557 107),Z4951,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1516 u94 94),Z5655,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),Z7476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3458⟩,⟨⟨Z908,(R Z5094 u78 78),Z908,Z908⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z7837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4192,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1134,Z5250,Z1134,Z1134⟩,⟨Z1995,(R Z6822 u24 24),Z1995,Z1995⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4566,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1358 u94 94),Z5449,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2212 43),Z7101,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z625 45),Z4992,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1540 30),Z5708,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7572 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3521⟩,⟨⟨Z970,(R Z5129 u78 78),Z970,Z970⟩,⟨(R u107 Z1818 107),(R Z6402 u24 24),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2575,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5159 u78 78),Z1018,Z1018⟩,⟨Z1876,(R Z6484 u24 24),Z1876,Z1876⟩,(R u60 Z2648 60)⟩,⟨⟨(R u1 Z206 1),Z4296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5315,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2054,Z6893,Z2054,Z2054⟩,Z2942⟩,⟨⟨Z480,(R Z4906 u78 78),Z480,Z480⟩,⟨(R u28 Z1418 28),Z5502,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2241 107),Z7170,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨(R u80 Z753 80),Z5046,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1604,Z5763,Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7662 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1044 23),Z5197,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1931 109),Z6717,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u8 Z263 8),Z4452,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1292,Z5362,Z1292,Z1292⟩,⟨Z2077,Z6967,Z2077,Z2077⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u43 Z519 43),Z4927,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1468 30),Z5610,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2277 107),Z7419,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5077 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5907 u24 24),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2511 113),(R Z7685 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4146 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨Z1981,Z6758,Z1981,Z1981⟩,(R Z2785 u126 126)⟩,⟨⟨Z341,Z4528,Z341,Z341⟩,⟨(R u30 (R u28 Z1320 28) 30),Z5431,(R u30 (R u28 Z1320 28) 30),(R u30 (R u28 Z1320 28) 30)⟩,⟨Z2173,Z7032,Z2173,Z2173⟩,(R u109 Z3143 109)⟩,⟨⟨(R u28 Z568 28),Z4956,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u30 Z1522 30),Z5662,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2323 109),(R Z7506 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩,⟨⟨Z923,(R Z5101 u78 78),Z923,Z923⟩,⟨Z1774,Z6145,Z1774,Z1774⟩,(R u49 Z2531 49),Z3760⟩⟩,⟨⟨⟨Z165,Z4208,Z165,Z165⟩,⟨(R Z1143 u94 94),Z5258,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,(R Z6826 u24 24),Z2020,Z2020⟩,(R u56 Z2843 56)⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨(R u28 Z1362 28),Z5456,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2223 43),(R Z7110 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u109 Z659 109),Z5001,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1577 23),Z5712,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7576 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3540⟩,⟨⟨(R Z984 u87 87),(R Z5133 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1830 107),Z6422,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2603 113),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30489 ok30489)
