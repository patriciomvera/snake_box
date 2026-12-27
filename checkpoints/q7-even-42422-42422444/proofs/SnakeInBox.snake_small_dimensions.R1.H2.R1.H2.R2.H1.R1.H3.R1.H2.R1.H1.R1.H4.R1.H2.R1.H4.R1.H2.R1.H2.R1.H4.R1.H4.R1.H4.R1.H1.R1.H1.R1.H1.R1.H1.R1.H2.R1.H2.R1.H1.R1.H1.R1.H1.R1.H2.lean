import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s32027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105931) (lf 882802289357127728) (lf 57349)) (node (lf 2886000675) (lf 837755298235498524) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 136347495612500) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523702375) (lf 8559919828922833928200) (lf 8523702375) (lf 8523702375))) (node (node (lf 79791760533807327459983364) (lf 1138772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 12483117114) (lf 103915728511141) (lf 103915728511141)) (node (lf 129756131049668) (lf 134699301863432) (lf 129756131049668) (lf 129756131049668)) (node (lf 2089211) (lf 7305766411889671651336) (lf 2089211) (lf 2089211))) (node (node (lf 11879456905) (lf 112157300195339) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 900814489514475564) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 134700241387542) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 6272586620770541846548) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 94565113888792) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689374) (lf 100062672404534) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731139018789) (lf 1130507971483648042) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 1044936278686892054) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204357) (lf 112155286503435) (lf 999917876880851032) (lf 1204357)) (node (lf 55528894275589) (lf 1026906483659014172) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 139646433312852) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 17046683655) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 13690896460) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1130500272888872972) (lf 13893198023) (lf 13893198023)) (node (lf 141304358953151) (lf 5682263784414951669772) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013756563) (lf 126450683035659) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 100061195714612) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 1130525562596212762) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 7305649324896429572116) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 1008911876090232856) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151792) (lf 102260353433658) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 134701986218032) (lf 7047274535) (lf 7047274535)) (node (lf 3473749) (lf 8191327230915257237530) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 85770967089180) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 11543412780) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 1144037459110920282) (lf 128106595147913) (lf 128106595147913)) (node (lf 2040053) (lf 101164196823048) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 9060401204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886352016) (lf 868438) (lf 12886352016) (lf 12886352016)) (node (lf 48933972369429) (lf 1130493676355878932) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 1144040758518464614) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 139646433132596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 134705744511008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 8560172037099036901396) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 136347495596056) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 918844280784126024) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185733798) (lf 1130514569895690302) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391845) (lf 828755800930730020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 1144000075715018763) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 15301640244) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 102261695397899) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1103509461987557396) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 101164465651724) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 12482723864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148527) (lf 900819987072614454) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 1130496976098770982) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 1044917583901622294) (lf 3473723) (lf 3473723))) (node (node (lf 14966841503) (lf 10469670940) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1144024264971468872) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080077512) (lf 134703731048522) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375481) (lf 909828290939273254) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 85763786211339) (lf 8560181059691454447664) (lf 548869)) (node (lf 11476967587) (lf 864776897476165660) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 126450683035732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523702319) (lf 6124985639985762959368) (lf 8523702319) (lf 8523702319))) (node (node (lf 900799099506311300) (lf 15033491552) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 12885639232) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131000460) (lf 1130525561388253192) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056381) (lf 882780299124572168) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 125351037141003) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035922479140995116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048137830297449857048) (lf 1103509462121775126) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277079) (lf 693635711844433940) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 123151745187864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1035927976967716918) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 138000118448170) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 891795194960723990) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 9060401176) (lf 891820483728162884) (lf 1204359)) (node (lf 94569074278532) (lf 1008892084881145884) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 126450683035734) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 7231799291609604079624) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 516143) (lf 126457528238156) (lf 516143) (lf 516143)) (node (lf 53331750412361) (lf 1130512367516958732) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249067257) (lf 6272559594774731063308) (lf 17249067257) (lf 17249067257))) (node (node (lf 29138736029715) (lf 136348770959450) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414162721943142426) (lf 105559156588596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745501) (lf 138000118136864) (lf 745501) (lf 745501)) (node (lf 3227943) (lf 747678907372978196) (lf 3227943) (lf 3227943))) (node (node (lf 1946378253) (lf 109956934729752) (lf 1946378253) (lf 1946378253)) (node (lf 5033730115) (lf 102261695660090) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 1103509463866605616) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 107764488110112) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 900805696709787676) (lf 2483134469) (lf 2483134469)) (node (lf 126456052375686) (lf 125355869110316) (lf 126456052375686) (lf 126456052375686)) (node (lf 128107668906121) (lf 1144040757645852762) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121147495) (lf 972852292208558088) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 100064886947894) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 868442) (lf 3557187603) (lf 3557187603)) (node (lf 5973385237) (lf 1130500273425743892) (lf 5973385237) (lf 5973385237)) (node (lf 3318163) (lf 765688905285763084) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 774704900767711256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 7114276916) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940110) (lf 1103478676735262756) (lf 139653010940110) (lf 139653010940110)) (node (lf 3375413) (lf 8560181044298291658772) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 126450683002904) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 109957203263560) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 1103509464806129726) (lf 8121032807) (lf 8121032807)) (node (lf 3539301) (lf 7305793448880598712356) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 425995) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 17046683700) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1103472077786349576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161192) (lf 8191120055436793167880) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 94564040212524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 1103472078725873686) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 688152) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251527134608856825886) (lf 9371864823832450269238) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17181712606) (lf 138001058676774) (lf 17181712606) (lf 17181712606)) (node (lf 3350935) (lf 8560027923010472411158) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 126454307012636) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026932878448541828) (lf 112157300260940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 134704670638160) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 1044936279760633894) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 196619) (lf 909834889216999492) (lf 286731)) (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1026943867054456916) (lf 1646665) (lf 1646665)) (node (lf 860209) (lf 7231790284410349322248) (lf 860209) (lf 860209))) (node (node (lf 109960827576452) (lf 15435874315) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 7969885227341442498568) (lf 2007277) (lf 2007277))) (node (node (lf 5570224147) (lf 139646433132555) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 94564040491052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644776136) (lf 1130496975293464602) (lf 16644776136) (lf 16644776136)) (node (lf 3162395) (lf 855765297221861396) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 100061195714584) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421881) (lf 864793388674187322) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474179749) (lf 138001058758704) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 8191327228716233981974) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 1044953867785797712) (lf 1335435)) (node (lf 125355869642884) (lf 1116978477548650524) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 1026943867054456918) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 7969669054559328321544) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 94567060389932) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 15033172052) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 1130525561656688652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 1117015860944044039) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 112156226453556) (lf 105015911276715) (lf 105015911276715)) (node (lf 696397) (lf 16845832224) (lf 696397) (lf 696397)) (node (lf 3162411) (lf 792714903646765076) (lf 3162411) (lf 3162411))) (node (node (lf 1946329101) (lf 112155823800344) (lf 1946329101) (lf 1946329101)) (node (lf 6644359235) (lf 9371981919621785370682) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288167) (lf 16443179088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 107757508788256) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 85767544340491) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 139649520484396) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874296242312) (lf 9371972933313251541088) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523800631) (lf 7010501413119470108680) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1103489670777962516) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 76971182915596) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 85767544340504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 7527109351664846848054) (lf 1564735) (lf 1564735)) (node (lf 139652943691934) (lf 1130507971080994852) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522869) (lf 1044916484390387732) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 7114276888) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 109957203279944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032777) (lf 1130525565414785092) (lf 8121032777) (lf 8121032777)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1103478674856214536) (lf 1679437) (lf 1679437)) (node (lf 141303956185273) (lf 7969786148149640167432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731785) (lf 109956800512011) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 9371765739143089799212) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 1130500273559961622) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 5682272796012252938260) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 15301640216) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117051) (lf 100062672355382) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181492323) (lf 1130514568285077542) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 765694405394120726) (lf 3522881) (lf 3522881))) (node (node (lf 87045020344130017658339344) (lf 774704903452196892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 47834058006599) (lf 1026932871938129996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1040491) (lf 1103509466953613406) (lf 1040491) (lf 1040491)) (node (lf 3219847) (lf 1044936280029069354) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 9328558104) (lf 1044943977549987910) (lf 548899)) (node (lf 1351717) (lf 9371864809538799108124) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1144039658134208596) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 7969660047360073564168) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 13422510152) (lf 3288719399) (lf 3288719399)) (node (lf 647243) (lf 1130493675819008012) (lf 647243) (lf 647243)) (node (lf 2089087) (lf 1044909887320621064) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 126450683002891) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 94565114265644) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107586635) (lf 1130511268944838682) (lf 6107586635) (lf 6107586635)) (node (lf 3178785) (lf 81369229426708) (lf 3178785) (lf 3178785))) (node (node (lf 837756402579759242) (lf 1116992771199516696) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 141300197744817) (lf 918836584605384762) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 1103490772168654896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 882790193923620890) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 139647037456408) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1144000075715657756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 1144050653250650198) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859795) (lf 6272586614173472079880) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1144008871808172043) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 16643981396) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 1130488178797658132) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 1144039658134208523) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 125351037141044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 138002265882656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 1044936278552674324) (lf 3375405) (lf 3375405))) (node (node (lf 103364630364308) (lf 6040485912) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235326147) (lf 105560230543424) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963206) (lf 134705745166440) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3318163) (lf 127550328799264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 1026906483658555403) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 13690830900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 9372063008604333998182) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 102263910203450) (lf 1695889) (lf 1695889)) (node (lf 169328347856932) (lf 136354743648356) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 1130514567077117972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 828759097855049740) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 1116978477548142616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956091) (lf 9371783759039157452854) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 134701180911652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 882787994900365334) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 1144037459110920216) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1144024264971337800) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 138001997496390) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539313) (lf 828759099599880230) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1630343) (lf 12886040640) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 112162668904506) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1130507969201946632) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812360888) (lf 909828288926007304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436088337) (lf 112155823800331) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 837764095804915756) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1130511268676403222) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 675621313334919188) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 17046683672) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 1144014369366655030) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 1103509463195516966) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 882806692101259286) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972785569808) (lf 1116978477548339228) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217785703672605851654) (lf 1117004865827848268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843855) (lf 630578716770140168) (lf 843855) (lf 843855)) (node (lf 3408255) (lf 972878686393663536) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 9060401163) (lf 8560172052492199690288) (lf 90117)) (node (lf 3422871587) (lf 837755298638151708) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 139646433149012) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181492303) (lf 5534689829625983565832) (lf 7181492303) (lf 7181492303))) (node (node (lf 9740205138888510980100) (lf 1106006) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 137997836746760) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056379) (lf 7453340364479616499720) (lf 2056379) (lf 2056379))) (node (node (lf 96766755176584) (lf 1144026463994478603) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642742935) (lf 94563772039212) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 137998776270870) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326229) (lf 828747003763834900) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 102258474123288) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287656606) (lf 1116992771199811638) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603338648727339076) (lf 1130511270018580522) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335429) (lf 9060384792) (lf 1044953873154637912) (lf 1335429)) (node (lf 10773348923200854310916) (lf 85769021194268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1144050653250650196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1666396739890462770) (lf 6493929528659879837704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 17046757502) (lf 1663115) (lf 1663115)) (node (lf 385067) (lf 13690945612) (lf 385067) (lf 385067)) (node (lf 14966972619) (lf 138001058463756) (lf 14966972619) (lf 14966972619)) (node (lf 1153061709118619870) (lf 666609712812425228) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14161240211) (lf 7114276875) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 100061598367796) (lf 34638576050203) (lf 34638576050203)) (node (lf 794715) (lf 134701180551200) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 738671708118220820) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 1026926274868150296) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 102261695610938) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 138000521101360) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 101166210138144) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 85771235524636) (lf 2483101701) (lf 2483101701)) (node (lf 100066766635142) (lf 11543429164) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107668906181) (lf 125351439925338) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007269) (lf 882780298318970888) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 6040223755) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 15033172058) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 1130494775867523092) (lf 5704933445) (lf 5704933445)) (node (lf 3260675) (lf 7231817308207136849932) (lf 3260675) (lf 3260675))) (node (node (lf 10470203524) (lf 136348770959466) (lf 10470203524) (lf 10470203524)) (node (lf 12953559227) (lf 6040502324) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424395685918) (lf 1130494776941264932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 891794095449096212) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 139646433132568) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 918844281186779208) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 134702925742142) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 828759099465662500) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508746) (lf 15435874356) (lf 102266125508746) (lf 102266125508746)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144050661371723958) (lf 828755799051681800) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695903) (lf 102263910383674) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 16643981418) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1130531059751780372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1044936278015803404) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 12885426200) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 918834385582129206) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1103478676869480486) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 7305649325995941199894) (lf 3244351) (lf 3244351))) (node (node (lf 999903581552459926) (lf 10469687324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878649893058) (lf 112156226519116) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7181262891) (lf 138002265931850) (lf 7181262891) (lf 7181262891)) (node (lf 3408249) (lf 101166210482214) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155655) (lf 85771235328024) (lf 1044931877553176624) (lf 155655)) (node (lf 12013838499) (lf 900805693018800156) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 7114276948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523669583) (lf 6493920521460625080328) (lf 8523669583) (lf 8523669583))) (node (node (lf 900799099506311300) (lf 15301927012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 125357211287616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1103509461182251016) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 8560172030501967134728) (lf 2105589) (lf 2105589))) (node (node (lf 5570207763) (lf 126452897726548) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 94565114216492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 137999044313114) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 747678904554356756) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 125351036878872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 9371981917422762115126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727093284) (lf 1130525563669954602) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162443) (lf 7969885235038023893014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 9060433944) (lf 8560181070686570725444) (lf 1335431)) (node (lf 125355869642914) (lf 1026906483659063324) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 7114276950) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 7305586267904576503816) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 837764092583575563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 1130514566540247052) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 6493920523659648335884) (lf 17249067233) (lf 17249067233))) (node (node (lf 29139004465171) (lf 139646433181707) (lf 29139004465171) (lf 29139004465171)) (node (lf 11584834533905444192282) (lf 1008911876090232884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794709) (lf 134701985955872) (lf 794709) (lf 794709)) (node (lf 3260711) (lf 7305676346494193844244) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1008916274136809496) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570601027) (lf 1144016568389943354) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 138001461477438) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490135) (lf 108863999754272) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 918820090991050763) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 126455380754476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 136347495776346) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147479) (lf 1044909887320227848) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 100061329932299) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 16643981402) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 134702523645972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 101164465258508) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 837755296490422296) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 136347495645236) (lf 12953559197) (lf 12953559197)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 909808493958610964) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 136347495612440) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1008916274136907848) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 1130531062570352702) (lf 7047274569) (lf 7047274569)) (node (lf 3359083) (lf 882795692287361060) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 1138740) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 113263389532298) (lf 1130493675550572552) (lf 113263389532298) (lf 113263389532298)) (node (lf 206716307161176) (lf 8560054936911655288840) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 1144019866924613643) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1144008871808237612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 1130493676490096662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 891789697402585100) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 704536) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251527134608588390430) (lf 100061330178102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17181712600) (lf 1130507971215212582) (lf 17181712600) (lf 17181712600)) (node (lf 3408193) (lf 828753600967917590) (lf 3408193) (lf 3408193))) (node (node (lf 53328528777241) (lf 139648446742556) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026932878649892996) (lf 1117004865827668044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906480301) (lf 138003608223824) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 882796791798988838) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 1138712) (lf 107764488208452) (lf 548875)) (node (lf 15235080355) (lf 8412634117704157593628) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 123152416637012) (lf 44535120453701) (lf 44535120453701)) (node (lf 663601) (lf 7305577260705321746440) (lf 663601) (lf 663601))) (node (node (lf 1138699) (lf 15436177510) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663631) (lf 1130485979237498892) (lf 663631) (lf 663631)) (node (lf 2007229) (lf 8560181037701221892104) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 9060434006) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1144008871808516140) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 1130500273828397082) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 882786895388737556) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 100061329932312) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421873) (lf 864793389076840506) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041039229124) (lf 1130507971886301232) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342667) (lf 8560262110191096102934) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 9060565016) (lf 8560289168072744091736) (lf 1597579)) (node (lf 1368103) (lf 1144000075715526684) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1117015860944044118) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056419) (lf 8191029983444245594120) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 94564040146951) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477585) (lf 15301640276) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 1103509461450686476) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 7305577262904345001996) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801187861) (lf 1144037459110920203) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 5772050484) (lf 105015911276699) (lf 105015911276699)) (node (lf 696349) (lf 138001460477984) (lf 696349) (lf 696349)) (node (lf 3195179) (lf 882806691967041556) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 1008918473160097816) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1144016568390074426) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 16845832272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342681) (lf 1044942872669356064) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9463472261) (lf 85771235786780) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488291) (lf 12214255668) (lf 32438747488291) (lf 32438747488291)) (node (lf 1663051) (lf 9371981940512506298464) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7305649318299359805448) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 918836583665713163) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 139653010145376) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1130511268542185492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 828752500785184780) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279848181766) (lf 1008892084880637976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 837769592289312822) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 8191327227616722354196) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 139646433181720) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943859833552900) (lf 1008916274136924232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835916005) (lf 1103509465208782916) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309935) (lf 1044925280483409956) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 126456051843126) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303956054201) (lf 8560081958509419560968) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473609) (lf 109960491597896) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 7084387488397454164012) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 6272568606372032331796) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 15435874328) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117047) (lf 1116992771199762486) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181459523) (lf 134701315129382) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 828759098526138390) (lf 3547567) (lf 3547567))) (node (node (lf 87046200935750735069642768) (lf 774704903854850076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630151028807) (lf 1117004865827717196) (lf 56630151028807) (lf 56630151028807)) (node (lf 876623) (lf 5460866824533992112136) (lf 876623) (lf 876623)) (node (lf 3416479) (lf 882806693846089776) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258473893899) (lf 111063023091786) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 85767679016988) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852103) (lf 126450951569492) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 8559955857719852957704) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 8523604031) (lf 8191327221019652587528) (lf 8523604031) (lf 8523604031))) (node (node (lf 10403111059) (lf 7114244107) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 1116987273641672748) (lf 16644513974) (lf 16644513974)) (node (lf 6107586587) (lf 1130512368456482842) (lf 6107586587) (lf 6107586587)) (node (lf 3211553) (lf 972858889278324756) (lf 3211553) (lf 3211553))) (node (node (lf 837755303000948874) (lf 102260219002904) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115557171377) (lf 8486421110491804434490) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 1130512369932877872) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260753) (lf 891797393312579610) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 10470088732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 11543150636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 1026943867054456922) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 7010456377123196321800) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 9060384820) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886352044) (lf 17046683732) (lf 12886352044) (lf 12886352044)) (node (lf 5839151123) (lf 134700106776596) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 126453166194790) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 126450682986548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 16844980256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 7305793440084505690132) (lf 3391789) (lf 3391789))) (node (node (lf 103364630364300) (lf 123151745450008) (lf 103364630364300) (lf 103364630364300)) (node (lf 13624729795) (lf 1144019866924826688) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963174) (lf 138004280049768) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342687) (lf 999917870841004064) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 1035913685531148316) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 688180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 1144050653250650218) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 7010510420318724866056) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 102260621656075) (lf 1302667) (lf 1302667)) (node (lf 169328347856916) (lf 139653278580836) (lf 169328347856916) (lf 169328347856916)) (node (lf 65426780905495) (lf 134700107169812) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 1144000075715018776) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 864791190053584950) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 891795194289324054) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 1144039658134208536) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 9150593976835685220424) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093924) (lf 1103500669249847366) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 855785095410728998) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 12482936890) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167947789) (lf 1103490769484300296) (lf 5167947789) (lf 5167947789)) (node (lf 9445854497302812229816) (lf 101164197216264) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5436219409) (lf 112159514853452) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 9371783753541599313964) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 1103490770423824406) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7969669061156398088212) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 94561490010136) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551833759) (lf 1008906378532306998) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 1103478677137915946) (lf 15504007331) (lf 15504007331)) (node (lf 3260741) (lf 891813891356016662) (lf 3260741) (lf 3260741))) (node (node (lf 1335331) (lf 1144000075715215388) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 6040502356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843823) (lf 828739306377019400) (lf 843823) (lf 843823)) (node (lf 3441023) (lf 1044936280431722544) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 136348770959367) (lf 891809488611885104) (lf 155653)) (node (lf 6644097059) (lf 837755299711893532) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 123151745499220) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181492271) (lf 666607513789169672) (lf 7181492271) (lf 7181492271))) (node (node (lf 9740205143287027277830) (lf 1138774) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 12885590080) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049612) (lf 1103500665089097736) (lf 129756131049612) (lf 129756131049612)) (node (lf 2105595) (lf 7969849198544423469064) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 9328836692) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 94564040474668) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 1103500666028621846) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 7231817312605183361044) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 112155286732824) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019321196298398) (lf 1144014369366687798) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1603338648727339044) (lf 1130512369530224682) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 882787995705966614) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 5637341195) (lf 1044957171689521246) (lf 1597573)) (node (lf 125905692565667) (lf 1116978477548601372) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 123151745499222) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 828744803935240200) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 17046683659) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 123158993305676) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1130507969470382092) (lf 14966972615) (lf 14966972615)) (node (lf 1153061709118619838) (lf 6051198665889813790732) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7748434236364146507923) (lf 9329000538) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 102260219002932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745557) (lf 137999715434528) (lf 745557) (lf 745557)) (node (lf 3162407) (lf 828753600833699860) (lf 3162407) (lf 3162407))) (node (node (lf 2214830107) (lf 918844280247222296) (lf 2214830107) (lf 2214830107)) (node (lf 1597507) (lf 1144016568389910586) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 1103500667773452336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 91264834125856) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 819740903416971292) (lf 4630585349) (lf 4630585349)) (node (lf 126455045701766) (lf 11543461932) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502109321) (lf 1144039658134208602) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023543) (lf 891787497707929608) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 126452897726516) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 15301640282) (lf 3691421747) (lf 3691421747)) (node (lf 5704933397) (lf 1130496974890811412) (lf 5704933397) (lf 5704933397)) (node (lf 3285391) (lf 7305604284502109274124) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 139646433312779) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 123151745499188) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 1103475378200330276) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260721) (lf 7969885233938512265236) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 6040502296) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 138001460625470) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 891813892295540772) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 11543863340) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 868404) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813212455107) (lf 1130488177992351752) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321723526) (lf 1116994971498381370) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 34638307581975) (lf 17046683754) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7305793435686459179020) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 13422362648) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705567) (lf 8486421108292781178934) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490649) (lf 1130500274633703462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277119) (lf 738672807629848598) (lf 3277119) (lf 3277119))) (node (node (lf 35736342749209) (lf 10469720092) (lf 35736342749209) (lf 35736342749209)) (node (lf 918844288368394372) (lf 1008918473160163404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630361895557480490) (lf 1130525565817438282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424633) (lf 972878685722574886) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548871) (lf 196615) (lf 999903583229689918) (lf 548871)) (node (lf 15235063971) (lf 918820091528314908) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 136347495645268) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584173789402480686) (lf 828743704423596040) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 109960357789828) (lf 15301959780) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 12885770304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1130531058946473992) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 7453376393276635529224) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 7114227723) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1116987273641623596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 1130493676758532122) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326231) (lf 765693303332274196) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 136347495333912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1144014369366818870) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425541) (lf 1130531061228175402) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 8560181045397803286550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 1044942872669454404) (lf 1597575)) (node (lf 1026915284114751620) (lf 1035913683048022044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 136347495645270) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 704596) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 134699570298892) (lf 6510223433) (lf 6510223433)) (node (lf 17249067201) (lf 828743704692031500) (lf 17249067201) (lf 17249067201))) (node (node (lf 29139004497941) (lf 123152416636939) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 109957203165236) (lf 105016045559963) (lf 105016045559963)) (node (lf 794701) (lf 138000520839200) (lf 794701) (lf 794701)) (node (lf 3309863) (lf 765693305882492948) (lf 3309863) (lf 3309863))) (node (node (lf 2214830101) (lf 1026930672914726936) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 9371954898024021098554) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 138001998348358) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211609) (lf 127555697704992) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 918820095219302428) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 11543593004) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 139646433312858) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147447) (lf 6272631650169745866760) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 1026920777309929483) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 17046683738) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 138001058529300) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 47832446984211) (lf 900805692213133336) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 139646433181748) (lf 12684992669) (lf 12684992669)) (node (lf 139653010940062) (lf 134702523777060) (lf 139653010940062) (lf 139653010940062)) (node (lf 3424565) (lf 972858889278717972) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 139646433148952) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1117002666804412488) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 134703328395332) (lf 8121032805) (lf 8121032805)) (node (lf 3391851) (lf 8560172045895129923620) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 12214501430) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 1130494775062216712) (lf 112163810721930) (lf 112163810721930)) (node (lf 206716307046488) (lf 828759097586614280) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 3288473613) (lf 918844280247222283) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 819749695819005996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 8560181039900245147660) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 737304) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 1008906378532257846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1130511269750145062) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7305658333195195957270) (lf 3440961) (lf 3440961))) (node (node (lf 35736342700049) (lf 774704901304713244) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 1144026463994544204) (lf 1630279) (lf 1630279)) (node (lf 130307430383788) (lf 134705744511056) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539321) (lf 891803991053746214) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 94560952975371) (lf 1044942878038360132) (lf 286739)) (node (lf 12013887651) (lf 8486421093999130017820) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1117015860944044116) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047094321) (lf 7453151213295266594824) (lf 7047094321) (lf 7047094321))) (node (node (lf 106507) (lf 1106026) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 13422461000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 8191264170624869285896) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 123151745466379) (lf 10403094675) (lf 10403094675)) (node (lf 12886417590) (lf 1008900880974168108) (lf 12886417590) (lf 12886417590)) (node (lf 6376087627) (lf 138001058578458) (lf 6376087627) (lf 6376087627)) (node (lf 3244315) (lf 891794094777696276) (lf 3244315) (lf 3244315))) (node (node (lf 6862900449933387776138) (lf 100061598367768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 864793390150582330) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 1103489672657010736) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178833) (lf 765696601867157530) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 7113736203) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1035913683316555804) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 1144039658134208598) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 8559964864919107715080) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 15435874388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 1157564758855778496) (lf 7453151215494289850380) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 83418980732527781374738436) (lf 125351439925259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 6040485940) (lf 105015911211163) (lf 105015911211163)) (node (lf 630813) (lf 138001863180320) (lf 630813) (lf 630813)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 1117004865827602456) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 105560230494272) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 134705074077790) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 108857020432416) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 85767946993675) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 12482723892) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 9372063005305799114848) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986667575) (lf 8560027915313891016712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 918836587893719098) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1103490770289606676) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 8486340043499488362550) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338129) (lf 1130512369127571492) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 8560262109091584475156) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 123152416636952) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 1117002666804428872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608659657) (lf 1130514570432561222) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 828755801064947750) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 12483387450) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 12214681654) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835801273) (lf 882806691161735176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957257) (lf 109960223211592) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 837764094328520748) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 138001058545686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 868376) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117023) (lf 1144014369366638646) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 137999850012710) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7305703369191469744150) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919820304) (lf 918820090991247388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 1144026463994593356) (lf 56630687899719) (lf 56630687899719)) (node (lf 876591) (lf 5534653800828964536328) (lf 876591) (lf 876591)) (node (lf 3359103) (lf 891813893100847152) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 105557411430411) (lf 1044946176573243466) (lf 1106053)) (node (lf 55528894275619) (lf 85767947452444) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 1144040757645852756) (lf 57729796874311) (lf 57729796874311)) (node (lf 811091) (lf 5682272789415183171592) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 126457259802696) (lf 401455) (lf 401455)) (node (lf 647239) (lf 1130496974353940492) (lf 647239) (lf 647239)) (node (lf 1720444884563509310) (lf 8560262102494514708488) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013723795) (lf 136348502523990) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1144008871808548908) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107521051) (lf 1130514567479771162) (lf 6107521051) (lf 6107521051)) (node (lf 3244321) (lf 1044916484389994516) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 102260353220632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 918836585679126586) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1103492971191943216) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 84667764310042) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 10470121500) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 100067101294636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107668906183) (lf 123152416637018) (lf 128107668906183) (lf 128107668906183)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 5637570571) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879678096) (lf 737366) (lf 11879678096) (lf 11879678096)) (node (lf 102157552558725185994768402) (lf 137998641659924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847))) (node (node (lf 10470203538) (lf 1117019160754192486) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150619963546) (lf 7114227764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 134704670638112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 7453367392674450538516) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 125351037141016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 1035933474525855808) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 1130511271360757822) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3514795) (lf 1044953867785797664) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 704564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1130480481410842632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 7305658325498614562824) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 1026922976333217803) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 15435907174) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 137998642053140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913))) (node (node (lf 100065692762246) (lf 11543085080) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356211743) (lf 864791191127326774) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288977) (lf 1103509463061299236) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 82468741054486) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 10469408796) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 1035937872572366920) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 1130525565549002822) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391859) (lf 882806693175001126) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852209157) (lf 1106004) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577771) (lf 12482986042) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 9187586568371679461560) (lf 972878683709308936) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731940489) (lf 112156226453515) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 864785692092792876) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 1130512368188047382) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 8559964871516177481748) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 94563637493784) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299327646) (lf 1026920777310224438) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 909828289865531414) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 7527091322972686172188) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 123151745466452) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1040463) (lf 7010393326728413020168) (lf 1040463) (lf 1040463)) (node (lf 3506559) (lf 8191210149419573297200) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 85770966892568) (lf 7969885249331675054128) (lf 286725)) (node (lf 11208532131) (lf 864776896402423836) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 125351037190228) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523702351) (lf 6051198663690790535176) (lf 8523702351) (lf 8523702351))) (node (node (lf 79174032212100) (lf 1138778) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1130522262853320712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 7305793433487435923464) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 6040485899) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1008900880974118956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 1130525562327777302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 5637570584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9371972910223507357750) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 1130514568553513002) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 8560172038198548529174) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 9328820248) (lf 891817185193279550) (lf 1138823)) (node (lf 125905692565637) (lf 1144000075715477532) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 125351037190230) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 7010438362724686807048) (lf 2007267) (lf 2007267))) (node (node (lf 42333143932933) (lf 17046790270) (lf 42333143932933) (lf 42333143932933)) (node (lf 385063) (lf 125358016593996) (lf 385063) (lf 385063)) (node (lf 122059683872966) (lf 1130511268005314572) (lf 122059683872966) (lf 122059683872966)) (node (lf 9445881521099733975230) (lf 6124985642184786214924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1220629) (lf 136347495645195) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 105558753935412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 745549) (lf 137999849668640) (lf 745549) (lf 745549)) (node (lf 3211559) (lf 7305658332095684329492) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 109956800512024) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1035930175722438714) (lf 4765294659) (lf 4765294659)) (node (lf 6912794663) (lf 1130525564072607792) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 101166881308704) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 837755296490422283) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 126450951569498) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523817079) (lf 74772159660040) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 864791188308672523) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 15435874394) (lf 3959857203) (lf 3959857203)) (node (lf 5973385285) (lf 1103478675661520916) (lf 5973385285) (lf 5973385285)) (node (lf 3293443) (lf 693631313797922828) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 10469212184) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685107357) (lf 126450683035700) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 1130496975964553252) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 123151745466392) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 109956934828104) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 1130525565012131902) (lf 7047274597) (lf 7047274597)) (node (lf 3506533) (lf 101166076264484) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 1105972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102266058326154) (lf 16643981364) (lf 102266058326154) (lf 102266058326154)) (node (lf 927853687049044106) (lf 137997836353544) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988264484952) (lf 7305676339897124077576) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187857) (lf 105562176667712) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 94563637559340) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 137998775877654) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 882782498147827724) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 13690830872) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 918834386655871030) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313240) (lf 134702523793446) (lf 15101313240) (lf 15101313240)) (node (lf 3309887) (lf 7969732112650693017622) (lf 3309887) (lf 3309887))) (node (node (lf 18143888220177) (lf 125354795368476) (lf 18143888220177) (lf 18143888220177)) (node (lf 1026930679425286276) (lf 1026932871938080844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 1130531063375659082) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 1105944) (lf 891820490707484740) (lf 155659)) (node (lf 11476983971) (lf 918820091930968092) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 139646433181780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860241) (lf 7010429355525432049672) (lf 860241) (lf 860241))) (node (node (lf 109960827576454) (lf 15436144742) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707655931444491223180) (lf 136352327729216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 891787498379329544) (lf 2105533) (lf 2105533))) (node (node (lf 3422740499) (lf 136347495596043) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 1144008871808499756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644833497) (lf 1130494776270176282) (lf 16644833497) (lf 16644833497)) (node (lf 3490073) (lf 101165002129428) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 139646432870424) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 7527136375461634375738) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307766132933) (lf 134702523875376) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244363) (lf 1044917583902015510) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 125351036649483) (lf 1044943972181082182) (lf 1204363)) (node (lf 125355399856260) (lf 85769021243420) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333810761) (lf 139646433181782) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023635) (lf 675614716265152520) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 94563637493771) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477615) (lf 737364) (lf 4362477615) (lf 4362477615)) (node (lf 5436416017) (lf 137998105182220) (lf 5436416017) (lf 5436416017)) (node (lf 17249018081) (lf 7010429357724455305228) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190542357) (lf 123154631311456) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 112155823800372) (lf 103916399583387) (lf 103916399583387)) (node (lf 794653) (lf 16443179040) (lf 794653) (lf 794653)) (node (lf 3326247) (lf 828759098391920660) (lf 3326247) (lf 3326247))) (node (node (lf 2214830093) (lf 1117002666804314136) (lf 2214830093) (lf 2214830093)) (node (lf 5570617411) (lf 1035930175990972474) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 138002266783818) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227993) (lf 891820483057057824) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 85770967351324) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 136350985551916) (lf 58827026571307) (lf 58827026571307)) (node (lf 1044953874296258696) (lf 1144050653250650202) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523800663) (lf 828752500516749320) (lf 8523800663) (lf 8523800663))) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 125359358771296) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1130507970007253012) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3416479) (lf 891789696731185164) (lf 3416479) (lf 3416479))) (node (node (lf 84022336846697872777953286) (lf 918820090991050776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864795044787617948) (lf 1144037459110920244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144037465621381278) (lf 138001058660388) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473717) (lf 999880487445594132) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 123151745499160) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 1144024264971288648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258185) (lf 1103500669115629636) (lf 7047258185) (lf 7047258185)) (node (lf 3441003) (lf 891802891542118436) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 12214550582) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 1130496974085505032) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775325369) (lf 7010555456314998652936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 109960223162440) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 819749696221659180) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 1130496975025029142) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 1044912086343876620) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 15033171992) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 1026920777310175286) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1130512369261789222) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 747680006884605974) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293657) (lf 7527046286976412385308) (lf 53330676293657) (lf 53330676293657)) (node (lf 47833655337027) (lf 1008918473160212556) (lf 47833655337027) (lf 47833655337027)) (node (lf 876647) (lf 1103509466550960216) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 9060122648) (lf 108863999836230) (lf 548883)) (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 125351439925332) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317119488048) (lf 666607517010395144) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 221195) (lf 868363) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 13422477384) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 137998104789004) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 972852292208951304) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013707411) (lf 125353386082390) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1035922479141044268) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087579) (lf 1130507970409906202) (lf 6376087579) (lf 6376087579)) (node (lf 3277083) (lf 909808493555613716) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 1026920777309929496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744825) (lf 9371810782835944980538) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003056068993060733092) (lf 1130511270421233712) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211601) (lf 101165404782618) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 9371981903129110954012) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125765) (lf 1144040757645852758) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056371) (lf 693629111553441800) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 94565113888779) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 868436) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1130485979774369812) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 1117018060974129252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 123151745450036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 138001997414432) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 101165002522644) (lf 3309867) (lf 3309867))) (node (node (lf 86321998758028) (lf 5772050456) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 1008911876090445888) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 138003608961118) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 1044943972181000224) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 12885426228) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 1117019159479009382) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114800375) (lf 6272640657369000624136) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302673) (lf 102260219002891) (lf 1302673) (lf 1302673)) (node (lf 837769598262853778) (lf 15301689444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 1130512368053829652) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 1035913683047514136) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 837769593363054646) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 1130514568150859812) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 101165136347158) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 1117015860944044056) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 109958277054536) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 134703462613062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 7305676356389798494246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 12885426187) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 139650191573046) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 138001058430984) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812360920) (lf 891813890416492552) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288604689) (lf 1008916276754251848) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 837764094731173932) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454856) (lf 16643981336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911309471) (lf 1116992771199778870) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 1130525563401519142) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 792716003158392854) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 1026906483658752028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98530627489893313900199942) (lf 9371981929517390020684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1040487) (lf 5682227753418909384712) (lf 1040487) (lf 1040487)) (node (lf 3383707) (lf 101166881570864) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 109960223064088) (lf 127555697705040) (lf 1138821)) (node (lf 55528894341157) (lf 1008892084881096732) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 136347495776340) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (node (lf 778319) (lf 1103478675124649996) (lf 778319) (lf 778319)) (node (lf 141304358953183) (lf 5534689831825006821388) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14161207443) (lf 125351037190155) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 9371954890327439704108) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 137999044706330) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 828752501322055700) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1144016568389681176) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 9371864826031473524794) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1130514568956166192) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 828753601236353050) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 774704900767711243) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1117015860944044122) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224480056518695862450) (lf 747672307484590088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 9328820276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 15435874390) (lf 105564995944592) (lf 105564995944592)) (node (lf 14161559698) (lf 1103472078591655956) (lf 14161559698) (lf 14161559698)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 10000416900) (lf 1144040757645852683) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 136347495596084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 138003608223776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325))) (node (node (lf 103364630315148) (lf 7114227736) (lf 103364630315148) (lf 103364630315148)) (node (lf 15235342531) (lf 1144019866924957760) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1130512370872401982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 737332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1103463281693196296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114783927) (lf 7453232278088559411208) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302663) (lf 1035930177937129530) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 136354877866086) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511405016791359471638) (lf 1130525562193559572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681))) (node (node (lf 100066162565254) (lf 426008) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956087) (lf 9371810780636921724982) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288929) (lf 1103475378334548006) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 972859988789952534) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 109961632350236) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 9371981927318366765128) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093896) (lf 1103509465343000646) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 688139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130514566271811592) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445854496202495295672) (lf 1044936277747367944) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 864785692495446060) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 1130514567211335702) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 693635708623208468) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 94563771711512) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287689398) (lf 1035927976699183158) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 101165136740374) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 7527109337371195686940) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 7114244180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1040431) (lf 7305541231908302716936) (lf 1040431) (lf 1040431)) (node (lf 9059893259) (lf 7305793455477668479024) (lf 9059893259) (lf 9059893259)))))))
set_option maxRecDepth 524288 in
private def p32027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c23146cf813e42c2174d0751bb9003600690ef21820ba43678d7ea20b1c1c0a746cf801a0ba403b86890d0a1a0c34080990d9e0e8c1bf838105c20c0c06b81c103c2076467a8d31221644840b1808700aa3332852c10d223d354e03f8005029d1b3e00682e91b211af602a808685d343bc86080770d121a0c34082f306fe0e14121838701b6038c0e081e103b200e40fd8207037611bc17486bd1a5a344c6508d4b1afa369c6cf81a30a3e09bc4f946bd80da354c36786bd04d609b464c46cf80da1b3a6a9c689037632746a38d111a52361c6c582710346147c4f942e983ba036c86082e919dd003603b800d040e441400686890d0a1a0c3408d53214a07040f081dd03b20e8c1bf82e1224544ae89380d0a23f447c06851298fbe1c1a891c09d22063644894912295231a0454685f1152144a602e9112a2170a7467a8d311a2a01b408680f7029e442c893c707224b1f7c37a5123998233d4890cc7700da0a740798d311a2a442c0b4810d223f1bdc88ed065029d429634486850d061a04852511b8c26320a88cc6c90e8d445e3098d1ea22b00241fc51098bc62b2287bc5e319fd330604b80991a21003634486850d061a0400690f694ff1fbc382400d801a1a24343809d22060a3406b81c103c207740ec8a7f01320a8c88480771a9633ac6868d251ab603dc24f911521b2058c0b48cc118d6016c0435115813a067c0d080bd00b63302884c09d2206003453f82a3013207740f081c101ae44246968cf11b4e127c8888c7300a6444a86cc06d21b1444e03b8086a22301b402180f102d2443e03f910d81a242be85786d8a213003403b91052211442e67a8db700da127c06851098c2636ca883c077220b0bcc1214a7f80ee090c1798d7e8e2f1f4438b46bd8546026424c85e31632096c39986bd0de6034407b8d0b0a3e34fa174c03521a600e407181e103ba11bc6788ceb19ca33fc683826b0bc6147c58c400d8d121a1c04e9103051a0034179824105d229fc3aa8d7e9aa71a2434286830d02035c8524a7f8d022b74525c5f715c922ce6a98c6b083235523aac6830d020944541860114fd0ba63408a4d14a21804525400d806a434c01c80230d121a1c04e9103051a08cc341868106a20dfc8548385070e030405e80e3038207840ee8471033e11bc0068cf119de339c6838ceb19ca33fc14e809901ee127c28f826b11661d02006c6890d0e0a34036800d0d9e178c1748a748d9f0a8c04c8d9f1aae34e46f2826b01ee127c3a042e98d061a042f18a4d15022b2457282cb0ca20ba43aa86cf0eba0c9c28f8d5b04d6369a006cd291afa34446c58d8701ee0a7404b810d093e147c00651038d06083c1335101870e07c287fc6830d020e54179837ea1fb0b841c39072a1f70a6403786830d0203443a086f5070e1b041bf872905c208e287cc38705c20dfa87bc38507020bcc1d150c9a1921c9287ac1cb029d41ce15a9073047143ce3f78724a1e31fc438950ef8d121a1c876c68305220a54874c0a121d143ae14a90e98412099a873c4a30aa11e463f7877e8d8b1fc4379400d83121c4c38b86bd0d8a1bcc3c880d1001a1172872c71903e5435e086806d21ad438e3418681070203941c3848b03e20344870d0af0e31437e34190dd813e066286dc6370c5601d403b830d2155436608680d121af1bc437986f50d721af436087190e261c1c0f981890a72054286ac0fd010d434e0ec90a082b3044c0ac50d18e12433e3e8872aa19b053c03f90cb8e0a43263f786d8a18f1c6c862c7f10df9430e3fb87daa1831a0c85fc0a104c5416e051905aa17b1b2439650bb80a6021a3e6c7f30f9942e607f82bca16f1cb406886c90df142c634190b084631a0c131422b8456008c11850b5888a0232859c201047142c608d819c8e830ad40688741215f1fbc37850ad80b602f2855c6830d02037c1c250a98d061a0406b8384a14f01dc3eac20704850236039808c8da71b4c3ea50a587460e02851c025007208a2850c683213f027c0ce4759894a154236bc6d70eb1427610882130c7d421e1a59086a137191c34e508fa11e1d6a84cc2db212f1f8c84ac7f30e95424e106803a8ea7194434e474d8fee1d4a368c74d071a1b443b6509182960baa387c6810cae1a9236ac6d50e1d423e3fb87e08eaf1b443ab82ea8f4f1fdc3d3508d8fce1d32845c035006e15f2844c21704c1421e05981ba85670acc0f6838ea10b1aa433c50838ca20d7c1745081804200dc1f2507fa0e241f6050820904c141ee03990798202021a83bc07308920232233c3bb08cd41d605184a1077611ba839c7250fde1d0219fc683068a0cfa838c683067d41be06b80d90a9541b634086ad20d70d2434b442f885e106c749506980f2101a833c78520cb1f443845063881216ac2d7863ea0c30374070803a841b082c106863ea0bf01e42508406a0bb028c644905b894611ba82cc6750a25415e08c84be8cfb196433e5055806e0502829c073010d19fe285867ea0a31a043418bb2a09f01cc223808aa09b12c43bf87ef0f29119e05184a108cd153663f851f191115262a680e30a91412e1a68696a0930d2c34b50478cd21614822c7e30f831fcc3e050438c7a18bc0eb81d90615410608c8123037140fe3fb87f4a07b048c0cb503b8c9a19aa81cc5f30bea034281bc2b10c2d40d616583530649) (ReplayFast.packedGroup 6 0x3c40bc87f90382038c06d806b0d0648c406886f10fde1b949198c93007e48dc8f08cb7022a066c0cf80ab015211c4134846b046248ee67f92398bc633ba91bc6cf2466324c01f81db1a0e48b40ec8cf7054a339c07881c100d648c48875235870e09a415c52338d9e076c683922d03b233dc1528ce701e20704035923101a21bc43f786d9234a32dc020816f00fd48c604c809519de48be90e8c92a45b125c24d8cff20ea33f2914c1d901b601ac34182e5234e34cc078816900fe1b6436d87ef0fe21bc438286e72452032c14c829f1b263604118921d04ce09a46528035015248ae0cf819aa4530764699816901e2076c6e381c100d648a4667810702a213646df90751b82026c24b80d0a453076469980f103b6371c0e0806b234a329404a80d1092e124424d916d1b8146a66c982e519e144060e080d70d121a1c1498d2522020ae2874c6810d0646a2362c01b01a21b1435d47378f721cda6a5c6831a9643a46be52278226488a903c209240d489603a815ca44701d40ef815a964b04bc0968b248ef31f7c3bc47898ed21e22910c3110635487e1ca82c0a43b0274341827b04c5486e089813ea433425c8d65217a29a034290ac05d04fe484e1048228a4231bcc068520f81e2349a906c109020e343c3678ceca41735f41918d92a41302848814ca3833e068c8ac8ca2a40f1a0c050827704c947860b291e0a40b46240f8520385e60e82900c207220d466e030919aa3ff0c8c0c351fd80d603a4054808123f7461c37451f9821a053a8fbc32304b147d629c8c50a3e71a0434181d9070147c604c8258a3df4714068474b8fe61d2a0ccc09f0d121a0c15c80d701fe06648508115037d471e04f86890d060084030805d238d47b61ac838aa3d71dc433687730fd947a662685251841479e37c80d10922125c24d916d1a711d763f9875ca3cb01ac07881c503e2053c8f1d1290e39468e85081150d9e468c65b91e182de339a8efc0d705814776039805520f1476e07f91caa3b31e743b486eea3af0ecc20351d580c204fa8e9c0ff05060ae28acc09d01fe0a0c8ac51d18fca1db28e7c7ed237947362a98548a3831b3c8e051cb85060af2857c0d1215e02028e4c02100a6471e0df819aa38b1f4437b51c381ae037c35e51c183b61a6c6834ba38d062ea42928ba2a37f1a04341839506fd46f63238668a2ff027c341819d03321a2401a8021022a08a414181bea13745fc6b247b58fe61ed23f2c7e70fc92b0684d8974951b1be40684a819a2e1b3c67b47f98d062a043408ae50d121a143fc835106b20d8c5468a75073e0c4c5718a6512ea191c1638ac105b61d443b987ed0cd6426e27f8ab6958325d40988ab68ffb1b3c68a47ab8f561ef43fe47f98d062a04564868115ca2b04327853f0d3a1fe43f9875d213546ee0b182daa3730b1c16d51b388de37028d8c2671b0141461c38683236646c482851b78d0646cc5ca51b5872a34528d9c68123660d4c1b18bbea3671a045c6835916b946c61af8b56a35f193c29e869ca35b0b1c16c51ab89323702118c09f046146a60ec83848d9f075c36751a5813e1a0c8d251a7813e1a0c01f8041194a333c8d2c1150366066a8d1c16902ca32f284dc327058e29923fac7f70fea426a37ec6fd0fe21b6a8c6c6812319468668885e31a3915362a68c64a33f0a5c14c8d60a2ef126c24b9176a29703f48a5519d822a434a8cdc207045142b606b80db215946668cc919b1922068464a519b8356068c65c5199997a342c0d38c96a32f34e40e28cfea2cf459c67281c319cd44760e08d290386071468886cf19dd182e88e806f0dee1cac068860b047d43ee12d80d10d8a1cca398c7ef0e6141de02b9076949705a403f47559b0e41d46c246c180de0a7406886f50d821ca43408201226a43ec2ce875514952b762d38add0be22b828cac0a10d06098c133826903f643ea8c9c7df0e5146466778cc518de463e0b2814ea31b29442f88a4ca317184c69d51898e3a461e3ef86dca30b01d40af518398fe41d463e516380de458a896c6830126025c04c8d0f1ac2076489651818bc635c28bfc00d22fb184c6ba517b82d207c28bcc499093a45de6b890751add45d603680d1224e05528b7c105021a45ba8b9c68109b215446bb517181f603423adc7f70eb545be8698d0ea2db41d46ec516b81ee03cc6334bbd8d022ef42fb8bbea2d3425c3345167838a072c68551658d022e342fb8b88a2c7010403f474b8e960b628b0cd710b4e37528afc7f10dcd457617090b2a2b7343c68e85a720ea346a861c62321861efa8acc05d0179455e39391558fe21cca892d1250e51454e0379134a2a31294898514f8386068c06880ab229b1bc43f786e4a297027402980bca2931a0c3408bb10be22eba044c07501124456344805300aa06f235cc03f0d92020c11d86d900321ae43bf83f88e4b126424e8dd48d9b1e2406886cd0df51b26392872d0d721b2436c87872229451e37a80d0a28b184c6c4514381a21bc437a86b90d821b643c19115a22a020a8a0c3a7227f03441fc86f5227b1f7c3c1513b80de01c46b75139853a184c3408d751bb244d424e872d0d921e1c1fc83ad21ce378a89bc1fb04cd44d6100823aa2670eb426c83fea2631a042a8512f8b4e0fe2896d0a1224700d4133512189321274885cd9f20ea366a858c5e3075a)) (q (ReplayFast.packedGroup 6 0x1fc01e803f1936456405e8d6504fe467a1adc03f06b51c560b480f1053243321adc1a3015108ce119824f82d203c40e082a7219908ce344814d0376067c0b480f1028a070407180db00d6343c04b810d23f21c1438487070fde1f443ef86d90dee1c540c38189046635c483a846b08fa35bc6ba8d6d083e01140404233812e070431b862b0a3e35dc0f083111ad641441aa845901a105360e080e301b618dc31586830d9e07640ed8233238205341278311241e35ac6bb8d272462292c6b0823104ce09a401a8039033611bc0cf8d7101360d6c1c4923d1aca48cc90e87d119361bac054435b82d248c490781f123ca1c7c90687d119861bac8d280a91935093e8e081db24120d6c3bf849f049d1dfe3428099013634a43aa84d90ad236242ad8914849f48240a691c103b20704035824f1b0234a407881690552034437a877f0fbe0014882477fa3824824694816901e207646c0835b029a070406b80db00d61a0c37886f50fde1f7c37287190e0e053c9148105070e0e240cd8d7d033e0ae492382690151093e8e081d90d9e070406d806b0d06440412791e102d234cc9228cbd054200fc08a80d103361bc40cf87ef0dca02a4134826f238e3492127d101029a47040ec81c100d6093c00291a7029e0a84895424fa20205348e081c101b601ac341824f033604140a787090fa21bdc1fd424f80f6093c91581d9049e49240cf835b029a47040bc87f9038201ac06886f10dea1bdc92387ef0fbe1f443bf87190e0e1d94136825102a634b46c981f30a7a0db2924c2a1052e364a127c19f06b60704035824f22020fec923c14d2382070403586810de21bd437b87ef0fbe1f4438c8707029e054c0839245246607cc29e89d2a48b325c8d28cbca20303c407a8d3a849f067c90481790ff2070403580a501d21dfc134824f04de034437887ef0e3244048e3c207238e08a23bfc0e9038201ac05486e70fe21bcc1fdc2a301a10d6e904814d2382076c0ec81c101ae036c03586831b8e34fc6c580f102d20264150835b01a21bc437a87ef0fbe1b9438c87072452053c1c38389020a00140838da70336337c15c819f234a09a40548cb086b7076c125c4991bca41d424e8ddc829b470411981db03b2070407180df01b601ac170835b1aee371c69f920901e205a46c58099054249046ad804303fe444403f86d90fde1dfc35b84991bca41d42378ddd00720e941da824b003637442ce814d08320fea3eac5e31bc90d6e8e0823303b2070407180db00d61a0c3ea920f1ad6349c0b491772462292c6b0823104ce09a401a8039033611bc0cf8d7101360d6c3f886e70152326c90e8d6507120a6c3a0435b8de61c6c068835b03e1292e119917703b235ac90781790ff2070403580990542034437a87df0f06292c8c05231807e010464d91a51985292e11991772382038c06d806b20ea11bc6b783a5076a13641fb84191ad91f5624f924500861f543bf87ef0db248248e0806b246234a40788a4aa46349140bc87f90bc648c2922c7d50f061f7c37a82e103b207040359241249235446928099054203c406847d585c2470406f9245248e1f54459c0e301b601ac03d8d5720ea11bc6aa83a5076a136445983f6a49348249208d46a48f4914918d20905c247040ec81c101c6037c06d8243007211bc69c8dc11b0e02649185245a4120b848e081790ff207640e0809b0bc6360469482a92482490e8888d46a483037c3ea5231854244428e0c23302f21fe40ed81d90d9e07040358ced19ce33dc683920901e248b467780990542034437a87df0f06470417090f701c6037c06d806b20ea11bc67e8039074a0ed41258cf90b3a479e20c83f8a3831b3c0ed8d07245a076467b823319da482467782a119ce03c40e0806b0132034437b87d10eca1a6c1b583891aa633c289bc59d0489354e0e080d70d3623461b588c7870e0b02119c1db03b21b3c0e0806b11a2354c6738cf71a0e03c4152922d046648c406886f50fbe1ca406d8683216608e489b8cee84671b3c0ec8d5319ee0a9467380f111a218dc3158233062205e43fc806b0d121a141d08cf10712231c8e04d5380f6354c8f3922b81e245ac69651e791a2076c36781c100d648ac15290cd23c205a465e8d3f234a325c04a923f0e5a1ee48f3523f81b61a0c8598239226e34a2866c06b0e161ee43968239002a001c8664d5391a2076c0e080db00d61a0c91582a5248248fc69f81690e161ee439690b3047244dc6c5470b80d61b843858d52a48348ac15288d1038201ac07880e9192e469490e8cbd1a52059408390b321a2053a91fd22b11a21b3c0ec86370c5608cc18886810d3629da892d125047948ae46886cf03b218dc31582330622076c0e080db00d61a0434191a71a66371c078816900fe1b6436e86df0fde1f7c3e887050e3a48cc0a78153170a041429e922aa47b1a043418b8506b22d4a91bcd3920ea34da919c71f0e12070406d806b0d0605a40a78153020a14e4915c19b033e07ca914c1c101b601ac3418169029e07c4082922a91a348a446850e181a243840fb48d182f21fe40ec86cf00d61a2434086850d06339c67b80f1054a48cc1d091a907124704468836311d547063678ce703b233dc1c481db1a0e48b40e086810d061d04134823119de09448e08b96a4671b3c0ed8d07245a076467b82a519ce) (ReplayFast.packedGroup 6 0x1a0c11c835306be2a0a1b0c08503be33b4254814d19ca025c0f08cf7054a339c07886370c560c440e0806b06fe08ec3018cf10b4e33f483a8cff0932034437886f30fde1fc4372873306c233bc19186b78bc6097a301c4a9029a339404b8cf703821a2434282ab074246dc30186c08953036c34181fb0402099c677437f80d602140ef81e119ee05346728ce701e2025c31b862b0622070434486850e5a1ee437c837f074240e48db437f83be021467380f1029a339404b8ced03c233dc15281c100d61cb43dc86f901a21ca43ef87630e6a1bb41b08cef04020c8c1b4860704bd0d860a681df19ca025c67380f101b61a0c131921d04d20d6c6494085838201ac31b862b028a02141b0870506fe0d4415282e506221d1c5ad80e9095248fc64b8729243a1f7c69487630d6d2d6e0e082e5054a1d1c04b806b247e1cb43dc86f901a2292e24c849d246d12a6172874706a21a2434283a1046612a45ae4747829a342a1bfc37f010a34ca360c2a700d603cc06886f50fbe1ca411d85ef0b3a2ef21bfc0850fba34fc1b0814d1a160dfc0a68d0b012e070469883951a5a03cc696849f232a1b046944705810a053438287dd0e8e342a3eec1e11a651d1e04287051a7e0e1c1bf8d328e57102420880828bf31fcc3ee862286ff0d8404286810d060dfc17082a700d604343958d39092e025c0e085f88e57070407180db0d0641d42378d370072136413381551a521c2414f90cf21651c161b081450c6e18ac1a882e506221a043418a7706b229aa254c2e5054a12a236ec26904b112a604b86dd1a6e34ec0e0806b01ea123c25446dd812e070403590751a7211642fccd3b01ea12a606886f50fbe1ca491f4361810a349a127c6810d0648f41a9835f175508ce340868316b62eec1b18b92810b08cc1b08085049e12a417091bf1ad112a6127823306c202140f08d7722ee45bc896814d1a1e05a407881c100d647e48f2870903461f4464d86f7243a03441518d60849f0d84119909b010b07840b480f100d6093c65e84a90e3a1c7c3ef87d10dba1c1c39486f700fe05a40e0806b000a05440b480f101c6037c0358085082217e46a58da7053e44d426c859d081a366a2fcc007000603c403585f88953093c0f0816901e2070403581f709521c1438487ef0fa21b6437b872b00fe000c00385f91b4e156c6d145f983820a6406885f9047512a60e080f102d207c40cf81f7197a093c0f0814d00d6353c04b810d194605443a1874714961f7c3dc8da70dba1be414c808501a212a46f54d4f9a1a34845258151020a041c65c8061027132f6341824f02d203c40a681c101b601ac38a86d90dba1fbc3ef87050e3a1d0c0fb81f11946344c14c82b504d209ac1318d109947067c0f081c1021a06840d181511496369c6588cdf05320ad413490ac94971a0429c853d1599093e12782e103c205a407881c1237e36dc5258d4f0e2a1b743ef871d03ee156c6d94a4b829a345404b816901e207040359207194635fc86b829f01a2124424b849b22da36ba38ac06b19790d86119816901e205340e0806b06c2292c38a91cb1a2e364c08691f923ca1c140cf81a30fde475c65286d9010245640218d50a397292c0e0816906c203c415290cca2f317c45c54a4b86c205140a681e3046605a407881c100d6343c6b5810d23f245e48f287071936067c0d087df19861d8c85691cb1ac20a8435bc32306cd0d860a2814d03c618dc3158311046605a4078806b0d6e343c6b5917919360d840cf81a1198642b48e58a4b029a343c6b58d6106461a2434086850d060e848db920d8be22e5a8e5c26900d6487413f8d651a860a6c02182b500fe461c3a14361a2f2326c0a68d0f046605a407881c101b61a0c0f886bf0e3e0d8419187d11ac21d14131921d04d20ad46b25179829a343c04b823302d203c40e080db0d06068c0f886bf0e3e0c8c3e88d610dd6098c134803f0151292e04b81c1243a45646b08d4305420c8c0ff86bf0342330c856826904b21ccc3f8917924211afe08680972382061a35bc14d02d203c40e080e301be01ac344868505ca345c8d88097021a1adc0cf81bb241a07c41d0871d0e3e48743ef87d11b021afc36e87070dee0a7c0a880d11496020400d841107e20e942038dbe9497035c02191cb1aa11ade0a682e51a2e025c8d880f1028a070406b80db00d6475c6e286b7007a00fc0218045194a35446de80bd017e4564134847d2352370414c848d0e8108ce0b480f1028a05340e080d701b601ac3408683070e08cc170837f14960b9468b8097241a475c8d88dc50d6e00f401f8043008a32946a88dbd017e456423e91a91b820a64246910d01091ade0a68d17021a025c0a281e302d203c407180df01b601ac340868501021b643f786b700360e9423785491b8215ac1d483ad1b7a36fc21b8406a363036c34181fb040246c2906c6830d020b841bf82e502d203c40e0819f241e07cc38e87df0dba48348ebcdc50822038c06f841f085236fc8eb8dbca41f0534341868105c20dfc0a291cd03c548360b491e181e2471e0358084a3831a0438987f10e3635b68e681f294970e1c341868104660b841bf81691ad60d4c1af899e846705a4078814d038201ac119824f1a1e025c8fc87050e121fbc3e886d90dee45e40688a4b1a8632f6021807e949703c406b80db00d6))) (q (q (ReplayFast.packedGroup 6 0xae4170838706cd40e603580d10dee1f443b286f50fbe1e0c37987f10e6610641d383f90b3a091412481fb05c2096491a83669ba30e1c15c4dab810a48240a68d4fa3421fe2231c5e308c51afe0a68085241234440e0806b0d7d28ce04292091a52053468881c100d61a2464e81bb034628cc6c586bf83be33bc0b491f90d7e0d4c0f84a338d021a6c28f8a329a971bd43ef8783074a00e40358419226e0fe209dc13b233134ee17082429a6b05a435f4cbd8fba34fa651d0ff1b6d2efe87f8cf4977b461c3cc4ba380d605a45de45fd810a17f45d1800d1b252ef626c815120ce0ff25d1c5fd22422e8a5d2c5e31505116e1508323002e00640c6845b04bd2e8e0a68085241233042fe8d7d0542070403580d10dee1f443b286f50fbe1c1c0a685fd1a2602149048d7d0646070407180df01b601ac34486871a5a2e8c6d381df19e205a4086814f0d7e0b840cf81a1034633246509241051a42b25d1d2091afa0a8419186810d061a6c5d5836d0a3e0b846cf846f0072090a5aec4d90d362e9257dc42315e701ac8a145fd80d6053404285fd001a48241ad8d33198207045798d290bc6292c06886f50fbe1e0c5ae8afb1a152d7652580e301b601ac3008d3920ea11bc69b83a5076a0fe420c8d3495f70c8c2fe814d010a482466081c100d6034437b87d10eca0db41708afa96b714a40c34afba4121a2434086870d064904692828d04d62bea579c7f91a520c8c5d14a91a0ea3792541c51d17511cd604292091b02053466080e301b601ac02181ff0036096c1d285e3236517f6042920901c6036c34486850d0e00341d0835b0e6a17f41c48d811b5618446e58a830072081c237828d1b82178c5264a83810a053468b92091982070406f806b048a090c2d982e105ee36fc67b849d02d242922fec085001a1a1434483a10e6a48241ad85fc91d71f7c88245fd829a02149048cc1038201ac3a086810be617f45df473585622a42395c16923c91b066e381df19ed180e37880d086c30e241918af286b7492414d8d8082bb330468882010dd9021604281dd02ba092e15382a91ad50576880808503ba0d840a6815d1aee371c690835b1b160c8c125860285d30ba46f2460386b6362c100814d1a42025c0e080e301b601ac06886f30dea1fc43ef87330f06097c2f18de520ea11bc6ee83a5076a169c8f38dd086b7053469080970382038c06f80db00d61a0c133803903f608242378d5b1bca010c24c86ed01a216742d386f11bba1fbc1ad415da20202140ee81c100d61a243408685093e05741d086030e56025c06886f50fbe1e0c39a86c11a4e35ac6b88d650d3623aa360c6c10d0a1a240ee83a101b61a0434181fb03fa46c41338d4b0d3634a46c388eb8712147c5dd46c1893e0704035809701a21bd43ef87290d0a1a240ee83a10dda08e42d382e115061a6c47586c11a72147c1274a838b3a038c06f80db0d0636fc6c082670072103a475c69b0d820e24475824e8d83025c24f868117761b04475c51f1b3d1cae3428689010a07741d0849f029a070406d86810d06343c68b8d0b1a26344434d838904ce23ac0fd86c08c071a14344808503ba05741d0849f029a070404c86031a1e345c6858d1304020e24360415d893e44040a681c101c6036c035815d0ff2343c3958cc11a22468406885e320ea11bc37a915b1a360e941da87df1a321e0c8f3472b829a070407180df01b601ac3418267243a00e40fd8c95012a00fc06886ed0de216742d387ef1a360d6e36c872a82bb127c88080850382037c06d806b0d06025c06886f50fbe1ca4301835b1a4e34a41338035247e0b840ae435b893e44040e0806b012e034437a87df0f06180c39a86f70fa21edc37887ef0db21b9404281dd01b61a0c5ad869b1506147c6c38263243a09a41ad8caa96b7025c06d86831b02098c90e826906b63292541d101038215042ad8d89029a1a24340921d240e06ec51981eb03461c5464c476384ce07ec11d47478d0236046c3869b0a3e312239ac0e301b601ac341845308de00e41d283b504ce360c6b087470ea9180e24f9101038201ac04b80d10de61fc43c68713010a0774319862b0c0641d42e187348e8f169c8f3473581b6038c04281dd093e0704035809701a21bcc3f887130f1a180c23783a520ea1bd43ef87830e6a349c69d8d37083e44ba39ac361010a1a142b480db01c6077424f81c100d6025c06886f30fe21c4c3c6860308d611c483a86f10fde1e5434086830e6a1a6c1918bb1175a156c8b685a71ae91cd66e28dbf0ab6107c2584603812e127c0e0837f0e0a370428f85e30c051c1634086830d360c8c28b8baa86ff1a0c1bf8d328953178c5d4437f9a720c8c2f1851f175102161b08085029a070406d806b0d0633946768d07012e12a4916837f19de099c01c82a70e0a1bb407980e9245e33c2382c0e301be16742d3840f19f91bb685b823a86ff0214676829f06c2341c916814d19ca025c0e0806b06fe33fc28f85e319ce03c406886f30fe21c4c3c6860388c6005c0d2818886ff053467280970382038c06d806b20ea11bc67e83a5076a169c67c841907f21e0c3ef86f501a203c46734361810a077c67681e119ee339c31b862b06220d84828824f095205346728097054a03c40e0806b06fe1cb43dc86f901a21164249849d22da33fa1bfc2a50d02) (ReplayFast.packedGroup 6 0x1bdc3e887b71b0234a46c5869b0a82156c6c441eb8382035c06d819f03d61f546df8d3320ea06840d18dc1199e32942f1805b08c211c405f47d58d021a0c19186dd17562ea483a869b0fa907ae3408d811a52362c34d854103d6274a37dc6fb01a1292e683851f19fd0dfe0be808503820dfc0f081df0a522efc5488c2b146641d48d58323195634d45254cab893233fa519c1df03c205f40a68085241233040e08d3719fa28cc0b491c0985748244cf4bbf854648241548d80952314a41bf81df03c205f40a68085241233040e0806b01a21bcc3f887130e6628cc83a86bf1522061c00a810d21ee097a548c37f0a521afc37887ef0e32078429b81c10d020c8c6a546bf8dea1f7c38386f10fde1c640f080852412360435f8d28946733f46c28dbf021a47fa4cfc4990ea922ce1548dbc8dbb067c69b81a10346335c6549159215a1b746aa4609829a02149048cc1038201ac06886f50fbe1c1c37887ef0e3205f42fe8d810eaa34a46778a3322b2490a1bfc17d029a02149048cc1038201ac340868306ce1cd41bf81e30546034437886f50fde1f7c38c87070c1222cc6838d471a7d22ce3048085241205f41b3814d06fe0a8c39a8cc10382147c4cf90751a7222cc67f499f82fa053404292091982070469b8cfd116705a486c4609829a02149048cc102fa1cd40e0806b06ce0a8c06886f30fe21ccc0cf81810c1206040cf814d010a482466085fd02fa1cd40e0806b06ce0dfc15180d10dea1f7c38387830de61fc4399851f133e41d469c8cff0342068c66c8cab22b242b413488b2933f05fc0c081c10d021a143418d3719fa429429c853f0ad22eb21bfc08502fa1cd49048367029a33040e0806b03ba0fec19182a101a20dfc37987f10e261ccc0c3801504b2097c134899f1bba41d43ea499f829a02149048cc1038201ac06886f70fa21d942fe80d70d3637441b44735893e377424c8a9086ff067c042920902fa0d9c0ee83fb05420c8c0a68cc1038201ac06886f30dee1fc43e887330eca0dfc304cddd1a7e41d40d081a31bca337c65885e3215a09a412e437f87f60a84191869b06d2182469b907506fd1826340868303d2267a1fdcdbf1b8e41d428f8dc086cf1d5428f8d8a82fb0534042920919820704035849d02fa344466983fa82fb05f4341836717521a042f88baa86cf05f461583670382182439a81e10fba34d467b4735985612740a68085241233040e0806b0e6a03441518d6d021a33ba39accf90c1330ac24e817f0e6a07846b68d2482fb05f46158367093a05340429209198207040358d5b177e034481c86810c112efe61583670bfa053404292091982070437987f10e2606240868bbf19ed356e0be8c2b06ce12740a68085241233040e0806b030a356c0688d6d207307846dec2a31b0135b604292090382038c06d806b054634a46778d8b09b2147c8528d870e1211bc3e883a5076a1e141fb84191b05356e1b381c10d021bc43f7871919f214dc0f08d4b8fba1b040b48d6c99f31bd43ef87070de21fbc38c8c2b0bfa02140a681c100d61a0434181e321fe34c467c8d4782d207c487c91f899f330ac24e808501c6037c06d8d070a3e33fc2378d4b076a33e2615c367093a0534042920919820704035814503ba1b046c082a301a21bcc3f8878d185642c46e04c2b829a02149048cc1093a070403583671b020a8c06880e301be036c2378d4b076a36f20bec18102fa1cd40f0873503ba021490486811a4a18261518cef1b1613646158609185d349639a81dd0bfa021487f849d029a482466081c100d6034437a87df0e0e34c467a90a509b236da39ac19f06ce12742fe814d010a482466081c100d6360469982a30342068c0688ccf194a1bcc8ac90ad0fe2354413486bb0e661cd21b3c49d029a02149048cc1038201ac15480d106ce334a459c14d010a4824660825904ba07fc6ad85e31165334e24e8085029a038c06f80db1b5611bc6a583b51a310d9e0a680852412330424e81c100d60aa406886f70fa21edc37a87df0e0e1bc43f7871906ce34946c48d2919a61afc6c5869b0ab61502692c367029a02149048cc1093a070403582a901a21bcc3f887330e2617f406b8323030e005412c82690579334e1b3814d010a4824660849d038201ac15480d10dea1f7c38386f10fde1e5438c80e301b63624694841f0d7e362c28f855b1b0e12c4238846a86cf05340429209198212740e0806b0552034437987f10e661c4c2fe80d701be036c0cf852906ce466465383232072063400a810904b2334c134805f0179329e69481a119890d9e294819f029a02149048cc1093a070403582a901a21bdc3e887650de61fc439987130bfa035c06d8d4706460d9c0c68d25002e0054653825904d202f4828841f195d351e0cf814d010a4824660849d038201ac15480d10de21fbc3ca86d90bfa035c06d8d891a52107c0d18c9d22b2016c05f8d4708e2010c25881eb0101435e20f81650101433e23884b0a16f05940a846dd83fe1b72852c06b02d20542692c1a31a5234940ff826f04b1329e0429209055212742fe814d1982070406b80df00c6016c64e9039194d0d9e04282a90382035c06f820704860b844638366a137035c15e5051829a02149048cc1093a070403582a901a21bdc3e887650dea1f7c3c185fd01ae037c1fc859d0492)) (q (ReplayFast.packedGroup 6 0x1e0415e87f104d21ccc12e41858dba057c2518259010a1a043418181030a14746e0838507020b8418183871a721cac67f46dd84b2057c0bf84a3010a1a0434186dd0df237041c083951b5d1be60af862b094a18cc2e18259010a1a0434185e3175e169c5ae46dd84b2057c0bf82a30946122c04b808500d61a04341818301a21bd43ef87830e522ec410085a70c0e08fc5d68dc082ff09640bf86dd241200346c046dd82be05fc25184a5091618cc31585c315221b740c191490dcf169c3098d648dbb101c51b86dc880f0a741538d6482ff09640bf9209080e36020bfc15f09461294245809700d618cc31585c30dce1d8c396817f243a358415386f9223a1b320bfc17f0386325a396c687014a11d424286810d062e745cf860117351b9e12c815f0916025c04286810d06060c0c0872d0dce05fc90e8d8107020e546bf417f82be128c2458c9d02fe326a396c15f0946122c6c38d7102ff0a9c0bf46e7807e11d405586e70fe21e5c3964d2585ca33d62f18b56995f12946ec4259a2020962651c07701c932666f185e307da18cc315868319ea35d212cc15f0d020214873825896b710a4258425982be0214340825909161542468c389172909660af80850d0232640af80850d0209642a845fd883e378a28bc713012e005c5ad42598a2e0a8404b81cd00d6034437987f10e66147446880770dea1f7c3c183231bc6107c2fe825904d21b7446fc0d9057923461f68517064618cc31585c30a3a1d8e8b091488e5b1a0420f91cd0961145e0af85170d020214873451782be021428b82a9039a057c04b808500d61a0406886f50dee1f7c3e887830eca1d8c9048d870e5a482446f88d115232a446c448df810a44c2468d20900ee0aa406c8d890c0e167412482e10bee23423b1c15f010a1a0446f8763193314743ac8dd48ec702841548097039a01ac06886f50fbe1ca434183ed146e35c48b08762946f025c03580d1075a115405086f30fe21aec04b806b0d06099c011803503f608246a180430036042409f8cc288ab028403586830b4e099c1b4c1fb0dd905fe050809700d603440af80850d06481c90e826304ce09a40fd817f22a2375437987f10d761bc43f786e5012e01ac6aa8ca9008611520bfc09700d6034437987f10d761bc43f786e5146e010c1b48d7119360eb40bf436980d60da251bc6f30fe21aec37887ef0dca025c0358d5719320eb401f817f82fe02a246fc2a9012e073403580d10dea1f7c3c180850d02361c6b086f90e5b1d646c246f98b4e181c6c44517a2a21c921b6c2e52199097e14d82a51ac9057e28b8ca320ea377437c825f02be371c657872d0546127404b806b04020da62d386ec82bf097c04b81cd0646057a12fc0f51bd5057e0af8da70c2637aa0afd0751bba1274151806b01a21bd43ef87830e52057c03b86f70fa21d9437987f10e6637ac1b486090b3a091412481fb05c2097c300836c86d30a8c05183a5003211bc12f80d90be20da20afc2a31bba021403586330c561a0c6bb85c30402169c11f88df05c20b940af8d068df3145c65190751bba127405180971b16440c6bb82a70b4e28dc37c8dc7039a349483a8af31bb9349683a8ddd083e37aa67ccd770c6618ac3418ddd19eb170c669c5a7175d328e28b851d1bc91cb66bb8ca300191be604b808500d61a0434180a1220635dc1338385054e07ec17082390e5a1ee437c80d1195f070c69f4455946602a422a817f82fe006a655c5ef1857107c051806b0c120ff41d28539219e11b25dfcdbf07020e546d64bb1810a1a043418b5d9ad62d741c04bad85c20e125d1c3b501fe12225aec3951ad1267e2f885f72292060451a48c78d02267a1b4c2a9118e0da2548c6131af928de07980e901ea36246d1921d195d28ce01f80ac933f28e42f78a368fab036416047358c6618ac34086830b8645845d846dd8c26367a35fcde30d021a1434185691a72156c5d64607891a01ac1d686068c1301ac303c41f07f1062e0c580d086c309b41b045fd80d607ec00c820107f244dc6b8445b9a521d546c48cef0936107c5d1437f860616fa0f5c2671b11062e37a9187010505f63408d8119de362c26c869b185d0536340868316b90216880814d02fa021468d90751b5502161bf814d010a482466081c100d61a0434181eb03c2077c5df845b146641d42fe818b0e261fc4379860701a1062e0c4818b021a0c8c67b45fd810a05f40f08bbf029a482466081c100d6267c35f80d088b707ac0f0837f02fa1a04341819f0c12116c2fe90750c0f46ac1918bab0c0e2ea22fec725092645b222dc19f0c1202140be81eb03c22efc0ef837f0bfa05349048cc1038201ac06886f10de61fbc3f886d90e261ccc3c686dd20ea116c086818d064634cc6e091d702d2118c004808088b733dc67f845b08c51b766df83230db91826042817d03d607845df81df2412267c30441eb810a48240f58bbf054617f4203d0ff1afd07ae04285fd02fa1cd41bf814d241233040e0806b01a207ac87f81dd15221f546989075029a02149048cc1038201ac06886f30fe21e3437887ef0db20dfc67a8169080e118c6d7440781c6037c03583a50012101c2088080952305f46d647d5810a48246bf41eb8dee1f443db86f30fe21e343998713198207040f5818b0312005c23083231b7e41d42318dc088c3) (ReplayFast.packedGroup 6 0x1fe4042806b1a36343c68e86b901361264903921d22a2343464a8db303fa03a42f786ec874b05f404286810aa218ac31983ed0b86092c0be815f010a01ac3408db30eaa114c051846f006e0e941da90a11a3234848ad8419093a1a6c1fc893f0f061f7c37a910101a11d560be8085195630ac3aa4cab82be36cc125817d010a30ac07a83ed0e4a057c6878d1d0b4e36ba615c6890d06414235cc15f1a9d05f60af87f902fa07ac6d986b924120aa46158d890bc645b46f14c2b81c248243aa86cf0d060374042819d006a04140f5848b04860b848808deb1a06362426c809922e928de677872b1a511d560af8d1e8d73057c0be81eb1b660374042868304961ae468f86cf033a00d4082811504ce45b4880855483d703740af87f9010a1a0c2518d1f1bc606742f1803503d51ae6315863307da170c0be815f0d02347c6ba8deb0b4e1b3c34d8d0309b230da22dc62b0c660fb42e18d8b215a1ae20bec48b01c203740af808500d61a0c07a817d185636cc51b92090552116c367819d006a041408a82451956114c83a875519fa335c04c816501a223ae12186f505c223aa655d20902be1fe425385b31956178c3078de69957183c6c64a3782be05f46158db3049628da615c0dd02be1fe40429151094637742f18dd4946f03d424580dd010a01ac341845b0d9e067401a8105022a099c2aa845320ea1d546b78cfd19ae02641728165223d1556245815f0ff201ac2aa809901a21bd43ef87070bc635c467f8c2919b1155624580dd00d601ec6e88d6119de026c17280d1224e464222dc0f5091603740af87f900d61a0c68d907523423474903921d04c6026c6868c9504d203440218475229a02b20bec0e101ba057c3fc80850d061554367819d006a045413382a90c1609142ce817d0946312420f80f5091603740358daf1ba233fc66c809900820594857417d8aaa1b3c30580e10d060374042819d006a091412182e10b3a099c154841f01ea122c0af806b1b66116c0be809901a21bc437a87ef0fbe1b643c183f90012468c040445b87da129c0af8db30d0603740428555033a0aa408a81050d9e03d4245806b08b6026406886f10dea1fbc3ef87950f061c1c6158d07231e337a22dc68301ba02142aa819d006a099c15480f50916057c6d98daf0d9e041422d8d8a8c171a0c06e8085033a00d41338115020a1b3c0af87f90c6e18ac1888a370946182c624c1d12475182e154815f0ff2182c85685a7230130a6172918e8c170fb431586330b8603d424580dd00d61a046d78d711ba233fc66c82010132182a51bc6cf0c6e18ac18883ed0c66170c34180dd010a067401a8267055204540828037083e03d4245815f0ff201ac6d984a708da11c46558a3702fa026406886f10fde1e5425885ef0d02312429e8c289957057c6d983ed0c5618cc2e182a900d61a046c58d771a0e337c04c85a70402182e17281650c162e2a51bc2a901ea057c3fc806b146e42b404c80d10de21bd43f787df0f2a1e0c65550ad8b4e358251bc3ed0c5618cc2e182a901ea01ac35c809921591ae63408d6119de1a6c1728b8a8aab03d4245815f0ff201ac15486b9241233048d084a31b663484068869b0de21bd437b87ef0fbe1f443ca87830f6e32ac2aa46b982be0aa420f83ed01ea122c3fc86330c561a042e18d0f0b4e1ae48d084a31a4242c451b46b982be01ac90e86b9192942c60af8d0f0b4e0fb431586330b860aa407a848b00d61a046d984a71a421a6c49f90ad81a21bc437a87ef0fbe1e543c18c2aa0e70a946b05051813e437c0ce8029022a41440724cdd89b242dc66e505181fe06fa81cc7910db136f60af80850d06345c6c0809f1b7937760af80850d06346c6de8d849ba3057c04286831a3a361c6ded123033936ce0e881d51a0e1b3c6904daf80d6026c36686069b5b35ac319862b0b8636fc2d38c468fb31f643b98771071d36ae1c48b929adb15446e34233849e08ca0afc15f0d02356e5668d578be22b226a3c06b1a8d355634d85a71891352e6d384d919e1351e06e868304ce098c0fd826920e5350e8cf829f1ac932be6578d891b8a34dc5d5c6810d062eaa69bc6831bba362c83a83230952379269ad1e303ed118e1d684629a63362c2528d8497570c8c34d8baa8aab15542a04ca7839a073c6e34bbfa24a03425d8c29f21651d8e6b586330c561a041f68762975b1fc43c64b9f814203925cec0a308d52e6e03580d10de21fbc36c8083000e1bb25aec5ef18912b766b0921d193528de34d8c488ec7170c2d38c490be2311a37ccca5243a3602373c0e102b6073406e80970d0600d4082811304ce06340c48323194d057e880815e82ff0344893815082bf057c340808502fe154236ec30307090966051846e830b1a0434186f882ff057c252817f195e06143098d9a830b0214340868304b2057c2528bbf02ff09640af84a50c6618ac340817f1b8a06140068d750b862b720c2c0850d021a0c12c817f1b8a0e041ca8db282ff09640c2817f001a184c6c9417f82be06140bf82a3083e128c252848b012e01ac319862b0d021a0c2e186e70bc61b7406881830df345242fb8bb28dcf02140358d9f22c244e236ec6f50fbe1e0c3738606830b09640af84a30dba06146e090ff1b5d06160c2817f0546036404b86810d06178c5d986f90bee2eba37cc59d0c0e)))) (q (q (q (ReplayFast.packedGroup 6 0xe0434486850bfa0e8c127c683013e02140ce8105006a437c0cf814d0d020e1418182e107020e1c904807700d630ac8d18a3701b2122c04c90e301a2093c67345fd829a07ac042846b8d021a0c1c282f302be34520f5c14d0c6e18ac0f5846b0d9e1d542aad1f321d20e54186446b81e2057c68541eb829a021431b862b0d021a0c0f58381070a0e1c170846b013e1b3c86f819d061a067c01a8105072a099c6a18a3688d71a0c0a680850d020e040af8d0f053246d468941eb83d6057c2f987f883d707ac13fc683013e02140ce8105006a437c0cf86cf029a01ac3408381070a099c1c382e1234628dc04c80d10de21bd43f787df0e321c1c0f8814f19cd07ae0be815f1a263474687849902be347404d814d010a01ac340868301a2465437a8d110fbe1ca48ae838482fb05340af80850c6e18ac340868307020e141ca87fd061905360af808500d61a0c0be814d1a2e364c540809f0d9e06743aa8035006e041408a81eb1b8241d42378dbf0916128c6de82671166371c04c81d30bfa03420f5c15f029a1fe40f58d6b2412178c6c0423d80d6093c06841eb82be053454081eb038a34ca0f5c17d029a364c0af8a811a2e1a0c04f8085033a045466781650eaa458c36c87ef0de20a6404d806b0d02034424584971ad905360be815f010a1a040f5823d24120d6c13f907508a6053488586131bb10536051808500d61a0c2aa846b21be06743aa8037020a0454237846d0916128c0a685fd01a20264677877f1b1517f603586f50fbe1c1c3098d0319ba37aa0a6c19f02be1fe43408da719e2352c6648d7d1b461a6c0a6804102ca026420f825123fa2c4c05d8ca08aab1b3c235c15f222e344a11ec1eb02be0214340823d04ff439c6d9423d82fa097c0f590750146114c0af80850d0608f48858d1b1ade03cc367819d022a32aa11ec17d03d6028c04286370c561a04341823d0d9e0674188803708de182c2518d031aea37ac172869b09b22de211ec25f08a6057c0358d131a1e456c24e80f302ba08f412c83b51a3210645cd86c9002208ea11ec15f093a114c8ad8d0f20ea18ac31985c30946331468f90b1124107ae0af87f903d6482435c86cf189207ac90486b90d06027c042819d022a041401a817d0eaa1b3c154806b0d0208f467f8cd91b0e059404c827f01a2122c24f845b8aa2379213fc077049f01ac475423d83d6482435c8683013e02140ce8115020a00d40be87550d9e0aa4035809b047a1264068423d82be1fe4904807700d601ec37a87df0e0e178c69d919083d707ac0be815f010a1a04125845b0d9e08f40e88db30eb233f211ec17d03d6092c22d8683013e02140ce81150eaa1b3c65b824b02fa07ac22d86cf0c6e18ac1888709093208c404d8683013e02140ce8115020a1d54367806b01a21bc437a87ef0fbe1b64383846b047a48c46768cc302ca01fa11ec09b00d6034437a87df0e521bc43f786e504d2057c3fc87410bde093c376823d08ae001c0fe82e5015a33ac13f8c9288d701ac6788cc91852359222dc15f010a344c68e8d1b1a1e026c24c845b22a236ca22dc0f302be1fe403580d10de21fbc36c845b19ca0b942f78bbe88b703cc0af845b022632e48b1816f1a15116e042807902b507ae0be815f0ff207ac90486b90d9e1d5462486b90d06027c042819d022a1b3c15483ed0e4a01ac22d8d8719fe336404c804102ca034437887ef0db217f4040445b855201ac04d80d10de21fbc36c815f0ff21b3c341809f010a067408a85e308d511561c481f0874b367c2f18d7c83d705f40af824b08aa0e946d98ba30c1607aa1d2c17d04961154341809f010a067408a8105006a1b3c3aa86810aaa1544125817d08aa027c36787550d0602140ce8035020a04542aa83ed0e4a01ac48c80d10dea1f7c383893f02fa092c22a86cf12321a0c04f8085033a041431b862b06221d541f68725074a116c118826919ad246631583ed0c66170c04d8cff1bca458426c891899af0fb431586330b8601ac3a085a722920d4c5df445b9b3e46a46788d4b013645d21d2c455013e1b3c3aa8683010a067401a8105022a15541f6872500d60e9422d80990402458437645558d06099c2aa445587da1c940af86b91a3a343c22a81c71a15115604d815f1a2603cc22a4cc58142057c035868304ce07ec376823b1b661b2420f81ea995733f46558cd6996f35c467f8cd919570b940b290cc9747057c04286810aa236ca3aac0f101e634b21d2c3ad092a026c12f8683013e02140ce8115020a1b3c03580d10de21bcc37a87ef0fe21f7c36c86bb0e0e1ca41d28755127f33b46619173216d1d56341809f010a067408a81050d9e01ac100801b008232dc17290b2874b1a0c04f8085033a04543678cc519de0e946b0435ba4920d6c6be446ba20201ac6628cef1b12010486b43a582ca458a0bec15f0ff20214035868302fa345c540809f033a469c01b8115199e05941d280990546178c6e0907508de36fc24584a3220237146e3841f03a642ba1d2cdbd02fb0214343817d074a482461586b9014611ac2378ba319450e960be815f010a1a0c1d28755014641d42378d1b006e06723aac3a5049605f40428c2b0ea91c26341809f010a067408a81050d9e057c3fc806b013612642f18d61198a33bc0b282e5029e1c243e886f701a203c4694475582be) (ReplayFast.packedGroup 6 0x214340854d1912320c633869b0ab63102127c6330c56021c0478025088216ec207415f81ae037c04290bb18dd051634486870d0612140dd824f064605141b382e51aea349c0af8c9a86cf1a0c6738d0302be324a127cd891a52358464e8cef08ea068c17289fc82bf068c23a89fe828b1a0c5ab8b5308ae2d42062c0970112070489d8725049603146e08d6b1b7e46c41d685a7028a33dc086815f0bc6360437c92071aa2012400d86bb0fe21bcc3c080d1226603ac65e415f8c5635ac6df85a7010a31e431985c30d121a0c6d68baf030228d48e181b8828b35ac6df85a70c5618cc2e18689028a1b04699851f1b5a178c6c086f9243a068c0dd8a2c818b18ac04486330b8618dc34080c51ae245840af831119fe0b948bc8b8882bf378c340868503be34e42b48de50ab61a6c62940c58c5618cc2e186370d06057c188824f014a4874062836708de2b721b3c2e506ce0c8c67740c58d0603141918cf485d30214637832305d1093e31586330b861a243408687090a06ec1278d751936349c23a872d034627f41b18a18849f1a1c24286bf0d72182a0afc08901b61a0c0ef8517049e17f40af8d8a8113022404286e718c9022604480850dce31e2044c0970d060224050826304d2487490381cd0dce1c0239ac60f1bc51ca630585ef22c91c26080802b00461c16220808a8e03021422d8c7e8dcf022405086830bfb17f4133445b810a1264636806f08b51afe34384850d020b946818c9319fa11d439685a706c62fda305c60b16fd1ae634085a71bb232a423a8b670c022da2305cb8908ae2d922fec1010951145e31586330b8602143408c6d18fa15346aa8c88895300ac230c023010d116e0428c6d190631ac62e82a5009211d4077827fa42e02b2044c6330c561a0c0448d4f039a329c6e08d6b1b0245442f185c31b7e36b42d38183175d022634080891a9e09fc28b84a91b82178c230855107f70fb41fd845a895318dc31583110d021a0c19184a91ae233fc1728b590d361d646f244a9864618dc31583110d06118425485fd0d0215443054461894a1182305c51f14960b946bb45fd86461a0c67a451784fe353c31580850c661a0c2e185fd18f237046b58dbf00e604042d385e30a2e36b22fec62b0c66170c13f8d4f0c6e02241888683064617f46b88cff22c20b945aa45fd84fe17f46a743678d060b9467e923919a50ba6042868318da3494631427f9a9e18dc315808906221a046c08d871ac233bc17280c507da1d643408d8b06ce1a6c5c240c58c6618ac6c285c3215a14745bf4089818a353c044827f22a20fb41748dc107f6178c22dcdc71a661a142b48dc50ab630f2174d15107da353c2fe870505d109fe31586330b8609fc08080750d06116c6e08d6b1b7e1d8c2d385e30a2f2ebc0c08a35222a021a22dc6810646145c39a869b08b5145e3408551049f0c8c34086830bc62ecc34d8cf8829b178c0c24089818a09fc24580d900ea053466086330c561a0c23091512276170c0448dc11ae2375412783230b4e03445d386f30dea1fc43ef85170f060fe4208808e811318ac3198cc1018a09fc23091510b8644ec24580d9029a1a0c2fe8d6b1b7e07ac1d685a701a2178c37a8dad175e1f7c0c08783146a0fe420880888bfb1a0c237c3231749118625383ed08c237046f283230d361afa230c6850ad211846e3851d1a6d118628f8caf175634cc2ad85e3187909fe04286330c561a0c6368c7918fe0c8c2f18ba90a9a45442e18cd318f9093e6f180f91a7107ae6e280f91a6505f60428c6701f2320a0afc6330c5636142e190ad0e8d03166c384991ac201bc0428c6f0202344403a814d198234a4062815f01a203ac85d8c9c82bf1a042a884991b16147c23040c59a52361c24c8d6100de053406280d101f23622062c4991ac201bc0428c6f02021bd43ef8783018a34c41d690ad1b120fe420884131b06024602c8090818b1bcc3f88713018a36020aec05321a905360a682a1053e35aa0a6d0731b01033628f8db6818b147c37340858d021a0c042814d02ba03141c08385070e0b8418180cd02be459c12784a31855057e062800d029903360a680c5010a1a0434183850606482413f40c5829a0214340868303d6028c062819d006e11bc2518381070a0e1c170824e818b07ac051817d02ba0314066814d02be021434086831a1e344c2fe8d1107020e14133838705c200e46a3846e8bfb057c68781eb20ea346c229815d019e0314066806b22b644d4364841f1a3d07ae042868303d6027c0ce803504ce07ac367827e88d71f44380427f82ba057c3fc911d0bc6465a127c683013e02140ce810521be067c367815d049e1cac0e98d3e849f339c0e48d0683d705f40ae80c5019a05340af808500d61a043418d0f1a261ae405090c104ce09a41c0838503f643f20aec14d22020574006814d03d644040ae80850d021a0c1c2830305c20e041c39209014609fc86f819d049e067c082860a84ff02140a6910108d605760f580a3010a1a0c0be815d033a00dc237848b080e09fa0aec1eb02fa41d40a6815f00d618cc3158d0f1a36344c14c85c3093a169c0ae8891232907ae880814d03d602143408683070a0c0c90485fd0d061ae404f8085033a041486f819f029a1a041c282e107020e1c305c2a3146d17f60a681eb010a1a04341838505e6)) (q (ReplayFast.packedGroup 6 0x34604a80ed04e2012405440c5811202141b18089010a0d8406281ef24120d6c3428689074202240a6809b0d9e0214639916b18c6319c03681d107120d9c630810702c60da40ed8c89092e034437886f50fde1f7c38c870703ee053c0a882e10a7208ca1b4c0850d9e318c036809b0d02437c0cf81f10e3e1f4437b80d10916125c2a88c8886cf02146378c730d121a1c8d2811518ba0a44850826d15fe076c28a8c8886c7053463c4361829a31fa0f7c0890d9e18dc31583110d0a1a2406283a1062905361b081ef00e61a2404390d501ae05321b0c115238642820ccc10702c6053a062c0c5011206640428c7903de01dc83c41998112031403b8199048600d485081790ff20d8401180d7010d0d860629209010a31fc2f18c6e8333031403b8089033204040f78086833b178c6c54199818a02240428c7f010a482463785e309320a843678c6300da319c0e3809b190605f406886f30fe21ccc3c6819d033209a412d801903fe117c635847523a631720cec6f70fa21d9437987f10d760a8404286cf18c601b463381c701360b8404f8683070e0dac34d8c8903b645440ce917f18fa041408a8c6b075a31840ff804d00350ba6341826684bf021463b40c581120314042825f18f1031604486cf0c6e18ac18880c504bf41ec0f7c055013e1a2434191c8829b06fc86f40c582f21fe4367809f010a1a043418c6d18fe319c631806f054a026c0e382e50932178c6378231240e4874133826918d6317401a80eb009209fc850845703b62e1434d8c888113031404492091a9d0316062825f03dd0316342868904be0e8404492090d021a0c0628d9f1a72361c1c4814c84c7081c11740c58112097c34286890742098c9048a9106460ba406291130d02093e06b80d90aa1031606285fd0646369c69f8389049d0ba6343868300aa014c88a80592332121c5018a0508ae27fa131d209010a0ba4639425f84c60224042825f18f1098e131808518fe097c04442638112097c90480850d0611bc637425f8d1204ec080920900ee1a1c15e90bb052504ee02b907a811304ec687806f1a3a026c0448d1704be344c3fc86831a16071c1c480f71a9e028424c874104d217bc1b48264827704ec04481ef9b26184c6e241eb80e6015c045415f810a446a09dc08904be1a2431b862b0d021a141d0813b02be35c46cf8d3900de0e2407b83611bca077c1888cff236e0b942f88b5e82bf04ec044815f03be18dc31583110d0a1a241d0851d0465057e342868901120e840af81ef1aca34b48908da700de07aa127c6830bc62e5209dc6850d1202241d0825f039a025c340813b1ae2367c69c806f071203dc13183611bca1544245824e86c334e40e680970d021a0c24f869b01a22eec5cb86f103021fbc38c81f50ab6378a131cd9f1a720e24342868907421a043418d87029b0c8c9068b94827702240a6813b2316097c8be80f70712073404b8499049f01bc050868304c609a43a041ef8d0a1a2404483a103de0514042868118ce153464483890d362eea125c6bd233104ee34286890742097c0e68097010a1a046398d651a5a448403781eb1b4e07bc02980fd0aa201bc0428c7300e612946d18d9b02760eb42d386f50fbe1e0c045841107f107be05086890d0e1a0c875826283d7097c0e680970d02147c34d8bbb13a607bc0f6854101a247143db414d8d0a1a2404483a104be073404b824f02be0ba403981eb013a03f407284a5227645141918361029a1bcc3f887130e661adc00a851d031907ae04486850d120e8412781bb03d60c8c34382910a3a092a1b0cc991bb107ae12f8d611a5232740378389034607ac2918a0685d302143418c6f18ce178c19188d0849f1a0c1d2920b150507ae0e680971afa327469481a301da0e240fa8a09140e1c7c22c91ee83c71bdc068415f8d0a1a2404483a102be051434486870d060a440dd81e3064607ac125851f1a7e0d84658424b8d062e4c57b838904da325a0f5c6831a5a32846d381a30a3e280a0f1cd7d193a34a46c581a30712147c503415f810a1a0c6378c7318ce15341918daa829b12348b8414580a601cc86a413b891a034407d80f91a59031634285691afa34a46c58d890712147c2ad8bb681131a0c04480db0382031468b8d1d1a1e026c03782a51a9e481c90e82630932343464a8269009204ec13f80eb1a1504ee23a8d1e818b02240e080db010a1a0c04b80c5027631e46b5806f2362092c8d581451b021be413387091b9616846e280ef0dd90516044813b018a35ac6e085e3028a18ac0f187dd2356092c8d8806f010a31e404b81c101c6035c06f80db0c661a1c0f580d10de61fc4399825b04d2053402980c10e0a12042dd83b3087610220a6cdc51b821a243438ca5090a06ec23a81a3142d05160ef83fa8277031404480db010a18dc3158683027631fc6b8824f062233fc17281451b0e099c38487351bcd0516340868306462d642f88b5682771a0c04480db028a099c01a802304c609a4344921d0376481c12686370c56093c18880c5012e0704319868708b6121438485bb0e5204ec1b382e51aea1cb456e413b8d1206ec1b1813b118d051604486370c56093c18880c505d2035c06f86330c56051402987050b76057c191814c849f02240ef80c5049e145a2fec51f1755093e07180d701be093a28bc6850ad2) (ReplayFast.packedGroup 6 0x404548c059209d2a0e0e882e5029d2a06077804b08f202b2525c05b027d0efe0218082877b0efc1de863e9473432411d4a37876e0f9251ac53903e528ce0fe8715219208e2517c43f011528b621c8408943312443014a1787361a5a50ac2e12309284601f842908f20204504d1fb0155281e0109052940b158c25849ff874e0fda3acc0730eb127f60ad803720d127ce0f980ab133f457c38d493f894a0532490c4a50819246637f86e891d707743c948d1a31207ca463c3b31167129483447fd806a04fa3fcc2c706491fde23c80aa8fe70f9c2f384848fe312cc3e247ef85b242543b5838a8fcf158c0f947bd8b221ef2144c289050e1a5a3efc3b320d11f7633a85108ab3156426981f323c605423edc4d902a91f5e30190e48fa7132c09a47d188d61b0a3e5d18701051f1631187488f87168c147c3a707f10a2e147869505151ef61d9843907cd1eee3ca84b08a2719d428947b98b220f9a3dbc1dd2309144e2a985128f67461c8e347b1a30e01fa1dcc3b307cd0ede1dc83b70c7d1ebe0e786028de301fc86586f08f470154829479f8226470c0ad479d888207aa3c9c11302b51e3621e840c8f1705a4378430f80b6486a183c3070c620c3a11ec07704791e0e012905484ff025413f46ed80de1bb23bfc06f177d1df603c90628eef12546d746c980e21b223b9c1c522211dc604c91f68ed303d45ad47678a6e1dfa231c09b08c51d9624b91328ec702548fe4199838a06623acc10121751d560e290a48c13123c3044751812a28ca2a6c0850a991d1e0308228885f10c4217467f8c8219fa041c06b010501fe035807e810301ac040423980de08e2056c0950159096e04c825a8313025c0c4418d812e06321fcc07107f102a604a80a888bf026c22f43f780e20fda1ffc07107fd0ff603883fc847f01bc11f423b80de08ea0aac06d02a90546036815082a701b40a9414f80da053a22ec09b08b902ae04a80aa815f0254057425d8132097235ec0750d791cfe3f387c28e771fcc39d47358fbe1eba37fc7df0dfd180e3f786028e671fbc3c5472d8ee61dc2394c7730ea11c963de87a28e471f5c3e246238fee188a38fc7f70f951c4e3b487ba8e231da43d947098ed21e72383c7690ef91c163dc87d2897b1f4425e47018fa21eda37cc7d10f611bde3e8871e8d771fc435d46f58fe21dda365c7f10e45188e3ed8622897b1e7c25e401b8d96006a363c6c700351b0e361801a8d771aec00d424b81e201ac12546f380de2ec2378c10d00da43d20c3c1c3030d1b9e05090888d831904842467d8c8219f235fc065209d030e04e80c28183027406045958c861652121c077048511a6051846888db028c236424780ee091a122c0770489092603b824884cf0284133426181420982132c0a104c91a9634086a486771a0c19d46a38d021a8a353c6810d4d19de3208676881301e4204416180ea0582047c073011d02fe04e80be817b027405e415b80ea056a2c9c6430b25166e321859a8b2f190c2cb45998c861662045c073011519e632086788cf7190433d43418d060d0219ec68306790ce634183388d73027c81e4197813e065a0cac09f0329066e04f819a881701e4205440d80f21032043c453010d1ade04291828c170eec82f45fd810a32222aac085190d15060428c828a3b021463f4517810a31f228ac08518e511be0428c6e88c30214636445b810a31aa22cc08518cd103e0428c6287f7021463043a5810a31721b5c08518c90da60428c8c86cf1aac34b43638bce1a5a174c17503e5092e902807e82b301d40ac4187812e04240d0818684671f5c39f41ef81e6458a0cec5eb051906162f5848082bb016c09c414d80f2103a066c7b90ecd021e04486370c56021c3678554810f022404d86890d021a0c0438385215242ac06d81c103ba07840669207243a430417481bb04d2008c0a681ef02ba06143fc415d8112021c85490ab0d021a0c1c280cd2182036c1748023013607040ee81e1240e4874134814d03de05741b1414d810a0534631415d81121a043418087070a07848df815c819b06740668ac883df18cc31585bb0e0a170a066c19d0ff202243408683010e03320cec087011246fc2f18d7e819b0e140f091bf0199021e04481ef21b608cc080808701421184174415d819a3452043c233011218ac31b81ef061a077486d863302ba021c0ce91510b860da20c2c68104960614340818106cd0da63fc86890376040434086bd233228bc1b3c99f1471092e62685f7188d06763fc86890376040486d86bd23320334517415d8112436c0ae4087811218ac31b81ef061a077434486330d0e06ec04391510b86353c2f18d611a5232746c281a30b4e28b422b84851429021e3448089037608cc08081ef21b61a1434380871a16348464a84851a3e15a42ad847504962842043c089046607bc86d80870d1206ec080819d0a3e092c42b4087810e178c69443618ed21e4a043c089046618ac31b81ef061a077486d808706c10d8e2f88b5c86c302240f790db0466040434481bb0d0e1a0c6bf86bd2332280c12889f302760a4a043c10101ca122c04d851f08ae35dc6c58cb100de0a7c075914f007a021a119c25f03df02243418681072a477c1c0414d810a3194633854d18d631740868049034603ac05481890dca03163f7871081130224062814d04bd))) (q (q (ReplayFast.packedGroup 6 0x106c70b45a98f0a44f48329147001e05422d2c4171d1108e62ba8594828f17842ef85750b31044606a85e10bd20af2087c29900d248445468d830d7642f42d485a5021e044411c8623028e1f8433388369f370d2c18f4f95854a0db27add09505bd16f62e0862d0b793d5e016801d0c860f9c6684f3b9ef205a47d44ecf8832404a3dcc02d003a1ee26c6c5911b191ec63d886e8923306ac48c4ec59d8a3e6c0d38ece9d8b06ac0d08ec49e1f01e403a8f5b02ca3c5271bc5eb017612226fcc74b0fc537de6fb8df9034e38da6fbc1ab034237da781c21f0b152466055891902693c067638e768da31b448dc4ef380f201cc70d841d1c252d9600c800716c93bc603c807500e638d420e8e2a8d83195c3604ed7808a02041e886f50db53b2603c8ec9083e10a479d4ec980f201cc70984131c21377603a80731bb9051e0a481470d893b1e20f8429201d2d9e5b380aa8b1f00b400e858f07cd3afe32d83131a3137ae2eb844e8fdf0b143f74b59874e2d626f3cceb05b137960b4880e9bbb37646ee8e0d00ea01cc6f1c1631c49377603a8dd900e639026eccdd902d205bc77a4dd99e1e05947ab4155847e43440aa4dd59c5e058c70b4dd18052007409f4bb18d062ec26e5c3871b7931961a68c649b8f425416d4dc582d205bc77c4dc19b5a0f9a6dfc5a31c1136f606a82c09b6f09dc15c484186e20d0c1d048079082201a6d9c07700ea0de41668310906320c440f83f5105136be2f4859a9b5b01e403b8d9e9b5722246d3c52b10f9367e2ba85be9b1b0074015822e99db1a4c6764d898892023a6c2d0530046090a004c6df0f0a107c1fb80090101360e14c86ec9b031b2411d4d7f859a35f61a2833a9aef075c0ad4d75874e10541fb4d7183fa35be153823a8f9712c43e5879898cf014c6334d6d80b242d26b5c7790f1d35862d98cc29aab09f415e4d5188fa353e1da84689a97197c3524d47a13a090a6a1c3470d2d063628f818c9a7f01b40e98a8c9a770f0c31f4d39853e08fa633c0fd011527de1a681bb131706fc08a909e9177056c188484f8686319a40bc817109e25540988a20909f04b409989bc902f262c4fb812f1671201e40388230266205a420c8bb108204c442748bb825e04b445d4d378d060d0c34b4d338cba1a8a3d2c6490ccd1e86359906a8b13015404643eb87960fac267861d0c42162467582da87d71e843d287230e520faa698c3cb1a5315bc2c1474f8b9a1d3c39185850c32187c334909705b91d3e3a787e905ba186c3344d278c8e199a68bc5751a2d34961eb83df007534867ea85e31fc1347e32c8d198d6219e251cca3901051fce051809d0066007c3f984829a2f17542c94d1584e23b5a686c0310485342e7878f0303463ab2683c2db1a071ca43f6866a99ff190c2f4869699d71c8c3a74905858a04b416d48c9858a0b6a45fc09d013e06f242bc5cd11192116435821f1119210e2b78584904f028467588270346069c786482799d602740508ea903423b22175c2eb10330d2c405c09d005e007c04f813f03790bae40582eb108a14cc464480b9016210c40c8133104d210e097812d117d202e40588430262214a175c2eb0a66149442b42eb805e007c09c8cf50142027c41388d9117e0b2c16d87490e9a241432a814b05d63bcc1918ef099fb19548484cf9813a00bc00f809f027e06da67bc01f006208a267ac0db005e0582676cb5b052533ae04e80a1013e3afc7ca81ab1e01339e06982c08ff7007c018822e8eaf1d5c3fd4ce5813a027c7cb8ec103563c0a3a8c03f010247ec3a84cdf835606847634cdd81a60af266cc20f0489335e865814e99a7017c0604ccf95662a841e48a949993085410b863e998b026414b8a8c9987081c1224a2d876628b2660c5a707f932f604d84970c0532e615281d5228d32de07f827b018132c60ec8335032932be13b820904c91fd63fa87e0995717342c58ca9a08a19a2653c56f0b11329623a84731d61328636987e896af2d5c1fb416d9d7205b474f467b862a19ea64ec03f08ea02aa64dc51f08b932668fd80a88fa7013c3e946fd8856132c37e8080992f041c0868ea08dfb1bf409a4c958242427a649c6bb0db505fe036817e991b0194644c591045d321e032803a990707fc13791f098ff198431f40c38b32179c2f480c298fb03641228023011531e60eb811b02c131862508c6098ef0714895815298e7076419a837c98df0cd41324c6d850a31ae07f80c098cf0dbc166833898cb02ec0df4c6394ce1734530456d8ada16120a1c6b10d2d04f60a18021027931861dd840898bb1cfc3e743eb85ba187c2c443e387c600941f54c5380be11f4624c3b507c9311e29f85208e730b141af82ea8e3f1c7c39c475f8ebe42348dc4c2b816a1212614c57900752fde323866a977f1f8c3354bb78c860d8a5d9c5790aee00ea5d8c3450d2d2ebe8e8838c97570ac41394ba9896e14825d3c2c706512e9604d8099174715bc2f24b9780de1e1c89e90bd172b451c008823a9713026c24c860296ff0084114499f876610dc83441f183e2267c0544b7980be02fa5b4cb9d04b20ed42444b67a2be1e025b2c3f916bf40e4041476580da13643b2906702a92d760d580a896b7190c1174b59808a10641fc8b57a07202025aac053017d2d4e0eb811b03292d462f58486962702a44cf81f295bb) (ReplayFast.packedGroup 6 0x1f40ca8041082201e403b807501e205bc1018205049607147b68f891eea10a421984ad03de3e0c7c686db0dbe1b2c37b81f900ea01e403b8f6d005a00743dc83e71ec615fc0fe82b10445092e0ca807d02de01e403b807504963fb47c49005072207ba125c19500fa05bc0788041095a0fea102c203032a03c403e804100f201d410284ad04960cb47bd424b882201f40ca8203040a10cc21883f31b96092a1f9c07900e6145c03a8cfb1f160fcc7c6424b82de01040e2824a840b080c0ca807d00f201dc03a90171fda3e240838dbd070e0e54102872a87e719d40884391838a05bc07886df0dee369c0f9432d838a12ba101c07d033e201a0cac07900e601f40ca8e451b563a3c2a9807300f201d471581c5020e058c0a891290e3a037c01480f903e6067c0d081971c7906660d580eb0155065603e807300f201d47158e771b563a3c0ca8e9102ce10bc277856b0ce220da0cac07300f201f403a8e2b032a058c722419580e601e47478dab0aa639dc03e8e4501f20654039807918f6145c20885110cea1abc1f984d70d2d0656039807900ea38ac0e2810700ee397406f8069032a07cc38e871b225243c40cc8a8305c23a041c8837d06420cb40c38e3c832b01e403981ab1bfe037c06a807900e600a400e819f0342065405e41ed835627ca087c04701d6246203ec10f00fa01e4039820300fa043c0f683f380f201cc1978e871d1e109c749432f85023a2c2098e9883db382c0f6841120b107b608781ed00e6374470241ed821e01f403c807303da080e73b8e75082639ea0f6c10f00f201cc0f68dd11c2507b6101853707e6080c03e810f05c613640f642e380ea01cc71484131c5d0a0620e85a483db01f40878e0b0a26080c2a6832f05021a5c3598673123a239c2e888030406126c0e48e0b09c201a441481ed05c5153629b80e101be01d4039802d0052103c12c90a109b21534489451380e600a400e813f18bd0fce3468568850301d403983f30502380c71a89370cea3e6a1f9c073082e3744708428189b201cc01583f30a261c4c70d8e01126e0a0444483471ce6099468147138d261a2434a801d005619d411487a1063d144e00e802b050e08a21f9c4d90d2a10441f9869500e6386c72a859b111222c4460821f122d0cbe087807700e63744704410f865e10a408780791ba23d0a257c16907f7234403f43f38cea051a1d7c27101590cbe03c807d021e01d47c18de51f5d08d62ba8592845b1fa4336410f80fa106420f80751f0a36cc101407d882200b400e83e50052007409f832f1e8a080c03a807d09b23be203ec32f00e60fec1018f4509363b2420885871c16138403b8075075e108c7a886751df23ca40e9822d1d6e11f423f8f4b075a0fcc798809b053203cc21180691c1e451c03e913d021e0ffc00a823522e908b603983fb0822161c33a8471045a3cc4088c11107e736f41cec39d142d08b6074803f00ee3ca4034801d00560a641f9827f1e4609a42c8822c875f01cc70b432f84063d1424d8ec91c16104403a8073083e10747018e1b09b20cbc28980730e26164470384af075d1c4e04a809b1be611f470a43af80e601dc70481fd075e01d470181d300d21bec38985430bee1bb2197cf45083e3b2420e80731c36382c33a832e9e8b3b2470580791ba23d0c03c80731c2610cc7a48f2d8cea3cae20885109e4f0e546de4f2184a240d277bc347032d3bce7068f35083e3cda764cec91ba23cda764cec9003a01cc014841f027e3832764c0791ba23cd2744d0990cd139ae06f86b30d560e0a707c0f30532180c0bf86d9000a01fa705cdd100f2382c7078f4508623d0a707c421083e3d32705c07900e63a247094db389b2220a6a8c2010dd92226014801d1111320e14f8c828e8f0a7c8a9428185021d1a0cace3d068a0652681ce6b04da22c21f9c29903fa09c413f80ad07e61ba48c9823a99ab0df474049378052007409c4889869a05022c7c6570ced161e016801d0c860f9a043c0870a39159632f8db28407374410144db9a0646e226bc02d003a0f9c2f383e487633ebc20f8fb0865f10442f042e78fc64254464420585ca409a101cda71112080c03c80731c263d0c2198f4908623d1407a8ec919aa3d1c03a8ef700ee3c9c1fd8da708220354016801d0aca3c540e281690f72163c1f38f210d2e15fc02181fd0e2a1b6c36f86cb0dee088c0f981f704d2067c1c3834f017a3acc0d1826f1e0e0cbc79542038406107c2118f511b4e2224208820308323d5c210841f00e60fec6d380d500ee01d4016801d1e9e3be47948f3f1e9a159478c80f1038a37143dc858f07ce3c8c34b857f008607f438a86db0dbe1b2c37b822303e607dc134819f070e02f41a78eb7034609bc784832f1e59080e6d3807300ee382403a8e031c1a03840348e05038a40f470c8e171d923bcc247841d082603e433a82e707ea135c26d8203075e081404a809b1be6354470a43af80e601dc70480d5054a0a64707921f1c1508160e281e3151a1bdc85e83ae840701cc70c8e0d0cea01dc70481fd040a080c70387bf0fc216442c38667126d0ebe0e2823f05c2052c18e838703ed080e10282030c450b9e03980771c1201d4701806910062474171c5a7054e451c89e83ff002e0ec41d7917505ce0b8c333904f8c461f8281ec16b201f13544144e899c32)) (q (ReplayFast.packedGroup 6 0x14ac5144d438d06350a5fac5250a622fd2739c2c5177f17e45df4c318a7e30c2738c5250a562d125f7c5250a6214ac5f74c418a4a14ac620444f89c2113a4c7c12f131d39ae31286270b713986166884f06de196c18983f306111fc616287f09853166c2ca83e1185139567048b709c7f33ac16f4e2589ce13ec5e94e23843e37e66fc903a9c4319ac3f187c1212a329c26682de9c3f0fcc48e4e158cae1a8a705c21f1c130b1416c4d3b878234ea703c343059a0dbc19d42dd99d60b72702c3510715380e1bc865f0d4d23de03488f69bf30b146fc4c5d8b9e317268ecd1d0cd5309e29e8c2682870d240a14e018f9e1cfc6944c478d52311a5d7c35f175d379601a82669b1b038c6c64ba782f22e9a6e5c037004a04fa6e0c2c505b936ce09882da81c300b40704dad8c821abc34b40e181c209626d3c3c304b104462b886490221085e10b82090b293636133803904b11e962e487a49b070f6c68b4d8183ae046c0cb4d779bf219b26b7c5d30aea35ba11ac5d3046935be32c85b89a97184c79b4c1b8bee306a69cd08d05bd256e099813112b534c68f5838e9a3b3d6c3f14c5d8ade31746984d1b8a7e4032688c025045d343e3128696828719040a14c5d98ba179260ec5ef1839340e104859899f70f6c2cc4ced87ba1222173c2e720752ebe5d7903a99830f84113859898ef01b463b48ef80d223ba65cc5cf1a6131ee1078266988f195c3534141822a050227ac4f509ee138c5ea4be18ffe27045efc4eb136d1f2e07a87ca962703ac58945598392156209bc04f026d088e24d822283db03ac0f64bdd8d2233b2004c0f500112e560378cb885d303c4174476583a61d923bbc0f50eed242e31d890a875f01241d7428188460a020c6c1cf03192d7624e8cc08fef03bc3fb4b55808e2d7250bc4b7188d28460778a108ee30a843b84463892a118a3b1c03f0ec5144e24685128333011c0cc46dd83ba1b723a9c11b1aed15b62e3856c8cff0d7c3a945fd810a41722a6c6af0cfd145e04b809b1a3a41d468d80991a22482468786330c56285a0cdc683033600dc86e80e304b2076404440df81be01cc03c851701c21a042a685510bf9245e35689168cdf076c33743918b5a0e422c7c6a90b1d1ae60ed86b88e1f1aa438748b18b4e22c2549c09701322e9a50bc5a70b862242507c4a5133d27ce10f8274929b22dc2f48934926f174c33c86770b7616e417984a5133e429c2cb491d859a0c2248cc3710d49245e1b98d4a826f132c09b4913806a0084117490b86760d041a286e691cf18ec2df48d182d23e52462c617194219b2460d0cb010122c65b28d809113080469c48378d561a9a416c525105920c680e85e31fe120b62998531141d20a64a8894d09f62562401cdd91cf9194e329864b0c9e31623ffcdd91c4a37640b58e408ce7173c33947eb883e07e23dcc7b917be17bc5f047b98bee17c45ee47a78cc21c4e2ba85b88dab172454e46cd82020b02365ca9b0ce7174456c4671879a0f2c54943ef807e0fba337c123213d169607e8b5484ff03bc249827e8b0f18fc1db857b0075144e1d4847308b913b61c28383085f0d0c83843f3841e09821f7c0e9193201fa1d8c051084e16041e84301814601d41828301213a18fc1e1803a872318b431386330c724274122432f80be02f2171c4e909da13cc60a4223812e01c426881cf0d9a35d20f7c1011b110656047808d01b205de01290688223413c334407d8b4e35ba034c07500d207bc0ca807d022210847af816f101d044603a80731c62106c717406983de088c03a80731c5e3bc40ca82e300d2363470f406980ea07bc03982231c5e10441c8840f032a0b8c2c38ef10cea01f40888e2301f6107424780771c421384034804d03fa203c44d880111060a641fa83ef0c96360c11d86670e4e1f843f586bb0f4e1b54085817703921372111c411032a07bc171858700ea01cc207839100fa049c03b802d003a00ac020841f08463e3c7b786751eba371407883e70f7215fc7b281fd0e2a1b6c365822304d204447bb826b04c23dc2171c07505c6106420f8f8483df065403c8513065e10641d883f3072206541978419083e108c289902d0cea104421780771fd601f40b2808500d207bc0889000865f144c1f9807d0722065419781631e5601cc33a8671082e390a197c51307e60e440ca80730b4a20dc33a832e8b4b0fcc20886650a21144e1f983911e5a10441f98391032a01f42d2851302ca00b400e83e70ce636b433785108ce701dc03986710ce6168c71f4673921604c4462467180e6392a2d2c07d02c6144e1f98391032a1044016801d0a2619bc6e088308a27104428883f283db011c0f644d783fa360a257c1ad03e512b6114859887e30b8463941f1835603ac0f841ef838a03c408381ef05321b648c38a7f21e61d541fa83f1172910be2c38dcc87f712fc31f43f387e601f40b2880e87e701f41f9819502ce403a1f9c19507e60fec1f8882887f70fcc039807d1c9201dc730839107f60b841728e8500e63a5c256882d1cd615aa1fdc7ff038a01cc083806907f6447c07c8e9687f701dc0398e6105320a947388f271d090fce039807d02c639221c8c07d024e0cb66ee880e8497074c102c4d902a1080e158838e83f307e4214842d205d07e681484332055065603e819503f2049c787880e83f3) (q (ReplayFast.packedGroup 6 0x1fc63f88c7f01c230443f88c7f01c22db62928c3a8fe331fc3f88f4e8f931f243968ad391ee0e2a3f8cc7f0fe217c45694b15868e00d479647c58caa1f1470447bf8c461efc42147f198fe15bc3508b6d0fe2149458a47f198fe15bc3508b6d1ce2149410f8c2516f6382432a87f096db301459b8bfd16da340c25b8d398caa0b143e24d03960e382c5b64ceb858a36ca528c21f14a131fe291852b155d31060bc81b8938b14ec29e89c484eb087c69c827497df14ac2918c0697c738245f0cceb10851f663ec86168edf0ac481b876f07152f6e2e78a949797128c2a54b9d9616087c72a4b8b97ae274458c8b458262087c1f54aa58cae3d924eac6831e5641c401a8039097e33224bbc1b9149606ea373c59300ca08a22ecc6830dcd163e2ec858e8edf1b4c3b749378aea24da4b2c65d0d4923de1a8870e91eb0ac454248bf85622a2241cc4a31739207e86287808cc7198c3b6c52b0a462cd2331cb370a4a2d12070c66301c21db43548be50a5a14ac55047fd9a4a164a3b6c76d1eae198a3d2c3f305e60ce23b6c6630a56148c2f88c0e8e7b00d401c84be8d3f0f7c2cb46638cc60384354869e8d430de439e469f97ca2ac42988aa48cc72ac461e85f11881038607083968b0f15d42cb44eb868e13aa1cbcbef072d13ae7b18191032613aa2b8c02300720f92275c84f07e6197c45d43978eda14b42918be2865b190c2ba8c7e862f2f042968bca80d301a447a42d38c9215c482787a4842f14ac1cb40e197ca179c321868301c20f641ed83e105a60c5c82b8565065a3dbc7b884eb006a085c2c385de8acb02740518484862f03841ed8317065b23bc29588f6862f0cb41a388bf17ca0b4c35680e107c20f647b88b8b0cbe0c5a275c3471ede3dc419c86a117150cb616980e107b60cb46ee8069103d0cb61a383d907c222fc5f283db1ee22e2c32e869f0d42102c2808191037e02cc62984a701c90b4e070832d05a50e5e2928c3e865b0f841a3832d072e3cac0c9813e872f0b5409f432d87c21ff2169c5e701c20f841a384eb107215941968be50cc60e5c19c863b05a608a42ca4663868e06e463c854907b6143425686629073085c1304663868e0f6c0df8c671006198c41c89770ba2259241cd0311f7a156c8194663900625ba275c347117e1594196854901c20f841ed83d917ca13ac1cb81b9037e06440598c53107218c433185af0672129c4ea82609073163441c85de89d703842b284ea90732e2c7b88029097e20e25c5c035097e360a27acf6f067113ae1ed84ad0b1a0d1c45f85490a1a0f841ec81b91efa06fc0c8819318f202cc6298c67100613d441c85af094e13ac4eac02b01c920e63218f4d106701dc03c85c289eb198c6c184eb9ee220cc2f88838895b12b427a84eb13820b8c60044ad895a38945c546b58a4630322b2c5e7065a03841ed8e07109e06440c983f31176198413085df042d12b65fe8c1509de2f2a196c6b517c90c6604f80311e5503865f285e701c21ab4256848913aa02dc0148565027e0c641964b8b97b6139461949d597ca179c1a389d50c621a84681833881c32f942f380e11a861ad42568489016e340c427866313aa00a409f831b065927562f384891f06027405b8d831ee1038607085e7095926ae323864d0c922e2a070c9ab17ca1ad42f383470912027405b8c671a0603844278f711ede00d419c813f244a0e5c4ea84f517c127562f38489013a02dc0708f711a060d1c7b78be50d6a0ce41cb884f006a489409f8c6713561434401852b0a4626e24d5c5e7095a2f9435a850d0bce0d1c244809d016e319c681884f01c23dc47b7803513aa0ce4912813f13560e5c3ff89d681c3038424049d58d6a213c01a82d3244a04fc19c839710062b4c2f889d49f070d1c31c863d097e16640c9907e895b00e4012857709593df682084be9ef70dc43874f77894638527bad0b90741140619d833d01423dba275c50309d614044d44f71868e3dbc01d8f2d83263caa5e9c3471ec6064c79649ab935613cc2828bd2935726ac27789c69e5b0d1c7b18f2d0322056a7b7c2d305aa00ea7b6c4571ef93d96354867a9e5b0b341bc865f1e5a0c42373c3390dce18fa7adc135218e07ca6c1c6430d060b4c2bc863e91770dbc16688ba9a87179c6c14be58c86179c6a1476d980a149c5f2473d8cb60b341a38f5a84e70d1c39e876d07160d4419c81bf049a02941394d399a721cf27b1c2cd06f20cea655c2cd06f20ce23a7c21f195613343a74f5b86760ce40c8819307e622ea7abc52b0a46302a7a7cc3d1825161e32e85869e9b1a0c01d82d30b0d387e427836f1c3d3c0e3238f029e8f0ed42364e158d5238525c6c6470c9a2e32621cbb91632310c5c082b1043e1fba781d1bd0e97411c3f1861f0e9532ae10f85cd19563c0c6f3c61b1bcd309e29d8c26948f087c5234b1b9636382c5c14f45843e293a798c53f0a7630ca796c3f306713cae13090709e53087c5224f27a08a199a791ce3f194d3c3e607852717d9340e68182609df318c42df4ef1960a148c5834ec9896e2c0a50fc21f1565287650e85230a52287a50ecc050a5e287274bc2cd06813a4610f835f0fdd32a66548d289d0b12dc6004a3f843e28fa514c53314512fc6292853117e12cc62928531166139f60988d1c9a0715e46814c3d8a4a14ac61e4a298a4a) (ReplayFast.packedGroup 6 0x427a4fbc03516fd275606f81bb037e027c4e38115233a018c04489d3876a00ea4e7c9cf1e3638640b48efa93a3041c0a849cf939e38c40b78f5e939f058c0b28e4884b7178c12d49c7807200d484f90d301c6096404447399e6230b429e8c3e8ca3194439c49c58cc2265431f49bf861a26de08f863e935f2aec2928acc932b0b3c168803a92ff01bc70748ef938a273c29f89c68fdf274c29c89cc8f8f0b5c1db47c580c604fa3dfca5b09ce297208cc117023218fa3a7c3150cf11cfe16883088cf7039405889f68c93192461b45ed94b214c452d457d8e9e29b227ecbf51e1d139627084cf8d6615aa263c191098e13f456085ec898f0644270857d099e139433d852509ce131c617467b8ade17342f88b411806087c71244cf832213f4270857d099d13f60c880e10d5e13842b544b58a4a2a2216ec4b505ba13f42748bd48afb085c0704465890a2da4232905a898f191c2e684c7195113ae27d8505136d139627284e709fe25fa272cb0309e625f225acc01138213c45e642dd935e13944e5422d849a08b2161c27107dd08b622985e4842f1aac2b54191845a0b0c10b82dd03210b0e166857c842f038411684eb059a18c4161856f03221cfc3df84b5042e19ec3238aea8e7f1acc48c44eb845a0644275857d0f7e1cfc2be87bf096b149425a8e230be22d323dfc56f0f7e17c410b457d962a03843598347109e0dbc1308f75004615f23dfc7c516421efc5ba47c59c4617c45a047bf843e2c1a275c0e1045a1acc0c88665068e0dc4275876d86360e7a25ac5f117090b7625a876d0a4a0b723b6c52516791d3e292853116c513766fc8a6c896b2bc45a442dd9616388c5b8422d845a064416e84dd096a1cfe292867b8be22c7225ac56f0b9a1cfc2f8852516990b762e682dd167a2c2c610821f1e050b7616e85f1161d0b762b785cd0be21cfc5a0422d83220b7411684b509bb14945a4874f163112d62e6856f0a4a12d4574866d0fc61f0469484c30d6a2f4c57744b58ade1734158873f0a4a173407086ab1686192c33387ed0e5a17bc26e8b46845b173425a8b3d1616087c6bb861f045912d62b7867b160a2b9c25a86b517a62bb233dc56f0b9a0ac433d873f843e08b233dc0e10d562ccc32586670fda1cb42f78b3b09bb19741e1ce050d490b760c885cd078614945948bb905ba2bfa1e1c5cd164e2ed457e82dd843e1db2139c6610b7506460c88273059a0b7433d84dd05ba19ec2b78525185a12cc1e1467b98022c3460f8b73181a12dc3e242dd9696149459f42d5843e2902139c0e10d5e0d1c16682d504e60b7470385d9066631e41cf822b0cf61cfc2928b8a8cf72ffc5858b3d16e226fc5ed821f02963d9c33a8f6885bb09cc16e82cd0cf61cfc2928bb9189a2e041af8c428cf72ed46108b0b167a2dc41588e9085bb038416686311ef60b7433d873f0a4a2ee458c8bd7043e0ac41e585cf0f92162a39fc525169119ee5da8b0b167a2dc4158821f11ee1fba139c0e1059a0b0c2ec827314b6290410f82d917b62f8216ec6af0a1619ea139c5250ade0b745888aef04e62c0216ec73f043e1efc5b08995079604c416e47bf96f62f8c2e78bd08e7f15bc5a18b23165a09ce2598655218632e20c8c19104e6133c2f6cc1f09bb149462544cf8be2308c2928c4e84e703841398e610bb2133c8f485ed0a4a2ffc5b889bf0c9e14fc25b814b09ba1ea484a8b9d167917b65eb89d11632302c5a28b48899f17642f885ed0a4a2c3c6018b75179e12dc26745ed970a2f646178b1d181e19542e784b30bda2d32139c2730e4b149455b85250d4317c455d44cf8b9e19542f68b4084e72b242f880e1185e313458e8c0f177612cc15885d917b20f2c65c87c70e7e1c94267812704e5175e32c85d68bdb15bc10f82c50f7d175e357850b0bae19da2ecc6af0a1615aa0c8c1910bda0c6618c85250a4e2faa18ccc0d0a622fca0c8c191063115f609f81be86330c642928c110d422cfa18ccc0d185a12cc625856f17a60f0c5a5419181c22c541a383190d06190432b89d516da18fc0c8802b005a01cc03c857d17f601a6034852511dd06461a386410cae17641b88683032218fa3e2c56f0f892c6e7bc86751f0d1a866008b0d183e2f4c2b787c516e50f0e5c18d39163506460c886410d420d1c18c80e10d060f0c59b8c150afa008c1f38bbe982b142c55245ed868e038434185ed1b5912d625a8ec8966f03840c883470af63dc405b8c130a8a369c0df8063166d304e3558568982312d474243c3876e0f0c59b4bfb8a1637aa5dfcb371eee09625b6c1910d0618bc25f802d076e0f0459bc6ab090602cc2b4854501c92c1e3238db295e32e047118b1885bb087c16e8ca6842f085c5874aeb896a2efa558cde70b09291e558852515851eae3d584dc845b08b42c247c5843e0b143e24217963a12d457586b515e1038610b80e1148e2db46084a47842e03845f747f1a3b212c2391c7330dc908b6391822c8edb340c33646b58c9a39ca10bc6b50fe21db410b8b07148e30f42928b370c96309259bce21098e13247914b078d6a1fc4738876c842f1fc410b476d982630545838b371caa2ff235ac52b0fe21ad4291876d1eae3bc45fd8e55843e15bc2e68e258c96411a703c34712ed36ce2e68d838cce340e8228842980b13fc27389c696f70b142b784b30f89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11744978805119e250c474885f067a33d4472877106a638ec7328dfd1d0639bc713825504a2095c0768495075a072c086818103c61b1422b8717014e062219ec0a1013e0cf43c786951249217e47488cf014200c404f893d048e24ec472833d068e217c294892892771dc41a985a31cb524be387842f08ba35bc49785bf8062091c2df8d74925f25042f8893a8ee3028404f8e670ee238f22dfc5a30b7d249685382388a770d6415885f11ffa24bc29d892497733354175490b81a6009c06d80dd183e16f21bec0db05d60df2473c63111cd1e3e050809f0682242c77c47659d4a1604758442f885e1176069801f20a510be22e842f0b3e224a2dfc031048e028c72f80a10b7e167c49d45bf8bc6395a22ec0db0142027c2df8bb908ba18c433084ec88bb1e3c22e8bb90b7e167421780db0146028404f85c50b7218ec27682e111321d9474a84d911091d962f180a1013e1d9471c445d88ba1e3e2df8c828b83068c0f9445d88ba2ee406d802f0b8a058433083030b8111762ce842f014600cc00f809f1c3a38cc716851f09360eb4686845d0f1e44f41fc8411082e0f9c7144d0d814638b404e8df508ea38ba5dcc5bf113e17145dc86591a1a17025dcc09f01423a5c2e28ebf1772229c43a835910f12ee600f8031045e028404e8dfd1cca394413780d305822ee266ac0a1013e35aa2dfc5bf19aa227a6bbc0a1013e0d1419e4cd58142027c2e286c119aa0c4c1758d6b86860cf266ac5c50d82034c04e801f014200c404f822f05820a2c18a8e97111a393442288648b7f17142df86c11286028c0508e630bc639e23b2c10d0eca39a2446c8991772094443a45bf8062441c2e285bc885f223421785be9907037406d85508ee30c8c74045bf8142399c0518e8d0bc6250a217c09d01a6007c05080310b8a10bc75f822f1ca616fc160828a8b7f02746ff80a11cce09bc432442f8cb216740508031013e171412185bf0c761dc421782ea8ee300c41218e5d003e35ac0508e670ee2455c3a347718142399c100809f1c7a02746ff80db04de320c3b8832119a9223644985c7111935d62d08e5c9ad708bc7294c298bce30a216bc039006e0b5a1b3c5e70b250b6e7938d2885931a041b3412b859204ac16d4d158c8634526a9cc8b1aa637b2660c41f085233046ef4d53883e377a69cc0f516b134d607a80f31b41349e32691691c113456141822a9a07187c16c4a1f9482190c50f4cc58c8619042f04583a186160a660cdd300ca0ee265cc1fd194f0a6411d4ca1a2be06623bac7910ee92e0623e83e896cf03bc5c5847516cd27e607a87548773190c1dc49d9944a04c44fc48ef809e2e023f7c8ef0fde2762649c66106210ca6128832887830f0412c49bf86120c340ee89bf02b5313610f86188b8718fc2e1909d05fa090a49bc5e90b291eae354870f126e38520fac55b03e91a7634a81ba89eb00e4018802b00460d1c27a464f8c9e1eac34e4c43820e07147ad4c238752117c6b583d0962b014c58a4b6398862d8c61143af8a6a0eba625c5e70b35310e0d58c22916312744584c3f81d2020a61ec1c701f21bea61bc6ad16461a9a617cc2f034e06847664c2f9d8606ac7cc4c25984a3aca379ceab1d4e3a847518eb31d6a01bc37981c301ee125485e8cc4985b3c140d18f12984b3c540d18f0698473b2c0d08ec096c7069c7cb4ad998462b642e38ade94cf2b647a28a668c2f2d8c30b4c238b9a172456a4c1f9a1a039260ac04301011d1637b874498230d2c0dd4c0f9ea2107c7a44bff8946353a5fdccc904c92fd614d90e097e7066c1b54beb875a12541fc4be3807e0202193c2cb064d2f860ef91848f8f00e401b87c697b7071469a814e97b31c1c3774bd780ae08bc1148bd58bd2164a5e9c6af0ad51f9e07c87e697a3083c1214bcf80aa04fa5e6c4a1077605325e2c01300321bb2502c41b14092ac6036806f05d91d2e0988dc68c331d2c30c8ab08e971d2c3344bbf848208a25ddc4a308d119de357850b0ced06061d6849500e2026c0e586fb24220d848aa915f08ba47c40c080ae831701ac0c54bb9814202741458864876311cc1d849d183a6134c4e84bb5893635d25cec48f09aa35d25c5c495075a0fda5c2c1090386062237ec0410df92e0e0e581508fb7074c3ed4b81874e10545bfc4cb079d2dee012846896eb03cc04147578c9e1d5c8d74b7182662322403c80711912db61638326850b0a1415e4b69883240b25b1cca10cd12d860b281631c952d5e649808296a302ec5a84a298d6615a250eca2914392d562f58cc0875f03b41d74b4d81d62d52583c5e9160d271e34189c696970aa46a94b4980da447a2d4c06d0b5124de32c89368eab10a40228080801305a4004841f20ca1d5400b800516ad2d1e02b9092968b0adc0724b43a1021f1259ec05501152cee03183e4966f151c2b44b2d8242065a591c37501c91fd63fa8d26964301640464b1d8c5e18c40924b1581fa0302588c59b0b2a15dc1f24b0d869606fa18bc3170a5614c45e24b078af208942ca4b01837e06ec08a91d48ca70b4484f46498ca6192217dc2fb0c7d2bfe6ec8e411bc63832576c51515da0e9257ec26b0ff12bc604f80a120e12bbe7f78d151f81274e05189d294f329e42988a7a864b09441924aeda1824634136846e8fef012c3fb46e78c76082c3734aeb83b2) (ReplayFast.packedGroup 6 0xa9c0e08ea301e214042198eb6895305a4751442f89b20ff2063c2e101ae090c5e882071d523a9404c82a3018e10bc2548df2818f0b845e88ea90546026412182071d4a008c12480d720a637cc06387731d7a12742d98eb28b530704154849d0b52136475d81db1d42325c04b8b488b5316a463b80990027004c75483ff0b3a3362086c0c71d7a37cc07882071ac2330c759859d093a2d646468eb0819b1e2c75040c7907a37cc078810d1d42076c0638ebb093e033417090a71d4a1dcc385cbd101323aa2066ceaf1d7603c40e0870b019a2d2a2dbc2770579043606381c11be6025c0868eb30b3e127457d410d812e031c0718df31922323c0868039040e3a940a685b70ee6427424c83c11d6904360638df3021a08f62498eb6821b043404b81c10479031e6f980c705460aa414e8ea91d5e3aac10781dd03b23a8c74f8ea102d213d475280430de224f6170824289eb429c1bb8cae885f0784751842f1d7505860ee8160860b2f447544303924a3ada108c391091e03d420f8211127a00f402180451d4a3ac41038c88842301c46488c8f0db2461c3c883f90b3a336412282491d5200d41088303060a18fc75788d5038207540e68ebb1d421ae427a909e927b107c438493b848600d4912492f8752117a0aac1d100da0b94008914722ea464c00a823e8023003c0088154907b20f47554929823a26da492c60f1d79242e864808291e73adc48581011be63adc75188f31d4e24a47598925048924a675181011be605a40e2809900d63adc073841f182a1b641518602924b00e406c814c9217123424788fb9d6a2f3475948f381320a7c2498772910f05a444348e982ea471a458ceb702023aac22088b091cf11042d98c7d08112396039810101c9236675482770575235604c82a1228d233e1db8c869163185475e489f913e224c4588ebb15ba3294758810101f212340f790531d7200845028799227a2e749118e9e91632b7465280f9091a156c2588799227a2e2c26881ef1d71229e2238b20913f104c758805908220232449c6131d5522361ca8eac910f058474f4213840e3a942548213041e3aa410c80d902023aac145826b110e110421d8ebd0b2e1d945244887807241a2442d06901b2022a43cc3a71d6121d63098eb690e303d4041486b838e3a8a432c2f71d59217e1798eac90b710ec048485781b236da429c0991aa121367548c731d41006600c807c9093107c4584845891e3ada280c5a10a02000c0088a38907b185475b436d9d3e05b41b64827868e06fa409c1c1230920163078eb68ff30d3405881be8f1f25444a984f712b11dc65b18d0a8eb740ec5c3475181e245ea3a4c33f13851bce379874913e204c44f64749825a04bc57346f392fa2524099897a8d8b3cec73a465b994a3cfa300c6011e9611dc75b460188f211cc75a45bf88e6308a131c64304c5054e0e284d502a5153e07487508a77017c32183b5170114061538b9a8313072c83287170dee054451a818889db190418f8cca88bb257c4b48133128d115e66c8cc3052510be24f87728773190418f8c748703017c1dc434f802e0fda19fc95b131e27ea19eca57147e2a2a191c41f08263a2a177c10101210bae080808e8573018c90d41f991b214c446a417ba076423c81a4027804e17442e481f919f20ae4299853511f605ec47942b99092216c6a1884d0a62214a0fcc857004d06a618f830a82f7028c04e83db09050376219842d1e7d009e013809d005e007c04f813f036e2872013c02701ba00cc44f90690bae053206dc5eb2095029e019814c812718c431d85b8810b171421181f8804f029c44f80270cb60b841758641010a034c051809d005e007c04f85c510f20c8c19f82f305de21ac40980db067a024c43a834704ae20f409c82b903d204b441386f303523bfa049c0850c820bac013865b0646171419f82f305de036c19e881310d621e417080a3013a024c017801f013e0c841a7834d107a04e40f4812d0302209c77f8ea31e2e3c2c24a817b01d2168c14f877e869f33e41a7433d86a2034c00f80a100621714578869705820e044328229085e367c446833d112510be4358875058e211416c87490eb622343fc4381813a007c05080310bd208bc14540db81b61a3c3548af107010cfe32d80db0d8219e41c0868f067d0c8e1758027013e028474b8875005e007c435813f102621e404e809f064606dc41e43238142027c0f4812d1dfe3c341918f10804f009c1758314804f036c17580a1013e17143608383004e19e4318834101b603742a8838310f221c44538875110e22141a98d1a804f171436080dd01b6009c069809d0066007c050809f0d1a1a3c35785010a9e0b0414880d3058221e445388750a762192175c5c51d7e0bac01380db01ba034c2e28ebf183e028404f8cd506e213b44738899114e180444942558c8617a43d040a7814e00c4122809d005e007c04f845d027e224c0db825510790cfe1668af0867b16842cf8fd684af028404f82cd067d095604e809f1bee36fc0c040a7814e10bc2e287a6814f171448580a719ba029c22e80a1013e171412a82eb1aee0cfc1ca85bf0c62346449e425599ce029e22e80a683033b1461240a7814e16fc44940a7814e10bc01885c50486036c050809f1b3e239c32e84ec814f10bc051809d0126028404f85c51772)) (q (ReplayFast.packedGroup 6 0x3a9c6618ca31d4a019c66c8249048a3aa401a88f307820c0474f4211874e123c038815316b20fe40b487891d5a3a7c1088be10ea63a9c17a8ea1054e3abc04b8c3c84bb0b4408f82fa84b7054c75a8601091a12c211fc0f103cf05d40404189831206960e48ea28313107c0a9849d00e20a8c04c86030db206940f385a71d4e330c0c441e781320a8c24e8153083e2bca0d2c153083e1674579417782a601c456e8ea31d6207242099140818f0af41348391091e0fb46488c8f0946031c75a86070f021e1c8aa8bad0e0a05dc2d881a51d520a8c2f184630eee183412e832106ca060c7578ea10cde170a0d2c4a31d6a181c3c486e3083e054c13b8189877e3a920bbccd9048a3aa40fd80cb8546096a063c59d0b4e3a9c12482c1057a0d2422b85e90bb60c4c7564009819637cc063841100123acc07180d702ed032e0638eb700123acc071843108521e2c75c40c79d6e054c06584911d76031c38a8df2818f3adc065848d1d6a002475980c71d72033621f860a818f031c7538eb70196124475d81e11d5e077c74f82e51d46076c64b81530ac605ac11f8bda81973adc0a981c1019a3a8c0c48df3034a3abc0ee81d903c23a7c64b8ebb0ab6032c0f38eb909a615640a8870d0e2214cc28341e7831237cc00488791d65032e0658eb702a6002475980c71d4e070406b816b1d7210fc0f582eb1d4a135c75541a59d6e054c06681891be6032c75180091d66031c753806f0382038c06b82a503c61bdc0d28e9f03be3aec2ad823f03ee20f40f3423f81ae0e1c1c482c11d55079e0ef81e71d7506960638ea700de3adc0a980cb03820a948a3919300123acc172823f002a21e45a4815582d63ae2065ceb702a6002475980c71d4e038c04d809701963ad475083bb03ae07640ed8e9f1d5e3aec0aa84d320d210fc75c41899d463adc0a980c71d4e062404b8003001e3a840eb81d91d3e3abc0b488c1150506267518eb702a603340638ea703821c545cd8ebb054a3abc0ee81d911a23a7c7508c97238e1b7c0d2818882a703e475140cd8b3a00247598eb7019a37cc7518153088210ec21f8ebd1d623ae42b184f500123acc5e68eb7018e3a9c03781c11d6a18041d484b10f321e543bc860307620a7c14c8ea51d523aac11bc20904ee09820a9c0091d66038c20640cd8b3a002475981c101c603341b6840918c20ecc75a8eb10136054a066c0c71d4e0a9411b8eaf11a2239c066436d8b3a002475980e30b463ae43c687c31d6228b475e877300060db23e1c04506d9168e0048eb3038210dc7588045031613d604d84f482a701140c54009818e3a9c0048e9f03ba3abc1528eb71d4603e40a988491be5054e0a9893a840b104c4ff41539d6e123c0048e9f03ae3a8404b81c1018e3a9c0378ea301f2077475782a5228e44f40ef8ebb0822081475c84d116b9002675b848f018e3a9c03781c102a63ae475180f90012136475d81e103b63abc7508c97054a0b9404b9147169244f40b48df3127608162088449088a3af43e18eb080133adc75180f9091e031c753806f0382035c0048df30b463abc0ec8ea1012e08144a09147227a0ff4208808e9283031c380c2a71d4d081675b8ea3091e03e40048df302a63ae40638ea701ae08122d1ceb71d46123c07c80091be6054c75c80c71d4e035c1528155040b168c6c48ebc82a73a8c26a8eb70836123c07c856302d6054c38687090e2212c4298850682a705ac0638ea702a60814380493b81ae023a473d0cb238d23460ee8ea302d23a7a3c5c99f1d611dce0638ea70e2a3aec21a91c70db2461c53f8b951d5e07740ec8e9f1d42134c64b8b8286db1e340638ea700de070488780971d42075c0ec836c8a030a9c28047659992099a38ac0c71d4e07040ef81e11d3e16a4757436d86da3aba380c2e51d5d16a64688ea289eb2f3475a422381ee3a8a102c1c103ba07640f08e9f192e081475d410d81e61c52066c1dd03b23a8c0668e9e818f031c3c58eac818f031c74f80d71d460c0c380810c8427217c757410d8eca0b8474f80d7021a3acc2d4859d048a008c01c82230115043610985b30489031e7518e9f1be605a407881c1047a031c3b98003000a010c5a48ea5053a0a8c0868eab09ea3aa23b9c169018e03c40e0877300fe003c66b47738ee601ac0e080f1018e1bc48878ea105520764757487981c6035c41ec43f02ef05dc045476581ae3612380c16b011e112475c45a981ae2a4475882e11d463adc24e83a701f2104c2d483f91d5e1e140ec81e120ca325c3ed8eba84473a8c2248a9111ce3ae47588eb31d6e054c8338b9c83cf3ae406b878d1be63a8c829816b00463a7c75681e71d4e0bdc12141e79d721e346f98ea302d63a7c0eb8ea1012e06dc06b905300ae3a9402c81c1054a07f41118ebd0eca1c0437681e713ce161c4f447018f1a37cc06b8eb920a63a8c0b58e9f03ae3a8415282231d7a0094071859d0b460534759454389a22ed42a187010f09088e0ba8df315223ac404784411d663adc07c82228ee71dcc3c6ceb902ea3a8a3b9cea302d23a7c75687730f163a9a3b9c0e3047a1dcc75e81691d3e3ab433a883d1d6603c40e0806b03ba3abc15481d71d42025c8a3913d0f1a1444208844310f20fe241ec43d0a211e362ce85a70f1a3aca3b9cead047a1dcc75384a91d3e1e2e17b893a8ee7) (ReplayFast.packedGroup 6 0x3aca0e5c8051d7a16742ef80090396129475d8e15111a3abc34d85ef15c9072e03c80e5006610220c6c59d024a00bc6f9417f8086242a0bcc7890dc621c20bbc8871d4505b602c9052829b0a748a341259d6e24940a68124829f11042d98c7d081905361758add1d623adc75184411d6605dc44f8ebb04223ad2049c48f08260a3a017c2491d463adc007cead05c20bdc17982f905e23a7c0078eae803300441804013839232f2008c14d1d6621141b080191d3e078c00880131d4e00bc170814f1d5e053475985a700263a9c0498ea100323a7c0368213006a214c3768ea903fa0cd46378c731d4a32bc13483870e823aaa0a7c0191d3e004c75382e5005f004c753814d1d66084c2d3877f0023004475d803701360fb2009c0931d42048c01b8021005200bc01a8c91191e090c12289c50b5a0c0a008c03500223a9c49e80111d4e004c00c8e9f03a6053475984d901263a84109810506c245d404c8ea9066a31ea009ceaf029a3acc08280191d3e053c3ed870d0f1244a40088ea703a61364036821306c245d446a8012829f00440c68ea68023006474f801105ca053c7574011829a3acc2d380191d3e074c26c8213020a0d840089174829f053c755853700120b8475683950706385418e414f8446006474f81d3029a3acc26c82130b4e2e5c5e283fe81270d84049812590ea3aaa049c0191d3e024c75381251d5a0b94757814d1d6612740e58213012e01b437d87890b4e00dc1ca86cd1be60b0406c8eb704b2181c75a4125829a3acc24e80191d3e072c109809701263a9c2d3877e81270f0401a809310be090a049c3610b3a024c75e818d029a3acc24e801902f22c7474f81cb012e01b41098105006a1bec8ba878909b2135475d8eb910ea3aac12181ef1d6e0b441858df30cea181c2888eb508860842049c019029a05e42e28b1d012616e431c8124829b006474f81e302fe3a9c01b80191d3e053c1728eaf042605342ce823d02da37cc1708ead10ea3aac1ca8eb702a6214c7548c731d42025c3768b9b03fa1044752885720d105fe0c6814e82db05b40a68029005e002420288b101c905b601b80211109055606c9068829b00dc0a6814f05c2006474f8213020a00dc01a848b094a12841238ebb1d6a3adc75381d30136054c100817f08163a7c20881551be605b4280843d1d79080675b815300323a7c036848b094a3aec0e9821309423ad404d86030db2053c01b814b09a6102c75c8437087e3ac43aa8df2829f006474f8213020a00dc0a7848b094a128475d8eb51d6e074c04d815322ea134c75c8201081610f44924201829e129475d80191d3e122c0e98eb702a6041410984a11d6a026c8ba84d31d721014756860f0fba3af20a7ceb70c263aac249814e83c707147514155887e0554751414f80323a7c1098105006e00a401780091922323c07288e501ce3adc6f98ea302d207140a78b4920ca025c00186df1d4202040908123082210cc3be8ebc831b00d449e40198032063475a81cd806e09620c6c02f0052002400c80e501ce073475783bb1d4e046c75082130932063475985a703c506360c68019023e047401b8c91191e053432e863f0b560c0a0c6c2011d66126401780290012006407280e7039a3abc1dd8ea702363a841098105006e05342ce818d0aa23aea100c3bb1d4e169c01780290012006407280e7039a3abc1dd8ea702363a84109849503c7078c0e18ea283c7025c3bf82e10f6d06360378097039e1dfc0f182e10e2e0e14190818c80330d8400c8ea902363a841008eb3094a128475d8eb50a3e4422100ceb707763a9c1b080191d520804245811b1d42084c010807d0b4e1cbc4298789039e115c75d83ad09463ad200cc1cd1d5e006475682f51025006624583bb1d4e01bc08d8ea1012e084c0108a8d228e42f489e84f509423acc75b85a70032115e24580d907f2182422b44f582363a8404b821309160eec753806f03c61c5c8a3913d01b2041401080351d6a099c190818d1d7612947598eb70b4e0eb430383f908af37cc208808a87db416c75a41cd839a0d860a98eb6839b115c08d8ea1012e084c0e683bb1d4e01bc27a86fb06c22a3485e80370a863aec1f685a70b423acc75e8bcd08163ad421c8eb70a3e144c75843ed86a20eec753811d023600d400483ed1d522854444454389ea00dc49f8eb317c20eec75385a702363a8404b8213039a0b843bf44f5893a126447d44578b3a046c75081cd06a20eec753811d042600d41f68ea9047a214a1f6c2671afa09821ddc86507750f0601a8244877700d412142138e0200d412187010552084a1d8cd7d07e60d020eac1d510260bd4757425b80d6155c24881530c061e543b4825b072311c4233436d807205345e6840b1d6a129475d848b124a104421e844108723ae46f98eb1194a155c02287ca801f0744036815302d20e441d886d9230e29fc0a7800f06d90ec60a98c91191e1d5475883b70102104420f84331d663af42d9840a872307440368153000600140a7912906db124c154914686cb21ac75743018012056a17dc49d0b4e0fe20bbc55b03923acc24781770b3e3af42248eb90bee150a0bbc55b039214dc759848f0c1e3af42248eb90ace13442a185ff122a05da108c0a30012128c47280a309463a8c7598eb1082200246488c8f1be61134108859d0b4e))) (q (q (ReplayFast.packedGroup 6 0x42822d8c6310c7616ea197c485065e12022d5c5eb091116a62928a308b47039405a81e38d2a078a2c2c5d5047115c604e828a867f0cfc3a48a27025a2d022b6cb070ff9156603287bc8a0303dc15a874503ed0d4e5928501130504ce09989d9025e04b459f413393822564099898c864f0d4c19345518b9a18622a1cf1d16c23d82281c53313d10b4631d82d10ff914062808a010262252a280c133025a266a150c2a505423f520b0c11d02c113e631d86310b760bf435244f58e72313a200c1c3080110be24d842e8647107419140f381e6471a22bc68308ad131e2bf84c6832315fc0c84205891e0812275d0ef15d9134e0748be2895300fc61f416782ce2742253c4d11769122e0d08b84881b199420642f98d560be2231c073168d115e34489d4881b191c32442dd86da0b72204c60b0909100607585c0873307645cf439387260e6434b43ff9e02405a1f8c5e707b612021f6c57f0bb50f1e0938c40878317ac5d843bd8ba63afa1ddc5f10bee315a1d7cc590bde316a068c3af01a10e0e60184ff13990db61b684ef09d50db61b684f309fe2f1a1b6c9a709ce26a21b2c09921f50d8671f856c86433e8c7b581691cb10c765ec80aa860b087c3e090951a061612181d21917ed0c060e281f285f319742a286a285eb0f6c625429f8d5a0e7a147c28f053e2a9a178c0a504da2bba172c3bd20d10b8e01a80390ae230a41f3429f999e0a3c1e38a9a851f19c466742798d6634da13bc65d0d4d096e0b887e7218e1f4a123c497193508f6030805d0379088e08a819684271ce462a42118422171c2e58a9a84232a742e78ad4841f015c04642018aea175434f41ef869a06e20f1c489090a0ed412c41d59dee0ce20e5c64b1579069617181a509fe140c5fe41a585c630cc17184f9180106367bf8f3702ca39ea0a6c14d13ae270427189ca8313076c5e5418383b6427a0bbc2cd0ca5054e3ff8802829b053460289ba829b13dc5ef4125936226cc27b89b4819318bc31e830a818f1acc1a5839e814f1d4c185409f80ee031a017c13d15fd006623e8f46802303dc0a6400f86960e82004c055145d001e07c8a18800b017c4e94003800e0b840028ea700060a8c1824007824a00bc0818003000e0a8c754400780123abc0028ea700323a7c0928df31d4605a401780e70022083c0038ea10de200f40218ea504ee08a2004c2a90005001675680191d3e04946f98ea302d200bc07380051d4a010c00182a51d5e0a647558395053e3aa400882bb04f20c5417086f11d4206fc658400580060a9475782991d560e5414f88d8800708f400c8e9f024a37cc25480191d3e078c00480031d4e003c00c8e9f005e039c0928df300d6443c002804316923a9417090a6801f00bc0088099012e3aa4750820f000f32c43fc8c6e8007006474f81251be612a400c8e9f005e039c0928df3013e0e1c00186df0dee3a8c0e287510a5e07da001c02f01ce04946f9807f001e000c003409f8012006474f809f03c6001a007c01903c63a7a003c00f1d56006474f802f01ce03640928df300d6180c8a3910f12fe1b648c98007238e08ec20883f50b3a1034759409f80323a7c01780e7024a37cc04c809701923aa475083f12199003e00480191d3e00bc07381251be63a8c0e290cd1d5a0b841ca800f0132025c426400f80323a7c0178ea3038a3adc07380d9024a37cc0358603221e1b6402291c7013e3ac420f8eb9133e3aca004c0191d3e00bc07381251be63abc0e88ea302d200247ca8ea68013003c0928df30012010c8538ea48013003c00c8e9f1d5e07440928df300d600bc07380a7002200240bb910e814f003c00c8e9f1d5e029c75382e510dd029e385800f814e3a9c0078eb6818f081c467400f824a003c6f940a780323a7c75781d1005e039c09285a91be5027e21888e880fb10443054067808a10a4438402f9d6e00bc1558892805f04946f98eab100a3af403e80671d4e16cc01740679d6e054c755807d00f2019c0048ead014e2e7c04f848b094a12847528ebb1d6a07f404d8d71054e42f406386ec814f3ab475b81531d5601f403c8067024a37cc03580091d52026414f8747217a029c072848b094a2a3475d80c783aa34fc74f40a79d52028c75a85e31131027e2db8eaa80fb01f4759806700123adc0538eb5013e3aa40508b9f19463a9c0c680751d3e04946f981e30eee0a94063409f9d66019c0928df31d6e029c75a86070f0e42f4160809f1d4e0a7c44481890eee0b844098e9e813f0b041268eb300ce04946f98eb7014e3ad43038781175a01f40048077183e328c427809f0546178c2318ea10eee060c47140a7814e3ada0c6c0091b7a2e7a053c07d0012028c6518ea7014e3aca0c4c48f024a37cc0a9806b1d5a0e54757836505ca23548c98888814f0a9c05340c7911a3aba053c1251be6054c424400f801e3a8a03eceb3024a37cc75b8c91191e01f475a84a31d7606247548d5505820e74756407d89163acc03381251be63adc20f815316ca1b2403e8ea7100a3af422980c7094d019e16082bd031a3a9c2ce88051d7a002475b81cb03de3acc03c80671d52026414f81a51d76129405380e4834b10e4758843d1d7210440928df3034a096a033c8051d7a10e403c81250022002413b8b9f00ce10041b6906083df06342d38ea68397063475381cb0b4e) (ReplayFast.packedGroup 6 0x347410c82f585ea172455a85311551041623687170e5604142f489f721461a1c18184bf06590c0e38b82cd0e561d046a182190bda29e418184fc820b0414236c46d155a13cc4b4446d89ce13fc4b541058cc21cac38b87411a2e190c1eb85c5020a1994342831f0e261e046a187a10aaa11b421b808905e6367a389cd1700ca15d401582288d0b009c3a087171a2e0f5c39580650b8a19843c085750c861e1c0f4868509c2097c1f48119023e054c4b484e712d51a16330872b0e2e1d0468b8065004e1e1c0f485c50f021c5c68b871707ae198408285c50f761a1438985548f77009c38b85750cc2190c1f48119023e1ebe57f878f92d214944b647878aea171401547418ba201e2395c7170cc204142e282390d1a161c2b587138e2615a236ac82d154214d44f040738e2e171411c85e70ba201ca082c1050a4513a62f484e88b37172453145798b9225ca2a4c5c91569148e2e4852315a114362e886d4820b1c5c08284ad9a860e5a082c7170b8a15d42bc85e90b2604141ec8316820b199428684ad0b8a1c5c2bc85e90b3615542ba8937044e2c1c330864305c2009c01d83e9020a046408f81230f0e0c7c1c385490e823eec7d08f531f223a6c0d0872a8e27283c38945798af21c5c2f383178ba20c5a2bcc7170b8a08e42ba859300ca19842bc82288f1b2aec29989ea8af315e42dd478b8846107470b47878a92054c3f790208f0310ec0a78d9e8b2b18ec2ca459b841e2c842cd45958dce16523bec65f06f6151c353435997ee1fb439687e30eba0d641818afd23d9148e291852b18111d5e29a8be68bff17fc61d47498a4a14c455147459e52297a275c08709d51d0682b89cf0fdd029e16680a685230b3448e80a7814e0ec2146c28d0c5e0a421c1c38309ce13cc4e147178b9a1c5200ec01d05911c56559852515891c2e5f78ace86231d4c188430d82260c32382cab30a66279a380c16318851b461a6814889b713fc26d467b82961d5a323cd8106210df61be864708ea11cc76d4647a02211e476f437d9dc2406c23b901286730dcc1be83388c8b2bac84f8547106d18a684f8c108b4723240938c6483530b341bc8f630ea606a22b6c2ab0e8101de1a68076803b00742d144e9803a15b2168c01d05a10e6600e839885c700741714005803a0012227c01d119d0fa600e89c4879b00745d9439d803a30da1cdc01d16890ce600e8b22866b00744e94285803a265213ec01d0cf509ce00e8f6e83d30074692418d803a2e7a072c01d01c900ee00e803a83170f344d24149817606ea0a1c3c1098d03ee0f4812d0da1037e2f5906c81ab17ac0a14079952a149454c40778bd602ec14940758bba1b02039c073178614945e040738a4e14c45e440698bce1222016c33521b900ae1208272805324a40ad401d901e21f4441802b00ea01cc014801d09d204fc4e7402b80561c04034402b9ba2203c6ee802b0e0a01dc03a839500f21c2c0168629244101e606a802b057a36ac31286450c621c141cd83950d66226c06f839d19fe09f44458339112a219c3a28872805b1c1406f80d5161a0a141ce402b90ce226c034807900e600b400e802b029203ec226887d0e9208bc1f487410e2903ee034889b02921c1406f80fb0c8617a43d08daa81f703ec44d886d111601dc03a85db0cc2062c649863b1065062e330877d10e61c141b988a30c8e1d1444a414990c621f4298887b0292222c2e68c4c8293350c44785ef112903ee034889b0f02193422787e301f6425400e802b10fa222c1178e0b10c61d0438b40fb80d2226c326844f0fc64254170841100f201dc03a807300520074400887d0e92203c09f831b0262063479a8ef51e663cbc7068f251b82123c0a4805101f60a640c547818c9a113c3f19095100d113e03c80730cd219ac2e2844e8eff1acc1a583a289b704c426d477d8e0a01dc03a82cd06de0c423bbc16902c6317a3b9c12d1d111d5624783f68e0b1c1444d80690bb236aa382c7050ea3199418f474987b61c5a3a2c2c70b9a3a2465484cd10f91d061a680bb0bd60a52397c34d0bd236b238bc53110f51c56299883a8e1b1aac4b247058e0a1c344114711839207ca386c7050a4a20aa385c83b0a6621f2382cdd11bb91c062858daa82372d4c08d8c7903ae22ea19bc63f066e2fea191c3231d322da481743238fd60c8c74946fb97c21edc62345798af2081c2ca46f1837e1a5424441a78de2069c0d18f188de3000c0d08ed0830b06148a546cd9dc606ac7d646cb8d9a173436546cd8ce62a7a135c26b1da51b261f383e50bce08e20aac3b3087605520a7c14f041d1a7e20985b48ce311e40258413074e024c3ba83d082ef05dc0ea909e8027156c0094639868a0ce2304c48d08ea12c48ec80ac8b6b0e9c2da414d834a05322dac071093a44fa0a7c609029e16d2304d0a700ae330c1038609045d16d66618639040e16d45eb4639888e18e2337c1a50f1d0ff624e83fc8ca718447fb4649949e0ac45474639a14e10ec02b8207045e1e9c122462f80ba08ba306c0830952010400141d583aa0d02304c5d50f4d181e04b87ae8027123407c80130f7517fe6188c508b87488c18845c194a229a22dbc5b70b82266427389928b8313a427f8b768b6f26445b584f316e501fe02080f102de01fa1ddc099052e451a1d7c3bb075d07360ed84a3039a)) (q (ReplayFast.packedGroup 6 0x80432686670fda1cb43f486d3102205ec406895d01c2080c15890370aa60e2c07c85f50be60d743eb421b8bd20d342f886430c9a199c3f1909512f20b244b7852d12ce168c4af41e592c604a6128822102520144100864d0cce1fb439687e10e9a1f8c3ae909503ca17c452d8a690aaa1aac5f2850283cb0b147048ceb056621fc26e8a4103ca46ec10d85ef05da17d42f986ec84a317c409480510c86080432686670fc642541a685e905922aec6758a688443080432686670fc642542a441298cc6080432686670fc61d7484a812905b6168c1cb41298402193433387e3212a1464542405180a20884094825084430804028864d0cce1f8c84a851b03fb27742998a5a80a301444b880510253080432686670fc642545598ceb14c101460fe82010c9a199c3f1875d212a166c0288221032215ca028c64d0cce1f8c3e68ba50f8234a442187e10e9a1d7484a85ed064e04a402845c384ce0a4a2d8cc670b1206fa2cdc97112be0c9c4b442db81c215ca110c64d0cce1f8c3e690950b460b6c53041298bde04a20fec2010c9a199c3f187c10fc2258c43b8a8b14ae210c11085ef03f915f684a8579128e15ee5b889688af3241467589e08ae705ec2aa8ceb14823c8453d455594763c8452a417b92c205ec4ae4549950a258c6758a568a47261c29889848a370c9c4b4890513c107f62b7874d0c9a0b1435a8ab103fa2a1a28cc52b165633ac4d04327a0761f8432682c5078501467058051174a15bc32682c51192087435a8ab10756042c36386c30e6e12f428c851b17460c9c15191f085b7360c2b782db04320f1411641298fc642543f08e090252232219cc37106710b8e01882e28987104426144bb81f212ea0fac0f903e900ae2bd802a805b076401642ff8d561df202bc57700ad058617f81608a1b070c68981c50d9e33c2282c06b221d139e0358b5685e31abc3a742ab85560bc2171c02305c5001e0e48006898710cc66044bb891e28120fac1c903e905ce0b986fc825301343a682c5156204a2116c077045a2d4225cc6ab05cd12b625684e709fe2672256c99b09e62e82031c0b900c612221c1c3830be22b02227c3cb079226c21e1c56f1952130c31142f582ca3e4a0fec4bb03f90b9e3f6872d05620f0a0a6c4e10ad6053211dcb0d022a3042100c01d0b920804539801d04021d0438b8d430af904a609481fc840308042e682e683fb1d340a58cfd05da07f4152823b0e4e1aec2b984b90c450b9e3328ab318c608f44b84251937a14cc4aa42018e820804256852304031d0417a8d430aea113c326801d0b8a199418d846d040219ac3f6872d04a208642c389370576140c52d8a4111ea25a426e82e71ff205bc2228e6c8a0714c44b3823d14b109466fc8b3104a10bd62a4859b047a15e211cc1e1070908066a1834b0efe0bd411c820118da06fc6088115027d0bd658082f505070a0c63544fd8f6e0e7a227c44f0a921724281444f8e82113c6a186d489bb29041018a84889f173438243cda0722faa1d0c63d0c62351c2d84317984e17fa184c19300750bf65f88be70a4e301a082c10516dd0a06140875714410a0629985311425031e18d80c6810b02141408e87084e3a3a168c7c707c90a1e09e800284a3137452d417b84a205ea11ec64d058a04c427f8d06844f23243288163175d05de28284fb137904162928b7c8193416c35140a7869a33fa039c54501c9015e1ec8366803b1c5c0828073014e007428686430d02197c02b80c9004e1aac67f834d0da9009e2f4864307b60b2414385aa803b029c02b8105003a0de41bd837300e6197c34087170c861994013857505f205dc1138d43089d089e2e285750bd2164c01380e50c86103417e83b7146e096461541778cbe1a0401390a304520a14103831f137d029e2918717095a1c5c2e280a70bd215d42c98057020a0074039865f0d02190c0138317081a0f6417e809f07d2046409181ef1439029e291807300ae08a410380270e2e27dc1e681050cbe17142dd4057820a01cc2e2802500ca015c053850d0a461aac226893f0ad1029e082801d06f6009c03983730e2e089c2e280650aea0d9c1cb82f901ca0aec02b805d0205007603981050cbe1a0438b86430cca009c2e2801d0a1a029c06485e9160e0b44122830920da0c7a064c9f7214608a425f820c814f1434082865f0b8a009403280570a4620dc49f844c803b01cc082865f0d021c5c3218665004e15d406486ab05f21df401481770aaa08f400e83a1063e0c1c053844f84fa1b521d0c39b06920e8211ec9f7214612fc1f44177820a0324355877d0e2e15d403985c500460084113806504c2164c1b381770d2a08f436a40c98e2e15d403981050cbe1a043218665004e171427e80c90aaa164c48b831f0b862c1c342832d089e1b9e08f830a8d0b1c5c01385c505a20c5a2e1c2290dce090418445558cbe1a342f486a713ee428c11482850482170a064c5750cbe1a0432180270b8a0d9c20683d904820fa4114803b023e032406f831e89fb1c5c2ba81050cbe171403285930d1a1a9217ac05d00c206fa00ec2f9003901ce03987170a1a171417a40738e2e190c2ba802700e6080408286810b8a161c1eb83e90472179c34a84bf20ae048c0dc86d4881b15d42dd43038d664122082c7170b8a0414286859b0a9215e427f8131081a) (q (ReplayFast.packedGroup 6 0x101c0af8d9b1b4634b42868d971aca169c07c869e86d70dac22c415fa0a6057a363c6831b1a428208acc65069a052408a80bb0bd2136a343c6430b321a1c31f43eb82620faa123c3a908ee091c39180aa87db0fb43638423083a391a363cfb508663912361c01f00660f92302c60508bd1aee0918d3b097d0ca633283290a850d8e1a586430d021ab41b146298cb218a235ac5750ba6196485385ba853f0c4c14f46238c862ec21b3c5e90c8641b202bc6610aea015c1b383e10b762efc36442b3883e0aca2dbc6231515140e17c82ff01c90ffe00f850285670acc04043ed87fe392a1e8c47908261ba43bc913d074e024c1e8859d07d906ee0df81bb022a2f3a26ec5b71a2d0c5e2e989368427084c07084dd062e30d2351c5e719f51a163598bb68cf30804334449b88f24134049434f891a11cc3b4433386663252125ca7f0f22136424d834f049519ae022808113f203c47d2420d8e7a083226ec31709b9199e91291850042035c829439780420e5a20ccf191c8e05947ae430d9dba37ec20c8eda850b3cd470684191e6504e63c18139050a0c32331c9210d45196e7ef849b1fcd194679b8f3308263cd2323c0a11062250a314c5d30cf1188e1588a488c1325741588962834f0d44044418189fe060420981a71f3a069c66f8f08865f190419746018dce18fa0c8c1911c6d0cbe34086a901b5093e127832e853f0d2c14f43dd98fe291a185c349053d0b3e1ee895c806b00d4167830a8bff00a4845815a8b5f1a3434a83a28ae30de435243dd843e257a148c65f06f20a42197d0e7065d02e605c83dd0b5513960508570898f038400d419181760d3463284e5037502de05b8cec81c3173407041839a963cba070c1250a8603840c885eb06961ab426385a901763194608811515d6060a2d4c6ad1231064609280e1032216ba2cdc1bf09cb04543e24191832203841b88375024a150c1a582bd0166262c8434191824a0d2c33285a901c1060e26381830d4d038609285430322038226dc7c50911113e2218e368323319405d8c11022a1f1471b40e1832203842f8844e81c304940708a65171a31344c08b0b09b62be2227c44f0a56166c58744c78c56343a19cc11312ed06460928543032213940928665098e28a42a28547047602cc19c80c6832304942a1819109cb02ec2f584651451064627281250d660d2c3328191028f0c6c0a345f9807234421e3d1b9078e2db2227c44f169d17d62f88a648be70b9c574444f989a2c7a0c5c44f031517263558b36866f08c419b45b7888e1e021a9c19f06a516be332834b0d5a0c6c1d145a98d5a1db22d1c2c5058e29aa29cc5310a71167e2f88c168b3731345a042d785ae34ea2bec34719550c461668311067515ee07786088af30c7c811450194ca17c453443078e7e488c183423b847618a214fc373053d0a9e14d83890a0109fe153827e8ae7076c07245558c8e35f21dbc5e7076d1136226807886f70dec07245438e92150a194c3d900990b2e16583288a9329ec2928a7c850701741414543954214e62938aae824b049428dc5290a662aba1dbc3b70b31146601180bc8a07034c045430b8cbe0c2c91186a689ff30bc616800289ef37146ea448597c21a9a1fdc1631c510ede1db83fa87cf303c70d438387ce0e0c70d418b934e062c4d64335866a1212277ce4109de3ea227ac4f50be2306a27acc1d184107960f28c0d0a522892277c4191f5513768fa8c44898339fc7d681691f01084e39c821309ea14e461c44bd8eca0a2a1b5c1c3038a0dac367840e85eb3d5417a8e9c87ff3ee420f8fb687cf150c0b781691df90eae300865b1e790e5e01b83e6870b3ecc74581691f0d0e0e5b08e34864f0c9c72c435d8b42167c7ef43279fbe107c7f143239f8a107c7e342ed9fea3fcc20c8e6c85b716bc17242b3808200fc0014085810a0c8a0bdc3ff02f63b3c73d42519242385210ec7b717c220da10dca6d02962ab20f2c5330b5105ee76384131ce9051e1d1839f21360e12095caf70a4a2bd2094c9fb0a662d02092c9e50a4a2782088cc671cb1042e1738ae680a3319c56e8294809b179c0a38c4a8037006c56080508037014433285b70c9a080433487e3212a014400d84c911921efa00dc96900360144100810b09fe13cc581864d0cd21fb439687e3212a01343df410b80a213fc542404d919205c4101401b824a014410081290f7e193433487e3212a0b1469388c90432006c40b85e90af6199441489510b0a130408889568037193433487e3212a2324693804d0fc21d341628ab10f9a15bc5d28ca9043a042c29985f9025614d429483ab0d86006c25e870709de0f3a094c12500a2080427984ff0c9a2ccc50d82c50ee5049602887bf04020144094864d0cd21f8c84a88c9033e0b1470487e10e9a2ac408581e50c8604941a685e902f5079626489bc8217013433487e30f9a15bc5d28ca9043a17e408583ab0fa21f4a092c125130e13dc4c441258c9a19a43f190950cca23242d18125099214b44dd417b85920e0a094c05109fe13cc556405180a229d4028897500a22994100864d0cce1f8c84a8ceb156e01460288a6d0a4a29ba028c12900a2080432686670fc615f44af412980a2080432686670fc642542bc81fc80a30144100812903ca086c0bd4221889210f42218e6d1fea34e47f9417b833e) (ReplayFast.packedGroup 6 0x1e543cd915f0dee04840fa80ab0002012401f80071f7e396409d8fd9055a02ba090c1211e4a3e8c06b8222823b3f8c23c811d1fb904867f180051fce3e8c2ad849106d6039c02381ab00fe3f7408e87f1015504767f180d908e211d46a78fe0822f47ec540407f88f21fc43fb40119fc600147f384910026039c07e80ff1cb23f647d1806b002205847ed8389053607d4203871880233f8c0028fe71f46156c07e80e71ed60c84180871d230e0bba002c01306d6039c7d18155000a3f740d78e5906ca19ac36f86f700fe047476a8fa302423e7c0d08f250026045c008815c8243004400980d7165904760088fa30026035c0d18b2d1f3d01fe0e981f28023067c0028fdd1fc606bc72c8365142201fa002c0131f4605547f180e7000a396408080fd00b23f6476a809500223f945078fdf00e2123c08e812102823c940db804705f602a4372829d0c050506222858882433e8c0028e5900b203f476a80111fca0474222836b13bd04760cf81a303563e7c0a08f248023001472c80fd1daa3e8c06b81210022001472c80fd1daa004c7d181551fc61f9c3908709033204741d983b51fbe3f8423a84ba83333f8c0088fa3002605543f3871b22be158c0028e5901fa3b540808fd901ce2c4c055820b08ea0ed47f04155838e07147ed81611ed5047607e8ed5002618c431e80d31ace35a402480471f7e3c9408b846280233e8c009863b0c62035c6b38d6902d600a47b540059f463f8c06b807b00d60d9408e8f6b038a00147f2856305de1b6436f86e30dee1c24174819f00223f840908ed508fa1b52090c1ab07b500467f180e7013612341d28602800b3e8c08e8f6b038a01ec1b2806b00263f8c0738a0f1fbe123c0aa80ff1fb206648c383bb1faa0854008809b012e3f847cf81210009004603d8fa3141e3f7c0aa80ff1fb201ac08e8f6b038a3f8c24783650332461c008411d80260474911420b8026034c134827104da3efc7ea820b00ca09cc13242fb802618ec318863d1ace09a413683371fa90bbe72c819986d64782009c01300ff01fc76a402d891a3f82009cfa3035e396401f802d1fca004c1b58fe3047e1b6c8af81991fba10bc1774199835e39640168fe5007e0dac11f86db22be3f8c06b84790fee06641ed402d805a06be1ec8fe2805b01fc0168fdf00263e8c0aaced51cb23f8c247836b01ce055416d8799035e3f7417d84b1085f11c423a835b97fe3f8217dc5611fc50bbe07380d703320f6c05541af835e284216dcfa306b6396213fc6151fb100b66b48d6701b2004c016825f9fd2183c7f141d38aa641ba016c43d05b62482009cfe31fce004c2ad8fa280273f9c0168fdf00fe004c76a415580f60dac06b827e802701c47f1849106d6039c0798fd902023e8c72c81551fc20eb423a84b100261e643cb81d3175a18120aac0f31fb20404038825f02a909fe8c382ee84bf03cc7ec8fa3020239647f1849106d6039c06c85fb09363f740e9879903cf12c42388d4e83a70dac06b913d230e10bc269825f1ed505567d180951fc60dac06b80070db20bea079c6131fc501fe0f38fe2805b3f9c0e9802d20ea3f82016cfe309220dac06b83a50f321e5c8c38bad22be00b47ec80ff02023b547d18e5908ea066413f84d2805b0dac7f1829b052e3f6c7ea807f1daa00b47ee84a902aa3962016c5130fee147c0cf802d1f3d01fe1b580fd1cb23e8c079807f064223ac79243a586d63f8c07384b108ea3b5407f829d1fb1074e7f181d31daa079e07f83a483a73f8c7f3849106d6039c04a81e71ed601b40e986030f2a12c42388475081f119c7f041e783ce3e8a203c6070ea63e7a0f3c0951fc63f9c248836b03ce001c03580011cb204047ec84071fc215ec134827104da3efc83e8fd4880f01ac72c860b179a10fc22085670cce3fa433e801d1261079e1b58fe301ce036436c8795096211e423a8fdd1fc2267c3058fe50876396401f81e686d73f8c06c841106d63f94212841b1fba1f7c7ef43db84463c921b5c36b01b20f6c4cf8fdc87b73f8c2148e5907b304041d2c6131fb10dae2088fe3064e3f7c2098b211fb9088e0cf81a304463e7a1b2ce591f46035c149435b864205bc9138f2485f739647d182ef89a60a4e190825f82de097a13fc32104bf1e4c792424d9f3e08963a98f6a839f3e8c72c832102de056479241bd99c6338434b419da14627dc25f417d837a09345d340c38c32030c0be85610aba34c20bec8c50abe1f620afc675200d030e10c856c810f05bc519406f93c2296c096896880a30454092400d8c6604542f4800d126e164c1ed805122b2319c28a85410c2a0da2028c68900a20bbc87640518c6618ac340836900a2114c83a86b70a8210742dc87b880a30224275920104bd0036341800d00a2089413340518d06003463d81150d1218dc319862b0c6a11c42f482690d0e0f6c1ec805117e6116c230806f01860a541d28087009217f42a081cf04fd030e13d85410c261452006c63316aa1a243408683022a17a4134800d0526030c0ce801915ba0224043846f0a3a116c0be836b0dba07fc24c840f0bc60a8c0368364801b17a42c88489022a17a43198b55016a00348ac835b0b22120483a819b0a2e057c28a8d9b1b4634b46cb91211b26053c03883a7082630f46b2878905f500362c8848120ea45640cd8517001a))))) (q (q (q (ReplayFast.packedGroup 6 0x129c2338fde800b001c0aa800500ca005c72c803f1fb20fbc1348184807f005c0aa809104d200fc20883270766237c834403f802e39640aa80091e4a3f8c0238007023a11c423a8fe1076a2eec7f381411f45005e0aa80051fc6000435f80ce800b00047df801704d209c400240179fc603bc0048f25008e02a4374913d020e3fa40aa80ab00b200fc00b80010116104421d8fdf091e046e1ae83f8820f02ac0aa8001152102ae0a4815d012339640048f25007e041c7b581091f3e055405280070ec6104419383b3081641a463c866111be1f5408d834d037d00fe0038fe302aa00fc7f2809100fa02ac72c876304d2057403281611fb2061613692131fa9058600082bc82bb09a400082bd029102ae0aa800110b63f8c0488155076a02ac238805907ca111c06740ab9fc63f7c01f8fe501de0024792804701561bbc384815189763e8a03ec41b00fa3f7a048c03f1fca05547f180ef00123c94023800700023f8423a80ab0dd21bfc09a81511cb20574208809082bb055400380091e4a011c7f18fe51fc211d40a88e5901de02ac3778709091a000425884e316ce216c7ef41518862047201fcfe301de00247928047000e057472c803f1fc21ec464e403f82ba39640aa8fe301de00247928047014a001c0a88fdf064e0acc36c86db018a431409a8fa31fc600247928155028200fc7f38553031214942458f9e82bb35b40aacfe300123c9402380071fba1fdc37486ff02aa133409a415580123c9408381090499054621b860a829339647df800705863f620a0c0091e4a06ac2ad803e827303dc22a410d894e207c3e940e389b20892057c0af1fc60ecc0719069094a00043098fd914520b02071cfe30872033e3078fe8815f154c7f180091e4a001c7ee80af019e07040718e5913f203d436f86f7021a12447f381db1f463e7c0d081f2821b001c7f18e5913f21b8c384855301fa3f841c8876881c7038c000883c819f3f740048f25099a3f8c7d180af00123c947ee8553000e033c7f384910392043472c843f0c163f8423981ed0243319c76a410d81f2154c00389f90dbe1b8c37b870903e61da40cf84710da9033e0578fdd0aa63f8c00384a5019e3dac0868e5901fa3f84305850b087a27045f0801d1fd1043621f89fc81fb27e45de834e819f12947f18fa301f200247928fdd009e000438081a119ca0392057c0091e4a3f747f284cb000e25a202dc27f1fd1012e022823e8027001c208843b1cb203d407e802c801304f41ee8553000e067c0048ed500b606cc7d18f9f0386012c7ee8fe301f207cc38e918713f2004c72c404b80123b547d181b31f3e070c0cf83dd0aa6001c7f180f903e61c748c3804b015e396419391e0815f3f8c0258fdf091e3e8c1ee8553000e067c07c800102823f9420d80ce80970004025885b1cb1012e0048ed51f4606cc7cf81c307ba154c003819f1fc603e40f9871d230e012c8f0402d88e211f401684b080970ecc0048ed51f4606cc7cf81c307ba154c003819f1fc603e40f986f7036a10442198fe9167615640a480ae80130f740cf8553014a00247ee804b1cb23e8c7f1803f08220434193868d0766102459d403f81d2001c269803f0dbe3f9c37b8710821b15ac2b48a0f064d012e7d18fe307ba00247ee804b000205047f2819f0aa6001c2b3807f1fbe106c24780cf819e1af47b540cf838a0c0426a810d0e3101fe21d88c680130024025c0eb1f4500260cf83dd0aa600040258fe5019e002459e8fe31fbe1044247807e819f067c0038e5914223f8a025c00102423dac02581391f3e0f742a980070856134c36f86f708023e8a025c1211ed6067c0678fdf082a012c23c8fe28097012c0038001023a04e635e8e58819f3e8c0908f6b0096067c1ee8553000e033c23880ab0dd61bdc0f981c711d63f6a067cfa30096067c1ee8553000e00040a880ab0dca1bac39986f703e6033c0e481c71fce3f6c252846707323f84690892e8243012c0cf81390f0a1bac09080ab1fbe11c40a8c477081d04e60cf83dd0aa6001c37b83011f4504865ce8fe2823b134c0748a08821b1e4453f83f7002e054201fc0f9000e00fc26986db22be02ac64e847106b503f63d9879881cf12940ed854a81a7396400387b2815f1b7c00380011f7e0434002408f830a120a003c0071f45004689e83fc800f00040038e5900223dac0b187a31e49004e000905280231d4c0038e5900020044792817100263f92024c0010027281c6b68fdd1f3e3c940d092231fce004c208843f1fc6196c07c855b00fe051476a40138002023a008c0071cb2000435e400780f60b6c0b78f250642001c008813d033e038c7cf8fe7022603c43e28fdd008a372c5258ed50d3a122412384691fc1004603d8292800f01ec3a98320800b0af47ec400181a6035c00986311f46000476a80fd1cb2001c0cf800502de073c792805b027100160008ed501fa396403580ff1fb200147f38fa303923f8c2ad849100260dac07380d700923f54008826923c20a9c36c86df1fb61bdc19981f71f3e0abc303404980d6072424883bb230e4782008c0011daa03f472c806b01fe3f640028fe71f4607247f1855b0922004c31d86310c7a039c6b3821504ca0cdc1988f9f1fb6025c1c48bf4800f00040088ed4800300147f38fa31fc6156c248836b01ce025408e84b10f2e) (ReplayFast.packedGroup 6 0x4c7ee804f075211cc07e84b11cb21e6421f877916fe3f92009c0151fbe104401f8ed500163f8c2ad81c900123c94000843708763f9472c80170026011a00ac411007e3b540058fe30ab603e40e480051fc2001c00083ad005a3f740248fe509a21d543c2913d0dee1e6400a87e6805b00147f083ad00163f8c2ad80f9092e001c23980fd096239643cc802d227a1d52024c411007e3b540058fe30ab603e40e4800700021114069871d0f3200540f94047833e2de2016c00b0012134407184d900923f9200bc041047e4624174400b800a3f84005848d1fc5002e005803f1da9002e00b8fe70016011c7f1400b80b23f6c15481c7002e3f940028fe101360024792800b1cb201ac02080f1221a08fa005c00b1fba01647ed82a9002e3f947f3807f1fbe01c47f181c7000a3f8404d8007000203e42b18c3d0fae1c2400ac19f005a2de2005c0591fb60aa40e380171fca00147f0809b00123c9400384cb0096396400a806d00163dac02d8ed500a601f42398fe280fb00147f083a900123c940278007079e1dec2358135033e06846c08f9e80b711dc0874015800a3f8404d80171fca01647ed81c70552012c72c80091e4a00540298ed501d611dc650921080a710446334015802e3f9402c8fdb002a03e47f14015800a3f8404d81c70552012c72c83a900123c94265804f000e451c9088b890dfe1de48aa8719079e11c423b8ed500a6169458a819f04d204e43e98fd9002a32dc0658fd4809701ac21580f1221a012a02cc0171fca00147f080091e4a001c0008fe3007e03e42b18ed500b2396402080fd086208fc7ee86d90dc6184c02f87310e123f6401680c1196e0a0c1348fd51f7e07fc0654059807e3b5400b8fe51fc63f9c0028fe100123c9402c8fdf00b63f7423980a900f9016e7f1860f1fd2111c02d407d88e623ba02dc03f02410166000809d03c2129407240479fca1044212841b1fba231c7ef40179fce005c0238059007e048419340599fce01e4023c047082200147f080171fbe0eb424a80091e4a001c22284431fc639647f480f90082020436c87910235011e7ee80051fc2005c7ef83ad092a001c7f180f908e6097c2248e5913f22d6436c87330bde117a00bc0051fc2026c0048f25000e283c7ee804f07523f8c07c848d08e6005c208843f087a39647f480fd13f23b5c2a986d90b0203147df80e70c2a3e7c7ec82370212070c0c3850509ce094c7ea4017894a41a401280011fc6283c7ee8079011610a472c400580123c947d18017000a3b5200bc01720ea3f7a00bcfa31fc60024792800700fa3e7c04b81c303420244023801700b6028c00080e503c23f6c150829b1fb209ec28c8260808f00247928fa300fa3e7c0d081c3012e005c02d80591fc6011c0518007000238dc0dc8347012203940f08fdb217e0a82048c48f00e203e42b087d680fb016c00080a30ae6005e02c8fe3008e3f74209848f1f4603e423880091e4a001c7f380170392156c0f984b103421e647cf913d01c6081202dc0591fc6011c7ee8413091e3e8c07c847100123c9400384a31fce005c0e4855b03e612c40cf81a10f2a3e7c1258d811ed5016641c8fa31fc603e40048f25000e3f9c0e4855b095e005e0238fdd002e001c38e918713f2396402c80cd1fbd016638c8059000e011c7ee871d230e27e472c913d1fce3e8c00b8009040a038c125804980923daa02cc0471fba1044209860b1fbd011e0048f25008e016476a4047802e314c221825e802f024476a801700a601f40238fdd08fa10ec6244047819e01f40488ed5002e014c02d8fe7008e3e7c7f280091e4a001c00080bf08fa3f8c7ee84250aae132c05585090cca02bc077866e815700247928109000e1eb486280ef0fa501f60488ed5002e014c02d8fe71fca002479280011fbe134403e80bf08e211f47f18fdd040a1dd4477407d80b63f9c7f28fdf09a2005c0048f25008e3e7c0848007033e04347ee8fe300fa2a5c2238fe906ba16f44e4401780b63f9c22980171fc5016e0048f25008e3e7c08480911daa3f94055847d1fc63f7402d8e5901ea03bc0b9405b8156024476a847d1fba3f8c2388fe500123c9402d8fdf11de1de43cc815080b702ac0488ed5017a02ec0048f251fca11f47ee84cb009e3f8c2128471008e3e7c084800700b63efc08387d314161c0c22087071fd216041ea410780123c94077c1a11f45016e05580911daa02f405d8fe3000245643ce805a817b00240488ed5015611f47ee80011e4a011c7cf810908e23f8c07780cf017903be0048f251fca132c0278425000e014c02e8e591f7e27e436d86f5218a0f5416a81368157128c5bd80ab1fba024476a8001017e033e0cf8fa300123c947f280471f3e04240e1825b1fc502ae02380911daa00240008cd303de2de2023c0a30002011c7f384a30ae502a63bc87990975011e7f18fe508a6002479280070aae146c7d181c901f207cc38e91290e6a059c7b581d700fa011c051800101c9005e72c80f5002d02460048f2500b300147d1403f80123c94002c1ab0009005e7f28fe100123c9472c8041000e3f8c21885570922020436c86df0dc61e4437c8709096211c4023803f002d011e2ab8fe100123c9400384a11fbe13442648506807f3f947f185571cb210c4248800700123c9402080810dc61c240f340179fba)) (q (ReplayFast.packedGroup 6 0x80404c4097812a050c1008097013302645d24097828605841c3801b012e026c0558945018624b4355818912461f8c3ae87b50332246c0ba8e028187050c100809514ca313445b80c30a5e2172061c1430402025406181608157050c0b083870036025c05587e30f6a026c0bc4095812a225a04cc7cf0fca061204ac0950be2229204ac165112206243f1875d012a17bc0cc40958316190c0b2889103121f8c39d8161012a02645d585ef116e25341a282c9125a14bc296885d022a24020c5c165112217bc49a417d859a32ac2be83410d1e1ae413b416583121f8c0be814302c20e1c00d837902c905f638683dc82c3050c0b08679028605840be8187803a06120bec1430c9a192c46541658eba05f40c38a9302c9061e3ae88d7152605f20b2c52511b5058643b818b0fc605940c3814301c224d40b2816104aa0f720c3c349028603843e6809b013217c42f285ef0c3a187c44881871272066c35989330a5a240c08a852f10c1066e0b08cfe830f1ed43ae809701360264356865d1a661a9429b835106e2148419588da82cb050c07087e30eba025c0cd85f10bde22440b288cd116a24e416586ad0cba246446e41658f9a02642f788910136179430f85f10a86061c452875d0d5a0d8c32e86a506a20dc41928164830f22e44578363030d066e48685251245062e0c588768333299454988e08317225c2f88917122214944954189828608040c2c46d0cd905f64618525117905d629b8ba88287050c0ba85290a66241a0bcc923142e246a0bac8550a4a21420b2c8470a66235a0a1c16502860f720b9c6830c7e1aec19d41678bd208d20a1c14302ce2f4a0b5c6af0ad1059e35781610a1605f20b0c517138e1a0c13385170d9e026c04c8cef1b0e1d9c0e68d8a82871abc04d80990286145c1188d87039a15a20a1c16b02860d1c43f81610a4a230a0b0c167026214940b088da82cf025404c881d102a206c549876104662eaa0a1c6af10d2050c43f853102ce20544108bb702e5059e09881611156234c5db816682e705e40b3c095013204c413a816111b9050e357864110d2050c457816711f2149c48341438a62149447e8bb70286247a0b5c3dd0d662274320810d0a1605ac0ba834b0b62061445788a9102a04c42928161115614c4456814302e5061604d809902fa1a0c28b846f0a3a3794363417d8c821cbc06d817d11e2243448488f9174a0f242e78e0082fb026c04c853111da23fc62e890082eb0f7444e8175030a05ac0c380d50a6205f20c3c533107d06160cd851682fb14cc425417587ba22740b588bd104a22bc428812d02c2235c341853501aa23e20b5c16b10fd059e5db890d02ce24220b5c869021a142c29982690d6605d4404834b0b6205ac2988821176e05e641a8167105d05d62998269012a02640988275026214940b0853102e6211c42c884b0d060d0c3424173821a142c1a585b102d6247c1a586b3176e23f20b5c0990a2e08c42374167812a02645d2871f13e505964938525121d05863af8a9282bb15fc0aac665000d054666d8613198d052627b84188283038c0234139a4060e8a09bcccb199a1a5a09ac3d115010486103862e823b11040ca411b8bb2179c03b4111828a06ea087c91323a9043626783dc8213197c41b410793c614cc55640fd8a8a15a2079c3830f1d03be27b8433084e0fec70840eb9eb2390c0b28f1281d30f8c3c7828f0d89039e53282011085022e2ba85d3077a1ad42cb808b05c6090a071c06f025e04c44ee40d3902e10441e483cb031628340968b2e819f142c2c740cd89ba1612065c411042103162ba83168183076419940bf8c860eda05ec5d30b0d02be1a38af106123caa055c01d237902a6189830a81471aa432b857081230c8c727408b8cb2174c206408187ae345a03fc7a5062101f67a884291e8101de6338b21091101c63b78a8e80db03a464c860c80d7197c1a281a880b71ab4420405985fe3854387854506f209f2029c1631c55013e16685548097294c51e821f14e101262e08ada808f0b3c4b8403f8f6e121200bc133050d00562138e1080172c540dd4009869a02ec0be8076800f0aec115800b002a002400b803f189a001c1588a56807f005c00480150016186451d401780121d1419e8017056200b62928a40802f005c004800b002a29746268a42802f002400582bb005a005c208800b002a192c30b849305760c7c7fd85db0892110c21e859d1cda3fcc7fa8043074e05e41fc4017802a0aec2f08016805b0c7c16784f31ff1002615d85b700120c7c7d34009801216dc15d831f12e205c40ba816b1e5e39b43cf8f72801316dc00a82bb0012176c00bc31f1ff500262db800b002a19b43f6872d00120cf41c782bb0b3a0c7c7fd8ff90bc2110c21e84491fe63fd47fb8e6d0ce2123c76c822102de05a4797830f1ee500262db822b001100560058c63003a1734009ca7112e208f4559400b8c9208ac53380098576001e18f8fc2800b0fa46a340019f4600fc76a8013000201ac088400180163f8c2ad80f9000a3f8424b81c9013600247928007000206b43eb400181e63f6401f8ed5002a3f7402f80011ace35a415482a31fb63f5465b827b08fe0e4c15f4015802600fc76a800b1fc6156c0028fe1000e03f4088401380163f8c2ad80f9000a3f8424b80091e4a001c20880151fbe) (ReplayFast.packedGroup 6 0xf743f6872d0a4a025454291ed097226ba016c00b0a8604540168080815742548dc81270eba0d2c3428b0d08fa069c1e340818016150c08a8a44801701c40058080801b003412a408194f6278429481870fc642548dc812d1371002e299852513c9001600281090aea02ac2ea8d4300e2002c34182cd033a0cb203fc2cd06de0d0c03f400b830e1f8c84a8219235a0204256800a810346b45c88531171d002e0c387e3212a086400e89f705b247543c7861b1cfa08648d6878f05be0d4c500834b001606e43a98382800b01c40c387e3212a15d40558219235a350c002825703f1001623685d5003a19842f480cd06d215d404080af000a190c1f484e920ae097400e83690cca0c7c3c782f504aa143a084c005070e1d4207dc20f16421662038c3dd0a0201c408485ed0bce15942328503016607f2038c3730d561a0403881fd014e28ea057cb550a85025613481450a4a23d2038c01d0cbe0f7435587bf0cda0b9c59385251651017604a87d6808b02542da402b812a135a002c5d50cc2050c002801d02e9001602285d50cc21e9c01585d5203e100c2ba85bb1a86119c02e84370876001202ec5d5203a350c2ba8bd50b2640541f9868d08e620c43148bf8800b15d42ea85bb1b76190c33e845107be191c00281e9023e04640a9878e808b15d405585d51a8610442bf86610b761e9c0a78405080639fc80f849308da408c21b8bd5202a0fcc2348045106216fc80e404d8cc215d416686830c8626fa01dc6611c3e0b3466285b30bc20aec03c803b00ba03ea01dc5e10a86179c2b285e100e2150c02683e10b5a0ca434182cd0cc2331431f82410076048c30083770a860f842f3814b04820b340578f2b0d1e0f74127856880bb15fc2d98241198a198470f82cd0d0627dc67b919b029e027c1148285007a0174186816102be18220b0c0ed1cea39dc1d384cd08f606c418e83d282bf05bc27740fb99ee03ea0a5c683059a0cb41bc814a80e301e43308e1f0c920aec527815f06a216cc7fa86611c3e1714038841f082639b44538ff282bf17846c882cd065a19846c785750c020b341f983b1208607520a5c3f302f903ee6c889f7029e027c17640d58a8a0632013c699004d03260ec81db188d02a633a817a81471d9439e82668117009c5628acd0f5625b456380a9001210445668251011603242e58a89157a13c41fa80a30576051406740a394be1aa434080a70146279453e88f701f5033e0af900881532b3404580c9006a0d441bc896d14be2b345448aaf14fa0b1c3a580a90ed605141c540c9959a195c55282f10ba625b455e800909c2297c0678a6e8117297c4b6808b004e2b12045cacd021a0024208808b01aa032453740d58012138455e80cf858a19540a58aaf09661d2c3d484df07ea2b1a064c31306e600d2013c027155d02a63a4832f0249009e054802702c22b32013c009159a173c0138387028a00241e585cf159a1f243a2858a804f2cd40138b04815302a45448aaf0f1e297c08684e100121d141f540a995122abc56680a90f1e29bc004852b0796173c2bf8ac3159a043432b800908221a0410e80d507c62c6c0a58abc804f0ac4182876b15a50026566816502f200241ee8a5f0d021aac0678079014e032401382190396080433487e3212a46b450185351731032635580ab0a8618b42bb80c907e1033e35585e90c45002656680cf02ca05e40b88a5f07ba0024035801a8013072c0c285cd0cd21f8c3ae90950aa208640c48a7d2372049c004812483132b34355801b01fa2b3436a834d10160bfc13e418585fa301c2998191145505c60b88a5f15920d9c53e81cb058e080456286690fc20f0c55741718b5219740b84179959a033c56541759a860c620b2cacd02ca033c03c80070a86350c0b8cac90bde2b1a0b2cacd14be033c5668165024a0d8c2a1416595962b143a28550819f297c03c878f155e04c42958ac30bae033c5638ac506c21d140b0c5310a662a8c19789e4806b1aa432b86a7006a09141834145917e29120a1c67707b904ee16b846881d303a413782711af503a66a2826d1a9102de57782ab04de3f0a02ac9770279000e001814506920bac10785af0529000e0a280e902c20adc09d814302da414c02a80b71e3e3ccc0018f370b0211e42d58aa6816f1e3c2a185eb016e038a0b0c16101d303a42ce878f04d23eb40b882b702c905c60a28ee302da414c80a80551e7205c45a690230dd210fc89e901f01264062074c78f028a09a41c380e91f5a3b8c0ba82b720a6008402a8f3902c61b345a68f810dd6488c37b901f03ea40920bac0e902cb3fec309901e81d303a456c816102870adc09d816d1b5d03a61a486c10d62346468f810d1d7e18b4270814307460e7c15b835101d205d42a6813b126e1e3c38585c702c905d60f58937042103a61a486b11d7e3464315810d09fa05d428580d50f1e03a4397802e82eb0d243588ebf073e0d440a1810d09c2347c360817502ca1e3a0bac2490b4200020b2ca7315c22afc568814b0cf614f4310864e82c3183c329414386921ac475f84fd1f0209a41c383a31f5a0adc0e28143028a414c771803d00aa3ce40b181f082870d243588ebf09fa13043c740c38bde2b8a055c6a30a85026e05d8b0c8133049c00440978d2a11fc2cd869c812b025c04a89010a62243204ac0950286))) (q (q (ReplayFast.packedGroup 6 0x373414e80451b620c6c17982f71b860744680403180061a4c3488049052a14ec3098d591bc2010c1e68b748023000c2ce805518e236a42d98d991b42004464f80591a92000c63880431b42366420f807901ea167401884431b2a2d7c0494031800636846388d99083e01e42258da50a7636741d680308023000c6d48da101ea01646a48043083e01e432186930d16190434880a5052a001c533854308e212242218da5002203a409c8bd0802302b42a786e909e6004202cc0030c8619040248263024208ac6ca803d193e09a409a4055800618443078da08093019413140479aba000c6d480d1196500c602184110b3a00c436c8791093a0fe2018c411000608fc69540178bf241a2001c0170062000c321864105d61b2c6454031800601243058691008e00c42044047802e000c32183e3008d012e2f08dec8093000c662800300f219040248ddf084214446f74049800601e43208435084614446ed4047800601e432082dd0a22373c2168dee80630e042404017998a000e001801f014200c404e8bdd19b9000e3498125022204940248047000631a43c78d23002e012a001c003024a1e3c2a1807500aa016403540758d16190405f406b8c861c5202cc059143e1494794405994b6149452f4055889e319469e8c8500aa05a46824047808e1e3a024c6931a2a2c02023c049008d015634987530671012663a8d2f0d261a2c348805902de075c09b811300a9011e69786930d161a4463a805902de1e4c09b40038006011c1008db8808f011c0018641063600746a0806b0c820c7c1ca8dc906360b8432186930d161a4417b815b0f2635e40108913037a0a9483d8d5d191603c404340478006002432086930d161a448ef804906360e5400e8dc91a82011c09e81bd067e01ac0ef869b1be1011e320831b003a3504349804712ee075c035cd0900fe1e3a023c641063600746a086430a86244c0c781570da23574684807f008d012600486930d1636e41cf801d03c215a405540179a46190418d869302de027c65f81d702ae0152001c06b00ea477c3c780490d261a2c15e801700060e7c0ee8058802f02a400b813d0c82064418c40178c86190455c878f18c604c43498cbb196a1ddc3ac905302da06ec00b80b919a2336c23c80ae8153190418d869303ae055c4bb81e480eb19043c786930d161a446a08db900fe0c6c68481d702ae25dc09e8133037901ae320878f0092190c05b8a6701ca0b0403a831b122e02a403540758c82190c31386250d261a2c6dc80031a5e0e7c56c8c7500b210141bf8074817f13842b581a4816f012434980e5016e476c5808124816f190c3208d5d15b202a62028e6a80931904321868b01ae036408080ff029a02dc15b80a900921e3c5338d2318d2012e04f816f0f2632fa024c6410c861a440048543091202fc024804717ee1f8c84a80c318c6007450f81311192012a061c6930d161a446458d4102de05a40de82b91a1102fe3208d5d1a9a007418d40b78202035c3c78641063e34bc1dc816f00b21e4c27640ab8d261a2c1cf81e1015636d2057c641155502ae3218641042502a632187fb073608aa04fc64302de05a465a810f19d1016602c8cf280ff1a4c345869102d2058c64591dd037901d6349868b0d2205bc0b4813702b233ca035c641075d016663a81691a5d00ae2fb802a809f03b413882b4805b0f9c3c5802c804f296c03586c10b8a142c55980270c821aac3c78075155a12dc0278ab7052215bc53682c50caa160c1e0828e809f220417c86410d5601fc340812501b60164550804f156e1bec10d8f6c80eb142c03a406b95660e1c52d8a4104560aec158821f1f8500261ee80090a8a304a004c009024a0d34405807305fe09f4007866500d50026039807f00121aac2b84009813e02a40c387e3212a003c34c80ab23720b1c05780b700122c6458284fb098a0b4c0028b16816f003c0c3809f015e149458585ef000a2c22057c6ab00fe0b9c25a8a8481571aac03f812b05ce2a142928b928153061c355800f00fe02a429285f3165102a603f810b1509027e0078154812b1dc41be802f129d0206288857880ff197c03986570cba030c56f4073801e006a038c0a90109017657780b704d63b6202bc13d0f1e038c0c140538d020b42027c6810275003e1ee8917024a199440c800f009e28a42a2839b00b609f2027c375018d003e09288190a86003c0278371047628a40598072809f19940928917018d003e35683752136003a026c39b056e151c1ce403b8a4627d40978b2e80171e3c0058078805b3d0c70984331e9100ae33f849f06be0b1439687290dae0e2c1c68e09210603dc0e4802a801705241c183ed086610740298e12800b00b42a1800500ae1984005804f0cca0c7c332803b0099013e03f8e1e805b19842ba800b0c860d142f4802d003a150c08a83dd059201c43c6804f06a20174083404f84ae0d1434182cd0c7e05cc6be8639009e048c90a809f090d01c608a82cd0d06190c31f801d017e048c6bf8351020e1e3402ec7f50a7e017429989e480bb17c4605402d800a0db2005c00506da002c0cf800500e215d433081870fda1cb43f486d30fc6425400e85430bce15248d691b9043216641ee80ab005a01e40408a890aa60d6410182b1206e0e2c07c84ab06a20d5c1aa870d15762284098805c8103) (ReplayFast.packedGroup 6 0x15142a380030cae1a0435780e500020aec081805f0092195c35280c103721a54013859480032f4c00a850b00162d0c32b86af161a0a7c48c805f0001002e5e9816b0a16005484092231686283c6b6800a802b2f4c28587f302d615142a380e5002a02cc00f809708c9007e05984830de2372c82d401597a6142c3f9816b0a8e1514072801f002a2f4c33a816b0a8a142c03c8003005e00b44cf860b090603fc02b402d845604f404881411de500565e9813d02d615142858079005e0054507802c802b04f400b8014805f35b4046808f004a096200fc5e70066007c5e9816b141e04f42858079023600b600b802c803f2f4c0b58a0f027a142c2c6801f01f600ba019c5e717a605ac2858079000601a411a914b124201c2015cfc904e23b92014c657019219144138196802f038c22e400397a6000c285820f0a1600a412882f90fbe059c001850b0052094417c80168053000c340865700ce142c03c803d0d5e00ac019834d027a01c40148591005a149403740338d02000c357802b0cae019c285807919fe01c4014c3e300ca0e5c2f58334803f195c34086fb05fe00a2001c003003e036407f80330bd6078c025403397a6142c001801f01fe040406c80d7006609443ef860b20d227f406280371b961fe42858079032e00d433a8094806b00f400a881701a6173c1c284ff007d00ce5e9850b00f2000c00f810101ae1a04357807107c642043e280a702b6002e005802f80f219d4779802f08b9007e001801f021a0b0200fc003003e1abc07e401f8a1601e401a801f00660ffc834803b07ca01c201dc055058100d632b80e5009a477a013c6750f5d000e35780350516000c2b4854701a9000e10b8003006a040a001c0350516195c34086af0006011c03540038a16023401280d9006a01442348079032a162459080d70ff200840cb8181097e01ec01e86570d021a542f48061007e016c7b1831505e2000c013837d026200ea028c5eb00ed009e0138a84809f400c20e8ffe807f149c4a74015807e037400a8e16807f01f470d403597a6142c03c8c6709ca195c34086af00da04f402780b500aa17242b48545006a014417885030196018c07940358d5e19d401f850306f600d201fc657007e0162027c4e517a601b42858c670d5e17242b48545009e017c1f190810bd22c440ad867500b300bc3c7404f80f201c412886810cae013c02b84f900b1015e33a805680db142c63386810d5e029c058832f07c6142c32b86af0b9201b417c80e480db01e42ee86630109014e8d691b904320262000c00100a501ae00080a280cf00041064063800217fa030c0010979016600083a08053000401440558002037a027c00105c9012e00082c88093000451b404780022ec2022c0010f4100ae0008288803300ac09283dd0002006c03985430bce09e418186350c5618cc31b868708ae0064514823901110106004878c8057131c020807902ee00ac01e8525167100ae00480450fc21d343f19095008e00ac0248b6f044e2a12015c0450fda1f8481f89970056268a024c009008a1f8c84a8ceb0209011e004804880830104070800f008e01265c389db047a3062023c03d0a4a03842cf404597ee1d6a021c525007900462a180010d660d242f580110136036c05d86d100c6271c11785c280830384530403d9aae2b341ee869901162b2c0048d5a806304542a1401180020f02006c00d0da9000e706811d114e1942000c68b000219040a640018022190c320803d000239ac56c8003006100060008449198900f60008641087e1442008c0031b4a184c6f440018022000c3218641008a1674023800118e235ec6b18d350e8e43cc36c803d082219cc2f08da8807b000c32183bf0106352401e8041122604fc66340018c82011c022859d0022000c32186930d22010c115891304d20a3401181fb009234d40008d730532329c8c990f30e861b6415a8387009e1044339804a8003000c69a86910d26190c115828d03f6008c13489130b3a0154000838700b2020c020813f02a1016636c86e121e6446465382b5052e357a000c0550c821a4400186930c8608ac14681fb0046244c2ce804f0db243cc653831f00010156321864108221784261404f8106010409f84ec808f011c90a820916b60194030803d0c8608ac134804f00921a4424486430c2632b46e68cdb051e10440d8806c809f000c6d08c71193e365408b8066808f013c02a40438092004402186131ae5010e022864100b2010c2ce864319721c9c879915f0db22dd4208867300ea17846f6804700ce0e046e940598c263562027c0450b3a190c32085e10822013c00880030c2631c46a48d631a6a0efc36c90f31ae1013e0088003190235cc0278da080ab011400886270c4a16ea027cd591a6a05fc65c40458006190c32080448023000c3218641002201162ed8ad9006301646d440118022012402a806b00ea00c4008804f008901d63218641082217846a9404f8c82190c0038387045616743098dd71ab20a740218b750db21b843c8911917d6013c6f0853b19590116320864300d6004402a859d00ea17843098411008a375a03acd53089901ae00880550b6601663098dec8063004401880498c263202018c0110062184c6eb40318022167432186270c4a19042dc85e1082200c40228613002101160018d350c82)) (q (ReplayFast.packedGroup 4 0x5600a85eb004202ec00f8c650da2064c26d401f898e061c3f180150042007c3ae909500a61522010c041007a14a429285f11445007e263801d030e1f8c3e08a651a520f1407382190f9a00542b7822d001217c4094401582ba03840c387e30f8200740078015108617c42e04015949a0574070801d030e1f8c18287c101ce0574070801d030e1f8c182800f0bea1702008c3dd00620042005c5251571000e2f5804480032f4c28580790002002c038800b000200545e9816b0a8a151c2858003124222cc4fe8039004a372c00f8229017a01e4079878f051e03bc075401f97a605ac28588b31b96151c2a289fd004e002e0b585450a8e2f4c28583ff11ca2f4c2858c670006002c33a9077023a007c046805d0046098200fcbd3001619d45e9850b18ce000403c8003011a16243288021003e1bca005cbd30a16319c000801502d6151403c84e100061b04107802b001602342c48021004a00a423481b703021bcc1d589ee80572f4c28581948017002c015842708263bb47e88271019d00ae027802b083a3ba41388fcc8017002c016841720023f2c1388ee6805b402c7e982711ddd002e775900504e23f3a000cbd30a16002c63380008017002c00a8bd30a162d0c840801f805206da000cbd3002a142c1f1800b0d8605ac84092231686) (q (ReplayFast.packedGroup 3 0x1c17e834d002a17ac0258adb0be22b5a001c003001300f40078724800b1a8455b40038a8600240018d43007a149427a40038006001433285df000600741b680808007006c00f8003001a0f741a5800f0cca1acc0a3400d8036007c0fe800d001e168c00980110da9004e03c80190ba2086416c8d270e52473c53b4011801e350c4d58201002e3a22006c0150025000e00d866500220f740068021000604f418d801719990046008801a80430054140401f8036005400f83dd0042004e0098a6080430d0c34186850da9007e00d83dd002a007c00986b317ca150a00fc00f0a0100560218009002a14e45f685f117d1) (ReplayFast.packedGroup 0 0x3dd0006010c0008004800700f40058125002a19941ee80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32027 : (runProg 6 (evenMask 217) (s32027,get4 s32027 0) p32027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3903 u20 20) u84 84),(R Z7707 u104 104),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4969 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R (R Z5759 u106 106) u107 107),Z1792,Z1792⟩,⟨(R u55 Z2836 55),Z6729,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨Z163,(R (R (R Z4152 u20 20) u84 84) u106 106),Z163,Z163⟩,⟨Z1113,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1113,Z1113⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6010 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6849,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4539 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z5250 u109 109),Z1381,Z1381⟩,⟨Z2259,(R Z6214 u104 104),Z2259,Z2259⟩,⟨Z3417,Z7056,Z3417,Z3417⟩⟩,⟨⟨Z609,(R (R Z4780 u76 76) u117 117),Z609,Z609⟩,⟨(R Z1603 u87 87),(R (R Z5484 u109 109) u117 117),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2576,Z6460,Z2576,Z2576⟩,⟨Z3644,(R Z7255 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4007 u76 76),(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨Z884,(R Z5015 u106 106),Z884,Z884⟩,⟨Z1827,(R (R Z5785 u106 106) u117 117),Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4185 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6060,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3244,Z6885,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z430 65),(R Z4631 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5317 u90 90) u106 106),Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z6284,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,Z7088,Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z4831 u76 76),Z653,Z653⟩,⟨(R Z1656 u80 80),(R (R Z5542 u106 106) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u55 Z2620 55),(R Z6514 u104 104),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3712,Z7392,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4058 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R (R Z5063 u20 20) u84 84) u106 106),Z958,Z958⟩,⟨Z1854,(R Z5822 u109 109),Z1854,Z1854⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4278 u90 90) u107 107),Z296,Z296⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2140,Z6116,Z2140,Z2140⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4708,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1499,(R (R Z5381 u90 90) u106 106),Z1499,Z1499⟩,⟨Z2425,(R Z6342 u80 80),Z2425,Z2425⟩,⟨Z3545,Z7150,Z3545,Z3545⟩⟩,⟨⟨Z705,(R (R Z4866 u76 76) u106 106),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5653 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u119 119),Z6580,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3776,(R Z7502 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨(R u121 Z3059 121),Z6814,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4407 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5186 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨Z3357,(R (R Z6996 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1564,(R Z5446 u109 109),Z1564,Z1564⟩,⟨(R u46 Z2469 46),Z6404,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R Z7200 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5704 u117 117),Z1757,Z1757⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6654 u104 104),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3858,(R Z7591 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3975 u76 76),Z7716,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4987 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5763 u106 106) u109 109),Z1814,Z1814⟩,⟨(R u55 Z2840 55),Z6735,(R u55 Z2840 55),(R u55 Z2840 55)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4162 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1121,Z1121⟩,⟨(R (R Z1976 u104 104) u110 110),Z6020,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3199 126),(R Z6858 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4567 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5272 u106 106),Z1389,Z1389⟩,⟨Z2268,Z6226,Z2268,Z2268⟩,⟨Z3427,(R Z7063 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z621,(R (R Z4792 u76 76) u90 90),Z621,Z621⟩,⟨Z1614,(R Z5499 u117 117),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6476 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z7273 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u76 76) u107 107),(R Z7798 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5029 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R (R Z5791 u107 107) u109 109),Z1831,Z1831⟩,⟨(R u121 Z2953 121),Z6756,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,(R Z4191 u90 90),Z268,Z268⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5143 u20 20) u84 84),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2035,Z6076,Z2035,Z2035⟩,⟨(R u126 Z3291 126),Z6889,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z443,(R Z4644 u109 109),Z443,Z443⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5344 u90 90) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6304 u80 80),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3501,(R Z7102 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4840 u76 76) u107 107),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1666 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z6526,Z2633,Z2633⟩,⟨Z3718,(R (R Z7445 u28 28) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5067 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1864,(R Z5831 u109 109),Z1864,Z1864⟩,⟨(R u57 Z3020 57),(R Z6789 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4332 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2149 46),Z6128,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3326,(R Z6934 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z499,(R Z4734 u76 76),Z499,Z499⟩,⟨(R u126 Z1541 126),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6358,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3563,Z7156,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4871 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R (R Z5664 u106 106) u109 109),Z1724,Z1724⟩,⟨(R u56 Z2671 56),Z6594,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3783,Z7539,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4127 u20 20) u84 84) u90 90),Z88,Z88⟩,⟨Z1076,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨(R Z1920 u117 117),Z5974,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6826,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5200 u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,Z6178,Z2246,Z2246⟩,⟨Z3375,Z7014,Z3375,Z3375⟩⟩,⟨⟨Z551,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z551,Z551⟩,⟨Z1577,Z5463,Z1577,Z1577⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6412 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3613,Z7213,Z3613,Z3613⟩⟩,⟨⟨Z770,(R (R Z4916 u20 20) u84 84),Z770,Z770⟩,⟨(R Z1763 u106 106),(R (R Z5713 u106 106) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2816 126),(R Z6674 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R Z7595 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7742 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨(R u56 (R u55 Z2885 55) 56),Z6740,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4171 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1126,(R (R Z5126 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),Z6865,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4587 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,(R (R Z5277 u107 107) u109 109),Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6248,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3441,(R Z7073 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z628,(R (R Z4803 u76 76) u106 106),Z628,Z628⟩,⟨Z1633,(R Z5511 u106 106),Z1633,Z1633⟩,⟨Z2602,(R Z6496 u28 28),Z2602,Z2602⟩,⟨Z3666,Z7287,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R Z7844 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5034 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,(R Z5796 u107 107),Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z6760,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R Z4218 u107 107),Z287,Z287⟩,⟨(R u56 Z1197 56),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2052,Z6092,Z2052,Z2052⟩,⟨(R u126 Z3303 126),Z6893,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,Z4665,Z456,Z456⟩,⟨Z1484,(R (R Z5365 u90 90) u109 109),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3517,(R Z7123 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4849 u76 76) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1675 1),Z5580,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2648,(R (R Z6550 u28 28) u104 104),Z2648,Z2648⟩,⟨Z3729,(R (R Z7463 u80 80) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4083 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5072 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1870 u104 104),Z5842,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3031 57),Z6797,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6138,Z2194,Z2194⟩,⟨Z3333,(R (R Z6941 u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z515,(R (R Z4741 u76 76) u106 106),Z515,Z515⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u109 109),Z6368,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3570,(R Z7165 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R (R Z5672 u107 107) u109 109),Z1735,Z1735⟩,⟨(R u56 Z2683 56),Z6620,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3823,Z7550,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5096 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨Z3115,Z6835,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z339 7),(R Z4475 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5221,Z1369,Z1369⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3382,Z7037,Z3382,Z3382⟩⟩,⟨⟨Z559,(R (R (R Z4762 u20 20) u76 76) u84 84),Z559,Z559⟩,⟨Z1583,(R (R Z5469 u106 106) u117 117),Z1583,Z1583⟩,⟨(R u57 Z2518 57),Z6428,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7233 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z779,(R Z4927 u106 106),Z779,Z779⟩,⟨Z1770,(R Z5726 u109 109),Z1770,Z1770⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6702,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3868,(R Z7650 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u76 76) u90 90),(R Z7752 u28 28),(R u1 Z17 1)⟩,⟨Z864,Z5011,Z864,Z864⟩,⟨Z1822,(R Z5778 u106 106),Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z6744,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6048,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3211,(R Z6876 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4603 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5288 u109 109) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u46 Z2300 46),Z6264,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3469,(R (R Z7077 u80 80) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u109 109),(R Z4811 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1641,(R Z5534 u109 109),Z1641,Z1641⟩,⟨Z2611,Z6506,Z2611,Z2611⟩,⟨Z3691,(R Z7299 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5053 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1847,(R Z5816 u107 107),Z1847,Z1847⟩,⟨(R u121 Z2961 121),Z6767,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4251,Z292,Z292⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2097 57),Z6108,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4691,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1495,(R (R Z5376 u90 90) u106 106),Z1495,Z1495⟩,⟨Z2402,(R Z6328 u80 80),Z2402,Z2402⟩,⟨Z3527,(R Z7135 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z4860 u76 76) u106 106) u109 109),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u119 119),(R Z6562 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3756,(R (R Z7481 u80 80) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4384 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5181 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6148,Z2207,Z2207⟩,⟨Z3351,(R Z6982 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R Z4749 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1557,Z5430,Z1557,Z1557⟩,⟨Z2461,(R Z6382 u104 104),Z2461,Z2461⟩,⟨Z3579,(R Z7194 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R Z4888 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5686 u109 109),Z1744,Z1744⟩,⟨Z2706,(R Z6636 u104 104),Z2706,Z2706⟩,⟨Z3832,(R Z7578 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4140 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R (R Z5104 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨Z3119,(R Z6842 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z343 7),(R Z4515 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R Z5231 u117 117),Z1376,Z1376⟩,⟨Z2255,Z6204,Z2255,Z2255⟩,⟨Z3388,(R Z7048 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R (R Z4767 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨Z1592,(R Z5480 u107 107),Z1592,Z1592⟩,⟨(R u121 Z2542 121),Z6442,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R Z7249 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z784,(R Z4950 u90 90),Z784,Z784⟩,⟨Z1788,(R Z5748 u117 117),Z1788,Z1788⟩,⟨(R u56 (R u55 Z2831 55) 56),(R Z6716 u80 80),(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,⟨Z3882,(R Z7693 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3939 u107 107),Z7710,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4971 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,(R (R Z5760 u106 106) u107 107),Z1794,Z1794⟩,⟨(R u55 Z2837 55),Z6731,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R (R Z5114 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6012 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6850,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4551,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1384,(R (R Z5268 u106 106) u107 107),Z1384,Z1384⟩,⟨Z2261,(R Z6216 u104 104),Z2261,Z2261⟩,⟨Z3420,(R Z7058 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z615,(R (R Z4785 u76 76) u90 90),Z615,Z615⟩,⟨(R Z1604 u87 87),(R Z5486 u109 109),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6464,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4010 u76 76) u106 106),(R Z7764 u28 28),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z5017 u106 106) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,(R Z5788 u106 106),Z1828,Z1828⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4186 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u71 Z2018 71),(R Z6064 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3258 u119 119),(R Z6886 u80 80),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4635 u109 109) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5319 u90 90) u109 109),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6294 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,(R Z7090 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4832 u76 76),Z654,Z654⟩,⟨(R Z1658 u80 80),(R (R Z5547 u106 106) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2623,(R Z6516 u104 104),Z2623,Z2623⟩,⟨Z3713,(R (R Z7413 u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1858,(R (R Z5824 u109 109) u117 117),Z1858,Z1858⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6785 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z298,(R (R Z4283 u90 90) u109 109),Z298,Z298⟩,⟨Z1235,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1235,Z1235⟩,⟨(R u46 Z2141 46),Z6120,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3323,Z6924,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4716 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2426,Z6352,Z2426,Z2426⟩,⟨Z3547,(R Z7153 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4867 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5655 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u119 119),(R Z6582 u104 104),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3778,(R Z7512 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4122 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨(R Z3069 u107 107),(R Z6819 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1355,Z1355⟩,⟨Z2243,Z6164,Z2243,Z2243⟩,⟨Z3359,(R Z6999 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R (R Z4755 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨Z1566,(R Z5456 u109 109),Z1566,Z1566⟩,⟨Z2472,Z6406,Z2472,Z2472⟩,⟨Z3609,Z7208,Z3609,Z3609⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1759 u106 106),(R (R Z5709 u106 106) u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u55 Z2735 55),(R Z6656 u104 104),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3859,(R (R Z7592 u28 28) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3976 u76 76),(R Z7725 u104 104),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4992 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5764 u106 106) u109 109) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u55 Z2842 55),Z6737,(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4166 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R (R Z5121 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨(R u126 Z3200 126),Z6861,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4570 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1390,(R (R Z5273 u106 106) u117 117),Z1390,Z1390⟩,⟨Z2285,(R Z6236 u80 80),Z2285,Z2285⟩,⟨Z3428,(R Z7069 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R Z4793 u76 76) u90 90),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6484,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3661,Z7274,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4018 u76 76) u109 109),Z7801,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5030 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2954 121),Z6757,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,Z4199,Z269,Z269⟩,⟨Z1182,(R (R Z5146 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u56 Z2036 56),Z6080,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),Z6890,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z446,(R Z4647 u109 109),Z446,Z446⟩,⟨(R Z1473 u61 61),(R Z5345 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6306 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3503,Z7111,Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z4842 u76 76),Z663,Z663⟩,⟨(R u1 Z1668 1),(R Z5565 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,(R Z6536 u28 28),Z2642,Z2642⟩,⟨Z3722,(R (R Z7446 u28 28) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4079,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u87 87),(R (R Z5068 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1866 u104 104),(R (R Z5833 u109 109) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3021 57),(R Z6791 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4335 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6130 u28 28),Z2151,Z2151⟩,⟨Z3327,(R (R Z6936 u28 28) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z503,(R Z4737 u76 76),Z503,Z503⟩,⟨(R u126 Z1542 126),(R (R Z5395 u90 90) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6360,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3564,(R Z7158 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4874 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5665 u106 106),Z1726,Z1726⟩,⟨(R u56 Z2672 56),Z6596,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3801,(R Z7541 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5088 u20 20) u84 84),Z1077,Z1077⟩,⟨(R (R Z1921 u109 109) u117 117),Z5976,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6827,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4467,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5207 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨Z3376,(R Z7017 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z553,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z553,Z553⟩,⟨Z1578,(R (R Z5464 u106 106) u107 107),Z1578,Z1578⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6416,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3615,(R Z7217 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z771,(R (R Z4920 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1764 u106 106),(R Z5715 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2818 126),(R Z6680 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,(R Z7607 u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7743 u28 28) u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5006,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R Z5770 u106 106) u117 117),Z1819,Z1819⟩,⟨(R u56 (R u55 Z2888 55) 56),Z6741,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨Z194,(R (R Z4172 u20 20) u84 84),Z194,Z194⟩,⟨Z1127,(R (R Z5127 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6036,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u126 Z3206 126),Z6867,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4590 u107 107) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R Z5284 u107 107),Z1427,Z1427⟩,⟨(R (R Z2294 u76 76) u106 106),Z6252,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3443,(R Z7074 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z631,(R (R Z4804 u76 76) u107 107),Z631,Z631⟩,⟨Z1634,(R Z5513 u109 109),Z1634,Z1634⟩,⟨Z2607,Z6500,Z2607,Z2607⟩,⟨Z3670,Z7288,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u76 76) u117 117),Z7849,(R u65 Z30 65)⟩,⟨Z917,(R Z5035 u109 109),Z917,Z917⟩,⟨Z1837,(R Z5800 u107 107),Z1837,Z1837⟩,⟨(R u121 Z2958 121),Z6761,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R Z4221 u109 109),Z288,Z288⟩,⟨(R u56 Z1202 56),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z6894,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z459,Z4671,Z459,Z459⟩,⟨Z1485,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6316 u80 80),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3519,(R Z7129 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4852 u76 76),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5583 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6552 u28 28) u104 104),Z2649,Z2649⟩,⟨Z3732,(R Z7466 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1034,Z1034⟩,⟨Z1871,Z5846,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6799,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4379,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z5177 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6140,Z2196,Z2196⟩,⟨Z3335,(R Z6949 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z518,(R Z4744 u76 76),Z518,Z518⟩,⟨Z1554,(R Z5423 u109 109),Z1554,Z1554⟩,⟨Z2454,Z6372,Z2454,Z2454⟩,⟨Z3572,Z7167,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4882 u76 76) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1737,(R Z5673 u107 107),Z1737,Z1737⟩,⟨Z2694,Z6622,Z2694,Z2694⟩,⟨Z3824,(R Z7559 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4134 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5097 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨Z3116,Z6837,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z5222,Z1372,Z1372⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,⟨Z3384,Z7041,Z3384,Z3384⟩⟩,⟨⟨Z561,(R (R (R Z4763 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨Z1586,(R Z5471 u106 106),Z1586,Z1586⟩,⟨(R u57 Z2524 57),(R Z6430 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R Z7238 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z780,(R Z4929 u109 109),Z780,Z780⟩,⟨Z1771,(R Z5730 u109 109),Z1771,Z1771⟩,⟨(R u56 (R u55 Z2828 55) 56),Z6713,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,⟨Z3875,(R Z7689 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3995 u76 76),(R (R Z7754 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z869,(R (R Z5012 u106 106) u107 107),Z869,Z869⟩,⟨Z1823,(R (R Z5779 u106 106) u117 117),Z1823,Z1823⟩,⟨(R u57 Z2941 57),Z6746,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u55 Z3231 55),Z6878,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4607 u107 107) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5290 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2302 46),Z6268,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3470,(R Z7078 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4816 u76 76) u106 106),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1643,Z5537,Z1643,Z1643⟩,⟨Z2612,Z6508,Z2612,Z2612⟩,⟨Z3692,(R Z7300 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4050 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R Z5817 u109 109),Z1848,Z1848⟩,⟨(R u121 Z2962 121),Z6770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R (R Z4274 u90 90) u106 106),Z293,Z293⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2099 57),(R Z6110 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4696 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1496,(R (R Z5377 u90 90) u106 106),Z1496,Z1496⟩,⟨Z2404,(R (R Z6332 u80 80) u104 104),Z2404,Z2404⟩,⟨Z3528,Z7145,Z3528,Z3528⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4861 u76 76) u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5631 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u119 119),(R Z6564 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3757,(R Z7483 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1046,Z1046⟩,⟨Z1888,(R Z5871 u117 117),Z1888,Z1888⟩,⟨(R u121 Z3048 121),Z6809,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5182 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6150 u104 104),Z2209,Z2209⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4750 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,(R Z5435 u109 109),Z1558,Z1558⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3589,(R Z7195 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R Z4893 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z5691,Z1750,Z1750⟩,⟨(R (R Z2714 u84 84) u120 120),Z6638,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3833,(R Z7588 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4146 u20 20) u84 84),Z141,Z141⟩,⟨Z1105,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1105,Z1105⟩,⟨(R u46 Z1942 46),Z6002,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3120,(R (R Z6843 u28 28) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z344 7),(R Z4516 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,Z5234,Z1377,Z1377⟩,⟨Z2256,Z6206,Z2256,Z2256⟩,⟨Z3390,Z7049,Z3390,Z3390⟩⟩,⟨⟨Z602,(R (R Z4768 u76 76) u90 90),Z602,Z602⟩,⟨Z1598,(R Z5481 u109 109),Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z6450,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3637,(R Z7250 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z811,(R Z4951 u90 90),Z811,Z811⟩,⟨Z1789,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1789,Z1789⟩,⟨(R u56 (R u55 Z2832 55) 56),(R Z6721 u28 28),(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩,⟨Z3883,(R Z7695 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R Z7713 u104 104),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4975 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,(R (R Z5761 u106 106) u109 109),Z1797,Z1797⟩,⟨(R u55 Z2838 55),(R Z6733 u80 80),(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨(R Z166 u20 20),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1118,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1118,Z1118⟩,⟨(R (R Z1974 u104 104) u110 110),Z6014,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3195 126),Z6852,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,(R (R Z4556 u106 106) u107 107),Z387,Z387⟩,⟨Z1387,(R (R Z5269 u106 106) u109 109),Z1387,Z1387⟩,⟨Z2262,Z6218,Z2262,Z2262⟩,⟨Z3422,Z7060,Z3422,Z3422⟩⟩,⟨⟨Z618,(R (R Z4788 u76 76) u90 90),Z618,Z618⟩,⟨(R Z1605 u87 87),(R Z5487 u109 109),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6468,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,(R Z7267 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4011 u76 76) u106 106),(R Z7766 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R Z5019 u106 106),Z897,Z897⟩,⟨Z1829,(R (R Z5789 u107 107) u109 109),Z1829,Z1829⟩,⟨(R u121 Z2949 121),(R Z6754 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R (R Z4187 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5141 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6068,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3259 u119 119),Z6887,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z436,(R (R Z4636 u109 109) u117 117),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5330 u90 90) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6296 u80 80),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3498,(R Z7097 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u46 Z656 46),(R Z4838 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1659,(R Z5558 u107 107),Z1659,Z1659⟩,⟨Z2629,Z6518,Z2629,Z2629⟩,⟨Z3715,(R (R Z7418 u80 80) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1859,(R Z5827 u109 109),Z1859,Z1859⟩,⟨Z3018,(R Z6786 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R Z4294 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2143 46),Z6124,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3324,Z6925,Z3324,Z3324⟩⟩,⟨⟨Z493,(R Z4719 u117 117),Z493,Z493⟩,⟨(R u126 Z1535 126),(R (R Z5390 u90 90) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨Z3548,Z7154,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨Z2666,(R Z6584 u104 104),Z2666,Z2666⟩,⟨Z3780,(R Z7524 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4124 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1898,Z5968,Z1898,Z1898⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4416,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1358,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨Z3372,Z7009,Z3372,Z3372⟩⟩,⟨⟨Z548,(R (R (R Z4756 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨Z1569,Z5459,Z1569,Z1569⟩,⟨Z2486,Z6408,Z2486,Z2486⟩,⟨Z3610,(R Z7210 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z764,(R (R (R Z4913 u20 20) u84 84) u109 109),Z764,Z764⟩,⟨(R Z1760 u106 106),(R Z5710 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6664,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3860,(R Z7593 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z7738 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5002 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R (R Z5766 u106 106) u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u55 Z2851 55),(R Z6738 u28 28),(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4168 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z6024,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),Z6863,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4575 u106 106) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5275 u106 106),Z1391,Z1391⟩,⟨(R (R Z2289 u106 106) u107 107),Z6240,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3430,(R Z7070 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z625,(R (R Z4797 u76 76) u90 90),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5505 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6488,Z2589,Z2589⟩,⟨Z3663,Z7276,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z5031 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,(R (R Z5794 u107 107) u109 109),Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4211,Z270,Z270⟩,⟨Z1184,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1184,Z1184⟩,⟨(R u56 Z2047 56),(R Z6082 u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3294 126),(R Z6891 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z452,(R Z4659 u117 117),Z452,Z452⟩,⟨Z1476,(R (R Z5355 u90 90) u109 109),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6308 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3505,(R Z7113 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z665 46),(R Z4843 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1672 1),Z5571,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z6544 u28 28),Z2643,Z2643⟩,⟨Z3726,(R (R Z7451 u28 28) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨(R Z1867 u104 104),(R (R Z5834 u109 109) u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3022 57),Z6794,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4347,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2154 46),(R Z6132 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z509,(R Z4739 u76 76),Z509,Z509⟩,⟨(R u126 Z1546 126),(R (R Z5396 u90 90) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6362 u28 28),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3566,(R Z7163 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4875 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5670 u106 106),Z1729,Z1729⟩,⟨(R u56 Z2677 56),(R Z6610 u104 104),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3803,Z7544,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1079,Z1079⟩,⟨(R (R Z1922 u109 109) u117 117),Z5980,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6829 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4471,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5212 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,Z6184,Z2249,Z2249⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨Z555,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z555,Z555⟩,⟨Z1579,(R Z5466 u106 106),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7220,Z3616,Z3616⟩⟩,⟨⟨Z775,(R Z4921 u90 90),Z775,Z775⟩,⟨Z1765,(R Z5716 u106 106),Z1765,Z1765⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6682 u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3864,(R Z7613 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u76 76),(R Z7746 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5007,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5772 u106 106),Z1820,Z1820⟩,⟨(R u56 Z2897 56),Z6742,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z6871,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4595 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5285 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2297 46),(R Z6256 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3445,(R Z7075 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z646,(R (R Z4805 u76 76) u109 109),Z646,Z646⟩,⟨Z1637,(R Z5517 u117 117),Z1637,Z1637⟩,⟨Z2608,Z6502,Z2608,Z2608⟩,⟨Z3689,(R Z7295 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5047 u117 117),Z932,Z932⟩,⟨Z1838,(R Z5806 u107 107),Z1838,Z1838⟩,⟨(R u121 Z2959 121),Z6762,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,Z4231,Z289,Z289⟩,⟨(R Z1203 u20 20),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3315 u120 120),Z6895,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z462,(R Z4679 u117 117),Z462,Z462⟩,⟨Z1487,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6320 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z695,(R Z4857 u76 76),Z695,Z695⟩,⟨(R u65 Z1692 65),(R (R Z5613 u106 106) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6558 u28 28),Z2655,Z2655⟩,⟨Z3735,(R (R Z7469 u80 80) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1038,Z1038⟩,⟨Z1876,Z5852,Z1876,Z1876⟩,⟨(R u57 Z3034 57),Z6804,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4380,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R Z5178 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z519,(R Z4745 u76 76),Z519,Z519⟩,⟨Z1555,Z5426,Z1555,Z1555⟩,⟨(R u46 Z2456 46),Z6376,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3574,Z7168,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4885 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,(R Z5678 u107 107),Z1738,Z1738⟩,⟨Z2695,Z6632,Z2695,Z2695⟩,⟨Z3829,(R Z7568 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4136 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨Z3117,(R Z6840 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z341 7),(R Z4482 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5225 u106 106),Z1373,Z1373⟩,⟨Z2253,(R Z6196 u28 28),Z2253,Z2253⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z564,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z564,Z564⟩,⟨Z1589,(R Z5472 u106 106),Z1589,Z1589⟩,⟨(R u121 Z2535 121),(R Z6432 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7241,Z3632,Z3632⟩⟩,⟨⟨Z782,(R Z4941 u90 90),Z782,Z782⟩,⟨Z1773,(R Z5731 u109 109),Z1773,Z1773⟩,⟨(R u56 (R u55 Z2829 55) 56),Z6714,(R u56 (R u55 Z2829 55) 56),(R u56 (R u55 Z2829 55) 56)⟩,⟨Z3880,(R Z7690 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3999 u76 76),(R Z7757 u28 28),(R u65 Z19 65)⟩,⟨Z873,(R (R Z5013 u106 106) u109 109),Z873,Z873⟩,⟨Z1824,(R Z5782 u106 106),Z1824,Z1824⟩,⟨(R u57 Z2945 57),Z6748,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5133 u20 20) u84 84),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6056,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6879,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4614 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5291 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u46 Z2304 46),Z6272,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3471,(R Z7080 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4817 u76 76) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1650,(R Z5538 u117 117),Z1650,Z1650⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,⟨Z3696,(R (R Z7302 u80 80) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4052 u20 20) u84 84),Z35,Z35⟩,⟨(R Z942 u20 20),(R (R Z5058 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1852,(R (R Z5819 u109 109) u117 117),Z1852,Z1852⟩,⟨(R u121 Z2963 121),Z6772,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R (R Z4275 u90 90) u106 106),Z294,Z294⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2105,(R Z6112 u80 80),Z2105,Z2105⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4704,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1497,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1497,Z1497⟩,⟨Z2407,(R Z6334 u80 80),Z2407,Z2407⟩,⟨Z3530,Z7146,Z3530,Z3530⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4862 u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5643 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u119 119),Z6572,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3763,(R Z7484 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1047,Z1047⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨(R u121 Z3055 121),Z6811,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4399,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2212,(R Z6152 u104 104),Z2212,Z2212⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1559,(R Z5439 u117 117),Z1559,Z1559⟩,⟨(R u46 Z2465 46),Z6394,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,(R (R Z7197 u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R Z5698 u117 117),Z1751,Z1751⟩,⟨(R (R Z2715 u84 84) u120 120),Z6644,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3835,(R Z7589 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4150 u20 20) u84 84) u106 106),Z156,Z156⟩,⟨Z1106,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1106,Z1106⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨Z3121,(R Z6844 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z361 71),(R Z4523 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R Z5237 u106 106),Z1378,Z1378⟩,⟨Z2257,Z6208,Z2257,Z2257⟩,⟨Z3413,Z7051,Z3413,Z3413⟩⟩,⟨⟨Z605,(R (R Z4774 u76 76) u106 106),Z605,Z605⟩,⟨(R Z1600 u87 87),(R Z5482 u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,(R Z7251 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),Z4955,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5754 u106 106) u107 107),Z1790,Z1790⟩,⟨(R u56 (R u55 Z2833 55) 56),Z6722,(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,⟨Z3885,Z7702,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u76 76),Z7714,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4983 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R Z5762 u106 106) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u55 Z2839 55),Z6734,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z6016,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),Z6856,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4559 u106 106) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z5270 u106 106),Z1388,Z1388⟩,⟨Z2264,Z6224,Z2264,Z2264⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R (R Z4789 u76 76) u90 90) u106 106),Z620,Z620⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z6472,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,Z7270,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u76 76) u106 106),(R Z7777 u104 104),(R u65 Z24 65)⟩,⟨Z909,(R Z5020 u106 106),Z909,Z909⟩,⟨Z1830,(R (R Z5790 u107 107) u109 109),Z1830,Z1830⟩,⟨(R u121 Z2951 121),Z6755,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z265,(R (R Z4188 u20 20) u84 84),Z265,Z265⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5142 u20 20) u84 84),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6072,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3260,Z6888,Z3260,Z3260⟩⟩,⟨⟨Z440,(R Z4643 u109 109),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5342 u90 90) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6300 u80 80),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3500,Z7100,Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R Z4839 u76 76) u106 106),Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z5561 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u55 Z2632 55),Z6524,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3716,(R (R Z7434 u28 28) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5066 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,(R (R Z5828 u109 109) u117 117),Z1860,Z1860⟩,⟨(R u57 Z3019 57),(R (R Z6788 u80 80) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4319,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2147 46),Z6126,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3325,(R Z6927 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z496,(R (R (R Z4733 u20 20) u76 76) u84 84),Z496,Z496⟩,⟨(R u126 Z1536 126),(R (R Z5392 u90 90) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,Z6356,Z2437,Z2437⟩,⟨Z3550,Z7155,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4869 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5663 u106 106) u107 107),Z1723,Z1723⟩,⟨(R u56 Z2667 56),Z6592,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3782,(R (R Z7526 u28 28) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4126 u20 20) u84 84) u90 90),Z87,Z87⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1919 u109 109),(R Z5972 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6822,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4434 u107 107),Z334,Z334⟩,⟨Z1361,(R (R Z5198 u90 90) u106 106),Z1361,Z1361⟩,⟨Z2245,(R Z6176 u80 80),Z2245,Z2245⟩,⟨Z3373,(R Z7011 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R (R Z4757 u20 20) u76 76) u84 84),Z550,Z550⟩,⟨Z1574,(R Z5460 u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6410 u28 28),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3611,Z7211,Z3611,Z3611⟩⟩,⟨⟨Z769,(R (R Z4915 u20 20) u84 84),Z769,Z769⟩,⟨(R Z1762 u106 106),(R Z5711 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2815 126),Z6668,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R Z7594 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7741 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5004 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5767 u106 106) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6739,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4170 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,(R (R Z5125 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z6864 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4583 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1392,(R Z5276 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6244,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3437,(R (R Z7072 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z626,(R (R Z4798 u76 76) u90 90),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2598,(R Z6494 u28 28),Z2598,Z2598⟩,⟨Z3665,(R Z7285 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4027 u76 76),(R Z7825 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5032 u109 109) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5795 u107 107) u109 109),Z1835,Z1835⟩,⟨(R u121 Z2956 121),(R Z6759 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4215 u106 106),Z271,Z271⟩,⟨(R u56 Z1191 56),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2049 56),(R Z6084 u104 104),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3302 126),Z6892,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z453,(R Z4660 u117 117),Z453,Z453⟩,⟨Z1481,(R (R Z5363 u90 90) u106 106),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3506,(R Z7118 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u46 Z667 46),(R Z4847 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1674 1),(R Z5577 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,(R Z6548 u28 28),Z2647,Z2647⟩,⟨Z3727,(R Z7461 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z5071 u20 20) u84 84),Z1027,Z1027⟩,⟨(R Z1869 u104 104),(R Z5837 u109 109),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3030 57),(R Z6796 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5172 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6136,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3331,(R Z6939 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z514,(R Z4740 u76 76),Z514,Z514⟩,⟨(R Z1547 u90 90),(R Z5402 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2452 u107 107),(R Z6364 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3568,(R Z7164 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u76 76) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z5671 u106 106),Z1734,Z1734⟩,⟨(R u56 Z2678 56),Z6614,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3805,(R Z7547 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R (R Z1923 u109 109) u117 117),Z5984,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3107,Z6830,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),(R Z4474 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R Z5214 u109 109),Z1368,Z1368⟩,⟨Z2250,Z6188,Z2250,Z2250⟩,⟨Z3380,(R Z7029 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R (R Z4761 u20 20) u76 76) u84 84),Z557,Z557⟩,⟨Z1580,(R Z5467 u106 106),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6424,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7222 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨Z1767,(R Z5725 u109 109),Z1767,Z1767⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6694,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3866,(R Z7633 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3986 u76 76) u90 90),(R (R Z7749 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z5775 u106 106) u117 117),Z1821,Z1821⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6743 u104 104),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z6044 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6874 u104 104),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4598 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5287 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2299 46),Z6260,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3446,(R Z7076 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z647 u109 109),(R Z4807 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1639,Z5520,Z1639,Z1639⟩,⟨Z2610,Z6504,Z2610,Z2610⟩,⟨Z3690,(R (R Z7297 u28 28) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨Z1846,(R Z5810 u107 107),Z1846,Z1846⟩,⟨(R u121 Z2960 121),(R Z6764 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R Z4239 u117 117),Z291,Z291⟩,⟨Z1222,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z6104,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6896 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z464,Z4686,Z464,Z464⟩,⟨Z1490,(R (R Z5375 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2401,(R Z6324 u80 80),Z2401,Z2401⟩,⟨Z3524,(R (R Z7132 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5625 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6560 u28 28),Z2659,Z2659⟩,⟨Z3754,(R Z7472 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1041,Z1041⟩,⟨Z1879,(R Z5864 u117 117),Z1879,Z1879⟩,⟨(R u121 Z3045 121),Z6806,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4383 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,Z6144,Z2204,Z2204⟩,⟨Z3339,(R Z6972 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z531,(R Z4746 u76 76),Z531,Z531⟩,⟨Z1556,(R Z5427 u117 117),Z1556,Z1556⟩,⟨Z2459,Z6380,Z2459,Z2459⟩,⟨Z3575,(R (R Z7192 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R Z4887 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R (R Z5683 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2700,(R Z6634 u104 104),Z2700,Z2700⟩,⟨Z3830,Z7571,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4139 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5101 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1931,(R Z5992 u28 28),Z1931,Z1931⟩,⟨Z3118,(R Z6841 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z342 7),Z4486,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5227 u109 109),Z1375,Z1375⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1591,(R Z5479 u107 107),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6440,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7243 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z783,(R Z4946 u90 90),Z783,Z783⟩,⟨Z1787,Z5746,Z1787,Z1787⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6715,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3881,(R (R Z7692 u28 28) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u76 76),(R (R Z7761 u28 28) u104 104),(R u65 Z20 65)⟩,⟨Z882,(R Z5014 u106 106),Z882,Z882⟩,⟨Z1825,(R (R Z5784 u106 106) u117 117),Z1825,Z1825⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6058,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3243,Z6884,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z428 65),(R Z4627 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5297,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6276 u104 104),Z2310,Z2310⟩,⟨Z3472,(R Z7085 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4825 u76 76),Z652,Z652⟩,⟨(R Z1655 u80 80),Z5541,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u55 Z2619 55),Z6512,(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3703,(R Z7322 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4055,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5060 u20 20) u84 84),Z943,Z943⟩,⟨Z1853,(R Z5821 u109 109),Z1853,Z1853⟩,⟨(R u121 Z2964 121),(R Z6780 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R (R Z4276 u90 90) u106 106),Z295,Z295⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6114,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4707,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R (R Z5380 u90 90) u106 106),Z1498,Z1498⟩,⟨Z2413,(R Z6340 u80 80),Z2413,Z2413⟩,⟨Z3531,(R Z7147 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5649 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6576,Z2663,Z2663⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1049,Z1049⟩,⟨Z1894,Z5958,Z1894,Z1894⟩,⟨(R u121 Z3057 121),Z6812,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4402,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5185 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6160,Z2213,Z2213⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,Z5442,Z1560,Z1560⟩,⟨(R u46 Z2467 46),Z6402,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z7198 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4909 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5701,Z1754,Z1754⟩,⟨(R (R Z2717 u84 84) u120 120),Z6646,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3854,(R Z7590 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5110 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨Z3123,(R Z6846 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z363 71),Z4531,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5239 u109 109),Z1379,Z1379⟩,⟨Z2258,Z6212,Z2258,Z2258⟩,⟨Z3415,(R Z7053 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z606,(R (R Z4775 u76 76) u107 107),Z606,Z606⟩,⟨(R Z1601 u87 87),(R Z5483 u109 109),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,⟨Z3642,(R (R Z7252 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),Z4968,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1791,Z1791⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6724,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,⟨(R Z3895 u76 76),Z7705,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32027 ok32027)
