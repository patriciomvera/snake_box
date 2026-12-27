import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s28871 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 116557292929078) (lf 286731) (lf 286731)) (node (lf 11074289796) (lf 1008911876090232872) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693419988264484952) (lf 828753601907441700) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 80999653353768227677749252) (lf 15704580202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 109962706092076) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 134699570757644) (lf 51133264076869) (lf 51133264076869)) (lf 3162395)) (node (node (lf 1946361877) (lf 954846690597830680) (lf 1946361877) (lf 1946361877)) (node (lf 105015911211163) (lf 1008922871206674486) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 1044916486538067988) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 103914386186389) (lf 8633941003393546321948) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115943860034904068) (lf 1116994970625966138) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307900137643) (lf 6051198665889813790732) (lf 130307900137643) (lf 130307900137643)) (lf 3375485))) (node (node (node (lf 1597579) (lf 918839882200645643) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1035944469373550632) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 136353133035596) (lf 130305886871693) (lf 130305886871693)) (node (lf 208915397443676) (lf 855785095410728998) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 7527046286980775231620) (lf 83569594925080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 14899789974) (lf 134705744773224) (lf 14899789974) (lf 14899789974)) (lf 3457321)) (node (node (lf 954848893111279748) (lf 9150638986443679940632) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 69823350956087) (lf 15435874358) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134568226422339960868) (lf 882795696045457444) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3490133)) (node (node (lf 14966579355) (lf 954848891365916700) (lf 14966579355) (lf 14966579355)) (node (lf 12027736542807803314182) (lf 8634031095177303195712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726093) (lf 6272586616372495335436) (lf 15906726093) (lf 15906726093)) (lf 900803497418096664))) (node (node (node (lf 10000375941) (lf 1035940073541779532) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 126452293746728) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 128657088397396) (lf 7449862223) (lf 7449862223)) (node (lf 141303889002688) (lf 101166881636400) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433759) (lf 10200989720) (lf 1433759) (lf 1433759)) (node (lf 417827) (lf 1116987274044571692) (lf 417827) (lf 417827)) (node (lf 12691900407449987383320) (lf 1103496268921569316) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3391797)) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 109963645616186) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 882802293115224112) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 15101075601) (lf 1116978477951549468) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852101) (lf 128655746220096) (lf 48933703852101) (lf 48933703852101)) (node (lf 1076488969238724782) (lf 936849886958714892) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954848891969896476))) (node (node (node (lf 684626317392527492) (lf 123152013983755) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 7084387488397454164012) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 15033417824) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 1071984267011932264) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 864774699795087384) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 1035933474257109046) (lf 16644571321) (lf 16644571321)) (node (lf 15101321423) (lf 127555697860712) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 12550643867) (lf 7379535384781250838556) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 1008908577824047162) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 909834885995774020) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 11476983971) (lf 123151745204264) (lf 11476983971) (lf 11476983971)) (node (lf 1044945627757707400) (lf 1008916276150272072) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603)) (lf 94561624227851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 12885426216) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 8634085144969901506636) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775456441) (lf 828759099465662500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112709673787525) (lf 16644104312) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 918828888695078956) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731908) (lf 134701181370404) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3375389)) (node (node (lf 5704491029) (lf 9150539907251877609496) (lf 5704491029) (lf 5704491029)) (node (lf 855787295844155546) (lf 116556688949302) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007363) (lf 101165137199126) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 846763051944411276) (lf 900805694092541980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342661) (lf 109964048269376) (lf 112713432342661) (lf 112713432342661)) (node (lf 129207851638955) (lf 828743704692031500) (lf 129207851638955) (lf 129207851638955)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 105562445217856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122667058085924) (lf 116556688949288) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1062963875027697860) (lf 8486511196778003169364) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 936849888703545382) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 7822194189957278826520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1008900882987483180) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 134702523580428) (lf 53332287332425) (lf 53332287332425)) (lf 3244331)) (node (node (lf 10256632915856606773254) (lf 774704900767809564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 128651317035062) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 1071946880395362340) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 10671595673) (lf 9150593952646429409308) (lf 10671595673) (lf 10671595673)) (node (lf 13893181639) (lf 1008911876358930496) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 8559982881516640485388) (lf 1957999) (lf 1957999)) (lf 83571944226840))) (node (node (node (lf 13221666949) (lf 116557293060180) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 1032232) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 1117009264277127252) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 936853188446388286) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 7822257240352062128152) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 954865381221548086) (lf 12550824083) (lf 12550824083)) (node (lf 14899822746) (lf 134702523793446) (lf 14899822746) (lf 14899822746)) (lf 3522869)) (node (node (lf 12416393353) (lf 9150359765465805717532) (lf 12416393353) (lf 12416393353)) (node (lf 17248559295) (lf 918836585276473402) (lf 17248559295) (lf 17248559295)) (node (lf 8781695141208057757862) (lf 1071953477465129008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539301)) (node (node (lf 1008911880251736208) (lf 954857684640038952) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114912455614661) (lf 7822338331533634011208) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899)) (lf 10469212171))) (node (node (node (lf 900803498022609030) (lf 123153758814219) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 15704342628) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178773) (lf 891820484265033796) (lf 3178773) (lf 3178773))) (node (node (lf 5570207763) (lf 8633977029991542095896) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261784) (lf 1008916274136809526) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 134705744511064) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 6862900449933387776138) (lf 837755299309240348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 1044942874817134660) (lf 136904835915977) (lf 136904835915977)) (lf 3359091)) (node (node (lf 15235113123) (lf 136347495350312) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 109959619313736) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007253) (lf 6125057705276382412822) (lf 2007253) (lf 2007253)) (lf 1008900883859898412)))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 13691027532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1121531563521933496) (lf 882806693040783396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95118293049477) (lf 1032203) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429617172) (lf 16443179144) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3522845)) (node (node (lf 86321931657349) (lf 9150593950447406153752) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 1117015860944044086) (lf 12685107357) (lf 12685107357)) (node (lf 1053968771877191842) (lf 747682209665957914) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3178833)) (node (node (lf 6375596055) (lf 8265060165114212745244) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 918839883811356736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1035937874518523976) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 15033172008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 1008922873220038740) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433745) (lf 9150359763266782461976) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1116987273641754668) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972287513) (lf 1103509461987557396) (lf 48933972287513) (lf 48933972287513)) (lf 3391789)) (node (node (lf 1253401) (lf 954848888546983964) (lf 1253401) (lf 1253401)) (node (lf 105565935485086) (lf 7527136375461634375738) (lf 105565935485086) (lf 105565935485086)) (node (lf 108203214782563847118798918) (lf 882796795557085222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 15101075615) (lf 10469802012) (lf 15101075615) (lf 15101075615)) (node (lf 8486430125394151096454) (lf 1008911878103760960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 828753600296828940) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1053925885017407512))) (node (node (node (lf 319495) (lf 1053958870097805396) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 954857684640120876) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1117015860944076896) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 107764488273988) (lf 3514795) (lf 3514795))) (node (node (lf 1187981) (lf 102264782405656) (lf 1187981) (lf 1187981)) (node (lf 169328146415636) (lf 1053944574500094006) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321693) (lf 134702926594110) (lf 6510321693) (lf 6510321693)) (lf 3522871)) (node (node (lf 85231410240267290920763402) (lf 954848888547098652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559289) (lf 9150503897146556252218) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 114361558433872) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 8265096218100487585864) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 7231871355800711905300) (lf 811091) (lf 811091)) (lf 109960223064104))) (node (node (node (lf 352267) (lf 819211) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 8265006130714777223212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 1032292) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326229) (lf 1044942872669519940) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 7822338305145354944536) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 109959619084342) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348696) (lf 693635715602530324) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205)) (node (node (lf 1279072873654468628) (lf 9150422815860589019164) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 55530505183301) (lf 1116994970223149114) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644907208) (lf 1044943974328762438) (lf 16644907208) (lf 16644907208)) (lf 3408249)) (node (node (lf 3020234789) (lf 954865381221548072) (lf 3020234789) (lf 3020234789)) (node (lf 13758980291) (lf 1053952272424058952) (lf 13758980291) (lf 13758980291)) (node (lf 8121147447) (lf 936849887629803542) (lf 8121147447) (lf 8121147447)) (lf 94567060717612)))) (node (node (node (node (lf 1335431) (lf 12482723851) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 13690830888) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323595) (lf 126457528238156) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007675) (lf 1044936279626416164) (lf 1007675) (lf 1007675))) (node (node (lf 6346382602072256233604) (lf 702645111464624152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 116559775957036) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 134703731507274) (lf 16577716423) (lf 16577716423)) (lf 3211559)) (node (node (lf 702645114753925252) (lf 83571340247064) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864795044787617948) (lf 819254) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134568226422340206660) (lf 84671522865178) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342675)) (node (node (lf 1564831) (lf 8265096193911231774748) (lf 1564831) (lf 1564831)) (node (lf 954875284611965060) (lf 918839885556187200) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742765) (lf 8559955859918876213260) (lf 7315742765) (lf 7315742765)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 109960223506504) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 819240) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1117009263874310228) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544365527102) (lf 936849888971980842) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695883) (lf 954846689523843096) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 128654404042796) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769369) (lf 101166076616740) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 84122774184073) (lf 10469310492) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369022) (lf 8486367067296275890234) (lf 21475369022) (lf 21475369022)) (node (lf 128108608643239) (lf 1071947979906990118) (lf 128108608643239) (lf 128108608643239)) (lf 3440993)) (node (node (lf 12953297041) (lf 128653330300956) (lf 12953297041) (lf 12953297041)) (node (lf 57729259987013) (lf 1116998268758032448) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 828759097855049740) (lf 131407344877742) (lf 131407344877742)) (lf 83571944439832))) (node (node (node (lf 1368199) (lf 14227767307) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 1053936877918666796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 128657893703776) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 114361558040656) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 8265006119719660945432) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 918839882200645686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 102815008792731) (lf 10469425180) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 8634031091878768312378) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 936853185225162814) (lf 66527500755017) (lf 66527500755017)) (lf 3441003)) (node (node (lf 11208532131) (lf 105557411676200) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 954873080621727816) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669)) (lf 327691))) (node (node (node (lf 1400971) (lf 15436144742) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 9150449846254446313516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 136355146301546) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 1044949469739286608) (lf 3277079) (lf 3277079))) (node (node (lf 801725406134829203) (lf 112160387203096) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103916399648923) (lf 1035940071326974006) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821471) (lf 101165002981396) (lf 17248821471) (lf 17248821471)) (lf 3162439)) (node (node (lf 10537361557) (lf 7822284264148849655836) (lf 10537361557) (lf 10537361557)) (node (lf 97926090784102505085681668) (lf 128655343566906) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609002) (lf 127552476479576) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 8265096220299510841420) (lf 15772278987) (lf 15772278987)) (node (lf 16712130791) (lf 7674611231267590848538) (lf 16712130791) (lf 16712130791)) (lf 105557411676171))))) (node (node (node (node (node (lf 286739) (lf 9060515894) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 105559827677224) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161192) (lf 828755800930730020) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81000833945388945089052676) (lf 15704342539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 134700107628564) (lf 51133264076821) (lf 51133264076821)) (lf 3195163)) (node (node (lf 46731190542357) (lf 8486457120597125791768) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 116554944118838) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 693636815114158102) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 10537312397) (lf 105563585773596) (lf 10537312397) (lf 10537312397)) (node (lf 117111478853827) (lf 7822320312737077985344) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059)) (lf 3391869))) (node (node (node (lf 1335443) (lf 954868683179196480) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 1053958868151468072) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 13691240524) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105589) (lf 882806693175001126) (lf 2105589) (lf 2105589))) (node (node (lf 139275) (lf 1053925882802274328) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 8634085127377715462188) (lf 16040583343) (lf 16040583343)) (node (lf 16510599318) (lf 134706147426414) (lf 16510599318) (lf 16510599318)) (lf 3522857)) (node (node (lf 1237015) (lf 1053925884144992280) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 126452293746742) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 936838891574001700) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 12819095703) (lf 1008892085149630492) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 116561118134336) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906726061) (lf 7010456379322219577356) (lf 15906726061) (lf 15906726061)) (lf 918817895927611416))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 15704342568) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 1053958869493825620) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 1044936280431722544) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 83571339870232) (lf 1695903) (lf 1695903)) (node (lf 417811) (lf 864793387331960886) (lf 417811) (lf 417811)) (node (lf 14966939803) (lf 134701180977188) (lf 14966939803) (lf 14966939803)) (lf 3424565)) (node (node (lf 10268876937) (lf 774704904525938716) (lf 10268876937) (lf 10268876937)) (node (lf 12953575609) (lf 900822188511789114) (lf 12953575609) (lf 12953575609)) (node (lf 131407143297191) (lf 936845488643768368) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 864778000343957648) (lf 94561624227880) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 57729796874309) (lf 136352327729216) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007735) (lf 101164465717260) (lf 1007735) (lf 1007735)) (lf 954848892238331932))) (node (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7822257251347178405932) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1117015861346893920) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211535) (lf 7674728344649111994430) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 7822320290746845429784) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 12885426230) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 1103509465208782916) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 10671579283) (lf 7527109337371195686940) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 8486511182484352008250) (lf 15235326147) (lf 15235326147)) (node (lf 57731139051561) (lf 936856483760046148) (lf 57731139051561) (lf 57731139051561)) (lf 3309935)) (node (node (lf 12013854883) (lf 6711328808) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747592) (lf 1035937872303915080) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1859763) (lf 7453367392674450538516) (lf 1859763) (lf 1859763)) (lf 837764092583575563)))) (node (node (node (node (lf 1106053) (lf 442379) (lf 1106053) (lf 1106053)) (node (lf 56627600613411) (lf 105561572507688) (lf 56627600613411) (lf 56627600613411)) (node (lf 51132727140365) (lf 123158993305676) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303956185273) (lf 7305703376888051138596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95118293082253) (lf 16643981323) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8633995055385167888428) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731860) (lf 134701315588134) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3391773)) (node (node (lf 83418980732527781374738436) (lf 954846692342661144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846779546229620890) (lf 123152013983798) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007331) (lf 855766401699790870) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071986469458690250) (lf 7010429357724455305228) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506557))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 123152013983784) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 8634085149367948017748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 101166210547750) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 8264916047727113371672) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1035922479141126188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 909804098797781004) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 10268893331) (lf 85765531172892) (lf 10268893331) (lf 10268893331)) (node (lf 105565935583406) (lf 16643981366) (lf 105565935583406) (lf 105565935583406)) (node (lf 65427989127239) (lf 792724803009511462) (lf 65427989127239) (lf 65427989127239)) (lf 3342681)) (node (node (lf 12953313437) (lf 1008892086894460956) (lf 12953313437) (lf 12953313437)) (node (lf 15503794375) (lf 8634085138372831739968) (lf 15503794375) (lf 15503794375)) (node (lf 69826438324327) (lf 8781343810401557757964) (lf 69826438324327) (lf 69826438324327)) (lf 83572212662296))) (node (node (node (lf 13221798021) (lf 116554944118795) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 837764092583657516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 1035951066443448416) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 104465953390654) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 8264979098121896673304) (lf 5435957261) (lf 5435957261)) (node (lf 102266595197074) (lf 1008908577555300406) (lf 102266595197074) (lf 102266595197074)) (node (lf 1654938) (lf 101166210834470) (lf 1654938) (lf 1654938)) (lf 3359031)) (node (node (lf 828746454143238280) (lf 837755296490635292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559225) (lf 8486421110491804434490) (lf 12953559225) (lf 12953559225)) (node (lf 9076843046387410583718) (lf 104465953783870) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359079)) (node (node (lf 1008911880251703440) (lf 1008900880973791272) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007715) (lf 7674584206371291693076) (lf 1007715) (lf 1007715)) (lf 1116978478555529244))) (node (node (node (lf 1138699) (lf 126452897726564) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 837764097147093036) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 1117021358502264932) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 109957874253878) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 666609719791747084) (lf 53332690051161) (lf 53332690051161)) (lf 3522881)) (node (node (lf 1286173) (lf 8486340029205837201436) (lf 1286173) (lf 1286173)) (node (lf 55530236715075) (lf 1008908579568877626) (lf 55530236715075) (lf 55530236715075)) (node (lf 136355080093896) (lf 1071964472581406788) (lf 136355080093896) (lf 136355080093896)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 8456159272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 126457259802696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 828752501456273430) (lf 2023543) (lf 2023543)) (lf 94564711235595)))) (node (node (node (node (lf 1597573) (lf 918836583665713163) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 954875276826345512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 1117004865827799116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153058410180968632) (lf 891813892295540772) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 112710479093893) (lf 1138814) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 954857685714108460) (lf 11879702695) (lf 11879702695)) (node (lf 16376307908) (lf 134702926200894) (lf 16376307908) (lf 16376307908)) (lf 3178789)) (node (node (lf 117108525703317) (lf 1053925882802765848) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559213) (lf 123153758814262) (lf 12953559213) (lf 12953559213)) (node (lf 59930430971941) (lf 765696608175472666) (lf 59930430971941) (lf 59930430971941)) (lf 3211601)) (node (node (lf 6375858207) (lf 918820092602056732) (lf 6375858207) (lf 6375858207)) (node (lf 918844288368394372) (lf 8486421113790339317824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 7674512144379207122956) (lf 1941613) (lf 1941613)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 123153758814248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1035944469373681748) (lf 5436465227) (lf 5436465227)) (node (lf 14093884496544902529118) (lf 1044926379995103270) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695889) (lf 774702707247513624) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 94566456524844) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865689) (lf 134702523662358) (lf 66526426865689) (lf 66526426865689)) (lf 3440941)) (node (node (lf 48929945346069) (lf 1008892084880736284) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015844126878) (lf 7822284280641524072506) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 936839991085629478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342687)) (node (node (lf 10537345169) (lf 1116978477548732444) (lf 10537345169) (lf 10537345169)) (node (lf 1646665) (lf 1035933474257403968) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 828755799320117260) (lf 131407411994831) (lf 131407411994831)) (lf 10201653272))) (node (node (node (lf 581639) (lf 1053958868151468043) (lf 581639) (lf 581639)) (node (lf 59926672416811) (lf 1008900880973873196) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 123153758847072) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 837753102030815256) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 12482723894) (lf 20669825044) (lf 20669825044)) (node (lf 6241820749) (lf 104465953677374) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 10404098780955983101962) (lf 1008892084880850972) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17248559281) (lf 918836587021303866) (lf 17248559281) (lf 17248559281)) (node (lf 66527500755045) (lf 12349145176) (lf 66527500755045) (lf 66527500755045)) (lf 3342697)) (node (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 954873078876897352) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 7674593213570546450452) (lf 811059) (lf 811059)) (lf 116557292929064))) (node (node (node (lf 614411) (lf 1138788) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 864785693166534700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 128658296356966) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162391) (lf 936857580050448454) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 918817893578801176) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 954875276826345526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348688) (lf 738671711876317204) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227973)) (node (node (lf 1279072873654468620) (lf 837755301054070812) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 55531042054213) (lf 102263037919290) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 114358336815184) (lf 1925227) (lf 1925227)) (lf 3424633)) (node (node (lf 55528357437477) (lf 1008908577555300392) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523800679) (lf 6272631660065350516762) (lf 8523800679) (lf 8523800679)) (lf 94566456066059)))) (node (node (node (node (lf 1597575) (lf 1116994971229945914) (lf 1597575) (lf 1597575)) (node (lf 126455515504774) (lf 112158642372648) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082829) (lf 1035940072937799756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 8560226089090658467876) (lf 1007725) (lf 1007725))) (node (node (lf 7526974222789667537028) (lf 85772107743256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 134704134160464) (lf 14966907031) (lf 14966907031)) (lf 3260711)) (node (node (lf 954848893111279762) (lf 126454038577176) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564735) (lf 136347495727158) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206628) (lf 747687707224096804) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391829)) (node (node (lf 1826975) (lf 954848889621086236) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 8781316788803793485836) (lf 7315693645) (lf 7315693645)) (lf 702645114081869848))) (node (node (node (lf 10000343173) (lf 954875280248963148) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 136347495727144) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 116556689080404) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 101166478983210) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 1008889885857595416) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 9150638997438796218412) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1103489671851704356) (lf 66526426767385) (lf 66526426767385)) (lf 3178801)) (node (node (lf 101715094462613) (lf 85770363011100) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369008) (lf 105565599039546) (lf 21475369008) (lf 21475369008)) (node (lf 131407277777095) (lf 882798994580340778) (lf 131407277777095) (lf 131407277777095)) (lf 3490145)) (node (node (lf 15100780689) (lf 1053928083168247836) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852103) (lf 105561572802624) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 8560081960708442816524) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 85770967105564))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 11543167020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 9150639026026098540640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 1044949475108126800) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 864774698050256920) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 954868679756480566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576312652513787934) (lf 16443179096) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506491)) (node (node (lf 10671595675) (lf 1116978477548355612) (lf 10671595675) (lf 10671595675)) (node (lf 5570601027) (lf 116560715481146) (lf 5570601027) (lf 5570601027)) (node (lf 66527500754985) (lf 104462732165182) (lf 66527500754985) (lf 66527500754985)) (lf 3457387)) (node (node (lf 11476967587) (lf 109955995058216) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 1008916274405441608) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007267) (lf 792714904183635988) (lf 2007267) (lf 2007267)) (lf 1138728))) (node (node (node (lf 1663115) (lf 15435874315) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 864785694911365164) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 15704506474) (lf 48933972369429) (lf 48933972369429)) (lf 3293463)) (node (node (lf 1220629) (lf 9150503878454858579992) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1053954470104891446) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821457) (lf 855765302188163092) (lf 17248821457) (lf 17248821457)) (lf 3211591)) (node (node (lf 10537361549) (lf 8265006121918684200988) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 1053944575842664506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288167125515646877738) (lf 1071984263790706792) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539321)) (node (node (lf 94569074278532) (lf 102263037575208) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772246211) (lf 954875277900152908) (lf 15772246211) (lf 15772246211)) (node (lf 2040055) (lf 936849887898239002) (lf 2040055) (lf 2040055)) (lf 109960223064118))))) (node (node (node (node (node (lf 548883) (lf 6711328779) (lf 548883) (lf 548883)) (node (lf 11544076420) (lf 1035933474257109032) (lf 11544076420) (lf 11544076420)) (node (lf 51132458688581) (lf 954875279644983372) (lf 51132458688581) (lf 51132458688581)) (node (lf 206716307161176) (lf 7453250307880231714852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017446539126980612) (lf 1117021359509012586) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 134700241846294) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 1677893637) (lf 8634031073187070640152) (lf 1677893637) (lf 1677893637)) (node (lf 855787295844221098) (lf 1053958868151468086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181492323) (lf 765694409152217110) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 12684861589) (lf 9150449837458353291292) (lf 12684861589) (lf 12684861589)) (node (lf 117111747289283) (lf 8265042170506912530496) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027)) (lf 3416479))) (node (node (node (lf 1597587) (lf 954868679756480523) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 14227767336) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 1117004866230616140) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105581) (lf 891813892429758502) (lf 2105581) (lf 2105581))) (node (node (lf 385035) (lf 10200875032) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16510402710) (lf 1103472078054785036) (lf 16510402710) (lf 16510402710)) (lf 3162411)) (node (node (lf 84022336846697872777953286) (lf 136349643374616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405487) (lf 15704342582) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273482311) (lf 90169081004068) (lf 57731273482311) (lf 57731273482311)) (lf 3178841)) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 9150539929242110165056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 7305604284502109274124) (lf 15906480301) (lf 15906480301)) (lf 954846692946640920))) (node (node (node (lf 13221601413) (lf 1117004866834595916) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 128651317035048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 136353669906516) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 882809992917844030) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 7084387477402337886232) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 900822184887795766) (lf 3959873587) (lf 3959873587)) (node (lf 1818826) (lf 1103509463061299236) (lf 1818826) (lf 1818826)) (lf 3473717)) (node (node (lf 12416393365) (lf 8633850931400998748188) (lf 12416393365) (lf 12416393365)) (node (lf 12953575601) (lf 7822338323837052616762) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394310) (lf 96766150770736) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 1008893188419813520) (lf 864785690750451752) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 57730333745221) (lf 12885934144) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 7453340366678639755276) (lf 974947) (lf 974947)) (lf 1008892084880637963))) (node (node (node (lf 900799099506311300) (lf 15033171979) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 837764095402262572) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 15435874404) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244303) (lf 882809986475393086) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 16644513944) (lf 1116998268757737526) (lf 16644513944) (lf 16644513944)) (node (lf 1827023) (lf 1103509465343000646) (lf 1827023) (lf 1827023)) (lf 3440961)) (node (node (lf 12550660251) (lf 7822257242551085383708) (lf 12550660251) (lf 12550660251)) (node (lf 13624729795) (lf 8634085135074296856634) (lf 13624729795) (lf 13624729795)) (node (lf 66527500509225) (lf 107761267048516) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)) (node (node (lf 15235080355) (lf 126450682740776) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 13422592072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 135256306630834) (lf 7674728321559367811092) (lf 135256306630834) (lf 135256306630834)) (lf 954857684640038923)))) (node (node (node (node (lf 1138821) (lf 136348502523958) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 1008916274136809512) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 1008918475173527628) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153058410315284712) (lf 8560081973902582349860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112710479126669) (lf 16644137080) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 112161729380396) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 134701584023594) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3440925)) (node (node (lf 117108257235091) (lf 1008889886126374936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559227) (lf 1035951066443415606) (lf 12953559227) (lf 12953559227)) (node (lf 15772442819) (lf 882787999464062998) (lf 15772442819) (lf 15772442819)) (lf 3457357)) (node (node (lf 4228112411) (lf 900805695837372444) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071986469458690218) (lf 7231790286609372577804) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1035951066443415592) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 123159530176596) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941693) (lf 999900283486847014) (lf 1941693) (lf 1941693))) (node (node (lf 1187975) (lf 774702705502683160) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1053936877919043628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 1103472078591655956) (lf 53332287332377) (lf 53332287332377)) (lf 3326251)) (node (node (lf 10671562903) (lf 864776894657396764) (lf 10671562903) (lf 10671562903)) (node (lf 105565935583390) (lf 1032246) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731273252903) (lf 101166210940966) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 15100797085) (lf 1035913683048103964) (lf 15100797085) (lf 15100797085)) (node (lf 15503777987) (lf 123158187999296) (lf 15503777987) (lf 15503777987)) (node (lf 13503516619794991923246) (lf 828752500785184780) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035911486239457304))) (node (node (node (lf 7231862348606289805445) (lf 116557561495636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 864785690750533676) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1053965465221365856) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 909834889216999492) (lf 3326211) (lf 3326211))) (node (node (lf 5436219409) (lf 837753100285984792) (lf 5436219409) (lf 5436219409)) (node (lf 20669939748) (lf 102261292744758) (lf 20669939748) (lf 20669939748)) (node (lf 6510321749) (lf 134702523875376) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 1269787) (lf 864776894657511452) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 8633995063081749282874) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266164902) (lf 107764488667204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408231)) (node (node (lf 1008911880117485712) (lf 94564711235624) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 110514274869385) (lf 112163608428616) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 738671708655091732) (lf 1007699) (lf 1007699)) (lf 85770967695388))) (node (node (node (lf 106507) (lf 126453166162020) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 128651317035108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227925) (lf 936856480538820676) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 9150485864056349065240) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1053952271081603126) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 765688911594078220) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 15944730714125) (lf 8633913981795782049820) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 1053944574500438074) (lf 55531042021443) (lf 55531042021443)) (node (lf 16644907238) (lf 936857583271673926) (lf 16644907238) (lf 16644907238)) (lf 3252619)) (node (node (lf 1351717) (lf 864793387331960872) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 128656283091016) (lf 13893214411) (lf 13893214411)) (node (lf 8523817079) (lf 828753600967917590) (lf 8523817079) (lf 8523817079)) (lf 11543085067)))) (node (node (node (node (lf 1138823) (lf 954865381221548043) (lf 1138823) (lf 1138823)) (node (lf 95668720124038) (lf 1008918473160097832) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114897932) (lf 112158642569292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1040507) (lf 936849888569327652) (lf 1040507) (lf 1040507))) (node (node (lf 112711552835717) (lf 136348502573176) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 8486457131592242069548) (lf 12819243183) (lf 12819243183)) (node (lf 16376307860) (lf 134703328854084) (lf 16376307860) (lf 16376307860)) (lf 3227941)) (node (node (lf 117108257235077) (lf 10201366552) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559197) (lf 126450683117622) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 792718205939744794) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 1302683) (lf 112160655638556) (lf 1302683) (lf 1302683)) (node (lf 954873085387358340) (lf 112163071557696) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742821) (lf 666609716570521612) (lf 7315742821) (lf 7315742821)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 13422911560) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 126450683117608) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1053958868151599188) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529086) (lf 828759099868315690) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302667) (lf 837753097467379736) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 792723702625468452) (lf 66526963769417) (lf 66526963769417)) (lf 3457325)) (node (node (lf 153937533673492) (lf 85768618180636) (lf 153937533673492) (lf 153937533673492)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 91268592631846) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375457)) (node (node (lf 12953297049) (lf 85770363502620) (lf 12953297049) (lf 12953297049)) (node (lf 44535120453701) (lf 1053947873035321408) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994799) (lf 7453250294686092181516) (lf 131407411994799) (lf 131407411994799)) (lf 10200743947))) (node (node (node (lf 1122439) (lf 1053958870366240852) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 94564711317548) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 126458870415456) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 7527136356769936703512) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1116994970222805046) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 134703329247300) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 10404224881745549475850) (lf 85768618295324) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9445602264933595545776) (lf 8265096210403906191418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273498697) (lf 127555697967208) (lf 57731273498697) (lf 57731273498697)) (lf 3359083)) (node (node (lf 2886000675) (lf 94566456066088) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 679987) (lf 747678907909849108) (lf 679987) (lf 679987)) (lf 6711214091))) (node (node (node (lf 1155211) (lf 136348502524004) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 8486367059599694495788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 136354877866086) (lf 5704933395) (lf 5704933395)) (node (lf 3211543) (lf 8560226107782356140102) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 8486421091800106762264) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 1008918473160097846) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401323098192) (lf 747678911131074580) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260741)) (node (node (lf 10478164980977407000588) (lf 7379562406379015110684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1044949471886901328) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 6778331173) (lf 102261292744744) (lf 6778331173) (lf 6778331173)) (node (lf 15772262603) (lf 13422805064) (lf 15772262603) (lf 15772262603)) (node (lf 8523800631) (lf 828753601236353050) (lf 8523800631) (lf 8523800631)) (lf 102263641554998)))) (node (node (node (node (lf 1204363) (lf 102263642112058) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 128656551526476) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007709) (lf 828755801064947750) (lf 1007709) (lf 1007709))) (node (node (lf 7527046280383705464964) (lf 9150287705672744402968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 954857687458938924) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 16442785880) (lf 16577716375) (lf 16577716375)) (lf 3309863)) (node (node (lf 954846693886673028) (lf 1035911485635477528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8456536118) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134550210374361710628) (lf 792723703497883684) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424597)) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 954868680830386240) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 6493929530858903093260) (lf 7315693613) (lf 7315693613)) (lf 83571943850008))) (node (node (node (lf 11074084997) (lf 1008918473160097803) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 8456536104) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 882806693846089776) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 83569595039768) (lf 1433735) (lf 1433735)) (node (lf 450611) (lf 136350985551916) (lf 450611) (lf 450611)) (node (lf 12691792317210304249880) (lf 1103490771363348516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309873)) (node (node (lf 10268893321) (lf 774704901438930972) (lf 10268893321) (lf 10268893321)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 101166882029616) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)) (node (node (lf 15101075613) (lf 136349911810076) (lf 15101075613) (lf 15101075613)) (node (lf 57729796874311) (lf 126456722931776) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344681134) (lf 882806691430170636) (lf 131407344681134) (lf 131407344681134)) (lf 837755296490422283))) (node (node (node (lf 110511187370117) (lf 116557293273172) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 1116987273641377836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 1053965466563592288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293453) (lf 1071971072872398928) (lf 3293453) (lf 3293453))) (node (node (lf 1450129) (lf 8633941001194523066392) (lf 1450129) (lf 1450129)) (node (lf 136902151184537) (lf 1008911876090232886) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913288357932668928030) (lf 12349038680) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522875)) (node (node (lf 102814874558611) (lf 85770363125788) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 57731273269289) (lf 1044939576282251326) (lf 57731273269289) (lf 57731273269289)) (lf 3539307)) (node (node (lf 12013838499) (lf 112155286749224) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249747652) (lf 123158724870216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007219) (lf 882806691967041556) (lf 2007219) (lf 2007219)) (lf 136348770959400))) (node (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 7822320301741961707564) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 1117021358905032810) (lf 51132995625029) (lf 51132995625029)) (lf 3326231)) (node (node (lf 1946329107) (lf 918817895323631640) (lf 1946329107) (lf 1946329107)) (node (lf 105015911276715) (lf 13690830902) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752589668560) (lf 882786899952435220) (lf 140752589668560) (lf 140752589668560)) (lf 3227975)) (node (node (lf 12684861595) (lf 864776897073512476) (lf 12684861595) (lf 12684861595)) (node (lf 97926681115941660810297348) (lf 136351925076026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407546245347) (lf 5534689831825006821388) (lf 131407546245347) (lf 131407546245347)) (lf 3187075)) (node (node (lf 11544076450) (lf 918839882200645672) (lf 11544076450) (lf 11544076450)) (node (lf 8634004080183119200394) (lf 8486457149184428113996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023655) (lf 7674701303260138422298) (lf 2023655) (lf 2023655)) (lf 112159246352438))))) (node (node (node (node (node (lf 548899) (lf 126452897726518) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1053947873035026472) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1008918473428697164) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307046488) (lf 8560054952304818077732) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 95117487743109) (lf 1117021359777448042) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 134700510281754) (lf 51132995510293) (lf 51132995510293)) (lf 3277083)) (node (node (lf 5704458261) (lf 116558433779736) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221082) (lf 14227767350) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772475619) (lf 792716006916489238) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 12684861581) (lf 864776898818342940) (lf 12684861581) (lf 12684861581)) (node (lf 117111747322053) (lf 8633977051981774651456) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419)) (lf 3441021))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929636) (lf 1117009263874179112) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130305886822541) (lf 1008922871475208276) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 909828290939273254) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 7084324427007554584600) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 135254830006422) (lf 765688910721662988) (lf 135254830006422) (lf 135254830006422)) (lf 3195179)) (node (node (lf 10256524826167014998022) (lf 10201579544) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405471) (lf 1117021358502264886) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 1044925282631090212) (lf 61029942616135) (lf 61029942616135)) (lf 3227993)) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 13490512067) (lf 954868682575216704) (lf 13490512067) (lf 13490512067)) (node (lf 130307833036972) (lf 7453178237092054122508) (lf 130307833036972) (lf 130307833036972)) (lf 954846693215076376))) (node (node (node (lf 11074183301) (lf 112158642372619) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 16643981352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 14228111444) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 891817192172601406) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 7527109335172172431384) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 918836583665713206) (lf 12550824099) (lf 12550824099)) (node (lf 1818778) (lf 1044925281758674980) (lf 1818778) (lf 1818778)) (lf 3506485)) (node (node (lf 101715094446217) (lf 94568469331996) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744817) (lf 8265060181606887161914) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 1044931879700856880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533)) (node (node (lf 1008911880251736216) (lf 918828887084204072) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 57730333810761) (lf 1116998269160849472) (lf 57730333810761) (lf 57730333810761)) (node (lf 974931) (lf 828752501322055700) (lf 974931) (lf 974931)) (lf 10470088732))) (node (node (node (lf 900803497552822404) (lf 123154363039840) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 8633913990591875072044) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 126452293746788) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 900803495069286424) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 105561572507702) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826975) (lf 1103509466014089296) (lf 1826975) (lf 1826975)) (lf 3473729)) (node (node (lf 12550627475) (lf 8264979100320919928860) (lf 12550627475) (lf 12550627475)) (node (lf 15235342531) (lf 123157785346106) (lf 15235342531) (lf 15235342531)) (node (lf 13282128667113555558440) (lf 999906878543347780) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 12013887651) (lf 442408) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1117002666804543560) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7674755343157132083220) (lf 2040053) (lf 2040053)) (lf 1008900883591462956)))) (node (node (node (node (lf 1204357) (lf 9060728886) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 109957874253864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 1053954470105088076) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153058410315284664) (lf 855785095276511268) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112711552868493) (lf 1106046) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 918828890439909420) (lf 7449600047) (lf 7449600047)) (node (lf 12544200348022960848916) (lf 134701986676784) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3490077)) (node (node (lf 117108525670547) (lf 123155503644696) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 15033172022) (lf 12685107373) (lf 12685107373)) (node (lf 15772442787) (lf 738675010411200538) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 4228112407) (lf 7822338307344378200092) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965122) (lf 8265060184905422045248) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1071986469458493610) (lf 7305577262904345001996) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1116998269764829248) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1053965465221333032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 9150593983432754987092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753864851644) (lf 1044936279760633894) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 11543543852) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (lf 3375405)) (node (node (lf 711652314142883974) (lf 918820090991149084) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864796144299262110) (lf 136347898544182) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 855775197792813094) (lf 61029808136231) (lf 61029808136231)) (lf 3293535)) (node (node (lf 15100797081) (lf 1053928081826021404) (lf 15100797081) (lf 15100797081)) (node (lf 15503843527) (lf 9150593972437638709312) (lf 15503843527) (lf 15503843527)) (node (lf 13503584176538449985582) (lf 8560027917512914272268) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1053925884748972056))) (node (node (node (lf 188423) (lf 1035944471588290644) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 918828887084285996) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 15033204832) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 8633913979596758794264) (lf 9731940489) (lf 9731940489)) (node (lf 20669939732) (lf 1035930175722176566) (lf 20669939732) (lf 20669939732)) (node (lf 6510321741) (lf 134701986283568) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 32437673631771) (lf 918820090991263772) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526449) (lf 112162668904506) (lf 12953526449) (lf 12953526449)) (node (lf 9076870067985174806694) (lf 108864000294982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615)) (node (node (lf 1335331) (lf 1053936877918584872) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 9150503904843137646664) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007667) (lf 828753600833699860) (lf 1007667) (lf 1007667)) (lf 85770362912779))) (node (node (node (lf 221195) (lf 1106020) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 7822284272944942678060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 16643981412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277077) (lf 8560226106682844512324) (lf 3277077) (lf 3277077))) (node (node (lf 10403094675) (lf 900803496814116888) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 13422362678) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517712) (lf 675621317093015572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821)) (node (node (lf 51129237069845) (lf 102265050841116) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412161093) (lf 12483067962) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249672) (lf 108860778676294) (lf 15638249672) (lf 15638249672)) (lf 3375481)) (node (node (lf 6778298403) (lf 900822184887795752) (lf 6778298403) (lf 6778298403)) (node (lf 129206509478091) (lf 9150639012831959007304) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147495) (lf 855785094336987158) (lf 8121147495) (lf 8121147495)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204359) (lf 102261292744715) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 112156897542184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 8634112166567665778764) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007723) (lf 101166076330020) (lf 1007723) (lf 1007723))) (node (node (lf 112711552966797) (lf 6346382606463792283672) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 8634031084182186917932) (lf 16040468655) (lf 16040468655)) (node (lf 134154714382484) (lf 134703463071814) (lf 134154714382484) (lf 134154714382484)) (lf 3162407)) (node (node (lf 117108525670533) (lf 1116976278525476888) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 128649974808630) (lf 12684992669) (lf 12684992669)) (node (lf 59930162274341) (lf 882790198487318554) (lf 59930162274341) (lf 59930162274341)) (lf 3342673)) (node (node (lf 1302679) (lf 918820094346887196) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 9150503900445091135552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742797) (lf 8191020978444014092300) (lf 7315742797) (lf 7315742797)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1117002667811340360) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 128649974808616) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 14227898452) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902398014) (lf 8560081977201117233194) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433739) (lf 864774695634255896) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 1035922480751755308) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287234073) (lf 134702523777060) (lf 53332287234073) (lf 53332287234073)) (lf 3506477)) (node (node (lf 10268893333) (lf 1053928081825529884) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028272) (lf 864793389747929146) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 1044926382142717990) (lf 128108608643271) (lf 128108608643271)) (lf 3408225)) (node (node (lf 15100780697) (lf 126454307012636) (lf 15100780697) (lf 15100780697)) (node (lf 48933166964805) (lf 12885721152) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344877774) (lf 8560054939110678544396) (lf 131407344877774) (lf 131407344877774)) (lf 1116976279532273688))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1035922479140749356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1035951068054077536) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 936859785516154954) (lf 3178765) (lf 3178765))) (node (node (lf 1187977) (lf 7822284261949826400280) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 102263037575222) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241755165) (lf 134703463465030) (lf 6241755165) (lf 6241755165)) (lf 3440955)) (node (node (lf 10404224882845061103626) (lf 1053928081825644572) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4765294659) (lf 954865382295502906) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 882809989696618558) (lf 57731273498665) (lf 57731273498665)) (lf 3391851)) (node (node (lf 3422871587) (lf 102258474139688) (lf 3422871587) (lf 3422871587)) (node (lf 114912455598217) (lf 9150539933640156676168) (lf 114912455598217) (lf 114912455598217)) (node (lf 13651140118577370775602) (lf 7231916391796985692180) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1105960))) (node (node (node (lf 1269899) (lf 136348770959460) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1522262859110170642) (lf 15436071014) (lf 1522262859110170642) (lf 1522262859110170642)) (node (lf 3227927) (lf 1044943972181147718) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 8633995044390051610648) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 112156897542198) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321425) (lf 792714907404861460) (lf 15101321425) (lf 15101321425)) (lf 3342661)) (node (node (lf 1279072873654419468) (lf 7527136358968959959068) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55531042021381) (lf 1035930177333149754) (lf 55531042021381) (lf 55531042021381)) (node (lf 109412288176133265261609034) (lf 1071971069651173456) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473785)) (node (node (lf 6778363941) (lf 1053944574500093992) (lf 6778363941) (lf 6778363941)) (node (lf 13893198019) (lf 1117002667207360584) (lf 13893198019) (lf 13893198019)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647)) (lf 102258474139659)))) (node (node (node (node (lf 1335435) (lf 102263037575179) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 116554944118824) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 9150639015030982262860) (lf 112713566560397) (lf 112713566560397)) (node (lf 893021) (lf 828759099599880230) (lf 893021) (lf 893021))) (node (node (lf 7527046286980976582794) (lf 774702701744554008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1008900881242652716) (lf 12819226791) (lf 12819226791)) (node (lf 16510599366) (lf 134705073684574) (lf 16510599366) (lf 16510599366)) (lf 3326247)) (node (node (lf 954848892909928580) (lf 128653061865496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1053968763756265526) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134568224772871192612) (lf 101166076723236) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473749)) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8486457142587358347328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 6125012663782550487052) (lf 7315497005) (lf 7315497005)) (lf 864774700399067160))) (node (node (node (lf 13221568645) (lf 112159246549068) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 15435874344) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 1035944470984310868) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 936849889374634032) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695879) (lf 1053925882802389016) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 11543756844) (lf 483379) (lf 483379)) (node (lf 12691900403601361141784) (lf 909817292937314340) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3375413)) (node (node (lf 12416393367) (lf 7084324429206577840156) (lf 12416393367) (lf 12416393367)) (node (lf 12953575613) (lf 864793391492759610) (lf 12953575613) (lf 12953575613)) (node (lf 135805324288199) (lf 855780695350951984) (lf 135805324288199) (lf 135805324288199)) (lf 3375461)) (node (node (lf 15101075609) (lf 10470015004) (lf 15101075609) (lf 15101075609)) (node (lf 57730333745223) (lf 1035933475868033088) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678)) (lf 864776894657298443))) (node (node (node (lf 110511187435657) (lf 116556688949259) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532859376786243596) (lf 94566456148012) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 136354475212896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3326221) (lf 127555697705048) (lf 3326221) (lf 3326221))) (node (node (lf 1712273) (lf 105563317338136) (lf 1712273) (lf 1712273)) (node (lf 12886417560) (lf 105559827677238) (lf 12886417560) (lf 12886417560)) (node (lf 1843423) (lf 134705745166440) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 954865384040333370) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 891820487486259268) (lf 66527500738633) (lf 66527500738633)) (lf 3260783)) (node (node (lf 15235063971) (lf 116553870131240) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651)) (lf 8456044555))) (node (node (node (lf 42334217805837) (lf 126452897923174) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 16644030584) (lf 46734814781461) (lf 46734814781461)) (lf 3408153)) (node (node (lf 5704425491) (lf 8265096191712208519192) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276699) (lf 112158642372662) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 81372987981844) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 86322065875085) (lf 8486367050803601473564) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 12483280954) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900334283) (lf 5682263784414951669772) (lf 130307900334283) (lf 130307900334283)) (lf 3219847)) (node (node (lf 94569074278532) (lf 954868679756480552) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 7674755346455666966554) (lf 2039929) (lf 2039929)) (lf 112155286749195))))))
set_option maxRecDepth 524288 in
private def p28871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1435ac7670d693f760688075013602640e18fdd0b4a0c4c1384fdd81a201d404d8099038a070c2d2826b1d593efe02b81971f7d3ede2d282709f1b015c0cb813d1f6d3a3631f83131d191a1e7c686869fb7037c2364efb807a3bea030c03b00c11a063be86809fb301b40648257005e02027ebc2771fab034c15b4fd3804a0e5a7dec07703423ef27e8c1f51d253f3e14982b49f9b065c0634fcb825a12927e4c3ab09493a8e01f8ea29f8f015401e80649f43030c7d04fc5807a3afa7e1c19709453f061e980649f7f04f40974fbd81c23eee22380c69eaf3d5c0424fb992960c844af4fb7825e003c7b7406182720182337c7610cdd3ed62f68f3e8e0f1dfc3834fb380f20a440634fb181a63eba388c71108bd3ebe02c8293018d3eb605980c505693eae06880c69f5302cc15b4fa78e2211727d2c44f0b793e8e14e85bc8cc302bc06082b4815319840544fa1818216f23b5c7850ed6175a7cfc31f13ad3e7605780c1056d3e6e32586848cc7002405486630c853e6606284708de71db43794f9783b609d27b4c0ed1ed11c0e36f87029eaf3d5c05441fb8086098c0ed81fa845f0bb41174f4380b23d0a7cac071045d3e4e154833a9f230c7c19b4f8f8f261b563c286d49f1b1d843554f8b81ba0ada7adc7170dbe197a133c07501a6099c7ad4f898ee61b927c3c6031f0b18843b887850f053e0e36286a18ece1a82328c6510e413d0e1498f429f0311cc2784f7f8bda180a793c5f10c060b5c11183368da73c9c36947738eea1dca38dc7850e353df615f82ce9ef70cdc795cf2b0da53de615f82cc9eef154c7494f75858a0c8c1784f4781a23d1a7b9c4490b791e3e3c8878f1e693dc615f82f10da61e443b786029edf035c09e80609edb11240634f6b833e0cca7aac0cf1ea93da602b81a3025d3d9e0a4834301ae070a7b2c2bf1ec91a963be86a4824f013c0934f65859a3c641784f638f221b4a7b0c0c306653d7e1668f3f9e66180a772c03b1dc919663bf86589d2f175c3108e970ed118de79f86369ebb3cfc79a46558caa1e3c78e4f5b80860262493c07100a2075449382310d331a64353c77f0d4d3d6602889269eaf19843be86569eab01d401c80989ea700e401d81888dfb1db437e492783aa084235ec183038519de48d89270b56247a333c443018d049609280a88c971db433b41258cce3b8409242ad855a192c35e4f5183b207fa7a3c07503063d1a339c77d0ce5199602786649e9f0a7c10ac05904293d363b086869e97015403046838efe1a0a37cc77d0df1198e3bf86629e930a541a2832e8ccb03ac323c0a90cca191c33b81268d3703b409746798cf21d8434d466b8efe19aa34ec64b0d391d5e3c982058f0a1d5a0fec1fd002208127a3c04101313d1605780b106653d0e0ec821480cf01540334ea7807e3a9a7a0c6351e7f1e3c32a87818f021882743c39b09490cb62f68e8686570cb4060832a8da317a41c384928ca7194c3684f199e321b4a79ec5e90c1d07960f181e50bc93cee2f385690c19194632887789e7313442784f37811a10c279ac5ed1e393cce3b886c18f0a1b02327c7730c9e1b9419b4f31854e0cda790c62109e63c843c14f2f8e76194437483389e5b3b4c0144f2b8caa1b820ffc04303fd3ca62fa86369e4f195437083389e4b0ce416c8f238dc21b2e3c886ca9e431e1439b4f1f8bd2044c24a4f1d8c2a18da361c6c30672193c3724f1b8f1e3c663c886be9e2f0b3c76ac6211daa1b0a78ac2bd041a0b5a38ec7750e393c4e32786cf05b13c461838309058e091a787c68d1e1b1dd43614f0b804600942884f0983d20a741234f078bb63a62782c299048d3c0e2d083f5085111ce3b987750e7111ae23580b308e53c062fa832105ad3bfe0ee81db06153bf6183830b00f2076c14d82469df7015406c80609df303c408c4ef7826e03b408c4ef5982230842a98c189de7284c601856117f51aee35d8d73077a35ba309c63b0c251aee7748d75077e35b234bc11900460802155c2ab0d2e1df435d4ef1861e0c2a777c5fb0c213bb6189862e9dd702cc06181c49dd30f1c1dd8d709dcf016c2fe83b09dcb015406b814300c53b8e37f8ee18ec219e276fc05b08963b761d8853f8a6e14fc2f24edb817202fc0144ed98a423b5e31087431dab1dd43c34ed383ba077c2f24ed18bfa128402d844b07613b3e2fd860c9d9b3b342d285a10a3e140c55c4ecd8b4a2aba765c0d7032e04f40e14ec988aa031a763c5df09453b1631e86129d8717e43084ec181ae065c09e81c49d7f035c02a814900c1073605680bb0391071e0e680af038d29e653c830f16793af627b844708e13aee15b8eb98182072275bc05501b2019275ac05507b20192759c0dd069e0ada758c2970b7d3abe27d862e9d5b18fc3174eab894612842fe8ea9888a016c1e4835f07613a862228ea09d4f015406d83d700c93a9602a844507a20ec2751c05501b60f5c0314ea187a211c274fc621066e1e0c3c286e29d3b17c425c86049d370c5c3174e99862a18ba74bc7910f013a560f082449d27180c28d8e918ee21d063c287409d1f188435a87670f113a362d2862e9d17118c23480c69d1317b430a854b0a9e15442d48e878c0618d4742c76f1d071e443c74e818be2181273fc5c9059939f62cc8a429cf71864162831d05dd08760f082990439) (ReplayFast.packedGroup 6 0x66419850a383120722850c6e30671427e1a1909d833202c41984647809e191a84dc04b040142660258028a12f0ac418985a5011e09d213ec27d03a6093c1185095887e149c1cf5093818a02cc10b801100c9421622590848af3067c180832e857315e418d822b06090ace15c80b105651b9678686e4a1230834710508f8a02146a39fc6df0e7d1e5e278873b0f2d423631e862e824303bc0b4411b8242003c08d508b85360cc2844c0d508dd421e16e860ea10b0d941d8439985a2174c28f438f871e004c1cc5083857a1b2416650818e421e0a83fc595206d41f62e98518a0f71c6c3a085190ba2122283cc4d306ea104a83bc31f05e541d604b907382c20622838c5a90c6541be31f84fca0db0af419082d8a0d71c643aa857a8e971d2c357506987ea4072833c6d71e1a3df2832c23d1de1418e26c84c6a0c30fd4262505f86d2124a82ec71d0915416e2f68604865f0a6c19750598ee2181282bc7730916171c3025055822e125a819c4d12065414e255848906d210c422b84f4a0a30584263504f861e18ba826cf890671412e0dd81ad018d41260848174a08f1ae412e50458eaa1c62821cf630d1141062ed858ca07f08f42c642f58f020afc7b182f4a07b3e14300503b847a0c1281cc2bf05e940de0398071206140d67c28604a06701bc0368172a063140c2bd4f6b85360c047b54fab80ea3eaa817c045013540b602382009fff037c7ff46598cb21bea7ddc19b01be3eea815c5070b1540a601c809aa04f13942625025833a03cc0b450238b4a10ba810cec50c26072280fc0d91d6b00fc75a501d89be131280dc0ef032a05e40b45019819600c420480848d7b0314236426981ba09a435e501781c20ad27f0c50f1fc1144628885e484d33d1c0c1804104d204842f4834ca02b0a54198436786ce17921a6c353069a18ba481c3ab1205404e22283b091e31214478501181c20ada807c3cb0761403676a82d0a01713dc0e5500981da04ec08c5007834a04ba802c5a10b213f3602b8fcca007140428f4345868a400614a8f8a9fff13dc0e44151834e0ca2001c2ed050e1a043528151000608ca1a3c3470c5d0546176818d02a13ff614a82b69ff70c9c0634ec9834e3b227fcc5bf0b7a3fde28385909feb0d5c1ce4fef88aa3fba764c2a31d913fce15f82ee9fe310240414fa7804e0802324c2cd0d821b8c19b426d824e3b84324426b84da09ac31742ab85560842381c2110d3e1c0c1d040a981523e9a7f7c2a30b7d3fb6242810a9f37049c7cd81528cdf19bc3244feb88a60d7c1d84fdd807a3d2a7e0c357073d3dd62d1827084e7062c075812684df09cc316826e9ee316843174f6585d60caa7aeced70a3d3d5e06a842501393ca61af83949ddf168c13a464b8c96049a76fc6210dd60ce21b1c3630bc93b7630582e09da30a8c1984ecf859a0b5c766c6cb0d7d3aee06b814300763d2a493c3d31f8d1e4602081831fb904a607581288f1b01b47ab46378c2a18da3c5c5f11ee11e262c98ecc8f0f016c76e47859da2128a3bfc3651dbd08be038822e8efb18547ae432d8c2a0cb23bac5e71ddd1aee2a886ba8d2f011c34b476d81ba3aea3b4c05b1f811d9e14289268ecb18647b247638c323dd23adc6151e5115ee30b857a8af3185c2bc45778c2e15da0a8c06f02a1083e028820e810b01b4042423180e208c20a9c06f02a5055e03781568743014c1d0439f80a60e7a040c06d01010fae03983ea873b014c1ce43a580a60e921d1c0530745084e0288212842301441084129809e04a21f4c07307d1020e0368082846701c411946338c2a18ca177c61905dd0bd630c82f485e7186417942f18c320bc231ac6150c6918e630a863882ab01bc0aa474f8bce3b3a030c05700c11d0e3ba874e8d9f1dd4367473d8eea1d0a393c7850ed11c2e3c2870a8d631e14358468b8f0a1a2a322c76d0c891c163b687268d2b1db434a466d8eda19b2054c77d01511bb63be87048dd71bb437546dd8dda1b72364c6ed0d911ae637686b88d471bb435146918dda1a4239dc73d0e751c8639e87208e1f1cf4387468f8e7a1a3a3aac7670eb51d463b387508e1b1d9c38647458ece1d122ebc7910bad1d2e3c887548dbf1e443a544778dbe11da3b0c6df0ec91d4e36f87528e671b7c399472b8dbe1caa38bc6df0e2d1bde36f86f68e631cc43b1472d8ec21cb2394c7610e51190e3bf86428de31dfc37846218f1a18823c1c78b0c411da63c186208e331e24310464d8f0e18822ebc7690bad11de38c84768013193400446498c920022322c6450011190e32180089fd3033c01c8f4a9edf01547b74f6783323d9a7f3c5f91e753cf62fd8f3c9e1301e47844f0580f23c12309c5e70c253b0e2f38ec29df3011c77c4ec58bce3b12750c0db1d413af606f8ebc814301d4050409d80ea02721fec07b07f9086602c8218842f016410b421b80b2086a125c0790495091603c8244848f01e4123424980f2092274ac0791d2918362f3860c892b17a424a43b180b60ec2097c057025d018e02a806280d30154034409b80ea026a04cc0750131027e03a809e892717a424944978bd2125a032c05500c918462f386108c1f179c307416980ee05a27b4c13b1ed13ade01e8eb6843b016410e4fe580ae00e47b74fe380ae065c09f812e8d37065c02b81370d353f8628680289fbf)) (q (ReplayFast.packedGroup 6 0x198e03780eb0316198a8c7c03f07b2018a8c6c1c50e3e070a8c5c59b0a3146262f78501220e180a8c3c59b1d25461628085530c061dc43a0876b0c36146234ac65b0d2a07e28c1c17b013546063198e850c0945fe07d849490b7042442d517d81ca049a8bdc191024d3b761a88edca2f312541c85177830e18ba325c0e50c953d1e016816d02151e46336868484d309a47a382650f2145d602d80590bfa152a042c25701091cce3bb860689b7136c399867ca2e708b473d51718ca2181a8b7c6c905a545b626c8d02a2d7180c8b4cf33059d459e1df83c51abd45762ce81f705a63d6686b85209ae30a147ac40bf8766016c02a80bf0d76459c8ae8d70a2cf016c02a86bb0766459c8ae8d78a2cf016c02a86bb07660eec8ae8d74a2cb1e3c7bf51639a9e354c1dd8d50817f02fc27b8d02a2c335c41db8d68a2bf3cfc869515da2a644ec2b550dba1b63df205fc0bf10c5453e2e482ce90fb1dc436090d2817f13a48a783b3017e02b402d805510fa11c46b6512f8d8a1a841144d778a06165428d487d876602fc056847110f934de2ef84a49a6744bc69b487da29e44ec05f80bd00b201546998d73096a454c43e852f0b7e35da8adc5010a31454e2fe913c8a9b1b0416945498a9a177c2a4514f80b601548a791531a9d45662f68632a2af0fd42c55153a276454c25a84a9096e216c3db9155828a12528a9d14f00aa016c6b751518b4a025c218514fa29e44ec1d98570a29f0ef41dd80551af1453618f8f3487d30d741f44665831619928a5c77122931b04166514783ea3de28a2c1f70b3a1482440c5a11101439e2ce90e68cb319640415143820e1242324c2bd0c91450610f8d44a27f435c166513d80b6015c252513b80b6015c2fd84a4a27302ec056913783960c540e2513586421d6c899c33722631bac3cc512f843e351a896cf0d0e7144ae7a5912980220852893c30f060d44961ab83b7073908460e8828d0421448e22983b0a243039c0b68152a23f079410a511d862218ba094c18b0251446e068817b0131446605680ab06c201240145117850a084a3b0c3ed204d1ab606780648b5b08c435687610b5944568268606a22713f46818e8aa2231c643aa8576a21f443c44c81071335443e08081091201441e3b887410a313bb6186862e8e47166c883471f8c7e3bb2246c03b00cd0e661b98399091a17442ea851f21ae0b3a1ccc71f0e461d143648398a21b174c168510b86e644262818518a197171c2e490caa20f0dc42af8518a20b066435551038aee1d5c31951018bda180287fc3f5085d10562cf807f0e321c3420a507d9e1a1cf483e82cea1fb18941f7842ca1f70c5c2d2809704e93f4e0078fd2a1f30c8419c4ff780f601e47fb50f78e921a8c11350f583ea423a879ce1d1c4e15d471850f18c7a1d3a877c3ab0a9543b63268f0d059943ae26c84f2a1d3095c6d950e783e61482872c07b00ee1322871c01f04291a0e34184f0a1c31c8424450df8b5218d286ec2cf21b71b243bd8604a1b3146c86bc7450d89435615e8101059d434e15e82ce9f9317f47e447db8fb6158443950d19daa3de27fccff90b1d433e3b886c11ef14336281851aa0af133425587830c9a1c8482b47c380ea00740068077023a06223d3c0fb03111e6e3cd810102121e9a3cdc79b020e1f0a865c48b21930b3c863c6c90e45431615b826ea1871c643a28518a18309d485fc0b701560ada85ec00d2177007c1004f139e261e5285cc2d9216f194c3bd50b588e210b2859c2bf1e2d42c603d8077099542be668862e9e4b17c4162831d1e4942b62fd860ea0bb41743265081a1021222855c5fb0c7a183a807c293201d42a6022809ca14f188c851c1e703d2179284fc5e503d20c2a807c1d9042d3fb6070846e9fbb0d7c80744dd89da13727b2c5f30c693d3e06e8f4d8332031a6f4c34f0565367606e8d198336031a15ac2910569345e06b8fdc97d7157c5f54d158b3a3b62689c5590aa62f923c7c78f0edd3446748860286cf12641b34d0380ae340a687c5030a3d341e20184011b1934167c28e809a07016c250409f8686027c16f4cf1808e04722a1c543042d0bde05881ca813f17841a18145027e128c84f8d03013e01f417b46838e761e0a17bc19909be428c19583110391027e1a18131013e0bdc0c580eb024e19d43418f6502ad33be01a8fec8b5f15d42d746ab80f20a6c063436b8b42163217bc09f0686178409f84a3213e12940a2814906560b1c7a7832b05ee066468190a3058e0b2417e82eb0332340c02d8451026201d47d5827b052a33bc355802b008a34540278cf11a2634646888d171a1e039403881d5090a087c1278f950d5219b434a87050c8a042c0fc816b06d6072427484bc9a070bfc195409f83320d0c09f809f1a0640546ce4d038bc204fc252805b094611440a481991f560a546834cef808617742f08ed300ea0cac16486aa813f04fc0a2814919de427c1a1832b03320d0c76882c705920bfc17b82fd05d6178409f84a3028a05241a18199214e02dc13d829f214634142f084a50d5642ac04f46ab80b600a41b284ca813f178425284a30bc6010c6f486ab1e9a132c854858d0842168c04f816b1a06039c0aa4de9846609f40ea8de8a157178425284a30ae6132c854c05b08a20d941fe802909be024c0e450a389be428a853c343214b) (ReplayFast.packedGroup 6 0x1d1e8708746938b07dc0fa89c4a5733b5c88450578212415a95bc2150a9d4ad6083848a9cff1b2473f52b389520dcc24452b18b5617cc3195059857a1dac82c52af86ea41ea956c4ab22154aae0839206a553053418452a789562c2a952c59914e54a1626a9284a54717642ed8544a54307c450f4ff181b23fc2864d0c909214a7e15e919905994a0e3268f0d2505498e9318746a53b07d44ea529b899a254a7bbc5010bde3dda94cc2bd0bee175a798c31b1e614a5e86b82d2a52b140c30b82bd0bea4a1c36286bf0e8a175c23e8d0ea52707dc927d24f1d01452e0fb82bd22961812948c6050ee21d043608d0f090e0b4a806cc7d201a2c9a947c2d3059e17542e4848f0a2a180a946c5fd0756127a7e7c55f1f9d497e2f7925ea51712ac81a528983ee4a1e15e82cca2df45bc3105285a4fe314a941c1f705a54a062ca92808aef14142d58576a107420c310500d8c2a0af48064c0f8d920b42545cc0f0b3a166c5454c0f955a167c60752818b32165c54451eba3d6153a93fc4ab24fb0424903527b932249e44c784cf133149e626884d717f1264626984cd09aa264293bc043013549d65c684d712f149ce1908edea4e3435c168526f854e09c2936c4ab240d49ae22184fca40f432c90352038642480a934c5d5091d499e2cb8595180d49962cb85951825498e3908490a38f41ec8e34f339e6618028afc5ef0ab6457a930c14d098d497e2a98602a4bb1b1c36487210c421734247525b8b3640da895d12b091d49661b2844b07f9495e1ee803f07c549560ca81990611494e34586e2a4a33b5c28d524f857a452a926c09504e9444630b85030b2a4442925c5fd0bc949268358870a48f1a6c2505245888611c2921cf7d059e0af45664a358aca156451a4ad1857a2b42920d1f70c0948fe03d8493092a0d840878028a47b48ec5ed84bb121948ee25a84b911cd48e60618330a0ab0e3482a52378626423291ac0ef023120de05f8836a4670c848eb523181f63df2917c14d207148b60128013023948ae25590530c0d48a607d82cea44f0af4168522588ce031a911c107059d48862f3863b0c5d487e153833aa0631654818521d8ac2291290dc5f5064218d290cc1a9018d485e07d814d031148562e28600a0a71dc43bc871b0e76414a909c5fd093d48462fe854ea32f465c7f9520f8c3242ca906c48f0e421d1a7dacfb51ef947568ea8794a417434c904cf1b0c69481e30291898ee21b0438d9188a40b037c23852038d86434a8e6c615239948062a88544a29f1c9c32687711e1a453c30151ff8bf6127a8fecf0d05a547ee35f82cca3f316ac61e51f78a9a1dc28fac10923e12f4e01482c90bc91aee35d8bd2a3e741ec3b851f1a1a61b9419d40a9819a02a28f7c5031fa315847e851ed802608028f5c5d90c5d47a608388cea3cf0ac413c508d8bce4232239c4730c0d479681c8f191ef1478e3c78604a3c3119427e51df88ce47761c48430a3b71b24167487d90fa3a028ecd1691d01475e8268e80a3ab1dcc7bf51d3937a042462251d19e1a0b3a8e7c195018d473639387711efd472e30a91c98e4e471e3b89100a38b0a4415b51c38ee218028e0c491218e0b4a8dfc5951361465e7c78634a32b165461b506b8c2e16548355189891644ae2ea82ce85eb186417a506b8a0641aa885c6150bda40d27c2cf850c0d41d630b9034882b135c20a478b8c321e2a81bc5532311137621b84dc9fff168c8cb4f4781ce3d1a042c02f01093fc6149912a9f9f16548854beb8aa62faa7a7c0cb1fe13c2614a8f4e9d2b0c4483a422f850e08ba0f1c1e30431381614b8eb29a1f16546874df781b23f3a2a1c2a10a8537ce190875a997f069c7684cab83363ffa3b4c0d90ed1329e29c91948ebb18ec85646ad80721ab235cc2dd21551ade2c28f088d5f0a6474a41ff8b2601cc0368071206e168c3f6887103ee097435c86b703fe32ac31041ff8d6e40dc438875d00da01cc2c980710b461fb40fb825d0d5e3d8c8dc881907fe01bc0ff8df71c0a010c0b080a083ff1adc81b887100da01cc2c980710b461fb40fb825d0d5e3d8c8dc88190d72090c0ff8cbf0c411ade81b887100da164c03885a30fda07dc12e86b90b021adc65386208d6f40dc2c0887100da164c03885a30fda07dc12e86af1ec646e440c862d00de1adc2618df31dfe07fa35bc06d0b2601c43f6825d0d6e1abc7b191b910321a3c828806f00da05cc3e451bd87fa0d8424b51bb82c213228dcc06f00e240e281bd037110546de22a829d018d1f660f887d8a08b3c3c16750378c2e164c4389045206d411e0fb825c8ebb21c42c9806d00e246dc42185a111061fb481b81f7208e1d728dbc5a5108546d62ab81f30b3a423a8d9c293043546c6011800f040146be0ec8218a35b0d5c1d051ab889e0a742c385baa22f075488b51a9808e047a8d3d1a518d2166c60e51a58b2e16546084ee9922a23e41ba89069a27036415b4bd39aea3ba46bc498997a604244c44be397ce344c5f15029819e40a28d1c1a1024146862f28363233f142c014519d8a76448a782c1e11e09466e2d0850d07e6162a8ccd19903e207d44a15199925207dc49a45b98bfa15122dbc5b7018a16e28cbc23d04e146562ef85db03ca0a4c10b5193808a02628c8c3c1081200c4065843506ae449437d86fd0de21c541bc84ad08b5))) (q (q (ReplayFast.packedGroup 6 0x1b143a2905f1a1d46f624b8189083e46f29b6c0fb1e2d4c16982851aa6d317f42f2919f8a12467a9a2c5950c2e07dc3268f0d0e7a4db2995ca91096622aa96cc385092d478e2f691e28e671ccc28d52b7847e4a56188905102c2139c84550cd8b2a4332782c561149108fe188932b047d3bf619882a3053e1522123c24726e92c9e2d492b68f4f4a5484143278b521522123c2f718be0bdc3d38abc847f05841858efd048e3c141888161061607a4183832720a213940dc823e8f4f4b643d382bb099a0bdc9bc934926b51e9e96c82f7099a4de49a4831102c20c1c185831b04561e9c9a29377164d4d161888161061608ac183831b099a4de4393936920d61e4c2e483e7268a3c723d3c7a7165d4dee1d583dca6df0f9c2654f1182c20c442f09051099642c427284e71e2202f4058936f03954de62ce859515754dde0b085f520c618da9bac2f718dd4dce066845c8b73178c2dc47338e8a1cca9b8c4b9120d4b6617b8c44945b154c2b08a2ca0b317c482c5291a522120424192d8a6db343c24282d2a6d716742ca8a96a19b180474890cca18f431c24751d18372031a84fc37506e62f323acc37506e62f2a17bd36b189e4dac62c85e7062205842fd90b120a2427c27284e709960aec164913b07ce0bdc31e8eed0d7204bc9b681b90842031c0c4832501f60c24115903123a21d629b7d36524b20ff42528013026e4cd29b2c16106220fc49b29320a6d70bdc9b5937118da185458b86b9057a179c31e936f0bf60c440b09051213e3bb427384cb059204bc9b6841d0842124c0c48c3501f6133478b53718bce0bdc31e936f0c2e4dac35c85fb06220584828909f1dda139c26582bb059204bc9b6841d0842124c0c480fb1e2e133461b5223857a488a94ec1f725394dae17b86b90bf618f42f3831102c242c48288eed09b2139427384cb213e164c89d83e705760b24097936d0372107421080c70926062419280fb061208ac9b58615059e3c5c36284cd0eaa40c4620536b859e1b1436387550e76311c81884cd26d6248a9b7c59322391e9e0fb82bd0f4d4db62fd925909491e5e3cb8f1ca6d712b427852dd89264b7424a5309a61216642ca8aaea6d307dc3d353679be63c6e78d92868d6707dc359825ca6c707d49b142f78bce0c440b082f70bf6414427284cb213e49641fe82c900260d8499a8493023a04dc25242f782c2179c18885fb2162414427384cb22760fc484f93211e224d9417b509fa13e091a95cc61725714d96088809303114d8e94390d7219944fe89f90cca6c30ce49afc6e5059d4d761068532a6070e1c981522588c248929adc1f721d928de0f88a36a6b305842655357820e4cfa940c0d700d12a2e9408a8aa6ab0a8488f4e858c0a3a1431a5353896e2f5a9a8c0bf10654d3e33586faa69b11645ea534b808a0622845c30b21160c1a852c30b0536429299cd34b185947e660084cf1882185c39387930ee2311c99c8f7f22b212d42a885a923f24cec5ea534b89a6302a788c3311e214d2630a861718f94d1e22683fca673310499c8b06a68b13648dd5343899e3002877c5fd21dd4d061d583e2a67f0af478b533d8b8e40d2955c4b325554cee1d585b8a673185c6825337a66e167c2cb8a96a66f2ffc2cc8a84a66b0624068809c97bf2f7c4765333895612bc25988e497bf12b42588bdea66330c425a8bd8a65f0af42f882d69d571a6c755491192222e6a5c1c2a9066d244625a8b8291db244447684a912114c5605a9314a16b01d403d80ab017242d23d0c0bf0f41005603b8015264d4cb69908304847f00640f5823f018d4cae03b801f048d4ca62f685f10bde2c8a993c307061201e4990532580ee01e41845323815602d40e55321858e0b24014531f80ee01d40c4531d831203440e546b7860a1adc2f2531b86c20ff298cc5ed21b93d96267910a857314142d582b91ec923a625c84b51e3e23a2954c22b255147f62ea91fca26744cc31a531783e20b3298ac0c1034e3c42976c2a10a9548a611592eca3fb48a424b46b3a3fa1aca989c10925f91e9e32687191e1a1ad4168825d00fa1e9a988c1f1250d4c3e393833b8dc60cea986d30102ed468601482c723414c2e0fb8ed8965317b42f88b28a61331a42ce8ab8a5bf4b7c2e185cf21b94c1e7bf91499d261dc42e99148a60b172489f53038226125a980c68d0d223c3431085cf059d4bfe86b908ea5fb13440b852fb8b3a4bca97cc1f703ea272a97bc10124054bd6786910ca5e707dc84152f183ee07d44e952b7848e17842a792b71e0a0a7c184424786160c1c14d8246a5df341458e44ef88b213ba976c31b0611399e1e383c5077e399a975c5e306093e067c08604a08b0af4080904502e94ba6249836925794b9e7488600a5cb124c24a92e386c24b860248392a5bf40d432685c923a14b761b480fb25b14b6e0f88a2aa5b34a5c68752d78bfa4682952c59525494b561b480fb092d4b4e86c82d2a5a345fc86952cf864248cc27592cd867244c43ad52c5a58a133c2688992a5974b245c784d712f54b2626784d112ed4b1e26b8932a58b301c26b89a2932f265c60684d71355265e26784d1132d4b0e0258047092d1d5e1548e9e8aef16ac2bb87571ec94b062cb859517f5193e3278602a57f07d465b46498642192295ec5951a22442295dc5770eae4ac2870c59d0e4d) (ReplayFast.packedGroup 6 0x43fe2d090fe96f718545bd4125809e04929cfc033077e0d5c28a848506f919960378664a73b00f4796539b85620abc06353998076018a9cbc1091ef94e5606f8f6ca72741343015391820243726cec2971b394d7e9af9338a203499463c478f8f1e44028f3c08b23cd4e3e01f8066a71b1634357854ea66335949988d78a68b12949a284a2a7170afc18f9364811b02342164015862202d405b833100290276067809c916b0c7c45a5389898a132c81381a1018d4e1e0cc832ea6874d0c5e35209863e48247bc425b845a096a0bec17d270b137c2635383857e4df29c0c24f066d2dee30c861716f543a62e48f1c9c7701dc03c830a9c6b0c7c5c14e039c6a43a47014dc39c7639041288dc2919701ec465537f86420c7c525537d863e0bc29bcc15f098d4dd614882970b194dae11682ee9e9f00c47a7412f833a03cc09748cb86c200a2464c8cb095623229b2c6c305994d4e14f82168b830a8c2e0534588a20ec2836c5f520d94d0e5c0831d165d4ce618f8338a6630ee46b7531582be4c54995d34709954c5626284c707fa057c76d4ecda50e3b34836530782b6131a900c5ed2172416a572d20115c92b1618f8ac49f3f27ac4fd831d141527b60f891e493b327b47cf89d897a32f4468f422783e2089a979c1f11ef14bbe0d384a0a303390470b824f1c753d5e1de8d4e94fb29fc2558a7c9d0b4ca481a4d3d808a3d5a541ca83154e12a454d4bd1a5de34f24f6c321064627b23e8c0bf0fa1239647288e309722f42472c4b3095623925efc5ed1d092cf62f6918095cb2cf41918ae491db2f7c4769353185d4bbe10f8d2ca5a70b8472f486790ba22542558866a56f00a40878494a4e313647884bf797ee49c49985291812e10b25c5c4ab159124464888b8b174a12a45d74911922212bc2558b8497ef2fdc62484a918c549c625784ab17c148fe18f82eea4770c74469522985960d8a90ccb3306462b6a900c321063e2b528fcc15b099547663678794a3ab03c42f251bd836648628a5c2bf057a2b2a881d0cf1efd3c6e78d921aa0eb4ce42669342a01b2cb418e8b7e9e77116479d4ffb844634b27acc1a706613cee1b784a91cd93c468ea915898d70c947fd4bef8b461c7a5e7c31701160ac413a401b8016006c02a805b072e0f82593c5ed257a12048e64abb9fa22892556c1f725a52a862b089d0946f106431749218bfa151a489cf59059924162529007093d240e2f685f1165923a62b88e5e910f07dc983457b845615ea442c179092915ee1f3857a8aab155463a48558abe1584508485187560f82426c6150c2e310a424c321066d1fc62b08a088fdf0da481b424786ea091a3f3c23f0f63137c82845a78b4e48823d5c1b705bd1cd6898863485ef17e431d8f3a848f0dcc5e7423f848e313c12382f7047e31ac39a84ab097230d478f89128e6b091c11f8b1705ee091c11f8c6b155a28dc927423f848e1cd411f87ab099e1ec425c87e71e3e124c91d838711e51f9e26784cd109a21245fd890102c24d9426547b1847e1cd412387b105760c440b09051099613948de80fb2632476458e47b18f5613341238c368f5708fc2f08735048e1f9c78f87b1097248ec24a8493227a1eac08b838326411fa62558c368fcf3c4411f93090592178439a831102c2414426584d9262a0f9c3f384ab096a12e40da87f08fcf091c39a87e720a213642f68f80847f08fc78847b1848e1cd43d885ed261241d23f3cc3b09561ec630b8ab30b324bba3d7c2bd26d91cd69ba82478e6a316439a92b705920b1c15d82470f5e1ec424a849301f6044c08b83690fde1f9c3f488ab005212ec1c18a7e8f631ebc39a87b115491ebe17b873518bd091e3d782470e6a4adc16385e305760c440b09051099613641f3885503ee21444428b010902120c3f748858a0616542f88e932522154c2af8c3118522f4488183ab164d215695b816109960f9c85885e10f5e414489e84d9048e140c2ca87350bc60c445298aa9265617c4881922925764d947bf85a91542496490048518b2a185c9a292f316011ebe123873502c2414426584d907ce0c443d787b183ee493c58747af94a62aa42f8937c8e6b4adc16482c705ee1cd44288855092a124c0898117110a23a425c83830f5e1ec49904885910e22144908029096e0e0c5f7485590a21cd495b885505760c440b09051099611348de80fb1652437242ac73505ee2aec0fb888526f2221c42892b705920b1c188816120a2132c27291bd01f6045c8068029099e0fc460f48518e6a4adc1238903097212ac482936b10aa2c146218851152e185497984cf02c2132c9b28bfe92071cd41238b2912061334582914b152d240e82884d916523e023f7c1f724e2343a39ad2b7058e1784188816120a2132c2728735237a045c89e923e8e6b058495b84cb07ce414427284e709b242c478887ef0b2a0b242f185e10e6a12d425c84ab227a1fc49b291f88fe304bc471890b094a4aec481473582c2132c1f381b5062206e49bf873509e2133454e8a51115248a474e47358e6e1cd41028e83206208ac184831b064a3cd43f880c6a6ff165430b81f70d0613349278b090bda4df630292298ee21dbc1028e83206248a479a4f119e224ada9b6d36d09291fbe12392b7058e0aec17b831120a2058426584e5237a03ec08b93770fde48fa9bbc1f705a2)) (q (ReplayFast.packedGroup 6 0x33e1f083e3019e1094817511387920f3c6714659819609242018658a1c732841e58c949f87063c8be4f298a02430a5edc3211419283e2ca92b8941b17c49c949b3807e3ca24c4c5d903363f0a473c4e3222521de2f385e9121204044cf4875820e267a3cdc0fb0c5617a498f879a90db12ac259890e834b176489e412da7f204b443684af095612cc43a81a5114921d69fc8109127106962ec8875094a015c43b80fb0c564c7c2a885e7034a4f3243bc855141d21d60db8a0d14560eac516486d825a179c52341a58bb617641d58989093d04b69fc85e7034a15840968107124904b62b0856310ea21b42a885db0bb2179c44493cd07564d04252849f0a8a152c02f812d08aa0a84871486d8aa24fe42b0856310ea176c2ec85e711124f3444683ab0212127c2a2854b137a111c43648758bce2fca0d2d3f90bce06942578c6e834b4fe42a885db0bb2179c0d2887517ce21dc0838109122e26cc473849f27fa26262a2854b08aa21b615091bc819f035406783e2834b4fe4255855b0966069443688e787564ff2436c5e911ce2f6c0db8988834b2f942ec849f094a06942a885db27f64ffc223886d25da4ff62f393cc90db015c2ed85d927fa031c2a5886ca7ff11a462753fd80ae438a9fdc3e324ae3dba9fcc5e927f230dc2f385e90ac231129fcc5e9144920ce01a8832a7ef248490883ab0ae14fd62fa861506463d029aec1f522053e0e2fb935c844f3e0c11346b786061ada937c31d1cf60cdc115926ea7e7135478b53f18bd23a6a9f7c4cb234613129f6c1f7229141ee83d91c2a7d708e477852eda5da1512050c04101414fa614f911ea7cf0eac2a250b783ea45220e2c0d70389367622a8d9c90770c8c2f8855b107642dc7bf51c786de134c2cd855f238d20ee106883a9a6734cc6934019804e007c00c801106224cb2443c5ed0b3a221a04ec03901394f9624a8493009240229f1c5ed25793f3e7e784af25cd4f8624a93df8092124a9eec323058a0bba5dfc0ef098d2ce603c829d27292b865df8b3906462b82176c22b029a0bb41848b5c9ef739ec18e8f7a9c874f7470c8e43043e38ba9eed3dd044a088470f53dd9c12088c70053db86e2462a9ecc0df09f94f5e26a8726a7ab004c03253cda7a24f3452353d1a79e4f4451c53d383ea07c452a53d18aa628fa9e7c55b0ac231929e6cc6f0aae31d29e5c56318dd1a5601782570d2a0212871d0e3018d4f262b08938a78f475408c53c59da640b2803c13b200d0e7e1ae843b073d4c6e221931aa78707f467953bf801e4efa178c2c505e14f060d08168a77f00941c95229804e009491453bd8dee197a9ddc0d7032e072a9dcc0db07b611c4356846b088610ba14cc1e10532085298ec0b11e951d4e0cb931c8d3f035c0e545678a52084434f87530acd4ede14b8fa91d614ed61b09346a767013c02882daa7630fd426553af8542086a935c4e124d61312982c30d098e132c226836118d64c9a8a4d1490b8a4c128a4d1490c054eb608493ab89aa481a101c04b04054ea631d874ea74f134434153918bde16ac31953198456163a966c5e109452a9e96688ab095622a2458ca9b154e12b445852cd897212cc54852b18b424232936c3fb098945b626b91cca113106c84451698c761832766c5f51d9944e6521859714313c4e2fa8f130eb5307e2cd8c1e8ccf065403b80df0ccd41360ca81689f03079410c4ed7832245f2433c43d2249216e21a9124909f01e414c80c6849310ec1ae839c83d3092412281e90b150cfe1a4833f0c5d20ce1ab83b7090a0de22c3c5871f4520be42786e286f71bcc1bd48238a0e40fa40dd06705e11f2e0a688408f83133493647bb857e4c623cfc68f25f91e762fd87c1039a218c3dd87cb097212ac3e0879d10463c7c3cf479d90c61eec3e584b90956340c26c881b0f3a200619092cc8f3b200478f879c9037219c78f87b88f971f04417881b0f96203444a92031066216a40dc7c1105e178444a8d0309b24a54406881b10ff37cc437d13126711eee3e087bb105e44ec05e80bb101a2254198832105c2392a417c5fb105d1f3618e88408f7745b43e0882b0f82218c2f586050ef21cec3b78e830bc23ce443787cd101e1eec18f92950fe91f366f9831d0f9a4a5440e486fa09a1812435c16110bb0c44183484f8daa2102422c10921a51ea692d87a890830afc178483f89724e4241dc2c505ad20c60a687628f831f0441888338bf6203415e8863112a185441b86d1092a211407d84cf10ea166c78b48318f8217f443180bf106621fc40388310c2a1b4442084cf10d6166c3d748338f8202fc41986d1092a03ec249836910760af4427883f22d2497a427d25b10dd20ee3fe925b10051f4e76b918a8f83340c26c85fd0bd6218c9d3883b0f82220442747c19a0613642f5805700aa005c00587d3036a047c0a5834b0f811f4e44087a48f8313642f585d906a2220442e87a5036a1f043e984d10ab647342c9862e910313342558f809077218c9d38d0309b217f42f585d900aa04c425c8d530c0a1dbc3bc913906a23a0c39d84f10c5e1334267884f10ba20ec9588880a74f17ec44453a58d82186415f91fd0bad4e8e162831d05ad40ee187903aa74340fc11e92eaa07f168c81f42698c5209a2811c097204549e626a9278a21316548844fff861e3ffa042c0c90109) (ReplayFast.packedGroup 6 0x8446cd845d04263e346be443f9b120a7c8948ebe841f0f4c21f412988a6035c02a8079220a0a746c580c71f9a0a2c0ca8d7d1afe0b54094867b0d3a51140e8820f043e11766c48e051b0d10fe06b944c874b0f4c2a0909307610d8e02a80d9018d07e61b1909883c3007c0ec8d8101ae0784008806507a636641e6941704fa3ebc6c680371b0a073c1d2824d03f21a4c3528199032a362c1178d7e874b07640f0801101ae01941e98d99079a505c6fb827d9b0a36046c3826f049e08944e642138426360c13f80d700a63ad46ca8d8d06ae36240a48fc51d7e01a46c0802b07b6074410f8d93086a033442d86630df61c046bf86a70d3a083c16a8d8b1f2a0d0c2bc8d84842708446cd82a10a7a085c00885ac84233e346be82131b0e512c1084213a896407c6c6843f1b2a4494380869d1df63604109829328a1084e6c1828d0a5e07441098d8905aa0d3c8008d8a8423035c7a580d7231e363421f8055002600f46c082111b0601a46ca83b307b644946c986fb0dfa0334353871508ba117c1ff8de709da365c0cd844d268e213c2b9827d1b09084610f83a50a5e1c0434e8210a8a33e2ca27c34f1b1151262a880d70736115ca2483dd289b01a4a25c1491b11512601f85ad9d7e3622144c2890b59511e1e69422a637105c98d4767843e093c3b354459b123f146c053338b621374396875e874b14bc1ab843f07493e560e9824f1f2a419c42053178796467247fcb830dca4c5a476cd65076a35ca472c8ed11ca4ccc25d84b511fd510e2ce859b151d4dfe25984b9184d2ea65d484ab17392b865708b77063a2c8a567cb1d17760c745b94a7b94f62b7c1918b3694f70c8418f8acc94c32b84190831f159d29369bf8a4d14c20c8c53d537fa6fe297c18e8a6aa86312640f2523b916a48ec47048b5916a230a9a1cae526852e2e7408b1c95bb2b9456e831f28560c845c54adda43212ac56e8323166937961879430954f2e94084898491632a9c4584d079a0e37926f3d4431bce101c6c95443881210046c8543b80c250ec66d544180260ec2656ccc3010232b2a1fc0450bd24ae2a1ec049023d4ae61b092b8a877020465753e78bb617649f35439993a02046414f5b9eb61172807c21d201e09daa1bc5e705c2337aa1ac361072916be14485aea86700141ce4d1f9aaa34b41108d1ea8633bc40cf8304916b22d445b4a5394a607dc585542f844234a2a16c1ed1ffd50ae18f8321159534ae85880c69a0333dc6958d009a6703dc0b44d2b844633d268dcd331a56346c6958d1ca733036c9cc48e3890a0edc4714ac586422b12a14cb0916be0c745d35427938a280a695cd33044a08846954d1b8446346aa12c3150235508e01f80649ce70f0c739541f81b201a2101c395004e080a934c011004e0e523edc10924d23c5a05ac7db0169506e2699034a7e704249f940b5911a506c05a80ab0aa21d3c31e941f0391508616f8774a83f18f42fd93230c1a18443138145263d507603a80790c4a189c13b541b8aa24ea44464ff78b463fda74dc5a51d3550662688edea6bf0afc9af54179b0214546c6541580f201dca08541380f201dc1878308a8230c34184540fa25e0b428fbc56103ea47dc7bf540d8c2e165c26b8726a6c716549b151dba2124af43a485c923b5502ea058967099a2592a05c4d109aa2d52a04c025280f132c9e084c4a80b2e6c2688978a5cf4b9c8844fcf8abe3f3aa01c30f04c20a54185819f018d267e4cf84cd1351500630f90b78ac242da9ffc4d1099a266a9fdc30f27f208e499653f98052059c99353ed899e135c4b353bb847a0c3c7ff92db84ee034c04d4cc18606179239ac31f0e6a4ce207ec2c301fa0b3a653c21d194e1632096c4d10e4d041618f882f26710206040812d01f6176466092db020a052c66f92f987a61292976c59b2291041697692db198217642f3810509494bb60408149025a328296dc081025a3e9c0a492bf834a3282889cfaf0a8d075e0e881d705993e9e2f3857119bd330665d8080997b148c2b64cbb827e04f46484cb3846a0c12654c9b503ea24ea652c4df094532362f88f3f250d289e20f902e90ef012c7d383948f374be496d8a9e8cbb174c16642ed8bce15b2156c3cf0ae106962f385708103444c09680810966069425c879b0c5618a41768fe91a2e035c03482ad0cba21dc4c492ed03860314513939b04f1289e080919890ef035c0348fe90bce06f49fc82e919be32a41ed83d319b2464466b465d8bd2309c0fa8a1c855b035c0348ca505590bb62f382e5192104161d5856c810304cc2f385e910ee4afc08388ed144e30e40fa8105196606e404093ed069e0ab464a8c8903fa012c100802703b643ec1cb42ad9e96345c01f8cba81030cd42f485e71872289c0fa862b194a32446448343069e324c040817b03f6321c1768c8c8103323c14085e90bce30e451381f5191207f4126816b1902032404082ad0cb932967f48d17194a33141ed83d31982464465e4cb38bce0ba465993bb19214afe2f385e9037a4fe417484851922289c61c8d17257d21de0838876a7f3179c0de82e919be335464881bb231d4fb666f8cd5192206e48c75113a226179c49251138bd2241c25788eb0956243c242812d09be1764311849f222613f29c9c59d27d911de1ad800988ee0022976c62311ce031a95cc41f072d)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c24a906320361364279501b861e406c2635063a0364e126b8c14d20c513ce2cd8317061e125407d84f3092a03ec1898bb7061e4d7c5b744f38b36187c5b989b518a63df4363868f0e7605dc20684f28cf30bc417782730cf235c2905c3232415515e191875aa8a3043408a8028a55f166c9575409a1325142959c4cd25654e762f4924aa6e70fc4a04425b8b32096a9aec56126b9402e0cd900aa42b10e49b951e780464852844c31523cd412626a904887d310ec1f441d188020742843c63d210d38de02a8e36842710d41094fb180ea3ec276bc4432111161e22785869b7704cc76b4015804200520c1c1831b754b5e2f492d6964f165459353998c2a49ca3d3c6150f4d4c5602a939ca27f165489f51858bde461290ac00f2629411e2ce90468d6716743594015801a00528efc4d524fd022604491de89b7136c8be51838aa63ed2796c0d1205d1e4689087911e8d35be0689182808f011c7964d6d82324f7c08d4d5f828e4e621a3c04506c2107c1c9420f8886083a19ec33d068d23b66af88ed07760edc6b14d5f9ade357c1e08d6ca0f70f6c1ec91508e7b0a7c10d4739899e0dd4255907a88e712e42398f388e47193481e873d0b8a1c8a39bc4b509de1cdc39c87410ee648543915455a6723e247e051f3a3e6181aa29d0071e795146a27823e8d9f1b3c16b544f8b4a4472926c5a5060649349905107a07a18042e59106a89b16a4788544b822a51261c58496a55f134c95750878bf2421aa22c5a5209d51062808f829d5712547558492a38f12bc8e3542f8ad23b0aa0bd3d908da13f29eac10909aa05c239ac735277b25bc5ad8ad3274b04249015333a66640da9c4d29d211d4cce1b4925f0ee24e943b753178a36435c867530798ea16ac63c52ef889211c2948c5fd09494a2e0a48068a4774e241fc80c71d1f139c983425f80fe135c747825ea31f179c2fd85e4a2af03d4165513d8b22162c14e85bea253125426f901d06c21a6c3c24eab9d5613f288ac0dd0395443625280ed120944161038f00a1bf090c0f550cf857e0b4284fd297211d426e1958e4aa00f12542498049072600941af849f200e1292791cf2305ad42662d0911ca12717c47c3505d83ea3fc23a1c7431f05407e30a8ede89d745942759114a00300c41bc93bd01053fc638c86210e8a1b247f848cf919e4ec44634ff58b3a07dc3a086c11fe3197428d4fcd89fe171486f858c9f2b3e543bd4fc5892a03ec9af4fc18972416a7cdc31f0bda3db44378f1c9f2b1bac99c4f6d89b2131c0a681049e9b185439386e326713bee867905a9c1f13349454deb9c02383c16a8dea9ddb427c5ea8371180113be26784ee92270afc4894ed587ea4fbc24b4ebf8aa617bc7af425180fa09447014ea58c7e3bb271bc0d722093836023804303110ca60cc81c901620ca2703c64d0b961462702c5a3246d36ee0688db78082026a51acae5165d16be2d785550abe28d22aac55518dd36be2d091569b3707d46c582d29b3312ac81e4d978a1e1cb26cac03d00cd364e2d1823d061e09da6c8c7410d82443428d4d399af650bc69c4d8f86ea462a6c6c5cb1d25362e86b851c9b130eb42524d87808e00f40a54d8589aa040c82e4d83804a004c08c4d81820e04044ce4d1980f6113468c46318c6236ec6d7824f1b6d35fe08089bc9afb11942184d09832a071267ccd531a1204cc67c4d6f91da35ba675c315061a05a25f5c5070ad52f8e2d2846c97070e1c24b499f9daa4c42343d3dd0ec608c43438152916b03ac7cd485b845a4f72427c32117051e762d1823d0b211d7e87f83850e6300a4397c50f04861cb61fa90048e07267c26a84d1185d1c062d085a5047d1a962f4862e8d3b169494846938f3a44f233dc2a31e99198e45a923b06420c8c46246318c6238dc12a8e0c8c63095c1288e068b63169421845af97c62fac5f945ad8b6e16fc2278590856b034c13082b48af30fbc2b3c5a12055126624c8ed28a8715042b7439b87360f7a29ec1d92135137614c8f4304ed117601f8f4a887f01948499440886710d41da8fc0851f0d7c98b427d81c20a5c7b64213876a3fd2108d0a30495083e20b846c825304a467541e183464bba0e8c43306b20faa094cd89041e36640e88d8f2892364c7538fc5282e052409482991fe209f20e8c129041e36640e88d8902923f146c082251fe2361a0e8cf8d1b12083c6cc812900aa035c0e88d97033602d42288faf1b0e213c6c28fc5042507466be821103a2148c094843f1b16366c318818f01ae36540f0872f09ba364c1e893d51d490786094821d1b0a08446cd8441087e362c318873103c2112c2d78d9083c304a40f08218842304a422981e10a8507466cd8441025210fc6c58631051e35f40c78d9503a2084422293331b2508462208129087e362c318828f041e366405a80d700aa3ebc42785b10ebe1cb426e8d9307a23a9c7e3941704f9074609480c10186078410a41299b06083c6cc80d70252366c0e88d8728963bec0348f4b1b020ecc01f822104210746a2581d11b1e083c6cc822301ae01a468b83b3079a3604108d4170acd04a66c1820f1b3208446c3822303a2363c0948d852896345c109cd8104de093c4e841d1a896083c6cc82231b2a51246c98ea71b1a0d5c1df852d04fe345c6c081d10e05084614b80d7289e0ada107c20f1b1e) (ReplayFast.packedGroup 6 0x26648d184d9029a122c189828b137527be18f86150f0218dc7b185c926f926ee24a86150e061c9c32687810f061e4c7868f630d1e26ec5b4897126262d724ddc9bb063e43a49be49bb954e3df24ccc317061e406a4c8c9c1170231244c7c61918f926066bf892492db133c26b89a6925b24b456a8a35108124b649687630f9a2f1a496cb8121f229e23edd10b1a0a2b5a31cc31f063a2572245c317061e122c2fd938509be406a245c313061e0c5c145848b125a189c4c7863916be0c5c1878627131e502c14586150c421bac1898b3321f22b2231cc627131e24b44b6940b0c72042498086150b9e2d4c5b582cf25fa1b1c92e8177029a1cec20490eb098d18e608486210f064fcc3648721057a1f6c31c8375248525b6a05897312be1854939894a925b189c30c898f1302434431086eb125a0afc30c93f312d926064c892791301263e2fd8493092a1d3c79e946d27de401c22583ab1fb925b64b689ff03ea2e72496c2bf0c3226044c890d10c423c5c375898f125a07d4a2e498fa67232a24c0c98f134225e44cc84cf1e9925b699c8957a8520ce2245c5fb0c4e122c3064683820213546c285d51e2d122e189830f062e0a2c5d0876126e617ec315862716a2139c34193b126e62d4427984d909151a0e8128d3328b1122e2a88b7b09161a0c5db8a0920ba07d496e8f128d072ed45038bab16862602245c55109162dec3418b6f10fe2c62341c68312ae25b44b38a31057e07d489f496d927241740fa84cd25ba44fc15f896492af25b443f89568d071a0c4dd84d120ba3b7c18f89f6937728bc5b281f527151a0e3418a3120ba07d426a92dd227e0afc5aa468389a23b7c3418f2120ba283c18f83c113dd122e638848b137625cc65482bf227d122e5bd848b1f1e31745198c31208707d496e4f8f89a241745244b4389a24172245c4d502121e0c78b87210baa0afc2458b4309522daa63ec4d5021242ca5d0c7610bf6189c7f3874f09e62e8463e84d92036131a63ec74f0aa21b4463e4f13a80a1354266897a98fb2deca2d8c7d15c628249b18bc098fb31f44ac89bf10fe25ba63ecf13021231f2789cb0716b621fc6234c7d98fa502c99f8ad298fb0afc9af8f1718b7311c2668c60982f3d2c1f04ba1a7620fd48128ba10949303662f84ad1889233e4de8bc318fe2df44678c44974318b47ee83cf08512e7e5cf85ab17412fc62fa832323c6181426c8771098e1b544184bbf92e62d7c8ef8b80972f0c845694b8796b604244b74b51a8c61312594c4d902463c4a095c12b1a6d2b4637590f88c732bfc56c8af3129e233c56344f3a6e6407426f84fd08ca518a145c28b09e60c5c18783130c4e18e2467c10926bd1dfe15e831d26c118e631c8bc518462cb430f877f0f3f31ec2ca8c708eff4ec462389bf16fe053408487cd208605c231cc63916762e54571897706464ec4830814d09b21d8c7c7875a8c7318e426c84c7098a053481284a31d8e12842f585fd0bf60d9422583b10efe233c3cf91e11821233e190859515a21afc3b788cf250e0fd42898f7f18f12b467418f630c6a4e0c2d48b4f1b5e2de23bfcb07163225645698b21165604248c146398c721e4c3cc86c10daa1bac3bf88cf07ea43e4562cb190b2a2c92467cafd180220fe42289948eff132c0a69383277918e66f98afd16322b4c2ca831f164a3c7431c83f50be616a42b38b2085170c5c18783130c56189c14586d126e620fc2fd913b092612543a7946d071a03ec9f794630efe0fd420f84d9057603c49e288cb059e428c35f86c104de3a0c37182a7119e25dc6f98f9115a525de5db88d58b2a2f02467cb2d23e22f12463c9150b2a247a41fc31305c20a2c189830f062e11cc1fa832b0da2519424a906301f620fc53d8595118e233c46a8b29096a437486d8ad091ab2b9463e48cf98ba28bc8fb8c5a918f2e1c5628bf0907f050c6a54473a7de1252125c24b04dd0a2e1878317280e12549f780fb0c4e418c249838328be1d3c279831308e651a4279830f06260a2c41f8b53172e2cc241fc4f3062620fc5c8935f182920fe7be86c90ef613cc2ca925f107e4d1c9468c16907f3df435f8e8309e60c4c316850f047616345a885a90a26308c2f6863524120c8c56c4473892a4fbc07d8d6d177e03bc26c9347051615cca2a861f181a17b423988c71efa0afc35f8e83229a25dc5c7883f11a9231e46384b9168d11ce30f8c0d0bda233c92090db0a26258c2398b46981b23f46068b53097213c48968f7ca80f0c5c18792e5280d51564798b9116923054a2a8c06a80f4fbca0393bf092d517e3138313061e0c5c27985510926125407d93ef25ca0f2ca36828b28be51aaa36c5fb1e7a4f94252546b97323ed4598545f96a22d4c5cbd203158d2d4615f8fb522d623ee2f88afe85172d445cb935f18490a1e14582871c39233e46a88fd119e517c47d5469a1621254831869328a15196a328494a8cf40bc1375465861e0c5c1899063038d50aea158baca8c7131c8128784a82f1784252526b89be49aca0b546188820a22754cea91a6d517e18f91e2a8bb25f40848b9ca4fb26c461b927d18dd4a168a68acf98764a144da4a7b94f62b3a279c313062e166c279945b93622edc6388c370212480c58c54598f0e12923cfc9b116de2edc6388c37189e4e0c084879f0db5406e81284a289e7)) (q (ReplayFast.packedGroup 6 0x24b62f8916a91a73a9c9dc48cf81ae3f1a391c55f0b361c8a44ec5ef0ab6180a38ec31f0e3921fe9608c4090eb385c720821f1c5521be2af9171256520be417833890371b4c17847db863a283239ac07504dd1c7619c8f891efd1c0e5a7859b16dd122e005801700aa122a361c13f032e05ca31cc5b5205515660fa891289e717fc17044eb929604245644491835e3ee2245c11f029506be31c81af130d0a2e27b8eaa835f0c8c4a64173a7b2070a0b4c173270a137c0b483170c56189c31693d9032a46320b4c313061e0c5c24581730ab2189c2489385204a053426f901d051618b40d784f3094613f49ec8d031d8e12840b492590bfa199c007823726ea026c2c6826f0b5207b42758ba50e062612275c4eb0d8625fc7bb897c8d871b0c381c4d502124c049ea46c3a4ea2ccc9fa8ada8c6f18dc08088748c6f2424084889c8ab3189c187817309220c5c9c29025029a137c80e831309160a2c31684f3094613f49ec8d031d8e128492c85eb0bfa199c826823726ea003c2c6809b0b5209bc0f685590e6a26422acc73509d713ac7bb8b7715c21d92275ca7b0eca2dca248d063092905ce189830f062e122c145824d02e617f424886370e06185438e87db0d863f144a5896b06421ebc9f684eb12c6156436889608d870cac26886c3239a29842a98a7a8fb71c74381824d06260c3c18b828b0916124431b86150fb62b0c4af84d10f5d1f6e3ed88cf12991f6e30a8bf10f5e12d44ba471d8e060934189830f062e0a2c2458173092218dc2fe8bad0e3a234c4b3471d8e3a2d8c2498369206e2d8238ec71d26be05bc0824703849a0c4c18783170516122c0b984910c6e17f43818b6b1762315c589871d063a265c3688be10ab22832381c313062e1c0c3ed89868e070c4c18783170516122c248824d0c6e1c0c3ed863912e51f6e0b98313061e0c5c2fe828b0916124412686370e062b84268871d15ae0af43d785cd09260da48c28a7a8e071c0c4c38b3f15ce134430c87ae8e070cac361897312ba18643d789970da2263425a91d68d875064669915505c518de31b89c118c62f1c5c08b2f09a228ba31bcae50c6e2da45d78b11229621fc26c84c7092a053407d881a8c6f2b9430a8637130a21bc53c46378c2a50644ad8f6d12e112460b985fd0bd6122c189830f062e0a2c12686c3092218dc3ed8703130a3d344b847db8c2a1f6c26684ab1d091f6e4b28f9b12f118de30a84d10e4e1e043718f630fb6255c31b84d9098e053449688411d0a12ac59949578c2a2b9456e8e848fb7185426887270dc6506499c8ae515ba1f6a361c1730626122c1878317051617ac2fe84910c2a452c361896727e62d52361c173061e452c189848b062e0a2c2f585fd0922185436193f31352234e4d28953107624ca361c1730626122c1878317051617ac2fe8491185e30a4580883b143912464ab8991092218645df44918922261c82b8ba68923124470789a0892313447428edf095650a20b9c48b06260c3c18b828b02e6131c26c84910d862644469895793562dac4c78c3091a72efc30c88d309a21c9c371905712ae2e9a469c973130e268430c84cd0956383c39390d11f0a171c3c98a0721011b0e248848b06260c3c18b828b133226ec24a80fb14661b0c46989ee946b0c7458948d389a24b7c25c920f11a528ce4c38bb111c2134425c92de93770c4c1878317051605cc26584910c56125408681150d26124c07d88cb21463b4c4dd898717622cfc268920e93770c5c18789bb0d8725cc7be86390d8528be30c831d1dbd26ee18789bb13df2dac3bf8b1293770c4c18b84d1260205dc03e876d04dd26664e08c631702233e268871d857e18649b6449182e6131c2458313061e0c5c145824d09221c74467897b1f8a2b524bdc4d91001256e4b8887f12b5233e5d78a790c2a2614437c4d10c9a3c343ddd23109291c76189830f062e122c46744918c2a0c4c18b828b10de1eec789864d1e1a1c744bd91cb13322e8c4c181090922433c28a8bb692f70c4c43787bb12f612ac5d147bb90de1eec4ccc30f06262cea3ddd17f0f7503e607c919e8f7725ec4378313062e1eec25a82bf133225d626892c90da225d24ccc61505163c5a4bdc313175a21be187831712f621bc26884cf099a3e6c4b289630da2258425a9233129521be0b984c709b22664437914c93330c3c5b3497b861e05cc263828b09b21df417ac31f172d05ce1878317051605344cc84d9234626ec0b98a2f05ea27bc885849516b612ac5b342f5851626ec189830f062e05cc4cc91a3145e0bd44bd910b095612544bc42f586260c3c145848b062e40944cc91a3137605cc0a684d9098628bc51986150e4e1e4c8ac85ed0c5a129424a90350b52244425583ab16662e7c98c82f49467185459a82bf27e628ca517c313061e0c5c5174a33892a2e6a517ca2f092a3c4a517cf9b092a502a0b9c30f062e26648d18173145e26ac2668495134128be26884d5092a30c20b9c317061e26648d1848b02e62dac24a8bbe82e70c3c18b899923460534189828b0c3205cc4c387830d1e12549ea8ba6940f145494241738c320a2c18b90d103da1e047b1814d10820bd411586390f061a3c0b9930f00fa0a9c13749bb862e0c3c4cc91a3029a122c14589bb1382318c5c084d10c321e0c347849527aa31224ddc30f062e) (ReplayFast.packedGroup 6 0xb244824d2ba28e284235ec0b10d7934660588eb882b305645cb4d039a06346420184011b79346672684091b7d340e6e08e57080e393a67cd28719a707b46354ca986d24572635d21f00b11ece18b87b2985f3f5c1384753825e1d4a614d40120b92d4e2b88b1119d1002e0058b5292e7002c4b94b5180162d4207cc00b01f1261e0058986808f002c0234bf1801651424c8c00b13212f9e005923a97c3002c9264bd7801634625e9c00b233d2f1e005936883f3002c0fc427d801609f233dc00b0cf52efe0059402976b002c8e84baf80164fea5d5c00b27f12e960058d2a9743002c5e94b3980162ce25cfc00b26592e5e005939a96ef002c9ca4b6580164c12333c00b0ccd24b60058d9c9197002c8de489580164b5a447c00b119522260058c6a90f3002c95b48638016489242bc00b264120e600591a0906f002c7d946ab80161aaa415c00b1e1120760058faa901f002c825480d80163eea404c00b1d91201e0058fbc818f002c063480380163a2a014c00b00511ff62ca8bec8ff7167454047f5a88a42643f347d7866e08ac15390fa8e8f4cf484045c78b4a48da05fc4d306ea02fc2e285c70e8e462a3e9d2af23851f460fa8501057a4a648fd47c7820e4a5a3dcc50727191ede18a92b08f67169404b82768f5b0c3c5bb47a98bc632fc2c647a5847a4bac3ce47a380160c440b0935907f64c9a3afc00b0ebe0e3487f45818b020c223d0c7a106024ec23d0c5a107ea1cb42c785071fdd1ce630a8bf4848f2f5c1238be68e63002c93680288d270c4483945eb80160e4c9d881670e6113d60058fe089e7168c317448b9e5e13d20e1c19502f2070a056c3850925015e06e91c4801744ec0054055843e322a005c00b0d25006e2d1858c802f04048b5400b8016122c172400b89161ecc00d800b00ae015467c8017015a122e0df801a815b06f408c401b815a006c16f41cd886a0e720a5c31d270239ea08fc52f1c15006e00d9350817b0af4496405b8a02366a00dc0ad028a125400d885680b30c5c02c401b803606dc3494059812e169413c401b817a202400d805902121f1a02cc4790016005c08f805900aa1f5c1068cf4803721e400d85691111006e23c805b00aa0f8c0e68465003502fe2cd8738817b13cc05640bb8b3614043e940ad817e223c05680bb017a1edc3d286d10926454c3d183690f521eb205ec693029602f405f8b6501f606dc02d805700aa1b4424984a522a612841b485eb19560f8c2a8916b057a200c3fe925b100d052e5b2888f01f620ac44a9203101902ee05680bb01f62d943d940bd80ae052a05dc88f015a222468184d900b6015c69b84790f82218c0a5805b00b2005c005811d0f72377c6e78b970f5a14bc2968f10815b223c44480bd01761e8419880ad0262070c02b805519f205e40c2882b00b6016425285e12116122c6a582d51a591e8605d80ad0262070c02b805519f205e40c280fb1056016c407935f0fea505c845448b80ae3c946f783211039052e0db848a817f02fc3fd882b00ae01540a587a119f203ec86986c10dc60ce41908838829702fc3fd805700aa052c07d888f106e17c4415805900aa0af48b591f11ff61f42447d351017a1dd42b4882b01760cc402c8809111e21e43eb832121212e5e02d805922ea48442a8944c970301249a54b77847a419418485e3034e3b4481f4b698bc617842a593550b712d9602a805702952d8e5a08459169d2d7630f91c096a717a48ea804696a301dc8e74b4399be2c465888b3f90aa2f942b28a3896232fcc9e58a46849f093c6d64ae582d209e21dcc3b91ce52b867388e77076a39e256ec06d00e6369a56dcabf05522f1256bc30f06092b0e1548abc954f0c8c59d437d890a00d41be4a7f8956289253cc5a51af91fc65db87f1178529860ec8a33807a0802506d011018a0382361c63b0eba17ec26f86c30945281e0cd84fc93df18e489e49d38f3a113c81f49c1808608024ddc2a7285926ae26792c693534e5c61b42858c2a18645c04231a3be311a0eac1d5050a08c24d2c5a30a1e08ec2c64999861e08f4777496d89aa04248b7443f92da26542688c0a874b0f4c1d28541004e10fc0588216932f3b1c490497380f246da17fc19f05fe34ca248c0af018611c20d7c491035e25ca4c3c50d0a1e5142318c30d060915fe25784ab14fd13262fd856c867f00fc1cb43338b5e15ac72f4199829a4e140a689870666035c0cc81c906920a6c9d8902905460a7c14a8ebb092a3d9c19f85930b4615fc85693f70ada4f3472f81fd1c8618c44b889cb13a627244e389cd13aa17d439c433381ae066426481c9066601544c689968993035c0cc8055099234aa4cbc3251a5513261fc84c8931f3604084889a8aff15fc265433f85460a6c820833e930f053426589870bc6176c2bf898e815310e4054498f867e4a541954987829a015406b898f0996263403d867b2762261c2c6499186564c84845498f9c6e26361fc84ca930f18b42d18f531d764cd2264c4e1099126161958e4892ff0acc71f40e181c211c24bad25d059d25c64f089e90956277a4b5d30718fd259e269837524c6363a4b2d1a30929258e2f085e30a8d258621691930851257e2ce859b151925760fa91470aae4bfa417c14d105d256e0f6936492af3c8c19c494da1a63c643e6481b863a206a4a5c4b70269))) (q (q (ReplayFast.packedGroup 6 0x187430f8a44887f17fc9e68783167e231459f87830da217fc21f8783037e1fc477e82bd18f6469c8a3872714721b3437187711c8d3c9e48d855b11491e0e9e8828b167e1544793878326824dec01f80d71e953c9e77e82bd0c3e18748a585611272135451247839dfa3c9c2b089391486289430b85950f053c9e77e82bd087e17fc61b89b11472211435f86c90d821b2c3bd86e3037e1fc4723cc7106423c9a45dc4df251922e645d84ab097222e221fc43f1c8d3bce43f84ab24ce316272bcb0f09562c1a21fcb3f087e2252723cb3f1c8e1b448d38e471dfa31ec3d74e479cae15847d5443f8da210fa580cb190aa62c822e6c5cd2275119e58584d112a9105657b84d712a90a2e48190cf167e119c36890cf1206119c77e828b26121054522d1471ee6304220ad0cf1206119c77e828b2612115c310933f0d9203ec94391991dfa4c2424b914706d2304420a8aae88cf3bf415e828b2612119c8a58ef30ac24bec4e84467967e1194723889508cd26de30a8a4488c324e42ad89b685172c04230863f0516433c59f8b0108ca469c77e82bd2296158451293f31271452e61b93f31361451e2b08939143242be26b87ae9ee7135c4d84efd9632305e2b089e696032cfc60b86d11f3617fc7b98b012799391e72b856114fd305e72b8561112a3eaa580c3ab0bfa154465949538f5e2c6244ac895133a13446164895899a13544d3478382124cfa2dccb0b160649fc4aa4513986a31348ef89ae88cf144c81a4461a7a22cfc23080b50aa20eac5b4849527c2124c462810d1129118e2b08a3088c317fc1708b3f02d20eac23184610b4a119423385b90c820cac4a990ae88c7154459f83ab0bfa118c77e8469182e2412231cb3f02620eac2ff82e10a460ecc2a890cf234e3bcc77e84e908d2118c2dc832b12a62c043c186210e4e391c39086c90ee2451c1eb8e45235a1bfc39484bd090a4a3c92151479e46407277ecb3f075617f42a88f9b1ee632ce951911f0a9116e62a88b6919663e842dc4cb3861e02d42a88efd1966031a44cc89909ae23ca89fc2bd15a544ee60084d71339144e2ff927d0a2616549278b249da3067c768512d870e10c24b1c5e1223e258a86dc5f10bde2c5284dcf79250e2b327a9c59b17fd2da62ee8b688b7316e42a482991bc92c064a9909a9337436c4cd48bb917612cc5804f2f9cee3cbc6034f23a4b24c6c1f04ef38bfe3bca4cdcf23133528167a985530ac22812882cc3f0956315a486d37f12193c665168f18a1d73c7c46250e9951e133c55448c58bfa0eac8868494916f231445b4af5a1d22bd42698b00a1d3133c2668af2a1bb0094482501b962612ac5844fcb8bfa0eac7e5494f929e134426b8af492a3406c58084d112a13bce7de85611de526ae4d58a1509a224ba779d0db1de6135c4cd50db89aa134c4c948c591ba229c42d88c49417282c52a859514b1282e2cc859d162d27ee26c928c92a729ec4fd85611416254c18e89ea93f727642b08a7a92a727ec2b08b72929f253c26789529faf3f5c57984d712a13f5e26a84d3129d3ef67eb84d51f7939c69ff8e71184d25d615e810906ea25d2867c6150c2e487463650c989be3aaa7c4cf8904e1424626a81092191420615e93f2a0e7133481a5063979a135c4c54da78bfe369a82bc4951b060e4a352c5a50d4941368bf887ca097035413a50418bd22f1a7abcf571aa140ae24a8393075a4432328c5f10c0a19443a3c4890e8d173626a84d3132912262e68488a037135494d416382c6132a635c5f10c2e3a049d6924f0ef626c40f686eb18d630448d2941aa02f17c415e8107096643727fdc36f18213fbe25d84af12013b3615e81f725123c6c9b38ecd0d7e16a426c81230d9644144cb4fe18d824c42047c08f08593f7631f8e9898f7185430b8c7a90db21b49b88c2c9faf284c26b89309f7b134c4974c5598aa29fe53f8a3098ab156c62a84ab18793eee62a89b723be30f2522c61714893eae7d58a249f730a4c80b4fb3946213345124e7d9cfa27427d5ca3124fe24e27cdc0b1018a11ba784cf0914493e3e058809a9f1349dc13a4f6d8166030c0e44e79892a39e4249490d921a12ac4804f67870621e27a9cbb30ab6280a791c4d717f5319e7918c669e333c645154f4d898e11349f74f2f89a6309a633ca3d0ab6319a791c5530ac2290278cc55b189507a60f4858e9e2726d4559807f18293c2626684d314293b269f08028982f003c7e98c169417282c2b08bba9d731254249838517e1142628585091d172fc424a49c184e2270413a4393a7c20e4c2494e858382031a12fc59f04bd39e61c18bf08dcb3de43728f909cef133c2668bfa9ce718547a04c6d8c2a185c6364e57986e39c472b8c4e9ce34ffc26a89a29caf17fc255927c9c9b0c3c9d04e378d3a454402594349b4f2c445778da70ee21b045f282bd059a07d45084e0f85ca397a705c6c125a137be365932e9bbf125407d817097d30af416784d90caa1afa3c2c4a10f0a0eb4842478b8f162fca178c3231d063d8c3ad84d905e1276e4008d7110350bc693082f08f172c445a08be913b61e2c5fa4be997d22bac3c5c3230f1635c48b24dbfa4c21d8a4edcbf526ba276a6dec4d32399369e3018f7f0be22bc23fdc7fb17c936762d985b5018d361613a8ed3138135fe15e8ebe9afb14042f793329a67) (ReplayFast.packedGroup 6 0x2d2243fc59709a6424a41fc83f10fd232630b90350b2e21fc9d68994917f3ce46b892fc890312047c348b7851617fc00488b70c3e49f245bc6170516002415e914a916724fc4228a6e915325f44228b9c912f140c82f85188fdf17c498891bc8d6f025c35b43fd8be218043b882050d82185c2ca90cd0506416215cd32b098d005e1fe8017057222fc25d84b315da2c143688493118a2bec1b48b1f24b62c5a15cc017123e0ff4259801711ba310200bc3fd002e391c00b82b905160d6c45e42b9802e0ff472382b907fa12ec00b828b09260da43f78aeb27c62bc23f7c49306d21b4446293290c064af43b88955281a2bda15cc3fd002e391c1fe828b002e12ec25c82b9092a03ec249836923b62c747da87b1159911de8e68a0f16390d6e24a849301f60da48ed42b996162ba42ca88c509261fbc58640178c2e0a2c2f8801711ba0d6c15c86030ee211dc2cc919e88ef17c414586030ee21b0444b884511510ae61fe801711ba0d6c15c84770be20a2c30187710daa1d0430b88b711661664849848122121ec446648b3851622b459388b2916f0ff446e835b051603f448044778be20a2c30187710daa17fc458823f22e6232215cc35b11ba0ff415c88e1002e0a2c7bf87710daa1ec445b435b85160ff446e88d706b611da46bc01711ba11dc1fe828b0be2180c3b786cb0ee21b043f389228ed743e461d466f847e2d5223bc3fd0966237400b85f1051629bc30187710d8246da15cc8d70956236200bc2b907fa0a2c00b88dd0be2180c3b886c121a6443c07ec5f10c061dc436090d3191a00cc3b786cb057a4ecc10286170b2a140c83f92bd03de03a49eb876b01fa11da00bc2b907fa0a2c46e801706b712cc2f886030ede1b2c3b886c1057a45ac86a813320da268200bc4b30be225e415e801685730a2c1fe82b9174e30c42f886030ef61bac3b786cb0ee21b040b582bd250e434c67c93b301d2185c48088f30906165c84940e98066180c3b882050c2e140c83f92bd03de1dac074835b0cde33ba618c5f10516180c3b886c10e82434c07d849706d2442448a4ba78be20a2c15c86030ede1b2c3b886c107fa237449183fd057217c414586030ee21b043b786cb11ba1ec425c84b321a604cc8368c30924712cc869813320da3c945af48dd8516228e2f88e0b0c050ae646f85f107fa0a2c25982b9057a228c5998ba722d6180c19181332171228e2f8828b25d22eda15cc3fd09662e8c1fe84bb062e17c41458da70da2460c30192e909260ae45dd43fda2ea2c948ba91a111ba228c14585f10c021dbc36587710d824704190892282974a1c145814b23824c441fe414b939e052c4fb4209841251827a9cf531869468614585f10c021dc43609175244646846204a23986a288c8e1c1f5250d20a630b8f8508ce470c4f08829125545d6145917513ce2c648e1c5030b2a07d439951c18be24a1c327821f265d46f6500828313fd46de98889fea34b016402b87b2a3470a6413851a1851617c43008e0b9c161dc28cfc90727ae226a8bad04d233e45d461b519f851600228b8d151111e1a725d9ce77184d20a62688f84801317c430087710e8235dc88482050ede1b2c360917100110ae6414876f1d061dc410290eb07060e2c5d988570571464e249836922121054368912894a71334529518ba2122c624c7c98f1b02241a8c2ca77178a216c59d51838b2e2e528bac28b0be218043b886c1244624528b8c5951d021dbc30b85f1057a44ec81a5059973a4a2453748cd915a45cc4664009806e41fc28186170be20af486981ef20b24ecc1ad80e9001140ae2fe902aa19b165486647478b3e134c1b78746a2df2c0c528d39314a145662cb8afca19b433428192e70af707b41b4857aa2ab133c84950d193623fd44a3500b8bfe1e2a05fc4ab017d1cde2af87369757170c5d54f4da16239e23d2c30f0f49366606f900a9b1b00948f34add80de2b7235bc4cd24550c0618086b696cb42c45b247a78b2a1e9a5f0c5fb28a52efe17c8be0850713346cc40a9850602a25d7c075177d2eae30d8d8c84a30a9c128475fa1621d7a5cfd0b117552a0e2d193ba94fb1864868412182422a0a533d413175d15fe9928b9e8af71ecc2bd902287fb0c74533412194fa15fc25a8a9081874fbc1fe80c302423d328a9c5fd07562412485c4af0976242a8a3c093009944ee28192bd08fa175a839cb0f099a2c1a829cc3727ae26c2629cc3b099a314a793cb03099a2c2a78cc025075a2412635caf7099e2c2a621cb0327ae255259fca5127ae24f2522c9f90ac22dba3c1c4f108c71364828443f98d22edc6358c36864f310c5af8ba722e62a72145cefd051617c47938f19167e15442ff8463279a1e0c30b90730b26187c8d39309087e4c0c04b8c37148a3a043b790530d9617541d58fc9251a048c26c879f05b62cf41038326a0e717c478f8463148a41cc5c14fab8c4a189c1384f279e3206dc1454f19967e0a2c7d5914722763eac59f88c5092a3c6479380fb097221f28a3d0eb160144ee59f8fab0da2137c89d812f098d44ee25092592039433e83f88709f572e0c77e9017114a158448a4e47960e12cc4604b83986e15845124a4588c629fc2558561186d118e2318c4e8f0731a42b08a42887f15842ca8a42851710fc2a88783167e0a2c522838717063aec1f24a459dfa)) (q (ReplayFast.packedGroup 6 0x3fac35d48dd9ff630da46ccc2706de301a46bc37106e62fe2466c49306be0e4a464c8e51cbd22de2f882829167111c23648a9922a0dcc48347ef8526447a2d6c7ef0b5a0f141e38d6290ff4cc48b39160909b379c6838de2907f141c9ce482999e6087c67a47ef8b5a35a41e08d74804b00941ca47cb9462116450c45ad9aca35cc1e18d788a5b168421745278a4e14a42968e548a4f38942938e30853b16b42c64245853a09123c1c58d0b1e01ec27a47739a6a4504692476b80920e522bacd3b1ad615d46b046b79eae35522e6c0db00d116e622c8c208b3303147b0457b892a17ec24984878796443223bcb4909ae25a21adc2b906c2132a102cb8f06ea2e6a00bc59b2399002600480171649052e25793ac81d313544aa40178296187c07486170012005c1458205163a3dfc3b887410daa0d6c62187b1270a2b3453d87ca86b73c7c8c942058516005c00480e902960d6c0db8b0709aa25620a5c0090296185c1458ac508ee47347c28b09090a453a0a5c0090516185c562917f229d03a60a5861f0012005c14580e9090e3c9c8b78a53229103a60a5861f01d2002400b828b0bfe08142438f27216e25c2243cf1f06b6119a102c61f10523c7c3038771040a1d0430f89511e4e140c399857b2211052e0a580090c2e0a2c2ff848701fa165482e8970890f052c07480090c2e0a2c30387710ef61b0439386eb0b2616545058adf161616e458186b70baa334c166414b81d20024145848702962c2c82f8a0e829712d40a585950da22baa243c0090c2e005c14586070ee21de4345873b1f0a16545858f1f092a255407d88be81d3002400b80e915ea3c7c4a740fda54e2c0a074c00922b2185c14580e901fa3e142dc8a0f20ba453c24289de81fb002430b91590e321d1414580fd2315052e30b847701fb4b548a740e98012456430b828b01d2395c7c240e99e3e005a004c5f10516180c3b886c101fa002400b82bd22d603ec07481b70b9a0af414585f122d603ec30187710d824e4c4a28845090d03a600480fd01d2052c15e828b0be245ac07d86030ee21b0411f85990b9b26bc4228495186916661459393154625148ef8487892a2a5a0a5c5f10516180c3b886c10daa1dbc365877b0dd6052a241c6030ee21dcc3a08e06887f01e403a90c081fb002415e80fd0be20a2c301916b0ee21b0446e843f0212288a21fc9af0be20a2c30187710d82470c49b43278ba2123a07ec5f1051603a430187710ef61b043758cf9002e06dc00b8f1f001203a407e8bff087e164c60484cd095617c414586030ef61bac3bc873b0ee21b5418b8c8d03da49bc193443f801203f460480171e3e2ffc255843e81fb005c78f80090be20a2c30187710e821dcc07e8c4d1856166c1ba84d31c0d03f600b80e9001203f478f8f530b3612ac2c984cf0be20a2c301877b0dd61de439d87710daa0c5c64681ed24de1e0c5b640fd899e005c78f85f1051603f4255884d1f0d03f626780090be203f221fcc09099a17c414586030ef21cec6828619064f1e0c5a640fd8516180c3bc873b206a47345bd878318b903a65e0800981fa002498485f10516180c3b886172126228c868905309aa4e4c54c400981d203f400b8f1f036e185c984828b212617c430187710daa08fc004823f0be20a2c30187710daa1664967832681fb03f421f85f10516180c3b886c1090621148df44838be2180c23c87710c2e3e1c82985f10c061dbc30b82bd227503f621f848301d20a2c00b84870cde17c414586030ef61bac09888b701fa1daa243c5f10c061dc4360813125a2185c8ca84872125120603c807504ed0026141800916c245cc54f40098be20a2c2408008890f39c407e800881d30a2c07484870b9919be3689129092517362f888a30c061dc436088b3251222a2243c0e9090e0a2c2f886030ee21b543d89184890f005c78f80e905164a9430b85f10c061dc4360848705061fbc53844878be2180c3b886c1254a185c3f78a6e887f120c14585f10c061dc4360928707fb07b48d240e9851603a42f886030ee21b0445188a9257a2e8c2e68481090e21f2074c483002e0a2c78f80e9012e17c45d18bb71f9e4af46d3836914f103a624180171e3e0a2c2f88131057a03a41fe848117510ff62f8828b0c061dc410280171e3e120c866843e81d317c4301876f0d964ecc3b886c102d62e745cd916b250e03a41fe45cd8c2e17c43018f870ee2165436088a88a0b14142d58f82890717c414586030ee21b0430b848311ba17348498597107d120e24181b7002d166654891730cdd120e24185990c2e0a2c46e927b1de6424a241c0171e3e1664098828b0be2180c3b886c10c2e21fc933909301fa434c2418c2690ff185c25592c1212603f473b45999192233430b85f10516413493d88d7207a4eb443f85991281233600b8f1f11920a2c5458923123d232646685f1209a49ec46448cd802e3c7c0b488d91d021dec37587710daa0a2c48f892324ce32340f688cd0b2649ba466c61f1d021de439d87831199248e43f86170be20a0c0048c0690ff185c43f491f8c2e4b0484980091765236648f92cb0c2e17c414588d8923f005c78f86170be20a2c3008771123e460c393828309a62e3a48fc61717362e342cb88f3899e3e1a46cd1832079120630b859509024af246bc28b266e3e1a466c5950b2e) (q (ReplayFast.packedGroup 6 0x221c7bf87710d8213bc2cf91cd26222d8244ccf7f0ee21b044c98a931512134c096c937239902862ff93cd025a028444c895f139224744978887113e272c4e384b91ec927264ea9393147924be78f89ab181124765158a17099e302244cc0a113ba226457d932913d607d47bb8c5716462adc48e84b9182922664ee80a1025a4ca42ff82e5113217fc4e448999efe1dc43608899126e24bc9888c6b239924be7bf876f0d96295455582bd125e083416b823f06361e8e24a81170f45226649b889893bb4ca44ee8afb13d607d47bb9393156d27ae58e8bd9156527767bf8771025a028449b90b7126e185478f92c50e4d13be9888af688ef12d427740a188ee028451e8a4113d64a746bf40a1837e11dc2ff82e5037a27245598919136a3c4c08081f11b8e02846d649c983ea15b470c447788ee06fc494c1bd12be3dfc3b886c111323fd444f892921aa270a23bcf7f0ee21b0409685e908ee06f44c9893088ef3dfc3b886c10bd23c7c23b89938efa42da23bcf7f0ee21b0423b8ea50b26473420a9311155d24c623b88990b263a9244ccf7f0ee21b048e684151132435494f492f94aa20ec532412d99e604b46338c550c2a416c3b886c1125e3c244af8726925f15842ad8aab26222c52096ccf3265204b45438d111586236646c879b03ea12ac603888713912366290908f220a3dfc3b888871b22121454a41218bfe221c090412d99e64ca430087710d8204b44ee8f09181227549448a3c825b33cc096893711b217fc2b681b505ca33847c248d9a8023cba096d27b025a319c62a905b22161dc44af86c1125d04b693d9329025a2a1c6888ac3239a4e24882412da4f64ca430087710d8204b449791cb11b124be5428d61125e1df68e1877c925f4eb44c9412da65218043b88a2d126224bc4af812d0c2a303451e48d98e82301c46c92af03ea423c60d48d9986226d246bc8d711b133ce0de8d69126e17fc9e68cf3239a2afc5248c7118ee07c46bf4d69933650047de4ac39e5e03f430187710d822b0c98891cd14792b0e5618a9e950f2a1430184ab0ee21e6c54386c1250e03f2497ca2d1426477c4974d618b362a142cf8a9f23be250a3e5c7cb1421341e0f88e0889131c6c24440c388e61254249836101853416026802899f3133c8e64cf3960e2bf46de8b2c99a7317489c8f8698bb28c42678a18989b3a3c8448317128a2f9c5cb823704e1310e54c8283154930fe32093f09863042486591890c0130ae08490c71089309e54c8845128d307e5128845127130562f88f3326212f6679f931080af015c13c4a83950601146c9496183e23232485c3f51b5e44f4059844912c11226244872691df242c5ec84b311dd30363e986011d22301a3bec59b0b3a293a33cc6190aa20c8c7a085a9163e4f3223bcf7f0ede17b430a8477126e3e1a329c6150c421b74329910b0bda0c8c3be86791e81288630a878113ea0bc44f1467989b219e223bc47705e210524e6c8c5205519e62d48551058a0b5c16c82070a52048c33c8997096628824afc95f139930262f686151efe3e1c3b889cd21c2166c4e349cd939a167c50b44db8322136a603cc3f187628a48da8a9c97f32a942668a9893ff27fc5234b6d90c610c2574c92315d22e6c3f44ac389562a4a501c5371a6d02ae03c8075015602dc8624a019f36404234cc69903a927fe5618bc293fb090406345119da614424eec9dd13c5279650189fd140202fc4ff49e1926608344f0493597f228e2499cc190b363192498c935126624c405f892e93c32fec58c40f98bc603e24efc1f324a127764ef89e113ba2db44f24c038b36300205dc37501752fee2cd8afc97f3166c50c4bb38436346a516ca2b142a287451687d297632ec455e4ae995d2313a537cc790b2a31ba123ca6f048d2ec62cf8c2097532a0c0208d92974f313c2cd8c0a95f7510c57d4ab58b3a2ad25cec59d14b52e6e574859d09562a62586cb6f0b3a29a23e6cb0d0f992db62a980be96c32c0c2698af696ab13345b04b3596ce13345ad4b33966a13345994b4994ee16745db4b278b3618824b8d42b12e12c7e283933a950f166c2ce8a86811b0fd40468be6961b05349d84b05a4ca307a57dcc150b3e2aca57ac7270c421b8c36e926e95db13648304aeb86ea48346c7419f860a0cc4182819f0615248e4918abc95d31674552457d8a1e15f2570c5c3220d1e0e3c1832306422cc23c1cac7063e2b62217d245085d15f627a857d00f21e0a551c16107f6132a54bc0c524712a4684980fc946b2a5c637497196d628d45d840b3816202cc2df457d8b6e13d42c2857d016e25c2367c5f50c6a1b3c3ca43b98772399c5518e6f077639aa1dcc3b915c12a16548859b0b3a2a121dcc3b91cda0ef47344aa387820edc73a4a978b363082538d2db04e129be5378a7118712a46549859f17f52a2ea148a79a4320c7c1908ac8848b168480282450b1529c61b78373182529be1b883731805294e6338c7e87630ec44924a238c76183a4d0c8f90b3624521d8c55f122907a61d89123210a03140f449958a42423c1ba8c1892fb311c2558c6092f3302c2558c0092e314343c18edb0b7d25a61f99004929f3034492494587f2409a4a0c61916e524de4af8aaf0b3e304248fc91f115d248e2ce8c6e923f167448a421184de09e42d18210919315c458888c891cb) (ReplayFast.packedGroup 6 0x486a381c8490f5e24dc38189690b864b144a981691392168c58c8b6f0c322bd24a0c6151281254e2e192c512ea2abc03f917f261924de3d78703092a03ec2e185ff126e264c4a984d7203a137c972928d08c1264e30a861916e6294c41f89cd203a4b941638f4c926f170c05e84150b9d1c0e3d78969092a03ec2e18b190efe24dc4e487028f5f1ebc424c01700111ebe42485c313361ebc4d88b19186e0af49f9861509d51ebe4c991cd0f5e30ea4c9d1cd136921264b4859f1091214605e8b0a9093170c4cd85ff132615444ba89a9186e2c6493e8109095e21143bf8da70d822dbc3718d931ffe2a0c81482a710a2212452949a98b862aba4c9c5c312ea264c08480bd1631264e2e18c3692eb170c4d84969802e170c5db495f82d20c62498d03b1e623ffa28bc10905a6145c89545c38b8615844af85f11261258636091c292bf2fec85b49319e7e470a495c22b247d170e50c80170b36170c4af87f11256279a3f8c5ff0fe124ae9cc8a488b87170c7de84d7114624aa2e1c59b239a120c2e7836906ea03ec24b8a288907120c2e285c3218524a626b859b12e91c8e25a8722923b185432648f791ee21b2391c59b0e4523de7e4915301ea20fa479d39315511c8e391837115c121be2cd89788f5f04242e7d14f0b86173c8b547a98aae51023d0c50f21bd0c06286896885f70bec1804781a63e232a3bcc2fd0f511cc687287308cf31e848304503895621ba27ac077177d034e0698bae85df2a447c24209892e28920acc4af186104b615e82bf13ad02860f88aae802f17fc05080170516056427585ed09ea15842af8209025a1e2c4b08c5d05dd082600b84f50abe158405084eb0bda056414585ff041226ac805896105df0bbc52244f58142005c2758159051615442ff84f5025a4f3458886351e5e313c2818a1f126a4ab2281cb8316de3bf4255832320b63bec3b782211bdd13d60ac92c50c2a13d428189e3126a1eba281c4f50bfe028400b828b041215442b2900b0c6a4f3227ac5ff0142005c145820902b24b144d484f4841302d47ff823d05624f34283882313a6367444481652821056600b828b0142194c0de84eb0c2a05642b08efd144a24e449a908082b3028400b828b0ca6266c0ac84f5041224d227ac28b0bfe2c442f68b6f05df19e477e42098bda0a2c3298573049a156c5b789311dfa30dc4d882bf0d7e0c8c0848e830d963d8c79a82ef265e082490541598142005c14585510bfe364c5419029279a2144588401782b2005c23b90b7149113c685b8a1a88ef166c611415998e2005e7bf87710e82271c0ac8017234e13c423b8cf9125113c68d38c4f19f2304223bcb6726ba28c200bc781002e02842d193f1283a313200bc159138e17b430a847712c2005c48e82831325005e4b085ed0c2a23cc30a8f7f0ee2226400b9401143911de05087810b4621cc6264159938e1e04050812d234e056423b85ed0c2a13c42818fd119a513c67bf87710e82290c0fa905f0a4111de6088c691efe1de439d876f1d06313c231847727222f948758c6482b302843c0812d234e271c7bf87710e8213c40da88f71efe1dc42f68615113205642818aba89e33cbc61b8f7f0ef21cec6278463095613c2096c5a31ffe364c8448075012204b444489d30bc613d40ae906491ef28640fa8d771b2223dc0838bfe938f06f43c04993968e4d7450a489989a6264a3c0c781138e22644ee89d512c3166c4b0893493bb3dfc3b886c1258a47343dd8702938f1e047bf87710d8202844e389cb13ab473485b89aa939724d48e18bfa938f17b430a92c5138e3e1c8d389c995062ea424b49c7a58a17b430a8f8713532e9c4d891df186d24a650c935d03ea35dc5a6478181421e042f48bef234e24a44d490b7143126e62f6893923de26e24d4d0b7239a257e26b8938925330442f48bef1ee624a23c0c1bf12be1e044c791f69327166c393495f933617b430a8f8713424aac61b489992be22643c08961a6ba2d3a4afcf7f0ee21b044cd91cd12631c0c4d489b08f0324d43c049298bda18548d38f86923b2d149ae8a129133166c3c0d0b71f7a47323bec5f11611194e2f48bee82b3316460e80bf188104b611e87a528223934227815881fb168c62640a1814204b407e84eb9e0a31c207ec0fd0aa20a2c2ff8635162103f630a84ef01fa13ac2b08f0925f63bf2275c5611dfa286497d84d7037a24e207ec5ff05162c442a8863509d63cbc2f686150bfe0a2c2838b110aa217f41d58937163e2da42a585a905323d048858621063603f436486312622194c4fa44eb926e06f42ff855105162c44275863587562da441f44eb933618543c08e830c421b242f685ff0516141c58885510bfa0eac58f8b690a9616a414c8635063618c4510924326224bcc27544ef95422aba096c899025a13bc4af89c9110e18544e589c722aa270a277c899025a13bc57d81f527262eac8748ff089df22640968f7f0ee21b043be8615185104b6096891d139104b64988f7f0ee21b0409684ef151104b67bf87710d8217b430a812d0b3e23cc3cd9287161504b654f84cf0259226644c81bf125227224a1d0d7228924c658e89611565226644c8c71125f4e4c55f4899913206f44978f7f0ee21d04498905f21cd24c62f481bf126124be7bf87710d82264c5448937037a45b44a148999132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5763a091090daa023c2e2827d0bd207a42d28097062a1adc0c4814d069a43ec02c822b03b640e4014815d16f11ade07d810f0d6e00a2221c08f0b8a09f40f4902322a2110c36892048d6f1b042a681f51efa07b43d9823913ed07a604785c503d222c43f341e9811e06e40da81bd035609f42f485c5062a17fc3e18369070e0e141c680631b4e21bc2d08f7106a222dc0f48507109107a62b581e90d6d22de75e906090df23cc3b8874122123fd455c47c3892609f604783150b8a06d43e181ab10de169404b87630bfe22dc17288c911e61dc446c8353055e13745cb8f0704fa218c34e844b23d63a6c2b68cde91b3025c87d8059045607b48d88cf10312053474a88d891e73dfc30386030acf17c42b348d98e821b546bb854d207247a45ac48b7862a06d43e181ab05ca232445b82af172e218c1f7869c916f169404b90fb00b208ec11b820107122db213ecfa104fa3e9434e486f90de1d8c47d450d8a1a23cc45b88d891f74c24047823f16f6240c9c98c4291b34e4c54e4897a652344446c4243a3360dac121802890df171404781b5112e21ba3f8c5ff0fe122c61fa9358912f141c2d083f5276205ec09790ff1d5210b2437c08f037206ac2e288499b5e1cb44b990608fe34e4c45847db973a470c4e847338ae233a22e2c01703da023c3ed81bd0b8a1ccc4248e930bda23ea399c08f1e3e1cca2e2c5c50ba63d7a399c59b1d2617b42f8873316251f6e3ed801703da1d8c43791488fb7005c0f686070ee21b044e591488f77009c8f647af979e22223b1c1bd011d1c0e08b8b81092d04862ff812117ed192e0fe801688e70fd423945679626406c25a86d115e111862ce89de84632bb43c7414f857a0c849b2408f8ec6053c2af8da7011e192c004870307ea146436887af08c226fc834823088c30af430a84610ace16a490d8f1b0f2607dc3608c2688c3154c2308ab527e630f23b1c14f011e1fc2325c7af0be2053c2af900b011e002438187630f76141c3ed85070e5a08ac5228e7b0c961b5c3688f0d108a311a3edcb3b178a0c8c6d7872d0b5208ac8cb47bb811e1d8c3d7814f0aa600243818a0516ea1f341fa86d708e63c344228c3c8f5f305c0a74763a792053a325c7cd1b5e1b742d487ae829f023c0048703029e192c3b18c8d03da15fc4974763829e192c2f8808f0c064e4c3bd86eb00121c0c64681ed0afe43e453b457f861e08f47ff8d93060201d404a88570afe2a5c069464b965a023c0a7939312b22b8c0048f7f0ee21dec36086eb14b6192c084917f160d192e16781d585a60aec0f68930829f023c00487bb049a225c2f886030ef61bac485814f0fb643e45bf414f8be2180c3b8876f0d9602f459d8bc50daa1b0486a82bd0be215cc19193dd0ec64cbc16c81d5029e192c354490b811e17c4301877b0dd61dc436a8c8d03da1c0c00485a1130625bc0b4926e912f225c7bf8b2c912f225c5698f951659225e0478ae28f77023c0b186030ef61bac9c98a4d067229da3afc095072919e65768df2833f140494c416f847a067a0b1c5ed0be21432047c70302de157c6d386d10bfe1c0c0b7855f05161d7c05a8da70f76225c28385a10a3219e41fa93730c72159c396823b0052058c6ce8863011d225e2a98fba8f770c4c2d0863f0ca606fc4ba862e8ebf05bc2af87030ebe1eec3688da68f7705bc2b087bb046224ea3ddc16f0ac2185444a87bb1736395c3268f0d183d08c61188c608f77416c88587710b3a1b046138a5a8ebf1c0c0b79069051505be0b78b2d191a07d4524450da726297a0b7cf7f0ee21eec3af87030b4a1654360850d02de242c2f48ea525a2225c587490b9efe1eec3b885950c2a242c44a8726921705bc3af87030b4a264c752416f8a1a17b43dd92bd06d23dfc2ca87710daa1b0430a91cd27ae124c5ad8b070ec605bc7be450d8f76165428689b8912f13448e647bb8a1a3dfc3b886c1164a470c521475f8a1a4c24443875f14b63dfc3b886c10e82225c613475f910e14347bf87710d8229648e189ce8cf302541c490fe8a5b16a4411451987ea19e43d2450d8e0616847bf876f1d061dc436a86c10bda0fd428684c5276213640a68f1d1e220c6c2d48e4d0b1e08ac81c8ad3238627e2286c7030a1a141c4b4450d8e060fd43dd85a11efe1dbc74187710e8217b448584ff0a1a143c9d8906109b23c7418d895113361d7c30f851906d23b542968497061a01045cf475f9efe1dbc17887710d8218548e68ab5161a4a641868167173e1d7c02291fc93374e4c52d495192a222547bf87710d8218548708c2692a33dfc3b8861512a2438452d47bb8e061eec2d0871f0ca6264e2ff81bf12eb0b9408d898f195d1eee3dd85070e0625a66d790610b5249c23ddc6151efe1dc43dd87270e061b54360897512d213544c990d3272603ec0b78763092a298a4c9cf7f0ee218549c98a57167e35f452549758b423a942ed890a92d34e4c4b447bb8e0616842ce8f7f0ee21b0452d8c270f7617a47528a6892d324f48cc8c8c918708f441185b5033d1cce2cd91870e6617c425c88c284bf0a9c12f4849991a2fea381c8490ac21c0c50c48498b8607b464685c303da2fec8a4470390921c0c26b859b0b86254e0f68efd09d618548414937857e44fa424d3c90e07170c0f692ec8b87170c3818c108f430b1c3d047af8f32) (ReplayFast.packedGroup 6 0x179c31e85a713161fd45a086130d7e0bc457745a78f4e171c245c58111d6040412f8bdd09a22f9439c8a810ff64a0a0b1c7a70b0223ac12f8bdd0e722f5425681631316040c24585c70ff62362245c16313162f5403f8be50e72169a0b1cbd504be2f742c088eb0f562e2425684cd0f4e01fc5f287391dbe122c3fe87fb08ae058a3d5c25f17ba13343d3858111d62f942f387390c7a1edc3fa87fd020e42cc5a047a78b0223ac12f8bdd179a133c5f2859b0e722bbc9ab89a9267d184e6958be48b03184c35c8b8904be2f742c0898b1e3e2f54266807f17ca1ce45e6859b1dbd184e2c0898b15de1ae45c48f1f17aa28445f28bf5238607d435f87a71d0619e45f645c997ea01fc19c93650dc2172415f8e831682118c78e458180fe2f9439c858117aa1ae42d3cb890a2e42822c0caef17ea1ae45c48405a2fe480a12fc4051712097c16e90870ade184a12fc8eb15de01fc15e825f1316435435f86cb0bf62fd42fa82d902463292202caef00fe2f9450881f5057a4d9212fc25f0eba4ea42a88aef0f562f943db8bed26c628421aad01d09be05f451b84fc84bf18ec03f8be517ea2f342cd81bd17122f845ea84d3203d01fe5fa85e715de0c841918b89168218f4186840500fe097c11f87f50b4d097e03f8bed17ca2fd457783211712101454081f7057a262c12f8bdd06aa2f549bb8101037e23aa1aac10905a21b143a2892f1aed097e5f28aef080a2a040fb87fb057a1ce426890ec80ff2fd4577832117120c8c5a0830d0b024ac44c5840515022fd4577832117120c8c5a0830d06362f945e6906300fe097c4758101208a4aa4359425f97ca2fd457783211712101454081f706462d04186863d06361ce416e825f06a916065fa8aef06462d041908b89061a0c6c846935902c21602202c40513162fd45778321171228445f291c30d9207d41918b41061a18f439c89b90ffa25b43108bd50d4a418a4dccbf515de0c847028b88880b2fd4577832117120c6c31e83231682179c3fa8bcd080a0584a08440597ca166c5fa8aef1422470c36287550e8a1b240fa832316821ce4115823d17da343c81884050c4126d62fa82d723b21d6a4d5cbf5057e0c7c9b081071f8a2f524d4d17f17a9089e98882a9044d264e360871b1325145e38d86c127ae135428b499b83da005a4c9c2cf0baa4ad212dc2a903e2096c7ef92f292eb21245db4185830a0c624b7c0d71d6923be24988ee92d307748ab49539aba34fc1118d2e92a3034493b44338cb61bf465e843292931894218493b8aa21dd2497c551275124ae2948223147d242e4e2942703e229ca47dc27704f223de1488d12906f189c31282b31f3a20dc13b48f3a5422a4a474c15d001101d603a807b085921fe2d6901310fd1e7683285e30f39239e2e9892b1f9923860f989e891bf07dc80148db88ca44b246cc4d10c421a449d38d7102e123261d585fd2219127624e8ed2917319cc37c843d286645ea453c8b9114e0aa445748b98552237a45bc23704ed22ae4ec8f9e818b03147d4489f9ab633ec0998d0a8fcf1f9c0c4489784463512443c299236609ba43cd0a5224d0096007802490df229c46d888711c116fe22485be909328e41548aae80af015c13b47f18d5a10aa1f7c6d11e9a004476983ee8fcf065488a47db91ce031a3e1c9b5021230ea3b1cf0f02ed1cd662f84cd18891cc654d8109129107a62ce81e88d6f2eb42668ba28c7307dc0fa89d0885f10bc235461d8b3a27422e2c1f703ea227a118cd8325b1045e1188117289116e663184cd1891162e62f84cf1841159e25891428a1b134c05d44ff815a415443c44438a024c5a1fecc5f0b722fca1f7d0a314e107a630a81f703d10f566ce8546871b1674985436b9b3a0daa1c3c23b06990b8e03c807504e90a0e11c801884fb01e439a42319ece124a046c08d02ba41a40044093812647720b1c3f50d3904860db808e811b0574004808f0bfe02342af85611b4e08c477e93cd02c60482118c5ff011e0574004808d0abe369c2b093cd04fa058e47b930314fd02360ae80090b42023c2ff808d05c6058c8d281ed050608c43688c8d11710a0e61f88c88463025c17183f521fe1a741ea8e5e82c705742ff808d05c6058c11886d111d108c60b1808d0da212546d3849301f612ec25a836922ba22aa0b1c08d02c6187c141416382ba17fc04687f10c0e1dc41718163011a1fc411842838b3a247c9558a9882c73374393408d811e3c7c04683870c061dc43608e57238629fa046c08f011a17fc0ae82e102c615c483d8d5282c705742ff92d282430ff4927408d811e058c78f815d001216840478b9b024242c444b83f50c723a3c431808c82c7023c78f815d0c0e1dc4360838d0012023c0b188b104620a0a1c6c59d0fb50e1e2f68566850740d48e58619272629aa118c15d011e002445881630c3e1874286823114f20a0c4b8434da6f21cc20aec76302ba0d342b0801718ba24d44a9434d8ec60d340ae828b0ac2157c2ff8da7279a229447b86d10ac228c477e8e9d0ee21c6c3608b831f66041c8a18515244d0d360da808e84fb158477e929313a107a632692f524a1057604781bd011e171413e85e903d2169404b831511e61dc43a081ab0372110c1b48387070a0e3485a815d1ee20d3487d8059046e07b4063851d21fa0fbc27f84490b15)) (q (ReplayFast.packedGroup 6 0x38b2018ce2b08ba373c006850f027a018c01f8e23092e238a016ce251c5611746e7800d0766065c22b833f07b6388c7178485005a37b409e80a71c5a219c37d866b1e8e00c2053c13d1b323b1424b890902ba2402016ce2506ae11746e7848500a600b4036800d0a1e332c072819d1c5a066c0e59125235a029c293917d04da25cc33a867d05823874378872b03a60df475f84be8397121401686fb0dfe1bc43948379097a133c2078f20833b36ec7718866832f3894715845d1b9e00347148005019605ac0b68df502e637b42618e2d09da065a0ccc4c31c59065e21a88b90e2105ce2618ecb20de3b02079c13d0b71001e22e8dcf1c5633242878007082e388c242841906ca112c77381970946131c2388d2d01e6067475784fb027a05f46758172832f11746e7800d0936130c6f68df503161e42003c44b08d9001622e8dcf000a34b401f800701ca3dbc6f640079a5a00142879447000d00ee1b09178800f38a40028e2b0bbe1adc22e8dcf005a003401d83ff000e042c33486710d021cac0cb8e2d09da12f20cbc36108ba373c26193471bea44840c681991c41001e71480cb0bbe00141b08e25086a00ec1ff803f08f20e441ec81971c5e11746e78e2b08f6102c2068e291c4a10d40028e2b0bbe1adc03d80cb001a143c665845f0e2a1c4c37e87050d4e0e8c0e684c10a46149c292852b000e0a2c22791ab0cf63a5c2b98e1d1c420afc1438232832f11e4715800d0a1e13a42768e2d17ae066c261827b039637d409e8196807738a47128435000a1adc22e8dcf005a00ea2efc0050a1e34b42ef83b32845177e002845d1b9e00b47148e271a5a143c32c94471c4900167148e23000a0f0471540059c52388c006845d1b9e38ac7a7865b0cda032c2428cef000a177a379c45d092a011495c46b78766143ca118d2c8d2b01b422e8dcf001a143c07281910c8e09ec5a8433f86c2105c24a833e8ccb219c9a78cee8c0300340c588b488ab115406341278df219cc1ce8005024d117675d8d2c88b70f2c249437b922a154c49241978cca37b2006cd2d001a38a40cb84f71c5a38ac0988ea31c461e3c1ed83d11c5e389443386fb0de23aec68b8dcf273e38020cbc1971d76373a0cbc13101f638ac0998ded1d82143c0cb913706f604bc0c4400d801a0dee0988fe91a5900360068e230262143c22e8d2c8397072c4368ec5129d020e436894e8077032c7ad8082801b04c4287800d076601a46964031825e37d2006cd2d1b6210240188601001a00f401d8e011b9e1cd4717851508b6387c72180850d2a196c003837a88b7102401886b708b61bcc1c084851c551e3e09885b888b7102406581310cb61c547a7845b02d605b42748d091be9084e10986ee8e6b04c4287806907a638ac8c88e248c0304c430046b7887210dc718892d1c5918062878f4a8bbf102480045b98a1e01a2109c6f90425143e06b8d2c84b732c4317422d8bbe16e4116850f04b61ada2efc8950a1e09342dc823f166916e644a90750a1e093441a907520e608b428785b90d6e316c7d987cd1e56213a2dcd07320ea08b42878b330bbe16e442791310cf116e65b584cd16bd096e2dc825b1f6508b6116815d1035161687b91b4845b206c44a8315045a423439a422da0ea143c1268895106a168459a85b90a1e08b444a824d106a07dc2c291e50d8a05343aa936f2061177e4f984cd13e1161628781f71ef24a242c245b99882133462c458595921334565450fa0ea2fe42d28895105e0c542dc83f511621a7485882110892143c2ed91f913de2ed2287c3f50d3a0c5445890b10422112404b90ff10821694317850f0e5a44f411d85fd0b0a0b2c0fc458586a60162287c5e30bbe143c2c281f90f65084604b90ff10820fd42d28daf134a163c2f185db0bbe08dc9d8880703f208422dcc82f11d61804629815d0b711806475882f0c02057439a475b97ae203434e460191d62364793828b0bda24bc48686010ee21dbc36a8e830f1e262c44a8bf902c220bc18a81b9098e13643ad831b06124d6411a8bd693172d545ab478f86461e3c26c8dbe925f20bc0da889491d72fe483a85c7105d23960c4822b245d1ff60b087fc91b330e42668c5090c70c743eb482f905e2fe2420c15f276120d6458823e905f225483a90b1106a20bc83a4835862e05848d288790f76383442b44538a8e152c2298fa2870f168c18b82791eea02441c3482f912a0c5c35b8b35105e13343fd8c60905f0c5c3fd8c46903730dc2668c4e900f1a7440384c48ffb1eb482847d78ffa03ec7be86bf0d823d8c37187d71fe51ff604b8317105e06223fdc31f012e4ce437186c10daa3df490b884089eb0c4c81d823d1c9a1e941808309089e3ac427a47ab8626168c11e8e4d0f4a113c3b1c0b31d623e22049c5a510c6024c8b8410189a204043b190d4864f1c8419347a78ada4f3473047398e920af46074613829a206a1ccc10716ba0e6214ec5b70542087414e45c981ae4a2a2d6c8e50b59169e2fb85f3165d16060fa896c89ff2cac245c15d16310bc69788a3b03e22ac212fc1a70d5501fe03f8da717e5058e3108e7f1f0d01fe39c8be500fe097c5ee858111d61e9c1788b8902c6262c4d5848b28322d0428c87fc82c7160447582f117121e9c0b18be5106a26ac2e48b4103da07dc54087b3047213fa178c7a717ea) (ReplayFast.packedGroup 6 0x2ee30a8335126a286451c80bb04920b7c1048a248493148c15e83210bea185428684d31d3e1c9c7a0892b0d9a0b5a104cf1f215e24e205dc935143228e43ae877518ba154499f80bb1e5203ec1b4820884673a3c82884e502c2018c5da4231863e239a0acc22d02b230b2109c31b03df13d43d5416f861e05ba0e8cadb1491073645388a4839724542588c36833b30b411683730acd06668538276832f132c20e835a831b18dc047910e8217042c52e418b862613ca0c0d22925c105ce0c093b082db4dd47ea41578f521cfc8ad4155a7a6270c0fb89e282a74a7451e81f1156500e62e28038825b0bc470c41278c5e1774182410b91c22c6a079c0ad1d91038e26a8c3081533ae4118409d861e09e47d58095047200a204cc4e520a101de6ce882280c70c3411a83250611013e004864109e5010602080ef02fe0462022c20d000500ee18b809711ca1eca01cc8ad03e22282019c039006600ec51c8aaf03e2323458c403b807200cc31c803b191a296a01dc033272600e601981fd0aa213bc9e68b1105160b8477e80390b3a4a24046856103ee1b2450c8cb90c42134c31a8a2480730acc4ba8d07147100ce15989ff03fa0bc41708e08806304b4167402da5121b0437190f8805735246bd82251a5100362f785a6800f34d444b8d78800b02c414b9112800734b400280311c56001c71480050006389c22e8dcf001a388c01a83590782100424283790dde1bd4376872903a215cc01583d31c5e0a2c25f402b88ba373c71180031c4e001c71484011c5612141e0802b0fe22f22015c45d092d001e75380030056001c6f6901d1d81001e7158e23000a0f442878fc71c02001c22e8dcf01ca013c0018e2706b200d403980330c8619d401640338006389c1ac840708ba373c2428035006607bc1bf403388ba373c3778673005b36ec031402b800a00ac0db8ea0805700141e885b8800b000c713845d1b9e0034712843b005600b40b580051a5a04f47518e231c56449437d866b19de038c7df4005805a05ac0028db100563f94696402d805a000c80e402d80563b04696402b8056000c7138e25005a19d438383e8805b000c7138e251bda00ac01c824907660d7421d8d2d08ba373c072805300e60034287917b04e63f0c7168df51c423f1c7008033005a0fac384864503a63dac70e402d8a1e01dc4048003005900e622e8dcf01ca000c713835d0876003428786fb0dfe1c1c77083eb22f609cc7e18e2d1bea388403b8809005b3dac879402b9bda000c7138e2507fe00ac71184071b6234b422e8dcf01ca000c713843b001a00e48148d6f02d637d4715818b076e33bc0938668805737b40158e2907fe143c69683d711661282015c3ff0006389c20184011b62388c0228f2d1ade05ac3008df4800f1ab46d8400388ba001c6d88d2d007200ac0018e23083e0f3401d4003813a05ac696802d1bea000c716845d1b9e039c0038db11c56003467780990cd102760038db11a5a00e40018e2d1c5611746e7800d0a1e026c20d841f1c52388c1e084ed090a12f422e8dcf0e4a02663398dbb013100ae0038db11a5a00e4715845d1b9e143c712802b01360ffc20d841f1c5205b4711402b800638b47158e2508ba373c0168df501ce001c6d8800d02d619943798e22800734b400180071b62107c711841b1c520ffc715845d1b9e00ac0b68e2481333f946f6402b8006001c6d8802b012a025c20f841b084200b46fa83650132388c7158e2907820ffc037850f1992066c8c6813d1bda013c0c5809d07a61da48ce8e1f015238c204ec45d1b9e38047158e23090a125c2878e2f2042145461c8f030515026600180071b6200ac04b845d1b9e38ac20f8e23090a106c71483c1092e10842878cc904d6249c717819b231a13e4810813d00fe31147e48c54805707f422e80071b62000c20f8e230a1e373c0168df501ce0ffc20d8e29005602640b5800d1c5633bc69680350782121433886f7106638941c086690d02380428a8e2f07a6054c079818b1bd9000e0038db1000602746964003800e36c4001802b807234b2001c10b1c4600ac22e8dcf005a37d407380071b6238ac006850f013605ac67786690d02000c6c68153031637b47df8d2c800715cc18b816b1bea143c66484f317ae08dc70e80031c420d24195410b800e1bcc6d8402b805a001c6d88e2b08ba373c287802b02161214711841f215201140aa402b805a001c6d8845d1b9e143c01580351c46107c8548155a76a2d943d6410b88ba373c0168df501ce001c6d8800d0a1e0554342866d02ae042c711816b144d055e2878bd708ba373c0168df501ce001c6d88e2b001a33bc0b58d2d00f600e47aa9029046a0fc442b8ef082ab143c5eb82eb08ba373c0168df501ce055c0aa818b031a05ac6f68e21064a3b2c696416d842620ca065c00f0592419404c402d8332001c6d8817b005a001c6d88d2d1c5611746e79029083e388c24b8485133900b60168e291c5605ac696845d1b9e13b421b800d02e6136c6f6402d800e36c420d802d205234b2016c00702f636c2003cd2d005a032c1e88006819700b4225845d1b9e38a4002816b02da37d40b98ded0332032c21b8694814f130c25140318a1e511a016ce2b08ba38940168e23067e38a41dd8196805b3894715802d006237b422e8dcf076e06740cb80639d7a))) (q (q (ReplayFast.packedGroup 6 0x144410082bb00860b442d886c5234e49643a2884d211e3042026d0ab0686013207bc12f09490136855863d03fa078c186874f0bf60b742f3941501ee0134183812f062a4be41aa404d8bc60b24163890507a60f2c1d3835517420ad402640f7a15618f40fe81e3061a1d3c2fd82dd061218c407b82db920a0f4c16d41e3843a078c39e8630864f048c85582dd01f612544c74315869e42aa16dc34f06a908ce6e98dd507823742091c233024509267f180f5249508ce0de863d0bf618347f3855121560b742f382330f6e5024124849306d20b6c18a891485b7179c2fd860d0aa2092403f82db096e313c8218c588493502403f832704920b6e94082db1d3607f455781f11a490c9e48a88a9062b231c2ac88d0846718f47f3807f21560b745f0846b071e0c5411988f91e76241a119cfe708d62f8403f84b7064e30dc600934d04650c9e03f84b7071e3cec60881f51dda0e6218ac90f189e30b446b824903ea0e62091c1230c7a17ec306856f062a18f42fd860d0aa242ac16e857b1642246c6328c3d126607d4083873913290c5631e85fb0c1a15443db8b2118ca4d8c63942dba5023a6c0fe86391a4908ce7f383ff06e22f84235838f1cd9048e091852302af18f42fd856f0c19048e85582dd02ae43c42a886090af608cc52d8a99155e22bc10681070a0218e491386bf057a17dc36586df05b614d40918e86846742ac2a882dd03e2148c1198b0711821f1c193423383e20834897931082af42ac16e863d0bce43c42a8857b04663a6c0fa85010802055c18d831503ea17dc15e820d1d9d10060fa8b0718020834200415783ea14040ab831591822fec57e8107211e435c18a415783ea148c2038ee91342244c0ab88d10b52393433b4407841a0af40fa8107281d08ce85582dd186e24541198b1888070d0c8554233820e31c4702887318d214143a686c10466490a200c59b211e1d243518228801f008c0078f0b17410fa6249848709290f5e2d4801a874746c467843919b9237341e08dca804b00949df4381821225521bdc37b12350d564148cf6867f346c0164327963246d45904325857a4d9c1909135043e26d218ec6211eba1b2432e431585a217541aa42d98a8246ba012c023003a3ae401241738bce18ec7b8849502e611ca143c31709e509ee28091c303ea155c86c40c38da2030a0f9c557055207cc2c2426d821209ae0fa82d31b360c9c36342538b36133c82e4249896e12c461641e997a200b20b8c4af23e5044e5238031806209b2016c103006224e40b88a3109a200b407d8a490c2a0a1c13d4103949200b407d82d9141100c64f38a490c2a00c449a802d01f605c462e933e817700c40b88c5d005a03ec15f8619126a3c5a018c02d01f605c451880bb13f2279c08988a500621afc3648f630ef63a74523877f14120c540818a2503d20c8c52441e9805a03ec3bf8a092562290c31e82bf26d61a944e84103822622940b88a3113ce02ec01680fb00621b243bd8e9d148e179c266810313f23a6c4e884790d7e3d8ca1292b11486216c524411382e228c401680fb0176044c51287c1148e08b44f389f90c3200c435f86c11ec61b8c35c8a09063a218c73d933f066e094c4e8410393ce02ec4fc8619005a03ec31e8a091492218c869933f0d7e39f47418678817700b407d80bb141229244f390d30d7e3a0c2318df2817705c43808311211a291c524810314fe02ec82d410382e21c04188908d148e00b45188113114a3f0405dc7710d8200b407d826a80af189402b402d892a05c4512822d005a291c53f89e71d021dc405d8a19147224d41ba84888177023451c402d805a1ae4081802d0c7a29240b8822d144a28c44528107095a1d3c7f38a390aa228fc280896703d228642e389d0805b29245128a09064a040c0168a3f0ad2282452489e7057a0c8405d8a391d9a0cfc4e8402d947228944f38a0914920af41908249005a0cfe4ad91a4805b282401689d08493282450c8935049109ae86989e68207040c35c8a09144a292413583259272042416cd20313cd09ae52481030d7228244f3880109b209aa081c8a5144a041c0b885e7045a292430a89e70206282431e82d9057a22940b88a3100fe12a449c8eeb0d06040484892050b2601f420783690862286216cce990b264cfa0b8c325070205c450489e7148e24e452482d9274a03ec19f4381949205c450489e70bea0c8431d832512724e9451284951d5603ec5f4437f8b3a237a1bec5a3116d0de68d7888686df16cc2bc4365895e1d1a1acc4d518550d562698aea8693141c2be42038096080a19fc49514490b664f382bd21a602f435f8e830d9637cc16c921a864b0c9452442d98aa213642d485f506423c0416c8207024614a44cb8a3e864b05c450489e7020606dc4524171837a05c40df88a482e305c4098811b060b18fc86442c186de01fa143ca390b26057430e9237148d09ee99f89e684db023c51c417193ce24e424a8a251b02135486986c70d1e05c40a69384820709b4518810313b627e2081c4e90206289440084d920a2131c49c814d21f21344371868b1bbd09b626f826b25ee24e2081c3210bea11e4518822d095a1e5c26c826b1272040c87c86e30dd21a2c39d88be84d74144263861313f108262f3863b0d860d5493540bb949224d430a8321017628fc17b8c5d1dbd) (ReplayFast.packedGroup 6 0x24142f0885d03c2422a020c097085e454200fc4931e3e12542fd910d06be043c0268169110a1c0c00e85e9003e18ec99183270346011c85187b3030100ae6c28270803f05a43528be1003b00ac4628493071600ac368801f003a01040ae80c3092a03ec08c80f101de045c3299065146a0a140f54117803e0074020815d005625ac2db82e50f4d030e24a801d0da242c408b81791d1e05a42d18945172e060a020c49307161b440b480410b46030c24a810f21620d2408b823b134a16442278eb10307060c02740c3803a0104329801f00561b4424a8d6d038a03c4832894118de4b1410b90db0b8607b4061421786f6245c4d0827c8187030c5d384b9042e493c15a40418082125213ed0db1f0d0106020817989261b440bc835a809f3e5c13c4041803e1b44015804f18dd0076368801d092a09f419881690b461254249838b0056043c1a490b1022e08ec4d28591089e3ac49c280411ddd0cc680e84df24b2491a13ec01d092a00ac249838b023203bc9c2404f8d2e170a00ec01f02d217a4027827d003e124c1b48c75003a1b4451a8c750b164f34794401d8da2124c51a802b07160e0c1b4917f1656185c30c850121a61b14360801d0e8a1b8c28f81ed17862df463c8857126109f600f802b09260e2c1c186d104fa28d45dc8c131636314415e84cf145e2dc48bf93610636299a13ecc4f122a2c6425c904c842f3bd44518af6803f124c015804d0bf6125488683cb05be184200ec01f003a0c9a0f5c93706a900ae0158492818718847c386c9250e2c02015c49500560e0c85889871d1600ac2d18f1f0da205a42f4823b134a16441fc83ef0bfa1d8a015cf1f018600ac1c1944b14cd068e014885727d500ae78f86d10056078410b81eb0b32068a0f5c02b03c2085c24a8f1f0da2170c0f5807904fa013444641eb821a0e0ca258f1f17e2215c11c90411dee07aa13ed09d202a519a0f5cd370e7a07aa10bc5e9042e17f47698f4c842f12540868217070617a485884c9008d085e24a8143005642f436883e31e46085c250880d09ee3e6a10bd44b040217a424e84c4805700ac368944b24b217a485d8e7909321312015c3cd07960eac78f86d10b8600ac1bc801f016e09f4a0e821706621d3c1a08d1f0fb90de63688f1f075200ac0d183ab0b8239e41d586d1289605a41e58f1f0b860f3492c85e9047229c431284c50e9e50c44b58d390225068e7a28f49205e1aac137402b9e3e1b442e183a9075617041e683cb034e068c25185fb12d600ac52343558b163c5a1a5c56f0ee90d0e8b1807e864f4c8c014431590fe01fa186c3b100fd0a0e141823e85bb012c01e83de85b714042ab846083c7078c9408f8d1f910b46657862e846717f478c41efa47a0cca0f1c2190436004498e41cb833611520e2d3e1246a1252015cd39236600aa0cec299236609c20c5c0b11f31048e4a1928880d3435c8ad404d805a013431e85f90c1a15a409190ab05ba062c03f819d038a507c9c78069091a019c6ca85cd016200441c882150466087c6ed8dd7078237620e2c63d0bf2183485582dd0bce071450181cb092a4f7c9e341cb833a18f42fc860d0ad201fc85582dd0236072c67f41c5833a18f42fc860d21560b742f381c50236078c2e381fd069e092429c835483c715a403f838f11ba33f20e2d3e52155067685582dd01f61254887418b809a048c85582dd0bf218f430685690bce062c24a910d27c214dc9e3418b83ea42ac16e811b131e062c776838f19fa36546e4418b833a42ac16e855100fe263c0fa811b0c7a179c1b98b0726c63104940818b2785067685582dd0aa201fc4c781c502361544855915d03ea153433f82dd0bce252c16986c50d8e1d143908789033a4a0438f93c2838b226c48388a909aa09aa0d0c1f502af155c84f404d82ae42ac16e863d0bf61d3c1f4804c825f07d40f88a88809b42ac09182dd02360c9c0ab863d0e9e17ec1a781a125f2048c19390ab05ba046c1a785fb0bce01340fe812e809b048c02690ab02ae18f419382dd02360d3c0d081c506961d3c2a881e303da46bc2e38cf5041a3f5c0f782b505a61b143a2908f14fa2b3215ac59b163107be57b8ac717f6110a0f1c355043a086410d83791f6e00447c741a19fc63e340d041c58bf612942f390ab05ba17ec31e874f02360d3c1a5834307a60f2c1e783a7034207140fe81e304020b2c02185110bca3bbc2c4842b109a23d460d8b4b15f20c8c44f41e38bf6179c76941c58bf6179c09741a1804646c410c8354825f3e041aa404da156048c16e811b064e055c31e874f0bf6179c18681e3009a04bc0d083d307960f3c1d383a906860d3ca0a81ef06aa003c7f181c505a2128c2e384c312a20ad2168c063103a16c492c82b5909a30620e2c19b032a4b3418341a1a1560d0c2fd90ab05ba179ca0a81ef073104be8558343215618f40fe81e3061a0b7408d874f0bf6179ca0a81a1060e18c40978195062a0d541e981c501ae0e6425084e313f90686855863d03fa0b7408d81e30e9e17ec16482da809b42ac0f1830d02460b7408d83270c7a055c3a785fb0bce0134201941503de0b441cc83d307960e9c1d48355001e2e5c15a830915ae04bc0d092cc856b08e415a8d0487334374007890485a317ec85582dd236224140f7863d0e9e15442fd85e707960f3c3dd81ed1da6)) (q (ReplayFast.packedGroup 6 0x1bc03680470f7e209c31d904f102246e436d868f2092209424a817301f6208426b8174808f007c2d186151116003c023830f0a32488441e88610b361f1426b806f00e601b438c86210e1a1a44209817506d20dd407d84971859011e445800f032e011c3618b66808f01bc03890770db61a3c007806f00da1f248248859092a202c07d894c803f220c023801f23722062023c6d90eaa433a00fc01f1106210c007807300e21f2426b9248803f222c18785a52442003c03980710f92219444184d12491003e4458197020a007c007823f116220b4035808b045a011c3f6408b82c22a8c18887a30e063a3c4c840479122202c421859f2731007e00787ed1032007c448882d00de01c417986d50dc638d405d401f803e011c19083231021011e3fc831f0fed007e00787f3103e01bc03889ed0fbd003e04580470ffa007c035816115ba01bc038806d1b4208e411a800f00d61a4c0b08add00de01c40368da1047208d46c680ed245a4d1c82840ed919604441fb8eda801f1a4c2f3870107da0fc400f9051033620345d285fb1e6e44643b5800f01da3f22023c01f045a011c045812902b605442d2831700d601cc036807107ea08442168b391b690546441807300e24922094c06f00da01c46d093871b4604a44164047811601bc0368071105a011c6d093870252368a023c82d011601cc036807102b6011c6da832f1b8a04a6448831f1031011e26181ad0bf6057c04583170bce01ac26283fb008e2f9c1be8237262a04a2023c4c5128a022c2d1815f003e01ac058804702a208ec2c482cb231d054618b827704ea33c43f34047898a0fec2d183170bce1e04088834d009e08ec4d28eb104ee17e4023408b82f6025c432882d108622440a8807f08b2022c190880a82a305ec448882d00de01c40a8881920ee1b743cc84c709b2515c405415182f6025c4488843012201ac03987fd20a2363444184d90346165c95d887b099615a40be408b8386022c037807300e237fc6fc8dfd04c6098414d815120a211340d38ba482a306140a8838683873b5c26541ada4b2130c8ff4185899e01bc039806d00e220b444888831032165c83b84110e1e1b6a0bed2591dae0d841ee4105820a0c5c31d801f03dd04160cb8104825301b40388cec820b041431d84df09f904160be820905ee11a40d681b709ee061424a817d03fe04a442184d309ee01bc828882510be041440a4185838609a4828887b00de01b40388da115ba1abc8d58d9f1b5614bc2948da5079e36a20bec17d244104a610481b70c76179c09486d1030a1fd410287b4830b079c3f241298c7608240db85e700da488488e9177030a1ed446d8129020e2162102c10703c21f8c0368071020e1acc0f0881683df179c9108e9b03fe2164269884283cf168442981e7109507ae2d1823d0f5d079e036807120fe1d2c82341e1a0ce46e20cbc04d111502fe0ae808d017e03f40c08aa503c2065c0f387371b4d079e26c808f03ce414480541e7899e157c39141e18302023454680bf038b02340ae80fc82e308f42d187a50f3a3b442c740bf832e023411680bf185a1d640e28bcb174e05c20e2c08d017e30b40cb8759045a166c6d381718abe05c205fc19703c202fc0cb8da703c212ac0e2822d011a23a4047815d0302157c28183730c0e17448f987710ef6164c3a086d50dd614740f68afd151a1ff418b926f169d07860cb808d03c22f2457984b51d021dc45798961142507860f3855f03c1079e0cb8da683c308b439141c5832e05740e28ba3011a05745ca80bf90aa02fa0e2c19702ba17fc488822d011a2e3c1028c2d170a166c2af91f2832f065c2cd81c5045a07840c191cc83c32cb4623822d0b360dd44be8650838b07140cb859b011e0604005849321d612541b480fb206e2adc9018a56838b065c2cd815d011e06040e2800b092643ac1b4903714e907160ae8bc502ba2e8c11681970b3605749568bac832f057404688e9011e06040cb8b99171e29b456c801d171a12ac82d876f1d061ff4598945709b24a345c98553107627920cbc08d011e06040cb800b151e10145274197832e02340c081c503c22bfc60d925f0ee21b048e18a1a83c30574047808d151a23a40f08bfd15e6154c92f83210ee2459436a84d90ffa131c4188b4483c30234474808f02ba12ac0f0905b0ef61bac3fe9339158d07862559232838b02340e2847717f625e419089fb23c50716116808d09e225e48854197811a302a0c1c561006106060ae8179849a045e2ff80328093012497085eb07ea4fba05cc07900f602dc05c8ff8821f19bc07ec495003a124c971901d092a1a6c249801d0186002c2508cab1dca071c0a2834281870d7c970400b892a007c78f800b05ca0602005c0c30bd2221400f81690e06124c08b84f30b46043c1a48179216217f4914800b01f906060c0801d003e3b94061878b0aaa15ac6aa4181822e17a400e8f1f110a007c0b48493018613cc08781790ca605740f7801d0bd217f441f81810596079c6cb4179a70a190208bc0c3003a3c7c772801f022e0b9c004832b2686352a08bc0c309260074772801f0bd2045c056922906be17f43c5856b0d7606f42354117835605a44428703021e42c4014849305721d840cb8097172e013a061c493021e05a444287031e3e030c0dc8b64818705a400a81a306be) (ReplayFast.packedGroup 6 0x2142a08ca081ab021401780390c56179c3148ca10ae20f7c29e91a2819f00e464740858072323c01c862b0c5200b4112824f191100be1078085005e15441f083ab042103262f38112810b049c017820f0792064c064862b010a3264a1f8417031a09543338b80819315442ed85d9054215149fe4085810a00bc10783c9019202d42a8825101aa033c407846e84a3021410783c9192e049c6448039191e0ecc01785e7190209540b58fd90cb61bf4128839e84ab322401c8c8f1902095c314862b04f217a47e985e7287a170c3988c82810b083c1e48c9706ba10ec0648127191200e46478193076600bc1ff84251902021432d86570dfa1bb484a839f07d6328c2918573054216ea107c20f005d08469fe802e832700bc2a885db0bb2179c05240c98bb2111c24f402f805e179c650856d257e50e47e48f69192100be017821128721a6c7e4402f84aa049c2f38c890e6601fc01c85e9191e324c64b828100a60edc64a838f082e10941ff8c99190210ec01780c904ae1e340c98ebd193d095665085e705590206040825a84230bb46504127824e084210bc0390446323a108c2110bce4f341088217075615441f042518a464f32108c21704220f3c6504211842e08441f0424f83b20a644e081fc847305141d142118bce324417285e7192215b410b813f1f9105fe8d881fd007218ac2f4862901020e8464186ff074640b48d48ee10262013c139817f190d083e2f38b10831b17a41b08417072d049e02580390c5617a431481fd0f7608041cb8425009d02962a593cc8073083c2ed85e7216202943308fad007237dc1b1829727ed00e601c80a503fa093c093820f0bce17a4108823905e205742f688f3031a4a340df84d911021e6a11cc239196d084610785e70aa22c441288fb9268106362f3807f0ae22c442578ce8807302940fe81270bce17a41728cb705e200e40ae88f30966336a0a0cfc9028250ea052c2110bb2029410881272162083c2f38b971f960b940d5862b0c46179c2f4862902360632108c1270bce15c4588821084a3176c2f3855121de2c42127c127049e0574638424f8bce31fa11cc5e7198a15c47e4813b1959049e0938239018a18a4315843f1f3a179c10785db052a0d8c7ea84dd27ee085c65f928c824f0314314820f0bb6049c9ba8f8a824f179c1708cd10bb618ac311862900124d0c09382991f464fda11ccf9d0bce0b840fe8cb71216055480a81530642334210bc5e70ae22c44650420f8bce15b42f393cd041e08461a78cde841f179c9e69436841331a42d58c70831b06341684205846e4dd477741ffa1f2494c97e41ef8b3a1d5a0f3c3170ff507861598e088387477c0848b0b1456457c625415982b2268a03cc07900f640120c0ca99030230da092c4af024906b67bc8b8705a5069e0f68386833b1f4430d827a80e3380c038824f1b71066e106802c825b07f40964197845a0a2c98482ee830b281c742417d8fd2313a071c9b101c630da0bac4491fb505ce24a8fee82bf17fc7074129832204a20adc30f1a323db45a8887882a31a6488b408b83ee022a095c1fd0b85049625a8c2c8003000409241298002191a088c0010c850416000864481eb2d8c5b340b3816616dc2df8449041e27ba076d1af033902ee5538bc4814b0ea4272849e814743bc1d5812b17a5022e2ce8ff080630b4c30f86c50e8a00c2039c107132501c6701825104aa3822036c0f51fc501ae1dd807e80b30edc03f4047809e28ca01dc4b100fd00c62ab90f4801f03ec01d4001801e00c4448800f00d6011c3b8880b0be2180c2b08073113a21ec28380010f261b8c90d884f0b5240fc3f54001903201c4035880b1cf61b5c786800f1ef6011c3b885f10c061b349d1822301460004052805924be4a24155405980e2003c035880b008e1dc42f886031ef61b349d182230fa9011e039805903da03b4023800f00d60cd4036806f8ffa170a036c07300d60cd42bf404780b207b402386d50d8246e440a92d10fed016602c806d00e603b4360800f00d60cd4187806f0ffe0b3440282bb25da230c580406f8d824a1a036c06d0d82003c04780ba80db016403980ed047a1b040358335001e17fc0368071012e04140db82e71b65016636a86c123720442023c0ed008e03b438586d500e601ac19a800f0b86022c037805881db03b43ec87ec81db1ac4036807101da09742ce887081db1b040764111a50e1fda082c00f017e02ea02cc7fd2372204a023c07300d60cd41fa8519008e025c02c83170d3a0df480840eda50e1f82045c07300d60cd400785c30ffa022a039c00f00d60cd4004406b801e01ac416406f80e601b42cd9078808f1b54345806f00da46e402340bba50e2012045d1b9102d01ae0ae8870808f41243de401f823617a49e3400f832e20b400f800f0fd9007e00f81970205007e0f882a900da01c412c86b50dce3e4a007c80b001e007c445806b10d218ec023406ba0661a3478690d3108a03ec24a885e808f011c00f881f061e003c44585e7244251140ff84d7108d003e007801f0f9d011e00f800f0f9e011c24a80fb03c1011e00f806f00da217c8dc86db0d1e412200fc197105a011c30a806b09a240cc348801f10862c9c438401f80de01c4023806b20661a247b19077003e146440c406b801e1f22023c01f0b46222c2f3800f032e)))) (q (q (q (ReplayFast.packedGroup 6 0x88e01787ee842f00bc4b14211805e492a107c02f1fb907ee01787f483f300bc84c41e5805e50220f1c02f289d075e017833c839700bc5e341a5805e07e20c9c02f278906460179228831b00bc17d4181805e4fa20bcc02f1d3505ce017917682d700bc7c04163805e20e20afc02f209d052e017871e828300bc0f24125805e447a090c02f2145044e017836681ff00bc76940e9805e18ba06dc02f0bc902fe222920480933dfc3be8602807f01cc05f807f011e01242ff80e901fe02341c78121007e0dcc8e38112807f01fc039855f02423dfc3b78e830ee21b543a0808d009203a406d8009024a294457985a327b64bb411881ed007e2b22092c07f00e6157c0908bdb01b50486074807301fe02341c7804901b601fc2af808f001223bc30387710ef61b543758121161230149c992ed153a07b42d183170ffa49bc5af41218d824abc57f922311f903fe0398121017d03a6039808d017e125424992e32039036e039807f0abe023c02485ff01fe3c7c173808d01b63c7c07440db8016036a07fc07f00e601245d18373095e02fc07f808f0abe02341c787d317321ec419587831cc9044e17387b106561e0c72240ff8bda17c457340e9919a0e4c86e85fd0665036e25d886e80e72c6406d804900de01cc0058aae81b701240bc40ad991a26ec3274073809201fc039806f12aa052c5814073801205ac06d8ba315be2eec25782bd015a21f43b8876f01fe1b0436a871b0d9601cc53d8b37265e478c5ef9201051a075c26c819101d101ce25780ad0ee21c6c004807314e60d944588b9081d315cc343906106ca2e4206dc1170012168c18b807314f6057c05687710ef61b0436a86eb21360cdc0f682a704e208ac7f98acd15a22dca039c7fd0011012603f8113009204940ae8073163a246480b8c3a80e705747f780ad0ee21b0406d86150bda01cc48f9035037a08b2039c15d1fde057405687710d82036c0de807281b7443c06d90d301d2481a039c15d015a1dc4116807303010496024815d0bfe01fc09284bb02e622f407d830d01790496826848a815b416c5c54049837e057405681252162050408981b5092a124c07d838510fa012458e8a0b08ce0a2c63691c8815b0494858815d036a050403f84b5015a124c24a80fb00920a2c3378850824b01fc0b181bf0249058e0b185f102ba06d430287710d82061661b88451361058e0ae81b512aa2c0c02a93aa82bf12bc61b4159963a054c64641418c96044e0a0815d022601fc0ac8163163a057c51e416380fe058c089814102b217fc27f807f096a382c82d416380fe044c0a0815902ba28ac585815f8aca228a0acc15d02be28ac2b2815882bf04940ae815f143e1594071415f82ba477c4d84141836a044c0ae85ff247a2c442b8815e822706f40178113062605040ae8c6d0516170c0f68c8d162e10548ac816282ff00bc74641418b4a3ab2089c02f17dd036e8698b0281af12dc03f40d591fe00b2067c59d26b503261b9807e814b00bca2240818c7e0612037c08f176e01bc27580bd01f6023c03784950f8501be4008bdb09b217fc9e6928d162100fe004857f00dd00e653d800916de24dc0bc8aaf0b462c645db80090072148c9e840398bda15cc6328507007200fc3698ff2807f15cc115858d0b5248243b386ce807317b489986e51ef644d422081d3051100be0528039005e18ac31185e70c5200fc75d80c91f920202064c02f007e02942ec92f8807f00bc09e802f0bb600fc05280c907a617642f3856d03c6153a040d3cd01010326315802f0bd232ec75d86290c4600e42f380c9279a337c12d82e9131e06f404140c9807e4f9c052c5e7034a2c4406a802f014a357c01c862b0c4618a404040a580fe00e42f380a5022606945888ce30782339a052c03f00fe00e42f381a5254616bc67283bb19cd00e62f38b53007e00e401785db0bb218ac2f38629014a0f4c2b6802d0a9e2984661829903e207d41388aae814b179c67493cd007e00e46678ce9005e176c2ec854714c2330c112802c807f00fc0178149019d00fe052803f0192035c017805f19be179c0a093cc81af336c2f385e90105032606b802e807f0294017817f19be036c66c803f19ae032466d403f99b201fc01f83b519a900fe01785e90c5200fc1c7839506c21ab421640db81b64bba0bfc07f02fe335c1df8cda82ff01fc0898cd5078a336a089c02f0bd226ca052c02f0bd2029466c811300fe05fc1e183bd19aa26cc66b417f9f4e044e017811319be035e1e9802f01ae1764a1d84a4822700e466680a5016a00bc31185e709fa035c0e582a10006088c08940a5805e176c2ec85e701aa0f6c1e88cdf014a00bc06a83db19be02d41508989100503562f385710bce2d0a064c02f051e0f4c66a8085878201fa02ac381160500be2f38113019203542918085005e00e431585e70c5201540fe82751916324410b8ca10ae2033c0bf818d0756325a0c6c369073505fe1d98c9521c650fc64b8c9d19320d740bf813f1909033e2f382e4819300e4647802f019e07ec06481db0402012c0fe824d01aa02142f38c9b1916320464a821720321024650865f086615c438b8c970766485429d8ca2819f179c042811300ab033c02a8c8881ab179c06a40858bce021406ac56d279a3282042c08501aa07f46448127805a028631c80a0810b) (ReplayFast.packedGroup 6 0x131a15dc1ab02c2018c0dc875b018e0fb48dd42b989960f9c83542b586223d6418442ad89ce13945d241e383c6058427c84c685031f5c0ae41a1834205fc9e6823100120a940e18280834300240e2802d04620a940d042818a022ab4015412b8256038c140915c8557023c16742a5a2fe06f4026821284af370471f82571c290a860fa800885372c84147c02d0aae2c62145cb21051600b2122d38f1aa9008e1fa82450996131401193c0851b0ecc1ce407f878e01fa145c55d00fd09662b1807e840b12a403f411382260962002c0c10009009e2d182048043008401340779fee01da144c5fd1b11001605b8004850f0c3c43c4243861e230a03cc079048500e611e8fff13a600e2142c2850296135c0ac4285850e19bc142428780e613540a54285822e13440a54283941e0122140c37100fd09ce1ee83b900fd09c65b3879b14f909a62d6807e84a31eec8d8825101fe0b2a047c2bf057a023a077d2771391032e397807b012a107c014849701de032a054c45900fd009e01380a880130024637412d801204b2120c0091249042e004810a8463002463a421980124bc2109c00923a5082600483fc83f3002458241d580122ec20e2c0091469070e0048922834f00241424197801226020c6c00912d506160049342830700249a4417d801229ba0b6c009111905760048bc282b30024610414b801226f2095c0091581045e0048c5e820f002463f40e38012309205ec009165d02b60048c48813300245be408f80122b52039c009188901be004910080ab041c9074049801231e201fc009165500ae0048abc80330824632400980aa0064004803f005601242ff93cd18e202645b740558092002401585ff279a31c45b7871d176d006601580490032319c0ac4019805601246328019015a00b444e8fe10ee10066004802b005a01245668155162a156c8814017841a2cb2004c05500320acc0fe803f0012005c1a981f8803300ac01f80190bfe15b402a8009005a01bc0fe808f03f20d4472140198532086439e801880df17fc01980558012168c01f80b904d100fe01f802b001200b402490db00aa01cc0378adf162a2c7405e855b1f6a1dc43bd916b159a1b0437581d4817b00ac0168049113a2c52039c009007e168c0248073003a052c02a802b0bfe4f3405e85cf12aa2c0c15a81c302fe2bda02ac049007e01cc00e805500de00ac01680e302fe170c0f693cf1919038e024803f00e6007402a806f0bfe00ac00485a302d203b40168213038626b44d1855b041a12ac2b68e32808f1ab475b8046807f00ac016804903fa00fc05681f1022e038c2ad8b15135a30cc03781bf0385045e02485ff0236443c1728dc681c700b405681f1007e07f401580490bfe15b401989b1186e038c66381bf15d225b2056c049155d00fe0fe803f0b8502061548ae280570204015808e810302b4024807300120dbc2d0850700f200ac2ff85fd07561ee42da811708ca02040194117809201cc368817d015a00242d0802b0bfa012403983ab0f7216a46388aed1679036e283807901620304120836a815b0024015850707ea36bc39684cb0bfa063201cc30f05622e5c4448165061100ae0048039047a141c4e9830f0b46012403985fd075602b406d82c7005622ec7f6811705ba080208bc009002e0232056c0090a3200e60248073075617f401c8009015a05fc368850718e2313c08b8c371d1212ac14c83d717bd045e5b78323163102b60048039002e012403985070bfe17f41d580ff01b602b45b493f70aa216a408b84d91e2231c208bc5070bfa036c1d58969094d040e2d18507046e4dd42da82a4815b141c14c82150b6a006a01cc04914f602b42d4810300720cb2056c5fd0012141c00d8299009201cc1d5854e811f17fc32580328013023c004812b015a00fe368803e815b0a2c02480ad022e05748e68c7082bb002402484d51361045e0248c36815b4c24047c10300120124636828b1efe1dc4056808f009226bc0248c350d82211456293d6815b0024024807305163dfc3b88b19009226c4360940d030a1b4460840999efe1dc436a86c12206003c4cd4009801206f40248073001231b404c864b0da2065a04cc04918d20124039828b02063dfc3bb8751001200b42ff90b109fe02b42828b6f18ca06e408b80991111045e0b0806310d64d6414194110bc6161c10a93f68207012463840ad80922c6419182c5107609cc632408f803a00fa046c5a304e205b413b40498092071408b404982ba040c024811711d20574046890315fa308c5ca860306421dec37580ad26722d3a024c08f022e23a42d180b904d2060c140815d1516040c0ae8ba300921dc43b7877b0daa3a0c3758337054e311c047811711d2168c2f68231229a461c26c81a685032d6c0c1c59b06ea134c0c184828297052c116427d8b4a10b43af8428815742f4055411782ba045a081c5610205084e50f8acf0bda30cc44e855b10761ddc3b78c8d16ae1d4436588f30a0a3c541098512848f00fc1234273a51a2ca47e4426982c208f43fe941103722634444426382d203a2130c1091531092647683df00fd044608886fa845307d42ab820d0451003e7bc8f7d03da003a017c02f049100ae017802a84bb00bc660425b805e0a1a12cc02f0f0d0956017849884a300bc288424f805e14fa112c02f1ee1)) (q (ReplayFast.packedGroup 6 0x96142803f04264cfa00dc00d020e006c004807b0296012430a8595001601cc2c0802c80370c3c2d1823d2076075c7ba400d804a168c03d802700360034118824305fe1de4263401b80ce009c84e807b004a08f42d180b9061e006c7ff8f8900861cbc18088570052059c832401b80ce009c54b831b00f60094031823d00120a1406982670bc615fc00d81c50b52052c73980ad017a24a40714067804e42740128ffd1331009e03d80250f4a39342c18067133203744cc830f004e0ada033c23d061e0c242d180b900ce059411e8e4d0f4a113c18785a300ee3ac41fa8f8880cf08f456b80750f49018e11e85a30172019c2f1859100d2018c03ac08707f6215a034c2c71b264b0c100406380c603ba033c23d0b460c3c0b7903b1bca02c480a82a31f1226642c7806387e6032a012c17d00f60a140ae8107273200fa011c4df0f0a1312010c1bf003e01ec005811b034217f4152863f02fe05a417281c1036200841d58d3301ee018c71d87da80430e3c1238ddc803f005401f800b04260a140e180db267d007615e85f512ad002e00f801d1622007c03382e5003e0094011801d00ce090400580210012124c1b48495022e01d477c80d7009220fc1994067892a008400e87bb217a007c0118571001600245f881df03ba076c9ce8143062a0da497080750b4a01242c680b304d100960118021003e125408781a10bfa064a011c1fd0043008c010800b02d200940df863f0d4a02aa012c01f0042002c142806908ae007410485a5004a09040cb803f020e019c15e861500fa3c5c21683f502f901d61428a0e804b007c00e80690412115c01085a500ea002c14281690012124c04684948043008c00f8009003a009401580791e3e124c1428369071a00840c14079803e00ac004808306d2125c07d8078810700ac091803e80f3007c120801d00d200247fa915d0cfe021409a4025837e15c40414023803e002400e905f016e3c7c1428a0f0092030c0e18021092a03ec011861520d204aa011c2850012188476c86c921a6042a010c01f1e3e01a422b801d0412124c01085a1092a4f840128075130e03cc03c80228187007c07e8169021e190435240b7816e002c08781c6816f007c173905f001200740618285141e012405b849327c2091408c856b17d603c410840b7803e00240cb80b68187007c0e1905f0012005410c8913013102de10c8dc6811b3ae41b480c3050501a603480b7003a124c20b8ebd098901a605b801d08d60c1400f80fd09260da424a80fb003a0e4c046800901d23c7c00a8233055601a411840e9850a41f448e812a81871694240823b130e09dc20f859080f3168442b80790f42410414e4023850a00245078023009102de00f80b7054200b205bc01d003e0472055c01d20ad023600f81c480cf00fc08b81010295007624a80671192043408a83ab003a154405a8b690395007600e801f024e002403390eb003e007424a88c9021a045414285fd0da2075424990b106d20e0c0b181a71db1019e00f801d0da2075411880090ada4f34280801f0012049c0fe80830a36331c78f8745050a1c6200fc4950bf60234886812d009a4f8416f80670eea064c2b785370a82007c00582b303d1023605b8169021a045478f812d0bf6013406180ab011a4a4480490ad0c4a064c24980e90996223c1a3819881d32f4c0b485fb204a09740b1802114e1023602680b7018602ac08681151e3e17ec1d68137094602344b28163092502362fd804d016e030c05583ad17e2043408a8bd302d204b40c98121011a132c92c84930b4a0d1c13b40c3822a3c7c09685fb018600849a290090695030e09685fb200e0d2a05bc02d016e05143ae40b781f6030c0268f1f01d202dc0a281fd009a1dd4704855112ea32a424940e992161e6c0a9919927a607fc6b888008187013415940b783fa045409685fb009a02dc09c814700ca12943ba909d074a37ac52d40b783fa043409685fb02c2348c0618125028202dc07986bc818704b42fd8d1b17a204ec30584a3094a114408984931e3e04b402680c3082e108c07484cb05f20c620b0c1fd02c205145e84161822a3c7c09685fb02d604940a080b717e20a241d690091c2601ac6a9412d8bf604b40b08f3d0e9e04ec22d84a482c3124c00e85fb03fa01341598161285e1dd40b583d903d1058600e85fb025a07f402682b30c1604ec0a38fc902d60cfa096c5fb009a443424983cb284104762b88e1a81b718540834033807e267c0164015806606d403d8015279a15b4041c2e5025900560b0807b01061c0400a823f01b60dbc08e408385ca01ec0d58233010623141c9408380f605840fe81270106385a0d5d3cd0ada04b20b0c1bd0065057e03d802a802b005410780b9047d04760d58bb4806700cc03dc161098e01ec0de801502be06ec08e415f86220c2411a880f09c2131a08ec07b037a04740e287ad09c2097c0f58106823b078c03dc31100f616940f2864106a60b8c15d407b82c206e403d816106220054320815f03f20c24183823504ca0b240c484cb098e4d1c22680131196002c08e41f9801201ec0fc8161020e07ac17e828683d70c6c024816106220c2c2f085e30996131c1f39259056a32fc2bb829f0a9e08c203dc161062208f43ce825b061201ec1fc81eb0c810b1629682308373018c0dc82bf855a) (ReplayFast.packedGroup 6 0xe4001820d003e2c3a023c4d909da00341e780b6807300b40858c6502160a9c00b807303ea19245904017805a00e4023810b0202031403080b102d218940288003002e31da028cfb1201d011e016813b0016311c63881f50192385c02a8e50807300e4056806f012a014404d800b0c4e189409b80471aa500e663b802d0272087405886270c4a006c01c413b8016007c09b4139802e000a01cc1fd02a600e2085c06f0159011e72086ad008e385c13c86390079036606c8eb70d5a042a09bcc61040a311a09acd53010a3532096c2c1015230b2095cd3d00190496092813d0491049604c84a480b3353c02c8d4c81bb1a6c06e411d845a0472032c0650491000607282d5000101ae0358d4e824707f40f4412192a600b208eca7d01e903a610280c78ee600b2040c07b010239b473180c7040a03a2040c07b1ab2031c06480d2802b0054040411b802a30ba031c01500c5046600a815a8177005405d4117802a42fa08ac01502e100267f3800880af005402b410f802a0732086c0152029042e00a8836818b00540624107802a3e2a082c0151155040600a8f9c81ff005450640fd802a15fa07dc015048503de00a895e81e7005446a40f1802a10fa077c015140103b600a91a481d700545a440e9802a25c2073c0151ed9038e00a8d1881bb00543a940db802a25da06bc015035d035600a832881a7005453d40cb802a242a063c0151515030e00a93b6817b005434f40b9a2d2002205bd1ff001102ce9108008816342b400440ad9d860022055c0150ed902763068008813718ec00440998bf6002204ac5f90011023e00a8ba2811b00545ca4087802a24fa041c015130501ee00a832a80f300540e44077802a2eda03ac015178101ce00a8bbc80df15a40044067802a2b8a030c0150565017e00a82de80a3183c0044049802a29da022c0151759010e00a8bc4807f1d3c004403d802a25d201bc62d086100a69d480088033002431d897b09f900360148e15005a00340fa8c70801b00b40148e1503ea002400a802d00ce00d42b480291c2a00dc72e801903e22edc55789a5007a38fc7ff821f001a000c18f93531c9100f60048067006a00a470a81f1155e168c2b48c65194e011458c4037801200540168067006a15a40148e15276e38fc10f93af000500d63ba80088053002401a8e5b005247fc03380351cb60f4c6a840298012019c85686251cb217ec00580290092130c01b83cb0936095472784290402064c0218d871bc2340c478403780ce0b7407f8200806b24ec004402980121dd400a80291c2a00d4159890b1c7e18e44244035801200a4033942f006a38e410e8003005a005470a821f1aa223dc71f4035802a09340148e1500ce00f46fd81d3005a00d40018051043e354471f805f07b20f4c68980611c9e394c14a803706ae392408286a9045d00d60048067285e00d40b480ec806b00240148e1500ce50bc2d185b71cba07d400c40299aa2005403390bd23621eec01f802903b2000c02881db1c72073c0fe81a3049a00f46fd805f07b20f4c7278e5306ae018401a81050d5208bc4c24035806a3aec6f0406181d6039c6f880611bc100fe033803d00ba354201ec02d00de00fc187807303ea385477f8201007a3542039c049122901be00a80490cc62612033c009002a019c2fc860f0c4a189c6a886ad008e23ec004801500ce35442fc860f0c4a189c0238e150d5a288c72c82b30f36095c102800b1531011e02381fc80cf0d2c0044055801621da026c42702e500fe01f80499aa23aec7c68de11be204cc72c403f802a07344bf4039802a07440f04033802a07f40a981d105663472015c01503fa054c0e882b31969009e013802b0459009e0138c368057002400a86c2804f311c00a8ba3160e20049cc84d9180646548308c40804b00540e34021819209aa00fc75d001100560268008802702a4552400f8bea0af4190814f0442255a006c02d03ea2dba004c00b020e002400f803f001a08b401c86150c421b2400a816d002607b410992268013026403980090296186401c8c7c8013026430c800d045a009401c86210d921b74007800d001202641168039043229f2006c00d037a0a1400680730042026401c81bf00aa0902012c027001a0934039815909a600e40838615004a057c04c80550091009601c8024804f01cc0ac84d30072041c30a8033005500360138067050a00e4109920f0019009e0338213050a00e4907802680d30fd42164067802a01cc0c2808f00ce057406a802a80cf05740c2809900720a040ac84d30c323b7a01cc039038901260da82408073041c01f85f5005a070c00485950092470c36286bf0d423a0c83084d928ae18cc11482c5013100360068098804f007c04c401b938207647d540138026059405780c1057d004e006807b061e004c05882af046a3ffc7db826f030601bc8178db7092e0092009c07b001a006c2f085e30026019c01c8125004e01a403c807480d3178c2f082b1044601d4013c00900920a141f38fa524b2153c0c69110802701dc009801b00f601a403c80c701360fdc013826e80f33ffc024800900f20344137407980f60a141158303057101de00682b1172e0fdc03ac2ad098901a600d800d00ce0fc426584c50606425c1564067814a1694164830f10ae027404a8b9704ee0fb4013c3030995))) (q (q (ReplayFast.packedGroup 6 0x39409481131acd0046001800d000a01bc2e48007071e3592006c00500de008c003c003000a002c003800d0022007c76e84fd09b201bc2e4801b004e01bc2a8803300b2006401e80128037169407b80b2803303240d686c50d8e1d14390851d0a42174430f848f00aa2e1c041938b137d00460018007001a002c00f800500de172401280ab01c6051406a8011004e01bc04a8019040a356c67f810901ad00662d2822d16ce269c9cb81090d8e1a3c00d817707ea01f4218887724d2092a006c0030016001476e800d014a0046002822d00de15440088027128e00b41308021155d0046001800500de1724019822d00de154430a8027005a0284009803d01923452006c003000a01bc005801f0b923b742a884fd014a00cc26c8059001a0042009c1fd00c23472006c615005a009c00680c90b3a14843a487450d92004c8e189588027135438c401180063b7427e84d90aa2004401384d5005a0984010800c802324f400c8086800f000c02f8003000a3b74003804d001601bc0bc8369003e17240db822d0aa200cc30a802d0142004476c80128023164c0349308800f000c02f8003000a01bc2e4801f049214dc0178edd02f2002c04a81450022451c003911b014e10aa003c003028a007c00380370311001e00180051dba007c0db81e5001605e403780110b9209240c38173044a164c116854100c201bc5bd827101d2001a00fc00b003d008e7768c11058230da00fc00301be00140378edd003e11140118be304c5008e00180051bd201bc2e4802303fa049c68e4023803e00e40fe8003000a01bc6f48445240a15042e4803b021e04fc011403b8076031a00fc00500de3af49094007811e00e49874005812a0274313809b00a2001405580e701c6007c0038999047a495440e40078006025404e809b006a014400b800b003e001407180e70156189c31280f1027e05242de82170a8e046428580d101be09e40f691b1034a0f942d891a71d8e1364013800718c218544b689a6800f01041028006808308b44db8070803f000c00f8005006a01ec04a809d013602ac0a48051002e048200fc003012a027404d8005006a02ac0a2814900a2041406b80171a02042424a8026800b000c0288095013a189c312803501e2051409f8149013606cc0d4804f054e03141a281071f5e0a4400282970206178c284850b0a922b5c1168079029a05ec02b81ed0402012c00f80d3008201fc0408ad3273202ea040cac50c9203ca03fca7d06462b12020cb7f0f3e29f200fcad7012a027404d86270c4a1d941d5801f008203d404040798312024407c404f812a02740288017000600d40a28051012a0274313862501e204fc027817b012203e404b81a9036601e42a592590995013e01a81a9012a027431381b300a218940788275053201e42298509000600d404a809d0c4e01443128275053209e402781a901e2052404d8201009601fc13983e10a92062c5bb407f800600d409f8fc90006025404e86270c4a014413c804f006a08040258275053203c40d981a900f207b40a4809b008210bc8d383af119608d408e808080f3025428383d480a3025404e805100f23f2404d80250c4e037201cc08f00722a6203cc003027e3f24028c095013a026c0289205031611242228cb280a3000c03085c900f2014401640799a8a350c03f8d4680e31f2c790406b80de14ec0ba824880c7019c01681f500c64e2c5694063958a01ac4ac80670b261854031830f047a1cbc58389c10a2e0a9c19d406b80ce079c28c8ad280cb166c1ba8615063901560648359005a0154136405982aa200406540558aa20a2c04a80b880a307f401e80a104b2349a023c0390142053c52d4039855200b201ac05f0005007e070904b08e1006e214819104f9005e31386250532006c1498f430235004671b81fc801b00f458c913500ed000e05886250c4e000c00682990022006c0628fb109b900460018299006a007c0058061002200e400b8205008e150c028807115490146356805100d604aa023ca6105b2080c02c40178006018414c80171b863d448c040178092000c04c801714b60c840c08e4a8073002c54c800b011e000c10380350aa200b41138b068023000c04c810b02d5003605780c1000600d400f800b043608540378541002249a424880648007000c06080af032a0afa001c035003e003400183db07a60f6409280bc800700d42a8801f001608b400b802d0006185482e801380ee4e6458c4003801a00e40168bd10006004c05886250c4e03c4085809913c2011c8d8809721f6013c0498237046a0942023c10b0162189c312801f01c6039c03c881d009e080404489e0802700e4091400d808e004c09a800d003e02fc028c0591aa5004e0238039016218943568013119e2b92009c1fd0016007c0588625006a234c00680510152004c0968045005a0aa471e4051803e02c4312803511a600343568949005a21d409780851c21011e01a896f001600e443b81e8807302c400f800b007203fc0068047026a21dc1c7806101da007c0554047818a036201cc0350aa2007c005822d002e185401c802d00060834023905d1631011e01680390006083403380510072005c2f98055054e00d400b82eb063e3e447a48e4b0dc2011c32a4055805a00e4001820d0216030c030810d158a39345694051805a) (ReplayFast.packedGroup 5 0x547f8400f8012001c01f8017099a004c01686150bea00648e186c50d7e1b243508e83164e1884114808d01e601cc2838aed20e22482004c1fd0005001e00181ed00262c640a780768007002c007801d000602d40098615005a096400f8009117608b40038017004e019c02480eb133d009e01680130c2a07bc00c8a5a803f00b42ab801305360064039400f805a000c0098b19001e01da00ec01f00ee002c00f800300261854016801d00ce470c12c85570d923c3403988bb045a2c9c326808d01b603f4075401f8006004c1908015851e0052003c03501460eac02e83e124ae346c1c480ee800700a40018b190016000c0168007045a004c30a905d01162fec0768a5a8007007c0098035005a000c192401f801600b4003822d0026185403b905d01d603b400f4007805a00d400080ab01c6001c5d9400389b2026400184a28027004c01586190c36172c596802d18e231ec5bf81f5238609ec3628c770e8a03ec28d8b6907560962009c00b188e002c014822d165a0af401a802d008631c444991c303ea033c36386c121062afc34786e30f3e11dc01389bf012e218c5bf81150026266422782971195009e005822d23ea042419c8177054e007403e8998804b002c623401d803a0bd4806402380522c3a010c2590041007e046859b00ed007605d8066803307d40a7401580022c82006c00d163216ac5928067005a00642d481f500362b4c0098a5b00c207f400a811f03e5004e4d285a3061e08f40098e4c803707d44ae86e517f6018c02340198a4600642b785ab001a00642a883cf07962c9458c861500162c1c2868f0315f90066016801b0aae006200dc00d16310066014800b005a003430a822d05b62c3c52d825320ba018c57e4013868a2702006c19b001900466c59286801b00340098011057a16ac2f986150b52002c047807500320b5c4da8aed0d9a22640464019863601d40248e4d0175004e00882bd0c2a4a242ce81f70d8a1afc78687450d96067c1bf908f06d214a4780864d08fa124c0474011805a083403b800d86420072001c13f0005001e0a48002800b3b7400140018016000c003801f000a01bc2e48523071e01ac12485410a6e003469880011a8201847598117018a20ac148824d020649646ab8d3b0aea054416a802f1a190006001800d000a01bc2e4801f000e0e3c124827f1ac60334016821f1a42006467e80011aae0ebc00940018006001403785c9000e0e3c00f800d1ac601ac6b5843900220924127806d1a1a063c0998000803308e400140138006001403785c9000e0e3c00f800d1ac601ac6b58439049246c402f8fe302620514686809f19fa)) (q (ReplayFast.packedGroup 3 0xb42ab8009160d00360128005801a04240088959005a155c0088003000a019c596801b0c2a143456981fb15f90036016801103ea055c009855703ea1534280861b00b60084169836d06ee1afc59685f3001a0b0c23a85d6802707d4018400d8f261d3400686330a6214cc21e8053041604441464011805a14042ab81f50022067410681f50aae0af423f940e801300341068008801f15bc00140098642486c36787950ba61d0a003c06f0007002c003802d0026000c0478019160d000e0018023000e00b4009801900520112001c00f099a001c00181ed002600240328afc8013002426680130006001c0f6861500c6) (q (ReplayFast.packedGroup 1 0x140168c6500322c82004c00318ed0006000800e800b000c00080728007001403b800b000a000c2a8802d00122c62005cc71000b002c002808f001a) (ReplayFast.packedGroup 0 0x400380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28871 : (runProg 6 (evenMask 217) (s28871,get4 s28871 0) p28871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h109 h110 h114 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28871 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4330 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5120 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1925,(R (R Z5714 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7491 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4710 u56 56) u120 120),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,(R Z5954 u4 4),Z2147,Z2147⟩,Z3441⟩,⟨⟨(R u26 Z452 26),(R Z4862 u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1487,(R Z5466 u91 91),Z1487,Z1487⟩,⟨(R u57 Z2509 57),(R Z6746 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z684,Z4987,Z684,Z684⟩,⟨Z1738,(R Z5586 u127 127),Z1738,Z1738⟩,⟨Z2755,Z6887,Z2755,Z2755⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4427,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R Z5152 u84 84),Z974,Z974⟩,⟨Z1960,(R (R Z5750 u56 56) u120 120),Z1960,Z1960⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7588 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4762 u84 84) u114 114),Z298,Z298⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6022 u4 4),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3512⟩,⟨⟨(R Z492 u90 90),Z4899,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1560,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1560,Z1560⟩,⟨(R Z2586 u58 58),(R Z6798 u4 4),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R Z5020 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u43 43),Z5613,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2806 126),Z6920,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5186 u84 84) u127 127),Z1064,Z1064⟩,⟨(R u7 Z1997 7),(R (R Z5783 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7693 u28 28) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5312 u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2267 u43 43),Z6382,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3564⟩,⟨⟨Z580,Z4926,Z580,Z580⟩,⟨Z1637,(R (R Z5529 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2649,(R Z6831 u4 4),Z2649,Z2649⟩,Z3776⟩,⟨⟨(R u80 Z804 80),(R Z5056 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1829,(R (R Z5647 u56 56) u120 120),Z1829,Z1829⟩,⟨(R Z2877 u127 127),(R Z6996 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4082⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4651 u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,Z5222,Z1105,Z1105⟩,⟨Z2057,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2057,Z2057⟩,⟨Z3382,(R Z7768 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R Z4837 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5438 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2429 109),(R Z6563 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3614⟩,⟨⟨(R u109 Z635 109),Z4967,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1692 65),(R Z5566 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R Z6857 u4 4),Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R (R Z5095 u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u108 108),(R Z5692 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z919,(R (R (R Z5124 u56 56) u84 84) u120 120),Z919,Z919⟩,⟨Z1937,Z5734,Z1937,Z1937⟩,⟨Z3106,(R Z7512 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z286,(R (R Z4722 u56 56) u120 120),Z286,Z286⟩,⟨(R u7 Z1145 7),(R Z5262 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u58 58),(R Z5974 u4 4),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3451⟩,⟨⟨(R u26 Z459 26),Z4866,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1497 u125 125),(R (R Z5472 u91 91) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2547 121),(R (R Z6754 u4 4) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R Z703 u110 110),(R Z4996 u114 114),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1751,(R (R Z5595 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2764,(R Z6891 u28 28),Z2764,Z2764⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4448 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5156 u84 84) u127 127),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z1971 u110 110),Z5769,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7592 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4774,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5297 u127 127),Z1193,Z1193⟩,⟨Z2253,(R Z6062 u28 28),Z2253,Z2253⟩,Z3521⟩,⟨⟨(R Z519 u43 43),(R Z4904 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1600 u91 91),(R (R Z5505 u91 91) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2620,(R Z6805 u4 4),Z2620,Z2620⟩,Z3729⟩,⟨⟨(R u80 Z785 80),Z5040,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u107 Z1796 107),(R Z5632 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2825,Z6930,Z2825,Z2825⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4566 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1073,Z1073⟩,⟨(R u71 Z2013 71),(R Z5788 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,(R Z7736 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),Z4816,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5421 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6410 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u80 Z589 80),Z4935,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1642 80),(R Z5536 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2662,(R Z6838 u4 4),Z2662,Z2662⟩,Z3783⟩,⟨⟨(R u80 Z808 80),(R Z5063 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R u57 Z2941 57),Z7087,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4671 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1118,(R (R Z5232 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2074,(R (R (R Z5857 u56 56) u114 114) u120 120),Z2074,Z2074⟩,⟨Z3412,(R Z7799 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z396 1),Z4845,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5447 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,(R Z6694 u108 108),Z2454,Z2454⟩,Z3618⟩,⟨⟨Z646,(R Z4973 u114 114),Z646,Z646⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2700,(R Z6861 u4 4),Z2700,Z2700⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R (R Z5100 u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),(R (R Z5697 u114 114) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z5135 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨Z1948,(R (R (R Z5740 u56 56) u114 114) u120 120),Z1948,Z1948⟩,⟨(R Z3121 u108 108),(R Z7523 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z290,(R (R (R Z4727 u56 56) u120 120) u127 127),Z290,Z290⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u58 58),(R (R Z5990 u4 4) u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3458⟩,⟨⟨Z477,Z4887,Z477,Z477⟩,⟨(R u126 Z1536 126),(R Z5492 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2556 u114 114),(R Z6766 u4 4),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3689⟩,⟨⟨(R u7 Z723 7),Z5005,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5602 u114 114),Z1760,Z1760⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4494,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1046,Z1046⟩,⟨(R Z1976 u110 110),(R Z5773 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z321 71),Z4782,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5301 u114 114),Z1222,Z1222⟩,⟨Z2257,Z6162,Z2257,Z2257⟩,Z3528⟩,⟨⟨Z546,(R Z4911 u84 84),Z546,Z546⟩,⟨(R (R Z1604 u91 91) u127 127),Z5510,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2634,(R Z6810 u4 4),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1814,(R Z5637 u127 127),Z1814,Z1814⟩,⟨(R Z2850 u56 56),(R Z6961 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5212 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5841 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R (R Z7744 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4823 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5427 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2364 62),(R Z6534 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3579⟩,⟨⟨Z620,(R Z4956 u91 91),Z620,Z620⟩,⟨(R u80 Z1651 80),Z5540,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2666,(R (R Z6843 u4 4) u28 28),Z2666,Z2666⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,Z5665,Z1851,Z1851⟩,⟨(R u57 Z2945 57),Z7099,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z5240,Z1124,Z1124⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3420,(R Z7813 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z421 65),Z4849,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R (R Z5453 u91 91) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6732 u4 4),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4977,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1724,(R Z5575 u114 114),Z1724,Z1724⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6867 u4 4),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3859⟩,⟨⟨(R u26 Z875 26),(R Z5105 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u109 Z1902 109),(R Z5704 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3022 57),(R Z7252 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4411 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1953,(R (R Z5744 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z294,(R Z4745 u114 114),Z294,Z294⟩,⟨(R u71 Z1167 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z6006 u4 4),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3500⟩,⟨⟨(R Z487 u90 90),(R (R Z4893 u114 114) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1547 u90 90),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2581 u58 58),(R (R Z6775 u4 4) u108 108),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3706⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5014,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1764 u114 114),(R Z5607 u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2781 62),Z6899,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4510 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z5777 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3235 u64 64),(R Z7647 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4803 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5307 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2261,(R Z6363 u28 28),Z2261,Z2261⟩,Z3534⟩,⟨⟨Z574,(R (R (R Z4918 u56 56) u84 84) u120 120),Z574,Z574⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5516,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z6817 u4 4),Z2643,Z2643⟩,Z3760⟩,⟨⟨(R u80 Z798 80),(R (R Z5051 u56 56) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1821,(R Z5641 u114 114),Z1821,Z1821⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6982 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4579 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5218 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,(R (R Z5847 u56 56) u120 120),Z2041,Z2041⟩,⟨Z3373,(R (R Z7759 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),Z4831,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5432 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,Z3594⟩,⟨⟨Z628,(R (R (R Z4963 u56 56) u91 91) u120 120),Z628,Z628⟩,⟨(R u1 Z1666 1),Z5547,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,(R Z6851 u4 4),Z2674,Z2674⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R (R Z5089 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,(R Z5671 u127 127),Z1860,Z1860⟩,⟨(R u121 Z2949 121),Z7123,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4698 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨Z2136,(R (R Z5869 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3427,(R Z7844 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4856 u56 56) u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1479,(R Z5459 u91 91),Z1479,Z1479⟩,⟨(R u80 Z2490 80),(R (R Z6738 u4 4) u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3642⟩,⟨⟨(R u80 Z679 80),Z4981,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1734,(R (R Z5581 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2741,(R (R Z6879 u4 4) u108 108),Z2741,Z2741⟩,Z3863⟩,⟨⟨Z887,(R (R (R Z5112 u56 56) u84 84) u120 120),Z887,Z887⟩,⟨(R u109 Z1911 109),Z5710,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z3046 121),Z7338,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4319 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4346 u91 91) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5121 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7502 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4711 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,(R Z5958 u4 4),Z2149,Z2149⟩,Z3443⟩,⟨⟨Z453,Z4863,Z453,Z453⟩,⟨Z1490,(R (R Z5467 u91 91) u114 114),Z1490,Z1490⟩,⟨(R u57 Z2512 57),(R Z6748 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R u80 Z689 80),(R (R Z4988 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1740,Z5588,Z1740,Z1740⟩,⟨Z2757,Z6888,Z2757,Z2757⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4430,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R Z5153 u84 84),Z977,Z977⟩,⟨Z1962,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1962,Z1962⟩,⟨(R u126 Z3200 126),(R Z7589 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4764 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),Z5294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6026 u4 4),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3515⟩,⟨⟨Z493,(R Z4900 u127 127),Z493,Z493⟩,⟨Z1566,(R (R Z5502 u91 91) u127 127),Z1566,Z1566⟩,⟨Z2613,(R Z6801 u4 4),Z2613,Z2613⟩,Z3715⟩,⟨⟨(R u71 Z748 71),(R Z5036 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R (R Z5614 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2807 126),Z6923,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4543 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R Z5785 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7695 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4812 u91 91) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5418 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u109 Z2336 109),(R Z6386 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3566⟩,⟨⟨(R u80 Z583 80),(R Z4931 u114 114),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u80 Z1638 80),(R Z5531 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2658,(R Z6834 u4 4),Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u80 Z805 80),(R (R Z5058 u84 84) u91 91),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1830,(R (R Z5650 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u57 Z2938 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4084⟩⟩,⟨⟨⟨Z189,(R (R Z4662 u56 56) u120 120),Z189,Z189⟩,⟨Z1108,Z5225,Z1108,Z1108⟩,⟨Z2061,(R Z5852 u127 127),Z2061,Z2061⟩,⟨Z3384,Z7771,Z3384,Z3384⟩⟩,⟨⟨Z387,Z4839,Z387,Z387⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2432 107),Z6622,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3615⟩,⟨⟨(R u109 Z638 109),Z4968,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1695 65),Z5567,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2682,(R Z6858 u4 4),Z2682,Z2682⟩,Z3824⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u108 108),(R Z5693 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2962 121),Z7146,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z5126 u84 84) u127 127),Z921,Z921⟩,⟨Z1939,(R (R Z5735 u56 56) u120 120),Z1939,Z1939⟩,⟨Z3115,Z7515,Z3115,Z3115⟩⟩,⟨⟨Z287,(R (R Z4723 u56 56) u120 120),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u58 58),(R Z5978 u4 4),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3452⟩,⟨⟨Z462,(R Z4867 u127 127),Z462,Z462⟩,⟨(R Z1498 u125 125),(R (R Z5488 u91 91) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2548 121),(R Z6755 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u7 Z716 7),(R (R Z4999 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R Z2766 u125 125),Z6892,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R (R Z4458 u56 56) u120 120),Z35,Z35⟩,⟨Z1023,(R (R Z5172 u84 84) u114 114),Z1023,Z1023⟩,⟨(R Z1972 u110 110),Z5770,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3206 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4777,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5298 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z6079,Z2254,Z2254⟩,Z3522⟩,⟨⟨(R u107 Z523 107),(R (R Z4906 u84 84) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2621,(R Z6807 u4 4),Z2621,Z2621⟩,Z3732⟩,⟨⟨(R u80 Z787 80),(R Z5041 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u107 Z1799 107),Z5634,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2836,Z6931,Z2836,Z2836⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4567 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,(R Z5208 u91 91),Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R Z5838 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R (R Z7737 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),Z4819,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5424 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6411 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R Z596 u108 108),(R Z4952 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u80 Z1644 80),Z5537,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2663,(R (R Z6839 u4 4) u28 28),Z2663,Z2663⟩,Z3784⟩,⟨⟨(R u80 Z809 80),(R Z5066 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1847,Z5656,Z1847,Z1847⟩,⟨(R u57 Z2942 57),Z7090,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4114⟩⟩,⟨⟨⟨Z194,(R Z4674 u114 114),Z194,Z194⟩,⟨Z1119,(R Z5234 u127 127),Z1119,Z1119⟩,⟨(R Z2077 u120 120),(R Z5858 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3413,Z7801,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4846 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5448 u91 91) u114 114),Z1447,Z1447⟩,⟨Z2455,(R Z6713 u4 4),Z2455,Z2455⟩,Z3619⟩,⟨⟨Z652,Z4974,Z652,Z652⟩,⟨Z1715,(R Z5571 u127 127),Z1715,Z1715⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6862 u4 4),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3835⟩,⟨⟨Z859,(R (R (R Z5101 u84 84) u91 91) u127 127),Z859,Z859⟩,⟨Z1894,(R (R Z5699 u56 56) u120 120),Z1894,Z1894⟩,⟨Z3018,(R Z7205 u28 28),Z3018,Z3018⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4379,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5138 u84 84),Z943,Z943⟩,⟨Z1949,(R Z5741 u114 114),Z1949,Z1949⟩,⟨(R Z3123 u108 108),(R Z7524 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z291,(R (R (R Z4728 u56 56) u120 120) u127 127),Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5271 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z5994 u4 4),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3488⟩,⟨⟨Z479,(R Z4890 u114 114),Z479,Z479⟩,⟨(R u126 Z1541 126),(R (R Z5493 u91 91) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2573,(R Z6767 u4 4),Z2573,Z2573⟩,Z3690⟩,⟨⟨(R u7 Z725 7),(R Z5006 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u114 114),Z5603,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2772,Z6896,Z2772,Z2772⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4502 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R Z5177 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5774 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3232 u64 64),(R Z7628 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4783 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5302 u114 114) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2258,(R Z6194 u28 28),Z2258,Z2258⟩,Z3530⟩,⟨⟨Z550,(R Z4914 u84 84),Z550,Z550⟩,⟨(R (R Z1605 u91 91) u127 127),Z5511,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2635,(R Z6813 u4 4),Z2635,Z2635⟩,Z3757⟩,⟨⟨(R u80 Z795 80),(R Z5045 u114 114),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1818,(R Z5638 u114 114),Z1818,Z1818⟩,⟨Z2863,(R Z6972 u28 28),Z2863,Z2863⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z5215 u91 91),Z1080,Z1080⟩,⟨(R u71 Z2022 71),(R (R Z5842 u114 114) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z7749 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z363 71),(R Z4825 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2365 62),(R Z6535 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨(R Z621 u45 45),(R Z4959 u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u80 Z1652 80),(R Z5541 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2668,(R (R (R Z6844 u4 4) u28 28) u108 108),Z2668,Z2668⟩,Z3800⟩,⟨⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,(R Z5666 u114 114),Z1854,Z1854⟩,⟨(R u57 Z2946 57),Z7102,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5241 u114 114),Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3422,(R Z7823 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R Z4853 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R Z5454 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6734 u4 4),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3635⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4978 u127 127),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1726,(R (R Z5576 u114 114) u127 127),Z1726,Z1726⟩,⟨Z2719,(R (R Z6874 u4 4) u108 108),Z2719,Z2719⟩,Z3860⟩,⟨⟨Z877,(R Z5108 u84 84),Z877,Z877⟩,⟨Z1903,(R (R Z5705 u56 56) u120 120),Z1903,Z1903⟩,⟨(R u57 Z3029 57),Z7308,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5147 u84 84) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,(R Z5746 u127 127),Z1954,Z1954⟩,⟨(R u62 Z3181 62),Z7559,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z295,(R (R Z4748 u56 56) u120 120),Z295,Z295⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),(R Z6010 u4 4),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503⟩,⟨⟨(R Z489 u90 90),(R (R Z4895 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1553,(R (R Z5497 u91 91) u114 114),Z1553,Z1553⟩,⟨(R Z2582 u58 58),(R Z6793 u4 4),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3708⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5015 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u62 Z2789 62),Z6900,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R Z5181 u84 84) u114 114),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R (R Z5778 u114 114) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4806 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,⟨Z2262,Z6370,Z2262,Z2262⟩,Z3545⟩,⟨⟨Z575,(R (R Z4920 u84 84) u127 127),Z575,Z575⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6821 u4 4),Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u80 Z799 80),(R Z5053 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1823,(R (R Z5642 u114 114) u127 127),Z1823,Z1823⟩,⟨(R Z2874 u120 120),Z6990,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,Z5848,Z2052,Z2052⟩,⟨Z3375,(R Z7761 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4832 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z5433 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2423 u43 43) u45 45),(R (R Z6554 u28 28) u108 108),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3595⟩,⟨⟨(R u109 Z629 109),(R Z4964 u91 91),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1668 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2675,(R (R Z6852 u4 4) u108 108),Z2675,Z2675⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R (R Z5090 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,(R Z5687 u114 114),Z1863,Z1863⟩,⟨(R u121 Z2951 121),(R Z7124 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4699 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5246 u127 127),Z1129,Z1129⟩,⟨Z2140,(R (R (R Z5870 u56 56) u120 120) u127 127),Z2140,Z2140⟩,Z3428⟩,⟨⟨Z440,Z4857,Z440,Z440⟩,⟨Z1481,(R Z5460 u91 91),Z1481,Z1481⟩,⟨(R u80 Z2500 80),(R Z6739 u4 4),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3644⟩,⟨⟨(R u80 Z680 80),Z4984,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1735,(R Z5583 u127 127),Z1735,Z1735⟩,⟨Z2744,(R Z6883 u4 4),Z2744,Z2744⟩,Z3864⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5114 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u109 Z1914 109),(R Z5711 u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7357 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4347 u91 91) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5122 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1929,(R Z5716 u127 127),Z1929,Z1929⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7506,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,Z4714,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5962 u4 4),Z2151,Z2151⟩,Z3445⟩,⟨⟨(R u26 Z454 26),Z4864,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R Z1495 u125 125),(R Z5469 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2518 57),(R Z6752 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u80 Z690 80),Z4989,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1743,Z5591,Z1743,Z1743⟩,⟨Z2758,Z6889,Z2758,Z2758⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4431,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R (R (R Z5154 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1963,(R Z5752 u127 127),Z1963,Z1963⟩,⟨(R u126 Z3201 126),(R Z7590 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5295 u56 56) u120 120),Z1177,Z1177⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6046,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3517⟩,⟨⟨Z514,(R (R Z4901 u56 56) u120 120),Z514,Z514⟩,⟨Z1581,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1581,Z1581⟩,⟨Z2616,(R (R Z6802 u4 4) u108 108),Z2616,Z2616⟩,Z3725⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),Z5615,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2818 126),Z6925,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R (R Z5189 u84 84) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7733 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),Z4813,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5419 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6394,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u80 Z584 80),Z4933,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1640 80),Z5532,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2660,(R (R Z6835 u4 4) u108 108),Z2660,Z2660⟩,Z3780⟩,⟨⟨(R u80 Z806 80),(R Z5060 u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1832,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7003,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4095⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4663 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,(R Z5229 u114 114),Z1112,Z1112⟩,⟨Z2067,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2067,Z2067⟩,⟨Z3385,(R Z7772 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),Z4842,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5441 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6646,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3616⟩,⟨⟨(R u109 Z641 109),Z4969,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2686,(R (R Z6859 u4 4) u108 108),Z2686,Z2686⟩,Z3825⟩,⟨⟨(R u65 Z853 65),(R (R Z5097 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u108 108),(R (R (R Z5695 u56 56) u114 114) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),Z7147,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4362 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5131 u84 84),Z926,Z926⟩,⟨Z1940,(R Z5737 u127 127),Z1940,Z1940⟩,⟨(R Z3118 u108 108),Z7520,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z288,(R (R Z4724 u56 56) u120 120),Z288,Z288⟩,⟨(R u7 Z1148 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),(R Z5982 u4 4),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3454⟩,⟨⟨Z470,(R Z4883 u114 114),Z470,Z470⟩,⟨(R u126 Z1530 126),(R Z5489 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2550 121),(R Z6756 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩,⟨⟨(R u7 Z719 7),(R Z5001 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨(R Z2767 u125 125),Z6893,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4459 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5173 u84 84),Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R (R Z5771 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7594 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4778 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R Z5299 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,Z6114,Z2255,Z2255⟩,Z3525⟩,⟨⟨(R u107 Z526 107),(R Z4908 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2623,(R (R Z6808 u4 4) u28 28),Z2623,Z2623⟩,Z3754⟩,⟨⟨(R u80 Z788 80),(R Z5042 u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u107 Z1805 107),(R (R Z5635 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2848 u56 56),(R Z6949 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4030⟩⟩,⟨⟨⟨Z87,(R Z4568 u114 114),Z87,Z87⟩,⟨Z1076,(R Z5209 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5839 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,(R Z7742 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z344 7),(R Z4820 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5425 u91 91) u114 114),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),(R Z6494 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨Z599,(R Z4953 u91 91),Z599,Z599⟩,⟨(R u80 Z1646 80),Z5538,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2664,(R (R Z6840 u4 4) u28 28),Z2664,Z2664⟩,Z3786⟩,⟨⟨(R u80 Z810 80),(R (R Z5067 u84 84) u114 114),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1848,(R (R Z5660 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u57 Z2943 57),(R Z7091 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4676 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨(R Z2079 u120 120),(R (R Z5859 u114 114) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3415,(R Z7808 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),Z4847,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5450 u91 91),Z1461,Z1461⟩,⟨Z2459,(R Z6719 u4 4),Z2459,Z2459⟩,Z3620⟩,⟨⟨Z657,Z4975,Z657,Z657⟩,⟨Z1720,(R Z5573 u114 114),Z1720,Z1720⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6864 u4 4),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3854⟩,⟨⟨Z864,(R Z5102 u84 84),Z864,Z864⟩,⟨(R u109 Z1899 109),(R (R Z5702 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3019 57),(R Z7217 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4383,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5141 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1950,(R (R Z5742 u114 114) u127 127),Z1950,Z1950⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7526 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z292,(R Z4730 u127 127),Z292,Z292⟩,⟨(R u71 Z1163 71),Z5272,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z5998 u4 4),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3491⟩,⟨⟨Z481,(R (R (R Z4891 u56 56) u114 114) u120 120),Z481,Z481⟩,⟨(R u126 Z1542 126),(R (R Z5494 u91 91) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,(R Z6768 u4 4),Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1762 u114 114),(R (R Z5605 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 Z2777 62),(R Z6897 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4504 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5178 u84 84) u114 114),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z5775 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3233 u64 64),(R Z7633 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4799 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5304 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,Z6359,Z2259,Z2259⟩,Z3531⟩,⟨⟨(R (R (R Z572 u4 4) u16 16) u28 28),(R (R Z4915 u84 84) u114 114),(R (R (R Z572 u4 4) u16 16) u28 28),(R (R (R Z572 u4 4) u16 16) u28 28)⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2637,(R (R Z6814 u4 4) u108 108),Z2637,Z2637⟩,Z3758⟩,⟨⟨(R u80 Z796 80),(R (R Z5046 u114 114) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1819,(R Z5639 u114 114),Z1819,Z1819⟩,⟨Z2864,Z6976,Z2864,Z2864⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4576,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5216 u91 91) u114 114),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),Z4827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5429 u91 91),Z1358,Z1358⟩,⟨(R u62 Z2367 62),(R Z6538 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3591⟩,⟨⟨(R Z624 u45 45),(R (R Z4960 u91 91) u114 114),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1654,Z5544,Z1654,Z1654⟩,⟨Z2669,(R (R Z6846 u4 4) u28 28),Z2669,Z2669⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R (R Z5072 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,(R (R Z5669 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u57 Z2947 57),(R Z7103 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4686 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z5242,Z1126,Z1126⟩,⟨(R u57 Z2093 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3424,Z7825,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),Z4854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5457 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6735 u4 4),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3637⟩,⟨⟨(R Z677 u30 30),Z4979,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1729,(R (R Z5578 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2735,(R Z6876 u4 4),Z2735,Z2735⟩,Z3861⟩,⟨⟨(R u26 Z879 26),(R (R Z5109 u84 84) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u109 Z1905 109),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u57 Z3031 57),(R Z7322 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4418 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5150 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1956,(R (R Z5747 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u62 Z3182 62),(R Z7568 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z296,Z4749,Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5276 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),(R (R Z6014 u4 4) u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3505⟩,⟨⟨(R Z490 u90 90),(R Z4897 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1554,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1554,Z1554⟩,⟨(R Z2584 u58 58),(R Z6795 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3710⟩,⟨⟨(R u71 Z742 71),(R (R Z5018 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),(R Z5611 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2790 62),Z6906,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3990 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z7689 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4807 u91 91) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5310 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2264 u43 43),Z6374,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3550⟩,⟨⟨(R u80 Z577 80),(R Z4922 u91 91),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1634,Z5519,Z1634,Z1634⟩,⟨Z2646,(R (R Z6829 u4 4) u28 28),Z2646,Z2646⟩,Z3763⟩,⟨⟨(R u80 Z800 80),(R (R Z5054 u56 56) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1824,(R (R Z5644 u56 56) u120 120),Z1824,Z1824⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6993 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4067⟩⟩,⟨⟨⟨Z182,(R Z4586 u127 127),Z182,Z182⟩,⟨(R Z1101 u30 30),(R Z5220 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5849 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3378,(R Z7762 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4834,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1439,(R Z5436 u91 91),Z1439,Z1439⟩,⟨(R Z2426 u43 43),(R (R Z6555 u28 28) u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3596⟩,⟨⟨Z631,(R (R Z4965 u91 91) u127 127),Z631,Z631⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2676,(R Z6854 u4 4),Z2676,Z2676⟩,Z3809⟩,⟨⟨(R u65 Z845 65),(R (R Z5091 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u108 108),(R (R Z5690 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2953 121),(R Z7129 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z247,Z4702,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5248,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,(R Z5871 u127 127),Z2141,Z2141⟩,Z3430⟩,⟨⟨(R u26 Z446 26),(R Z4858 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1484,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1484,Z1484⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6740 u4 4),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3645⟩,⟨⟨(R u80 Z681 80),(R Z4985 u114 114),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1736,(R (R Z5584 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2746,Z6884,Z2746,Z2746⟩,Z3866⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5116 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1920,Z5712,Z1920,Z1920⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7365,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4326 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4350 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5123 u84 84),Z917,Z917⟩,⟨Z1931,(R Z5732 u114 114),Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7510,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z285,Z4716,Z285,Z285⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,(R Z5966 u4 4),Z2154,Z2154⟩,Z3446⟩,⟨⟨(R u26 Z456 26),(R (R Z4865 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1496 u125 125),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2544 121),(R Z6753 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨(R u80 Z692 80),(R Z4990 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1749,Z5594,Z1749,Z1749⟩,⟨Z2761,Z6890,Z2761,Z2761⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z992 u28 28),(R Z5155 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1969,(R Z5768 u114 114),Z1969,Z1969⟩,⟨(R u126 Z3203 126),(R Z7591 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4771,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6055,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3519⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1582,(R Z5504 u91 91),Z1582,Z1582⟩,⟨Z2619,(R Z6804 u4 4),Z2619,Z2619⟩,Z3727⟩,⟨⟨(R u71 Z751 71),(R (R Z5039 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1793 107),(R Z5616 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6926,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4551 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,(R Z7734 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),Z4815,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5420 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6395,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z586,(R (R Z4934 u56 56) u120 120),Z586,Z586⟩,⟨Z1641,Z5535,Z1641,Z1641⟩,⟨Z2661,(R Z6837 u4 4),Z2661,Z2661⟩,Z3782⟩,⟨⟨(R u80 Z807 80),(R Z5062 u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1835,(R Z5652 u127 127),Z1835,Z1835⟩,⟨(R u57 Z2940 57),(R Z7085 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4670 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z2069,(R (R Z5856 u114 114) u127 127),Z2069,Z2069⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5442 u91 91) u127 127),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6682,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3617⟩,⟨⟨(R u109 Z644 109),Z4972,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1701 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u56 56),(R Z6860 u4 4),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5696 u114 114),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7158,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4366 u91 91) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5132 u84 84) u114 114),Z938,Z938⟩,⟨Z1943,(R Z5739 u114 114),Z1943,Z1943⟩,⟨(R Z3120 u108 108),(R Z7522 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z289,(R (R (R Z4726 u56 56) u120 120) u127 127),Z289,Z289⟩,⟨(R u7 Z1149 7),(R Z5267 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u58 58),(R Z5986 u4 4),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3456⟩,⟨⟨Z473,(R (R Z4886 u56 56) u120 120),Z473,Z473⟩,⟨(R u126 Z1535 126),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2551 121),(R Z6765 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u7 Z722 7),Z5002,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u114 114),Z5601,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2769 u125 125),Z6894,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5174 u84 84),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z5772,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7595 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4781 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1210,Z1210⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,Z3527⟩,⟨⟨(R Z540 u91 91),(R Z4910 u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1603 u127 127),(R (R Z5508 u91 91) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,(R Z6809 u4 4),Z2632,Z2632⟩,Z3755⟩,⟨⟨(R u80 Z791 80),(R Z5043 u114 114),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u107 Z1808 107),Z5636,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2849 u56 56),Z6957,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5211 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),Z4822,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5426 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),(R Z6518 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3575⟩,⟨⟨Z602,(R Z4955 u91 91),Z602,Z602⟩,⟨(R u80 Z1649 80),(R (R Z5539 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2665,(R (R Z6841 u4 4) u28 28),Z2665,Z2665⟩,Z3787⟩,⟨⟨Z811,(R Z5069 u84 84),Z811,Z811⟩,⟨Z1850,Z5661,Z1850,Z1850⟩,⟨(R u57 Z2944 57),(R Z7097 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,Z5237,Z1123,Z1123⟩,⟨(R Z2080 u120 120),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3417,Z7810,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z418 65),(R Z4848 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2475 u64 64),(R Z6731 u4 4),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3632⟩,⟨⟨Z659,(R (R Z4976 u56 56) u120 120),Z659,Z659⟩,⟨Z1723,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1723,Z1723⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6865 u4 4) u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3858⟩,⟨⟨(R u26 Z873 26),(R Z5103 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨(R u57 Z3020 57),(R Z7248 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4399 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5142 u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7527 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R u71 Z1165 71),Z5273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6002 u4 4),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3498⟩,⟨⟨Z484,(R Z4892 u114 114),Z484,Z484⟩,⟨(R u126 Z1546 126),(R (R Z5495 u91 91) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2579,(R Z6771 u4 4),Z2579,Z2579⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5011 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1763 u114 114),Z5606,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 Z2780 62),Z6898,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R (R Z5179 u84 84) u114 114),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3234 u64 64),Z7641,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4800 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5306 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2260,(R Z6362 u28 28),Z2260,Z2260⟩,Z3533⟩,⟨⟨(R u80 Z573 80),(R Z4917 u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5515 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z6816 u4 4),Z2642,Z2642⟩,Z3759⟩,⟨⟨(R u80 Z797 80),(R (R Z5048 u56 56) u120 120),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1820,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1820,Z1820⟩,⟨(R (R Z2872 u120 120) u127 127),Z6980,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4578 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5217 u91 91),Z1088,Z1088⟩,⟨Z2030,(R Z5846 u127 127),Z2030,Z2030⟩,⟨Z3372,(R Z7754 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4828,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1363 u28 28),(R (R Z5430 u91 91) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2368 62),(R Z6542 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3593⟩,⟨⟨(R Z625 u45 45),(R Z4962 u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1663 1),(R Z5545 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6848 u4 4),Z2670,Z2670⟩,Z3803⟩,⟨⟨(R u1 Z825 1),(R (R Z5088 u84 84) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1857,Z5670,Z1857,Z1857⟩,⟨(R (R u57 Z2948 57) u58 58),Z7120,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R (R Z5244 u56 56) u120 120),Z1127,Z1127⟩,⟨(R (R Z2105 u43 43) u45 45),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,⟨Z3425,(R Z7828 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),Z4855,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R (R Z5458 u91 91) u114 114),Z1474,Z1474⟩,⟨(R u80 Z2489 80),(R Z6737 u4 4),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3641⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4980,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1732,(R Z5580 u127 127),Z1732,Z1732⟩,⟨Z2740,(R Z6877 u4 4),Z2740,Z2740⟩,Z3862⟩,⟨⟨(R u26 Z882 26),(R Z5111 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u109 Z1908 109),(R Z5707 u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4419 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5151 u84 84) u114 114),Z971,Z971⟩,⟨Z1957,Z5748,Z1957,Z1957⟩,⟨(R u62 Z3191 62),(R Z7578 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z297,(R Z4751 u84 84),Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5292 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6018 u4 4),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3506⟩,⟨⟨(R Z491 u90 90),(R (R Z4898 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,(R Z5499 u91 91),Z1557,Z1557⟩,⟨(R Z2585 u58 58),(R (R Z6796 u4 4) u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3712⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5612,Z1788,Z1788⟩,⟨(R u62 Z2792 62),Z6919,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4530 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z5782 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z7692 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4809 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2266 u43 43),Z6379,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3563⟩,⟨⟨(R u80 Z578 80),Z4924,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1635 80),(R Z5520 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2647,(R Z6830 u4 4),Z2647,Z2647⟩,Z3775⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1826,(R Z5646 u127 127),Z1826,Z1826⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6995 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4071⟩⟩,⟨⟨⟨Z185,(R Z4587 u127 127),Z185,Z185⟩,⟨(R Z1102 u30 30),(R (R Z5221 u91 91) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z5850 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3380,(R (R Z7764 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4835 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5437 u91 91) u114 114),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6562 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3613⟩,⟨⟨(R u109 Z632 109),Z4966,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1689 65),(R Z5550 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6856 u4 4),Z2680,Z2680⟩,Z3822⟩,⟨⟨(R u65 Z847 65),(R (R Z5092 u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u108 108),Z5691,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4706 u127 127),Z267,Z267⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2145,Z2145⟩,Z3433⟩,⟨⟨(R u26 Z450 26),Z4861,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1485,(R (R Z5463 u91 91) u127 127),Z1485,Z1485⟩,⟨Z2507,(R (R Z6744 u4 4) u108 108),Z2507,Z2507⟩,Z3647⟩,⟨⟨Z683,Z4986,Z683,Z683⟩,⟨Z1737,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1737,Z1737⟩,⟨Z2751,Z6885,Z2751,Z2751⟩,Z3868⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5117 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z3071,Z7383,Z3071,Z3071⟩,(R Z4327 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28871 ok28871)
