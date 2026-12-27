import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36282 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 136353133035596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 7305604282303086018568) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 738675007189975066) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 112161729380396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 1103473178103300116) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 5682263784414951669772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941725) (lf 7453367399271520305184) (lf 1941725) (lf 1941725))) (node (node (lf 12416360585) (lf 7084387488397454164012) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 138001058660388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1818822) (lf 1044936278015803404) (lf 1818822) (lf 1818822)) (node (lf 3440925) (lf 882796792335859750) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 7527172404258653405242) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1103490773510832196) (lf 5570650179) (lf 5570650179)) (node (lf 123710025113761) (lf 7674755343157132083220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457353) (lf 127555697705048) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 8043555121041219354652) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 137997836271624) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614601) (lf 6494001586253917896712) (lf 114912455614601) (lf 114912455614601)) (node (lf 974947) (lf 7674638252865355120666) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 105565599039546) (lf 3288473609) (lf 3288473609)) (node (lf 417811) (lf 137999044263958) (lf 417811) (lf 417811)) (node (lf 6510223437) (lf 747674506507763724) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 7010528450110397169700) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426501156891) (lf 9150566939844758159404) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 1103490771497566246) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154224275482) (lf 738671705165316116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 1044936280029069354) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293649) (lf 136351925076026) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 1103496271471706186) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 747687700647411734) (lf 1859747) (lf 1859747)) (node (lf 3227993) (lf 891820484265033796) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 9150422815860589019164) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 134699301928968) (lf 59926403915789) (lf 59926403915789)) (node (lf 181425458995266) (lf 855785093397463048) (lf 181425458995266) (lf 181425458995266)) (node (lf 1728691) (lf 7674755346455666966554) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1130491477735243802) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 7453205258689818394636) (lf 5704933443) (lf 5704933443)) (node (lf 3260681) (lf 909828290805055524) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8043645207327418089526) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 138000118513706) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 693635712381304852) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 1044936280431722544) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454621) (lf 8412670166292385923136) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 6493884492663606050824) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 909823886718533654) (lf 128108474179749) (lf 128108474179749)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 112160655638556) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 1103478675124649996) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 882780299661443080) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905574121656) (lf 7453250305681208459296) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182981046450943836164) (lf 136353669906516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1130500274231050272) (lf 16711688377) (lf 16711688377)) (node (lf 1531272257522516036) (lf 7305676342096147333132) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195157) (lf 828759099599880230) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 119858981978166) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 138001461477438) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 7453277320681902964756) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 104465953390654) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 116561655005256) (lf 12013854883) (lf 12013854883)) (node (lf 21878071362) (lf 747672307484508168) (lf 21878071362) (lf 21878071362)) (node (lf 1908841) (lf 936859778536783894) (lf 1908841) (lf 1908841)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (node (lf 19730325538) (lf 9150593983432754987092) (lf 19730325538) (lf 19730325538)) (node (lf 57730333745221) (lf 8559982879317617229832) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307430383788) (lf 7010510430214329516058) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 1130500273425743892) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 6272559594774731063308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974943) (lf 8560172043696106668064) (lf 974943) (lf 974943))) (node (node (lf 12349341844) (lf 105564659515436) (lf 12349341844) (lf 12349341844)) (node (lf 12685107373) (lf 1130514568150859812) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865737) (lf 7453367388276404027404) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 936839987864404006) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 7822338323837052616762) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 134703328460868) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 999880487445659668) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293515) (lf 7674728344649111994430) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 7084369465202851627036) (lf 2483134469) (lf 2483134469)) (node (lf 102266259734699) (lf 1130494775062216712) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595131529) (lf 7674593206973476683784) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 101165405241370) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 119859250413626) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 137999849668630) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 76971719704588) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293443) (lf 7674611236765148987428) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 125355869110316) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1130517866820010022) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733439131) (lf 855765297221779476) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260715) (lf 7674728333653995716650) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 8265042170506912530496) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 1130525566220091472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 90165859352598) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 936856480538820676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 145136608681988) (lf 8265006121918684200988) (lf 145136608681988) (lf 145136608681988)) (node (lf 97318390292645) (lf 1130531058946473992) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982156300482) (lf 936849886690279432) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007253) (lf 8560226083593100328986) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1130500273828397082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745107) (lf 828752500785184780) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 7453340379872779288612) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 9150449851752004452406) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 1103489672657010736) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 7453205263087864905748) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 8412697187890150195264) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 666607513118081032) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 12348751894) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506533))) (node (node (node (lf 9887797121271134789636) (lf 8265123215508996046876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709976289488486564) (lf 1130511268005314572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 891787498916200456) (lf 114912724082885) (lf 114912724082885)) (node (lf 3113068) (lf 7453277327278972731424) (lf 3113068) (lf 3113068))) (node (node (lf 10537312389) (lf 125359358771296) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 1130511269347491872) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330785989) (lf 828759097855049740) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162391) (lf 792724799788285990) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 9150593966940080570422) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7121298999747529801888) (lf 138002669437008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 101165002588180) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 107764488273988) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 9150593976835685220424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646791) (lf 882780298318888968) (lf 1646791) (lf 1646791)) (node (lf 8121032777) (lf 122052099637270) (lf 8121032777) (lf 8121032777)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 112160655638556) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 123159932829786) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 720650713075810312) (lf 48933703852041) (lf 48933703852041)) (node (lf 860241) (lf 8560036932408750424090) (lf 860241) (lf 860241))) (node (node (lf 1695919) (lf 105565330604086) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1130512368053829652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966989007) (lf 7231790286609372577804) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 936836689329520672) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1103509463061299236) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248486494280) (lf 8560172032700990390284) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326241) (lf 7231916403891613597738) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 8265096210403906191418) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1130531062973005892) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564843680) (lf 855768595756695574) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244369) (lf 7674755366246876266558) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 8043600157037493141532) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 138001058430984) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 7674611221371986198536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007267) (lf 855768597501820954) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 136351925076026) (lf 14026940557) (lf 14026940557)) (node (lf 3422855189) (lf 138001460477974) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322191048) (lf 828747003226963980) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 7010555471708161441828) (lf 3449251) (lf 3449251))) (node (node (lf 837756402579759250) (lf 7822257256844736544822) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309487) (lf 1130500274902138922) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410684874907) (lf 81369766215700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 8560199070791429079082) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954589) (lf 7822338327135587500096) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 1130531064717836382) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134568224772871192612) (lf 909818389160312854) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211615) (lf 8560289157077627813956) (lf 3211615) (lf 3211615)))) (node (node (node (lf 145140366835721) (lf 7527172387765978988572) (lf 145140366835721) (lf 145140366835721)) (node (lf 103915460059301) (lf 1103466580496564236) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593516738) (lf 7305766411889671651336) (lf 119860593516738) (lf 119860593516738)) (node (lf 2039929) (lf 7231862355198526914592) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 123158993305676) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1130514567479771162) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794259) (lf 7674584201973245181964) (lf 1794259) (lf 1794259)) (node (lf 3326221) (lf 7674728330355460833316) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 9150485880549023481910) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 1103492971191943216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 7453223277486374420500) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7674755358550294872112) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 9150593972437638709312) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 6493920521460625080328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638225063) (lf 104459510726678) (lf 15638225063) (lf 15638225063)) (lf 3539313))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1103496267310956556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8560199052099731406856) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056381) (lf 855785095008075808) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 136354743648356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559987) (lf 1130525562998865952) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098999269653364884) (lf 7453277316283856453644) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 7379562422871689527354) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933327044768) (lf 1130512370872401982) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332287299617) (lf 855765298966937620) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260741) (lf 1044943977549987910) (lf 3260741) (lf 3260741))) (node (node (lf 6778298373) (lf 116561923440716) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453701) (lf 5903651732698609958920) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 7453205266386399789082) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 1277980) (lf 1597603) (lf 1597603)) (node (lf 163830185680930) (lf 125359358771296) (lf 163830185680930) (lf 163830185680930)) (node (lf 114912455614661) (lf 7010501413119470108680) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726385) (lf 7674611231267590848538) (lf 7315726385) (lf 7315726385))) (node (node (lf 2214731789) (lf 123157516910646) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 1130517865612050452) (lf 105564995944592) (lf 105564995944592)) (node (lf 999913480378728646) (lf 666609716570521612) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 8412670155297269645356) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 134702523793446) (lf 4362592315) (lf 4362592315)) (node (lf 52232909905947) (lf 8191264172823892541452) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 792726998811541546) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793629) (lf 119859250413626) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 134703462678598) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 999883785980035094) (lf 1876195) (lf 1876195)) (node (lf 3424597) (lf 8191291221909447508030) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 7084387479601361141788) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 1103492968507588616) (lf 59926403964965) (lf 59926403964965)) (node (lf 50032947060803) (lf 7453277314084833198088) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 7674728324857902694426) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 119859653066816) (lf 11879587985) (lf 11879587985)) (node (lf 20669825044) (lf 138002668584982) (lf 20669825044) (lf 20669825044)) (node (lf 1008921229322158224) (lf 693631314334793740) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 7674638258362913259556) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621714) (lf 102266795671606) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299327646) (lf 1130512369530224682) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224362949183415074970) (lf 828747003763834900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 891813893100847152) (lf 3375413) (lf 3375413))) (node (node (lf 12953329821) (lf 112163071557696) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 5903588682303826657288) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681093) (lf 909820588183601174) (lf 130307497681093) (lf 130307497681093)) (node (lf 3342687) (lf 1044946171204403274) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960827576452) (lf 9150485866255372320796) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915728511141) (lf 1103472078054785036) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 8560145008904202862600) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307046488) (lf 828753601639006240) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704425491) (lf 119860995244116) (lf 5704425491) (lf 5704425491)) (node (lf 104465954168998) (lf 1103472079396962336) (lf 104465954168998) (lf 104465954168998)) (node (lf 14698569875) (lf 7010510422517748121612) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 936838888352776228) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 8265096208204882935862) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744817) (lf 134701986283568) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 7453232284685629177876) (lf 15101321435) (lf 15101321435)) (node (lf 3277119) (lf 999895880608448560) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 8265060189303468556360) (lf 11476967587) (lf 11476967587)) (node (lf 179225227747394) (lf 7674512142180183867400) (lf 179225227747394) (lf 179225227747394)) (node (lf 15571108006) (lf 936856480001851414) (lf 15571108006) (lf 15571108006)) (lf 3252619))) (node (node (node (lf 774704907479523460) (lf 136349911810076) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 137998641578004) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 999873890375893000) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105533) (lf 7453340377673756033056) (lf 2105533) (lf 2105533))) (node (node (lf 152835740385303) (lf 7527091331768779194412) (lf 152835740385303) (lf 152835740385303)) (node (lf 105015911211163) (lf 1130496975964553252) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005383) (lf 855785093665898508) (lf 14967005383) (lf 14967005383)) (node (lf 3244315) (lf 1044936279760633894) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 8265006138411358617658) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 138001460691006) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 882786896731209748) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 1044946176573243466) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 123158993305676) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 6493947543058389352456) (lf 48933703852103) (lf 48933703852103)) (node (lf 893005) (lf 6272631660065350516762) (lf 893005) (lf 893005)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 119860995244116) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 7453178234893030866952) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676941) (lf 6272640667264605274138) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 1130494775867523092) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 5903624713299868942348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941693) (lf 7674728328156437577760) (lf 1941693) (lf 1941693))) (node (node (lf 12416458889) (lf 8412553061706957799468) (lf 12416458889) (lf 12416458889)) (node (lf 9224218816401005428890) (lf 1130507971080994852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14899888326) (lf 7453340366678639755276) (lf 14899888326) (lf 14899888326)) (node (lf 3490077) (lf 7453376409769309945894) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 7822320309438543102010) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 1130512371275055172) (lf 6644392003) (lf 6644392003)) (node (lf 141302345490593) (lf 909808494495481876) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162443) (lf 1044957171689521246) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 8264916049926136627228) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 1130488177992351752) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147913) (lf 828753600028393480) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 792718202718519322) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 109963645616186) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 137999446966294) (lf 3959873587) (lf 3959873587)) (node (lf 6510223433) (lf 765688905285681164) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 7231889378995314442276) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426366930962) (lf 8412724198492798189612) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228309023) (lf 1103492970520854566) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154224209946) (lf 747678904554274836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 7453340383171314171946) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808796176) (lf 7527172407557188288576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 1130517869235929162) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 765702099425329174) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 7674755369545411149892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 7527136358968959959068) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 137997836812296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113813212455107) (lf 882806691161735176) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126034062429536434) (lf 909811793030365210) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1543675923) (lf 112163608428616) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 1130493676758532122) (lf 65425170161687) (lf 65425170161687)) (node (lf 5704933395) (lf 7674566187574735667212) (lf 5704933395) (lf 5704933395)) (node (lf 3293449) (lf 936849888569327652) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 8265006136212335362102) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1130525563669954602) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 8559982885914686996500) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 7453340386469849055280) (lf 3522869) (lf 3522869))) (node (node (lf 15100813457) (lf 116561118134336) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 7453115184498247565320) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 936845484885409814) (lf 130307497435301) (lf 130307497435301)) (lf 3391845))) (node (node (node (lf 9887652997286160605188) (lf 9150503880653881835548) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 1130500272888872972) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8191237149027105013768) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058410180968632) (lf 765699903489130528) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312403) (lf 123159932829786) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 138001058627616) (lf 136352328261814) (lf 136352328261814)) (node (lf 1531272257522515988) (lf 7453250294686092181516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227925) (lf 7231916401692590342182) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 9150566945342316298294) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 138001998348358) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 7674638249566820237332) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 1044939579503476798) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 9150539933640156676168) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 765686706262425608) (lf 13490512067) (lf 13490512067)) (node (lf 8121032805) (lf 111056580591638) (lf 8121032805) (lf 8121032805)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (node (lf 19730448423) (lf 125358553464916) (lf 19730448423) (lf 19730448423)) (node (lf 48933166948361) (lf 7231844327605877866504) (lf 48933166948361) (lf 48933166948361)) (node (lf 893033) (lf 7453232287984164061210) (lf 893033) (lf 893033))) (node (node (lf 1695889) (lf 1409068) (lf 1695889) (lf 1695889)) (node (lf 1369129474381414416) (lf 1130507970007253012) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8707854109071898083468) (lf 6493920523659648335884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974911) (lf 891800693055733792) (lf 974911) (lf 974911))) (node (node (lf 12349243528) (lf 9150449846254446313516) (lf 12349243528) (lf 12349243528)) (node (lf 12685107357) (lf 1103496268921569316) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769417) (lf 7674728317161321299980) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 999890383050309670) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 8265060181606887161914) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 138001863344196) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 1044916484390453268) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457357) (lf 882809986475393086) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 7379517370382741323804) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508770) (lf 1130496974085505032) (lf 102266125508770) (lf 102266125508770)) (node (lf 128107132035209) (lf 6494019600652427411464) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 1044936278955327514) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 123157785346106) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 138000118136854) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 6125012663782550487052) (lf 123709085556937) (lf 123709085556937)) (node (lf 3318163) (lf 765702102512386084) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 1130525563401519142) (lf 106115691405471) (lf 106115691405471)) (node (lf 121510733373595) (lf 882786895388655636) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309867) (lf 882798991359115306) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516209168) (lf 8412616123096857378880) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681079912863791333380) (lf 1103509466014089296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 792724797103849494) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391835) (lf 8191291225207982391364) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989885118226436) (lf 8412580074508629049372) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 103915728511147) (lf 1103463281961631756) (lf 103915728511147) (lf 103915728511147)) (node (lf 113263389532354) (lf 101164197281800) (lf 113263389532354) (lf 113263389532354)) (node (lf 991351) (lf 999883785980543002) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 1638472) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 138001058578458) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 7010501415318493364236) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 855774095059959844) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 7822320307239519846454) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 1130511270421233712) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832803997) (lf 7674566191972782178324) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 882802289893998640) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 5682263782215928414216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 127555697704982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 8412697168098940895260) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 1103490769752735756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 8560181037701221892104) (lf 130306155323595) (lf 130306155323595)) (node (lf 2105595) (lf 7674638256163890004000) (lf 2105595) (lf 2105595))) (node (node (lf 14295474325) (lf 1835104) (lf 14295474325) (lf 14295474325)) (node (lf 1414164371814629418) (lf 1130512368859136032) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 117112149942421) (lf 7010555458514021908492) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545776) (lf 138003608961118) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018385) (lf 1044936278552674324) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 1044942878038360132) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 909801896485765128) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 127550328864790) (lf 16712016101) (lf 16712016101)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 100067236438178) (lf 9150593986731289870426) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874249) (lf 8560009900915381501960) (lf 57729796874249) (lf 57729796874249)) (node (lf 860209) (lf 6494019610548032061466) (lf 860209) (lf 860209))) (node (node (lf 113261375897744) (lf 112162400469046) (lf 113261375897744) (lf 113261375897744)) (node (lf 105564995961004) (lf 1103492969312894996) (lf 105564995961004) (lf 105564995961004)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 8560226086891635212320) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029859676187) (lf 112161729380396) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044787617948) (lf 1130496976098770982) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1549304248956297288) (lf 7453376395475658784780) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178789) (lf 7305703380186586021930) (lf 3178789) (lf 3178789))) (node (node (lf 14966841503) (lf 8412670162993851039802) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1130514570432561222) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430625952) (lf 891797393312530454) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260753) (lf 909831584239665214) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9463472261) (lf 8412535038512355262492) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1130507969201946632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747592) (lf 765686709349597192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007251) (lf 8191210137324945391642) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 109964048269376) (lf 10805715081) (lf 10805715081)) (node (lf 20669939748) (lf 138001863180310) (lf 20669939748) (lf 20669939748)) (node (lf 8265082710607389065360) (lf 7010456379322219577356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 7231916400593078714404) (lf 3482023) (lf 3482023))) (node (node (lf 981871590655615122) (lf 8043618185729653817398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911309471) (lf 138001058709546) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029675210) (lf 1044916484389912596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 936842186887659562) (lf 3244337) (lf 3244337))) (node (node (lf 12953329823) (lf 8043699256020504772672) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 5460866824533992112136) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422339960868) (lf 936839987327189014) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244383) (lf 936857580050448454) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9731907717) (lf 7822320292945868685340) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1130488178260787212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (node (lf 1693419988264484952) (lf 7453223284083444187168) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 945853788618653843) (lf 125358016593996) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 855785096552530086) (lf 1130517866014703642) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728707) (lf 738667310608580620) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 8560172045895129923620) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 8412634131997808754742) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 1130514568956166192) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338139) (lf 7674584206371291693076) (lf 6510338139) (lf 6510338139)) (node (lf 3506491) (lf 909823887658270768) (lf 3506491) (lf 3506491))) (node (node (lf 3422904355) (lf 125357211287616) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 7010429355525432049672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15637995687) (lf 999903577189629974) (lf 15637995687) (lf 15637995687)) (lf 3359091))) (node (node (node (lf 112710479093893) (lf 9150593952646429409308) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1130517865075179532) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 936823495189987336) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105589) (lf 909828290536620064) (lf 2105589) (lf 2105589))) (node (node (lf 1252030385236402194) (lf 2031736) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 103916399648923) (lf 1103509462792863776) (lf 103916399648923) (lf 103916399648923)) (node (lf 1098995421161226388) (lf 7674638245168773726220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 7527136375461634375738) (lf 1302559) (lf 1302559)) (node (lf 9445602263833815416992) (lf 1103492972131467326) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457315920) (lf 8560145015501272629268) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 936859785516154954) (lf 3342661) (lf 3342661))) (node (node (lf 10773348923200854310916) (lf 9150539935839179931724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 6051225685288554807304) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080077512) (lf 7674566195271317061658) (lf 136355080077512) (lf 136355080077512)) (lf 3441021)))) (node (node (node (node (lf 106663500726404) (lf 136349911810076) (lf 106663500726404) (lf 106663500726404)) (node (lf 163831125213227) (lf 136354475212896) (lf 163831125213227) (lf 163831125213227)) (node (lf 128106595147973) (lf 7453223270889304653832) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315529777) (lf 765696604954247194) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288473613) (lf 125356540198966) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1130525562193559572) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7453232293481722200100) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 116559775957036) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592311) (lf 138001058676774) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 8560199054298754662412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 8560081977201117233194) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530236715075) (lf 138001997561926) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 1044919782924828694) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 999903577189843006) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 7527109337371195686940) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1130514566271811592) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486237360156401730) (lf 7674638242969750470664) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056371) (lf 8560172040397571784730) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 123158187999296) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 138003608223766) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 828750301761896460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178761) (lf 792723700276658212) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1103492970789290026) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305051) (lf 7010456383720266088468) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 909828291610361904) (lf 3391797) (lf 3391797))) (node (node (lf 15100813469) (lf 9150503900445091135552) (lf 15100813469) (lf 15100813469)) (node (lf 117111747322053) (lf 6051162634893771505672) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 936842186350477334) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408225) (lf 1044949469739286608) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 7822338307344378200092) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1130493675819008012) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 7305793433487435923464) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303956185273) (lf 7010510433512864399392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946329093) (lf 123159530176596) (lf 1946329093) (lf 1946329093)) (node (lf 104465887019174) (lf 1130493677161185312) (lf 104465887019174) (lf 104465887019174)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 999889283538681892) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 8412670160794827784246) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1130525564072607792) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195727) (lf 7674593213570546450452) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 1044931877553242160) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 9150503904843137646664) (lf 12013838499) (lf 12013838499)) (node (lf 179225227747394) (lf 666607517547266056) (lf 179225227747394) (lf 179225227747394)) (node (lf 127558517047462) (lf 107758045659158) (lf 127558517047462) (lf 127558517047462)) (lf 3375481))) (node (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 1130488178797658132) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 1044909887320686600) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007277) (lf 7674701306558673305632) (lf 2007277) (lf 2007277))) (node (node (lf 1252030385236402194) (lf 7822239236948668891180) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 102816351084699) (lf 1103478676735262756) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899888326) (lf 909828289194442764) (lf 14899888326) (lf 14899888326)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 8412580091001303466042) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 1130525565012131902) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 8191237155624174780436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 114361558040656) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 9150593979034708475980) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 828747002958528520) (lf 44535120453641) (lf 44535120453641)) (node (lf 892973) (lf 6493992588950267789338) (lf 892973) (lf 892973)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9150566961834990714964) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7674539163777948139528) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 6494001596149522546714) (lf 15906676909) (lf 15906676909))) (node (node (lf 18119639056) (lf 119858310889516) (lf 18119639056) (lf 18119639056)) (node (lf 4362477613) (lf 1103475377126588436) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 6051198665889813790732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1810621) (lf 882793493800976416) (lf 1810621) (lf 1810621))) (node (node (lf 101165808386184) (lf 102266124582956) (lf 101165808386184) (lf 101165808386184)) (node (lf 9224227823600260169882) (lf 1103489671851704356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332425) (lf 855760900920426508) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 7674755353052736733222) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 8265042167208377647162) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103492972534120516) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 936830092259754004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 7305793463174249873470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 1130491476527284232) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 128107132035269) (lf 7231871349203642138632) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 855785094605422618) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 134701180551190) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632368042000) (lf 792710503452557324) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3260675) (lf 7305676355290286866468) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426501148690) (lf 123156845821996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11732417495893935570974) (lf 1130514568285077542) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1558295504352788506) (lf 765693303332192276) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 855777393594843178) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 7822320312737077985344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 1130525565817438282) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 792723697592205334) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293529) (lf 909834882774548548) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221798021) (lf 7822284264148849655836) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 1130525561388253192) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410416455883) (lf 891813890416492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 8560199061995336056858) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 1130494776270176282) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586627) (lf 720652912099065868) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 101166076330020) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 8412580088802280210486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028272) (lf 138001058758704) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 828750302298767380) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 855780692129726512) (lf 3359031) (lf 3359031))) (node (node (lf 15101075617) (lf 9150539929242110165056) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 7674476113383164837896) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 96762929217558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 8043735265026314502172) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130303739076749) (lf 138001058463756) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 8560172030501967134728) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056411) (lf 7010555469509138186272) (lf 2056411) (lf 2056411))) (node (node (lf 14295408787) (lf 125358956118106) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1130507970812559392) (lf 1531963) (lf 1531963)) (node (lf 1531270608053633044) (lf 765688908372852748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277077) (lf 7453277330577507614758) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 8412724203990356328502) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695649) (lf 134703731900490) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 792714904183635988) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 891820490707484740) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 119860189937736) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 792708304429301768) (lf 13893181639) (lf 13893181639)) (node (lf 7047258185) (lf 1044946171204288534) (lf 7047258185) (lf 7047258185)) (lf 3506553)))) (node (node (node (node (lf 1161964990027153412) (lf 105563585773596) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 161631833481250) (lf 9150611997831264501844) (lf 161631833481250) (lf 161631833481250)) (node (lf 57729259970569) (lf 7453205256490795139080) (lf 57729259970569) (lf 57729259970569)) (node (lf 893009) (lf 7674593216869081333786) (lf 893009) (lf 893009))) (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1103489670777962516) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 828743704692031500) (lf 14027448523) (lf 14027448523)) (node (lf 778303) (lf 7674755349754201849888) (lf 778303) (lf 778303))) (node (node (lf 12349341832) (lf 109962706092076) (lf 12349341832) (lf 12349341832)) (node (lf 12953559213) (lf 134701180977188) (lf 12953559213) (lf 12953559213)) (node (lf 1549291054346960968) (lf 882782498684698636) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3277089) (lf 1044926379995103270) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 112162668904506) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1130525565414785092) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564941984) (lf 765696601867108374) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 7453376422963449479230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 7527091322972686172188) (lf 2483200005) (lf 2483200005)) (node (lf 102266259726498) (lf 1103478674856214536) (lf 102266259726498) (lf 102266259726498)) (node (lf 1044949476249747652) (lf 7231889363602151653384) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1666396739890462770) (lf 7453340374375221149722) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 138000520839190) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 6272586616372495335436) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 7084387493895012302902) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372719) (lf 1103509463195516966) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 909808493555531796) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 7674755355251759988778) (lf 3457325) (lf 3457325))) (node (node (lf 10805829789) (lf 109964048269376) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115943859833552900) (lf 134705744511064) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134568226422340206660) (lf 101166210138134) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3490139) (lf 8560226106682844512324) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989885118226436) (lf 105563585773596) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318390292621) (lf 1130484879725854732) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593524939) (lf 1044936277747367944) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121147447) (lf 1044919782925336602) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 136352864600136) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1130507970409906202) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 7305649320498383061004) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 8191210142822503530532) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305586188) (lf 8265042165009354391606) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421881) (lf 1103490772168654896) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832738461) (lf 720657310145576980) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 8560172052492199690288) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 5903624711100845686792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 891817184522125334) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1130512367516958732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 7674755336560062316552) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 792721501253402656) (lf 2056429) (lf 2056429))) (node (node (lf 14295408773) (lf 136354475212896) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814629402) (lf 1130514567882424352) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510330671253) (lf 7231916387398939181068) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 9150611981338590085174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 134705745166440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 7453340371076686266388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 936857586492899398) (lf 3195205) (lf 3195205))) (node (node (lf 6778298403) (lf 9150611991234194735176) (lf 6778298403) (lf 6778298403)) (node (lf 1695943) (lf 936823494652641288) (lf 1695943) (lf 1695943)) (node (lf 15638241481) (lf 828750302701420570) (lf 15638241481) (lf 15638241481)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 6272631650169745866760) (lf 57730333745161) (lf 57730333745161)) (node (lf 663601) (lf 7231889373497756303386) (lf 663601) (lf 663601))) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1130514567077117972) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 1044923081460219936) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029725442067) (lf 9150503889449974857772) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 1103478676869480486) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987481672) (lf 7674755338759085572108) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195173) (lf 7453277332776530870314) (lf 3195173) (lf 3195173))) (node (node (lf 999903581619609754) (lf 116560715481146) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235375299) (lf 1103496271203270726) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 909811792090447894) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 8560199081786545356862) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1130511267736879112) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044949476249731208) (lf 828759097586614280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007219) (lf 8560145018799807512602) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 112163071557696) (lf 11879456905) (lf 11879456905)) (node (lf 20669939732) (lf 138001997414422) (lf 20669939732) (lf 20669939732)) (node (lf 941365585509941392) (lf 7453178237092054122508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952629915) (lf 8264979114614571089974) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7084410014100092207262) (lf 1130507971483648042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224371956933029675162) (lf 6272586620770541846548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260721) (lf 999892582073565226) (lf 3260721) (lf 3260721))) (node (node (lf 15100813471) (lf 8265060184905422045248) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 630578716099051528) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 792726996127137814) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277151) (lf 936859779073704010) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 8265042150715703230492) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 1103469879031496716) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161192) (lf 738678305724858400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 1671244) (lf 1220629) (lf 1220629)) (node (lf 104465954169010) (lf 137999044771866) (lf 104465954169010) (lf 104465954169010)) (node (lf 1728659) (lf 8560027917512914272268) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7674755351953225105444) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 112162400469046) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 1103496269726875696) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376087583) (lf 738671708655091732) (lf 6376087583) (lf 6376087583)) (node (lf 3522875) (lf 936845485422542896) (lf 3522875) (lf 3522875))) (node (node (lf 6644129827) (lf 136352327729216) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167501956) (lf 7231790284410349322248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15235342503) (lf 1044939574134423574) (lf 15235342503) (lf 15235342503)) (lf 3391859))) (node (node (node (lf 112711552835717) (lf 125354795368476) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1130525561656688652) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301381) (lf 8191291192222633558024) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105581) (lf 101165807894560) (lf 2105581) (lf 2105581))) (node (node (lf 152834129715218) (lf 6863008545114027376684) (lf 152834129715218) (lf 152834129715218)) (node (lf 105015911276715) (lf 1130531060557086752) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002017000365523092) (lf 792710506137124876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 101166210547750) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 7822284280641524072506) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1130514569895690302) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 7453367392674450538516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 111063023157322) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 119860458373196) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 6125012661583527231496) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 720660608680460314) (lf 1941613) (lf 1941613)) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 7379472334386467536924) (lf 1089541) (lf 1089541)) (node (lf 163831125205026) (lf 136354743648356) (lf 163831125205026) (lf 163831125205026)) (node (lf 110514274869385) (lf 7674584199774221926408) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047094321) (lf 7231916395095520575514) (lf 7047094321) (lf 7047094321))) (node (node (lf 5435957261) (lf 1490998) (lf 5435957261) (lf 5435957261)) (node (lf 450611) (lf 1103509461987557396) (lf 450611) (lf 450611)) (node (lf 53331750395977) (lf 8559955859918876213260) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 747687704002871332) (lf 3195139) (lf 3195139))) (node (node (lf 10404224882845128286226) (lf 9150539918246993887276) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 1130507971215212582) (lf 4362592287) (lf 4362592287)) (node (lf 50033349713947) (lf 936825694213242892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 9150593969139103825978) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128323) (lf 1130525565549002822) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 909815090625380374) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 1044939574134636606) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 8412553052910864777244) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1103496267042521096) (lf 26941055082509) (lf 26941055082509)) (node (lf 181424519471170) (lf 792708307113869320) (lf 181424519471170) (lf 181424519471170)) (node (lf 1859795) (lf 7453376403172240179226) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 134705744510998) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 8191147092427720228900) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 7527136373262611120182) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1130514568553513002) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 7453178241490100633620) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 936849889374634032) (lf 3424565) (lf 3424565))) (node (node (lf 106113677893777) (lf 8043735284817523802176) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840344261) (lf 6124949611188743929864) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 93464394285078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440993) (lf 8560289163674697580624) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217707533) (lf 8265060165114212745244) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 1130494775330652172) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 7453367386077380771848) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200461544) (lf 7453232291282698944544) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5704491029) (lf 125358553464916) (lf 5704491029) (lf 5704491029)) (node (lf 12953526455) (lf 1130494776672829472) (lf 12953526455) (lf 12953526455)) (node (lf 48933972369429) (lf 747674509863337996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 116560447045686) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557171377) (lf 1103509463866605616) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 7453250299084138692628) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 909831590682116158) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 8265096218100487585864) (lf 15235063971) (lf 15235063971)) (node (lf 179225227747394) (lf 693629111150755848) (lf 179225227747394) (lf 179225227747394)) (node (lf 15570878630) (lf 999906875724562454) (lf 15570878630) (lf 15570878630)) (lf 3408249))) (node (node (node (lf 918828891648401540) (lf 105564659515436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 1130491477332590612) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 8560289124092278980616) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007261) (lf 855771896036704288) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 8412535047308448284716) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 1130500274499485732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1818834) (lf 936849886958714892) (lf 1818834) (lf 1818834)) (node (lf 3293467) (lf 7453367402570055188518) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1103509464806129726) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 8560172037099036901396) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 1044949475108126800) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 125358016593996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 7010456377123196321800) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693645) (lf 7453223280784909303834) (lf 7315693645) (lf 7315693645)) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 161631833481250) (lf 123159530176596) (lf 161631833481250) (lf 161631833481250)) (node (lf 44535120437257) (lf 693629115311538184) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 828753601236353050) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (node (lf 3288702993) (lf 1130496974890811412) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 6124985642184786214924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445858999802391134396) (lf 8191237162221244547104) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10738630792) (lf 7527136367765052981292) (lf 10738630792) (lf 10738630792)) (node (lf 12953559227) (lf 1130512369127571492) (lf 12953559227) (lf 12953559227)) (node (lf 66526963769429) (lf 8560145011103226118156) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 909818390100131878) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 9150485882748046737466) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1103496271069052996) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 8560226080294565445652) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244363) (lf 7453367415764194721854) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 6863008536317934354460) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742114) (lf 1130493675550572552) (lf 95669055742114) (lf 95669055742114)) (node (lf 114912455598217) (lf 7453232278088559411208) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 909828290133966874) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 137999715434518) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 909804095509020684) (lf 123709085573325) (lf 123709085573325)) (node (lf 3285391) (lf 7453250307880231714852) (lf 3285391) (lf 3285391))) (node (node (lf 102815008792731) (lf 9150593961442522431532) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 1103496269055787046) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350171) (lf 792714901499068436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244331) (lf 7453367404769078444074) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225564) (lf 8043681241621995257920) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042086981) (lf 134704133767248) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 909817289648668694) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342681) (lf 8560199085085080240196) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 8043645193033766928412) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 1103509461182251016) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410282221763) (lf 909828288926007304) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 936833390794637338) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1130496975293464602) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586579) (lf 8560009903114404757516) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 1044936279626416164) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635348) (lf 105565330604086) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 1130507971886301232) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304989) (lf 7010483405318030360596) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 7453367408067613327408) (lf 3408183) (lf 3408183))) (node (node (lf 8265006124671624773776) (lf 8265123235300205346880) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 630578720528236552) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 111063023042582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457381))) (node (node (node (lf 9887797121270329483268) (lf 9150539909450900865052) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 1130507969470382092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531337228) (lf 7674737322161552801800) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056379) (lf 7231916398394055458848) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670547) (lf 1785946) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1103489671583268896) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531272257522401300) (lf 8560054939110678544396) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326229) (lf 7674638259462424887334) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197630113) (lf 138002266783818) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708908190) (lf 909828289731313684) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 936856486981271620) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 123158724870216) (lf 15235113123) (lf 15235113123)) (node (lf 13893181639) (lf 855758700152012808) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 114355115524118) (lf 66527500738633) (lf 66527500738633)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 136353669906516) (lf 12282290339) (lf 12282290339)) (node (lf 57730333810761) (lf 7674566185375712411656) (lf 57730333810761) (lf 57730333810761)) (node (lf 892977) (lf 747682206444732442) (lf 892977) (lf 892977))) (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1130511268542185492) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 7010429357724455305228) (lf 14027448519) (lf 14027448519)) (node (lf 210014640521278) (lf 909815091565248544) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101165808386184) (lf 9150485875051465343020) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953559197) (lf 1130525563267301412) (lf 12953559197) (lf 12953559197)) (node (lf 1549304248956297300) (lf 8191237151226128269324) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3293473) (lf 828759099868315690) (lf 3293473) (lf 3293473))) (node (node (lf 12819095707) (lf 9150503897146556252218) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1103509465208782916) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005126304) (lf 792718200033984534) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 891817185730150462) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 7822239228152575868956) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1130500272620437512) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 7453250292487068925960) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056437) (lf 7674701303260138422298) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1523770) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 16845832214) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 6493947545257412608012) (lf 123709085524113) (lf 123709085524113)) (node (lf 3416479) (lf 828759099465662500) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 7379535399074901999670) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372703) (lf 1103478677137915946) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 936830091722407956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 909820589123387434) (lf 3522861) (lf 3522861))) (node (node (lf 106113677910173) (lf 9150485886046581620800) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943860034904068) (lf 1103509466953613406) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134568226422340206628) (lf 855775192826560534) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162463) (lf 1044942872669519940) (lf 3162463) (lf 3162463)))) (node (node (node (lf 145140366778372) (lf 9150449837458353291292) (lf 145140366778372) (lf 145140366778372)) (node (lf 130304007577771) (lf 137998104707084) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860459299010) (lf 7231979435594699227144) (lf 119860459299010) (lf 119860459299010)) (node (lf 974903) (lf 7010501426313609642016) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 116561923440716) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1103492969715548186) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 7453223273088327909388) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 8560145024297365651492) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 109963377180726) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 1130512369932877872) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265136760400524181660) (lf 8560009907512451268628) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391803) (lf 7453376415266868084784) (lf 3391803) (lf 3391803))) (node (node (lf 6644080675) (lf 123158187999296) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 6272559592575707807752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638225095) (lf 909831583300042774) (lf 15638225095) (lf 15638225095)) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 8412724189696705167388) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1130514566540247052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 909801897425715208) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056413) (lf 8560081971703559094304) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 1867876) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1130517866417356832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1098999269653364932) (lf 7305703363693911605260) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595480224) (lf 1130511271360757822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332689952801) (lf 7674701299961603538964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 108863999901766) (lf 3227973) (lf 3227973))) (node (node (lf 6778363941) (lf 136352864600136) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 74772696449032) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 7010483408616565243930) (lf 16712016073) (lf 16712016073)) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (node (lf 1342104577746755618) (lf 136354072559706) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 99135754527527676485861384) (lf 6493992579054663139336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726417) (lf 7453250302382673575962) (lf 7315726417) (lf 7315726417))) (node (node (lf 1140957193) (lf 119858981978166) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 1103496267847827476) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972615) (lf 7674512144379207122956) (lf 14966972615) (lf 14966972615)) (node (lf 141303889002688) (lf 6272640672762163413028) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738724379) (lf 8265096202707324796972) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1130500274633703462) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 909804096448970764) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7674638261661448142890) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 9150539925943575281722) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1130517868967493702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 84668301131798) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 936853182003937342) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 9150404801462079504412) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1130512367248523272) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7231916385199915925512) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 7453367395972985421850) (lf 2056419) (lf 2056419))) (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (node (lf 169328146415636) (lf 138002265882646) (lf 169328146415636) (lf 169328146415636)) (node (lf 1008921229322190992) (lf 7674539165976971395084) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567))) (node (node (lf 981886983818403986) (lf 8412553067204515938358) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299327662) (lf 1130511270018580522) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956933029609626) (lf 6493947549655459119124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309873) (lf 855785096081817648) (lf 3309873) (lf 3309873))) (node (node (lf 10805813393) (lf 8412634137495366893632) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 5682227753418909384712) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 882798990016725014) (lf 128108474425509) (lf 128108474425509)) (node (lf 3318163) (lf 8560226109981379395658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069641) (lf 8412616103305648078876) (lf 13490069641) (lf 13490069641)) (node (lf 103915460059277) (lf 1130491476795719692) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162635) (lf 855758701897170952) (lf 59928820162635) (lf 59928820162635)) (node (lf 206716307161176) (lf 8560027928508030550048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329107) (lf 136353133035596) (lf 1946329107) (lf 1946329107)) (node (lf 101167352135846) (lf 1130525562596212762) (lf 101167352135846) (lf 101167352135846)) (node (lf 14698569923) (lf 828753600296828940) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 909817290588504100) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 8043735279319965663286) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 1130517867491098672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1576312652513886238) (lf 828753600833699860) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3244351) (lf 8560226095687728234544) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 7822338331533634011208) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 7453151213295266594824) (lf 1630279) (lf 1630279)) (node (lf 15571108038) (lf 909834881834975254) (lf 15571108038) (lf 15571108038)) (lf 3424627))) (node (node (node (lf 112711552966797) (lf 9150611967044938924060) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1103509461450686476) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 8560226073697495678984) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105565) (lf 1044936279357980704) (lf 2105565) (lf 2105565))) (node (node (lf 152835740327954) (lf 7084369473998944649260) (lf 152835740327954) (lf 152835740327954)) (node (lf 105015911276699) (lf 1130494776941264932) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098999269653250196) (lf 8560081960708442816524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 8043645209526441345082) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1130517868430622782) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 7674728321559367811092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 999910180299456586) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 8412724216084984234060) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 6272586614173472079880) (lf 40136939708425) (lf 40136939708425)) (node (lf 893029) (lf 6125057707475405668378) (lf 893029) (lf 893029)) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 7527046286976412385308) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 1130480481410842632) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035271) (lf 738665111585325064) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657384043480219696) (lf 7453277323980437848090) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2214731785) (lf 136351656640566) (lf 2214731785) (lf 2214731785)) (node (lf 483379) (lf 1130531059751780372) (lf 483379) (lf 483379)) (node (lf 5436448841) (lf 738667307118805004) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 828755800930730020) (lf 3219847) (lf 3219847))) (node (node (lf 10404368998033204142098) (lf 119858310889516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341815) (lf 1103489671985922086) (lf 4228341815) (lf 4228341815)) (node (lf 1558297154224275530) (lf 1044912086343942156) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 101166478983210) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 125356808634426) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 1103509465343000646) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859779) (lf 87966836064278) (lf 1859779) (lf 1859779)) (node (lf 3178841) (lf 7674737355146901635140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 1130517864806744072) (lf 59926672416781) (lf 59926672416781)) (node (lf 181425459003467) (lf 8560081958509419560968) (lf 181425459003467) (lf 181425459003467)) (node (lf 1859763) (lf 891797394520850458) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1572928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 1103469879971020826) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 7231844329804901122060) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 7822284278442500816950) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 1130517867088445482) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853197) (lf 7674539170375017906196) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 101166881636400) (lf 3473717) (lf 3473717))) (node (node (lf 123705863938193) (lf 8265096213702441074752) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377215173) (lf 6272523563778688778248) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 882802288551657494) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490145) (lf 1044957166320730200) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217674757) (lf 8412634117704157593628) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915728511117) (lf 1130496974353940492) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710733) (lf 7674728314962298044424) (lf 59928551710733) (lf 59928551710733)) (node (lf 140754200461496) (lf 747685504979615776) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5704425477) (lf 1736788) (lf 5704425477) (lf 5704425477)) (node (lf 16711622839) (lf 1130496975696117792) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 828755799320117260) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 7453250308979743342630) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 9150539923744552026166) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 134702926594110) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321423) (lf 765693306419363860) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 8412670170690432434248) (lf 11476983971) (lf 11476983971)) (node (lf 21878079559) (lf 738665108095549448) (lf 21878079559) (lf 21878079559)) (node (lf 15168225446) (lf 1044942872669356054) (lf 15168225446) (lf 15168225446)) (lf 3424633))) (node (node (node (lf 918828892453732493) (lf 109962706092076) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855780697969082534) (lf 1103472078591655956) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 130305886822541) (lf 666609712141336588) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007229) (lf 8191210140623480274976) (lf 2007229) (lf 2007229))) (node (node (lf 12416458901) (lf 100067101294636) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 134702523777060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1720518) (lf 101164465717260) (lf 1720518) (lf 1720518)) (node (lf 3375389) (lf 7674728331454972461094) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 9150449853951027707962) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1130531062570352702) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 7674737328758622568468) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 122058139484248) (lf 3342663) (lf 3342663))) (node (node (lf 125355399856260) (lf 9150611993433217990732) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 7231817306008113594376) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 7674584209669826576410) (lf 7315693613) (lf 7315693613)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p36282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185455c4ad38c2a2b4a88cd10f15ae0614550510f82fa060455d4ba397462d127f9c00507b52e8e84980a90cca3fcc819848f092e2e8c569910f17513fce05081d70cca18dc2eb91191446444c2468ff311cd44668738058a22702a40508a3ea1ff075c561c03d03f11abe13e90ff0ce219b433586670c7618e413486af15860cec19f8341059e42041b9809321d244540699113155e2d14565817d0c7218dc84980a901422da45188033091a123c03e801b08f20e5a88bcac902fa2ab2889cb4522262c0288ac15b211d444e1188b32a2071fa43744ac382e6063c0c5910315fa2a9c5618adb2223029485b510384fa43fc0c5818f032605cc04386710cda09a4332910315c22b245568b5b221a28bc019807d216e029c5ab846d16a6443e28d88e6a21b008c885c09f009244260429091a1221aea881c27d21fe1abc88181cd0316063c0c98173011e19c4336826904624414332861516d21a7c84e8b66a20f09f4882c2cf0425440e13e8213059e2cca880c7cb0df51a7e332891f04321c9434f86d5010a0294560851b15e1422600a90b100321994047819308a22ab45538aa1156e2aec118851b123d1abe10786aea10319c43358667010e02b484046af802a42c400c80110ce219b413e90ff04d208143338665062a0cdc844833f068201e404781730326062c09d84510d5e2ab45558aa322062a9a357c6710cda09a488091050d5e2272882cb5316122bb4881c231014a424a357c6670cca222c45788e70546193c16387470d5e1d3c176851b161e08c45ad510195be2cc45638b43167a0294063851b21a543fe33381df045943f61a081a2a1f7199c1a890f9859e0cda87bc42309fd1a9e38f86a70dde03ca87ac2770cce18ec19f833b06a20b5a879c667010a424c36b83410d460cdc38e82bb040d43c61a090ef85760cda852d0a50e3143b60be80f2a1d709f416b50e982a242f2873c5ed03fd439634d86e901e9438e3f48718a1c31fac37b50df8ce219b4333826d04e209ec86d50dd84e2436e0ec822c8eeb1fa43ba50d98dae1a8c3bc83d8a1af1bdc86ac7eb0da9434e08f90d18dee433e34f90cd8daa0212865c18b0cce09dc864c3570675431e34d90c58e0e0692860c0a52181420e338866b0cce420a861c3412183068c04290bfa1221c1a85ec6670cca04d285dc6bb009142e6333818b06a60cea85bc0c7216b021436b90b38d461bb407a50b1831e41ea857c0f3215b081c855c6ef0f961c7a854c0f30092429e37490a58fd21aea851c70921431fac370509f8cce080a84ec46d0899426e3558720a13340cc28150978e42021435586da840709ec11441fb83f60044101509583a2081a849c28b010a1cc4848c7e90da5423e01d8078a11b0cfc0c9908b8c7213f2844c667210f021c044833ea10b09f43e6c1d704251ace35987cca107022405a908186e60cea83fc2771ff93fc6009801903f11fee01c8ff08d731fec35c907d8fda19a283dc6670cca04e219cc63909fd0cde19c808d066d1ef628584a30bd21ef23a5c6490776152427746b78d6e1d2a82cd0590e9941e6324865ea0ef07840f18642a08f0c3c2a690468d6b1ad43f2507580da122a839c117028d41c63ed906f8d721fec836c64b0d1d41763ee873b8fe21cea2bbc6690aee41743f7506b8c461a3a834d01b0035419e35c875ea0cb193c34750638d721d7c1a350618ebe1d163fe8744a0bf15cc3cb905d8fe21eea39ec6490992152c07584f08d631cf41a386b10ec5416e3fd90598ffa1ce282bc2b5203b19a480e873ca07b0d1c3b086af0fde40f282ac6930c8a0b8432f47d78fae18b23ccc7e10f311ea63d487fd0dfd414e3fe87a8a0a31ac43a482c8a09f199c17f83010556089a826c70120971f8439e50498a9a01b40df816ca08f06f4036816ca08b0c3c343504384f2089a820c5490c060f0c24044c7897e131c1d4800d0ed61fa434c47bd8ca615cc25dc7df0fc21ef2258c4b1011612ea81fc64f06360b1a81ec5f90cd140ee0078017079940e60ed81d9205d40de17f902f03b240d613d82269ff30e347fc503389260e3422846638d22198a818c7e90e610c0e3338309060540be3338302a05b021c0458566a0570c343435029800a00041fc83d901ea409e3bd90258f961bba811c5cf0c8540862fb901f8b661f1633487c5203b1f843f9501b83b607743215019948a405e24a8450a02b151424350138c7a13f2808c6930cc53fce28b8fef1fe51ebe3f487aea01f1514245490b92160c244bf500d88560162805c6070d0d40262c09007892212e2802c297200702340e35001816a01627ffc42900b13ff605c8361052d3fee25287750fd21e327fcc49308913fde335866f0b2515fe2c385850d0d15ee2bf857b0d0d3fd624884b9010e159a7f9ca3b0a3629127f6c3871fd93fae2478fea9fe302dc21380589fdf06342c084910acd3fb6234848d08913fae21084b89fd319a41a287ef0fe21d827f3c54d06221a1a7f2c54d0d0d3f8e28f86690f523f863fe87ec9fbf19542d787dd0f871fc43e14fdd8c02090e12186690e5a1f3c3fa4fdb8c7218cc7ecc6071faf15143434fd5895212bc0494fd38fb63f463fe87fa9f9f03440994fcd8c7a175a7e5c64d0cad3f2626684cf00353f1e2fd82850c3d3f16151831705d53f0e14285fb04853f0624f84a313f5) (ReplayFast.packedGroup 6 0xa628fac0c702fa0b9c160811d23aa47ce88e86f8a3e340c44be50d5801a021486a869ca1b71edc3954afd8cce2bf486d8b30a3bf07648ef51ef812212e28f3c17f23cd1dbe3ec876ea3db0764136477f8eba1dfa8f5c351052d47a6333824d0451479e192811d0eb61edc37e5133a26602128f2c03d04a6478e0ec81f8a1af0b9c04290d7023943e633390f8a3c3468c1a551df8cce092411551dda2ae068a8edc1d7220d476604b80630096475e8aa86caa3ab031c07951d385ce085a8e8c27706752b2e0798acb0435473e83d80c902e1473618c8344a39709cc11651c98c4a1a3a8e3c6672341471606a8106a3871ffc3a7c7f10e9d470604f8177034603cc8dfd11d0e1546f63e58728a37709f419d51b9810e0a5a8dbc0b9052d46d63ca875d0da146ce39591b18f6e1b3a8d7c095052d46b6057825b052146ae13a8296a353192c3dec5530f79469e057825b227946960e28592a3471f7c3b151a183be09e4116519f8ace125c27f46a98e5600343db86a8a33b096c14a519b84ea084a8ccc655232f19a43ee87f10fdd46560d19193a1661c2a8c8c63909f5424604290910095463e338866b01fa04041b646b58d6a1e6a8c5c2750f9912ee25d8574a313192c32a517f843245ce8598726a2e3164c2b3514da29a2c5a3d5c7f10f5545ae20f84b4a0c703cc565d11d0e4d1d36831874c840b199c10288af159622fc18c8197068e46243b04acb840a45ac8b88acd06a62b2a8b8c2050cca199c0c481b9026945ae33388af0c760c5418f889d05ba0b523efc7e10fbd419e36d8084840b199c45786710cd6081418a8319063e22fc44e8af585ba0db2102c667115e419c10291731582063c8b5914511e609dc3258ae122fe2bd43a685e122e145ce102866f0cd6462c8b588f30c9645fc3a687550ffa1da43ed88050cae41b42b6855122e5419e83387ff231b1fc43a791748f2f1fc43cb518ba0ce1ffc8c4c7f10e9e45fa833c66511ce19bc335906711e641b42a8855322e7163447550678c5e19ac32f47ed853e0ad2102c667115e19c433587ed0502419c45f836d05c223cc8ba8667115e18dc3a887e10e920b7444e82a30c9e0b1c10291730bc21762833c667115e419c8ba47ed968e1fb48bfc66722ea22ba3f6c74d0ffa1fb43078668a2fb08b459a50318682199c8bf917c8e471c8c818828aa303199c8c05187920a0c64484518583a2460e89c9094a30325f48bfc31f0632251a833c34520ce1d328bec31b127145ee14f82b2a2f3199c1158229002a023483d517785460c7c1765115815a44528bac29f05d91b8637087eb0d7945ce14f82ed0e9a45c63fe87db0ca9420e04380b3210545be08c855515ad45b6055913094fb03248584a7b810e423a529ca7d14f6293409e8a5294f7050c09f8a7a94fb29f4560814114ad45163339144a2d7199c17082df066d451619f82dd0675416614f9058954345145508175154545a610c9167810a435439251598fd21c8a8a1d1592286297a8b2c01f0091458e3328b3d20662ce28b0c0850dae1a8e351871d224143ce13d8667045208b411781c921e5457e332844d2292114c8aec01f00c9456e3ec871ca2b308f41198af8a2af1c2c8aac7d90d7d454e3328a3b206628da8a6c69f22a61994554914d02ee061456e8b2b1fde18545945153814a454c56e514d8d3e2aa404286d70d461bb48a680f4a2a702840818a28a29b0304063914ca2a302a4042505985664164176514f8ffa1d32889c0a10136444c3568a1ea29b42c4562514b811e0cfa8a4c66520661134536846d172d451e05280a114492bd63098af4a28b05dc0be8ac0a28708c452d51418042012285cc6670c76062c85c82d7067d1b263f586c89fc318b43348fe10fa51ae635c868ea27f1ae4836513d807a01e289dc1d1224244e610c871b226f1fac392513582ea04fc042806522671b4c3f486c6a26300cc03c511f8ce219bc019803502dd1ab6246911e8d571dfc04286ad0db91a6e38c87210d361aac35d877d225144be36b8084a25b185459f512b810a1b4c36b869b0d461aec3bc91299fe6013286cd0d90109449e3ec8778a24b1c843db877ca2470724116512183a2082288fc6652139446e338866b0cce18ec16b8373066d43a61be83e095a309ec1164a658cce0aec19b835316891abe119809b21251a7e357869f04fa19c4335866715a229941b9833706760aec0b9818f21d12b4e063911894cb2b44357869f04fa199c0c5833b067e0aec5698a64a20b012400080f2a17b00dc8064ad3955e2b4c0be80c701364462844c61516d12b4e56581b921792b46357869f1689208624680928d3f437c84f827d0ce219bc3338665059e42e419f8213011e05cc0c9818f003207240eb816d08a22b4c34f8ae11592298c57e8b3116b62d4c09f851b046e208234fd08915a21a7c118823314b52b46576911115a14226338866f02da199452f8af9158e2b7c59e8b43047a04fc28d882095a7427c8448aaa8d5f09f435781d7220a19c4335866715a605cc0c7818b06e60cdc15d911aa23b1f64376511b968a43a65578ae31596031c0529118a103021437687d90dad2b4e13e90810d5e00f4338866b0cce0cec049834106e643a487f822f15a5446604286d70d461bb407d4ba38c2a28fa39bc6ab0e6d2b4e3328ba3222e44647f78ad302fa)) (q (ReplayFast.packedGroup 6 0x485e0ea9211810e023414a520f82e64362905c0850dae1f643bc83f723630ddc1ed4fe1810e48c2563d21501f6471c56381731fc142be07d91c715be4854563817314be04fc7f0caab23aa465418b81a2961f0f5c8c84afd8dae1f643bc8375241d2b261fb804a94c743ec5b542c3a1f62aba0eac0fb0586075434f8b4683ab03ec8e382c31662485456482e702e6199433380850daa1fac392878514c62d3c8198b531512266410e821b087a1a2c28e81d383aa074c569c6011fc12a26173800b0439298e0b980850dae1f64376921505862b2407d91c716620b9c0b986710cda2b145708aad018e03cc8ca82bb027604f409f8a8914c648441348a7a958b0f5c31c8ac1831a140a499c40122550b0e499921501f6471c0b9869f158a0b0c07d91c70d3e24cc90a86710cd6199c5698ac115be0dbc173897c95a7063449980fb238e0b0c90a8173010a1b4c36c87e90f961cc43ac868d244a2d0c173832505764844587823105150b0e90a80fb12661a7c8e38ad315f90af616182bd1fc1425e0c690938d1a2d0a569c173040a40c415d8b0115a62aaa580c2e70cce22ba57ed1c702e62b1691d8acd166a2dec5588085018e1b543f586f70e4a1e14562851b08820e04005812507061a2410c82e9046a3f82562c173010a1b5c3ec877924312a0e07d91c7166a073410c493381f6471c338866b0cda065c34f836f0dde24cc1a18a8303ae09a44454a8381f648545668173011a084c15d8ad3156124ce07d869f0cd619c40cb836f0dde05cc84946ef850a22fa357c6d3010903ee84580fb15521bbc35782088ddf023433381c903a208b455546af81f60634551809f02e6425a07dc63b15062b1491980fb062a0b6c57e82c11266031c18a921502e61bbc0ca8b010d5e072c8574b01862a4854333819516d62d6c1b091fd236224b257eca83158a48cc07d82c10c760c5416d893301421a3457e86ef8dde24ca57ec66715fa2d0c173888e95fb05cc0468667045208bc8494933a42a1a3491246af811a1abc1738afd12660d848fe81170aa620a40d8894292672ccc8ef8b008d5f1994333920b126503ee90a80fb159a2a0c5728ac5011a48ec91b923324722d843579215159a2de433282090e421edc3be921716ea146c4e5523d810a42e636b87d90e3a0822357c173010e023433381af06c247ec0509093045e08a459a86af0462299c89e8b0281f702345418ac5242a42e456080fb02e62b8c1a88ae101422b84879916115bd48ce5419233211648ee0c6819315c9485e0478665242d1f563f887d50c5948e65bc80c702e642ba07dcac51506023433390b9066e0aec07d523796f642e45785233958a18ec18a82c105b648ca8d8c08d0cce0b9c08b8b43045a08a48f481c9045e29d41038097003e018c8d88720a467199c916c319111d1bbe16086eea24708bc10b46ef831a03ee063817301f61bbc3e5871f2245489656b818d1581482e3338553036a24d2904c31b241147f6332866712820c7c4bb4ac595062b740c68b2b011a42e43468b1c95072a0c912809f158a1c2c3ec86bf0dda01240b98ad5800203d2562c09f15aa1bbc3e58ac495ab05cc04f81a9032648548fe8ad70ada2b528fec173162f031c07a4af7a2ba488a562c6d923f92a0e5418af724152a0e57b9215244a027c0b9808d158a2c7406391d5245a47043768a5d027604f43ec8a830eae29ec58b8b1322fb0b9c1924af7832e485431d82db244a027c0b9808d22fa2b1458e80c7245a2974919813b027a2a0c53d822f162e2c4c1739237234e2bdc0e69173042d48de58e86710cd60dbc8c04b17845e47a41298b1715ee48d6011828b009245543995233a45a297490a8ac5244a027c0b9808d0cce068c8ca870d05ce1f2c5898735045247a4117828b162d48b690a8ac5244a027c0b9808d0cce04fc0d191950e1a0b9c3e58b130d9a08a41179229803e018a8cac0c7244d45f690a809f02e60b0456680c722fa04ec8ca517d8582027c0b9808716de45f400e801f0046299c5818079234e08bc84991faa44b027c0b986670682489415d833724520b049168b6f221201428bed215159a031c04f81730096457687286ba96f3023433381c903a245f25b7c3ef24662ddc8ae8b6f08162de2919c41116f1457690a8acd018e027c0b9808f010e03d437487e90d8e1c1c91981a50ad212cc229847922ba299a919c087027a04fc5458a67007648c623c807aa45b485433382bb066e0b0456680c7013e05cc09d922d245f464c0d2522d8ce219bc0cb921502da199c15d833705822b34063817301ea1ba43f486bb24562de41f78569011e021c2b88b77081612cc23c8b6ea457027c02852298682199c91282bb066e0c6c58e5227823a42cc37c5225813e48540b9920b15a62b12911c0230091488604f90a8a417027c905521f804a012a90ec6d90109486e012840d00954866047866516ea485e819845116e20dd41f0521582220812909d10d15f1484604687cca41f0fdc1ed520d86820a5a905c1732151448e0468667212a081c8918adea15344143db8721040e001c00190a8a20b1b0c37891048d4f030c3539094a413199433383191265481e09d81a4a40b1f2c3ac50bf810a42fc0d45203810e023414b5201845e0a428ffc0c301e947f60b98084a3f72d1c1608aaca3f343f414851f784b6) (q (ReplayFast.packedGroup 6 0x1aa4595817f010a2ad45ad86150c262ea45d88a87011202445608b9d083e12d422980850daa1fac3c2843d001648f2560c17f1577021436b87d90ef243a2543c667150e08b255ac6d50fd61a7436987e90d8e1aa4333827323d208a41168a75045e072400f84398eb2018c21c8a91822a0032547cb7106760d445b14a89891a02f404946a98cca1aa48199190824303ec04a80a1012e028c0908093091a2d5c8f48a728eb3007c03346a98a3606043ac8a8f167a1a345ba827d0d522a22547c7590a3609ec3468b748eb3146c0c080fb0cce1a345ba833f05761aa404286d70fb21bb43ac46a9813e02843548aec9517022c14b4a89a2c22c92543c1c9247924ce050893294df0df41fd83da8eb3475454a46a9a1962d4a344c00907b10e06118888a81f7081407d818d2115075653a86ad175104865a18a5f167e146c3568b3c81f70484050809f01f62b840ea90fb15c50756090809f012e295c0518aef0d5a2bb407d91c715be19943338ae503aa0b9c1bc899915d210e423c898c83ab048404f809714ae03ec8e38adf01422b8457282e71546031c0ea8adb03ae0b0e12d8ac283ab008c0e686a90439048610282c301f6471c0b987590242062c0c680850daa1fac37b87250f0a19940ea903314de2a24063812505ce0ba45bd8b75088210fc005838107061a24569821883ab2ad459c8b71018e0b9c09241218eb205cc545819303aa2a1c868811f0242031c1738ab0950f05cc547808483ab04ec54382c31516064c3ac81d502e6199404286d30daa1fa43f586bb0dee1c943c28a9120662a24063812505ce2b945ba8b6f088200140254a8995622adc544844095232dc41738a90950f2a2c0c98a86956743ec5994a8b81f607541618759238e05cc0428a8b21f605cc04286d50fd61e143ac8665156640cc5638009018e110455b4ab385862d8a545c6d50fd61e1437b81730cca2a2c090811f001229bc1738b71206611045ba4a8b810e199409d8a6f15662dc45729033027a04fc5ba8a8b14ce00ec21f845300f52ace332866714f30b9c4cc4a6fa1262cd236ec6dd01091d6616180fb238e05cc3328a6f031606345418759010a1b543f587250f0a29e481981d30a3b1a345d241d385ce1474544821b043a10f434581d2952b2aec28d8ab694f31a345ce4a6f94f229bc0b980850daa1fac37b8725151e2a54553c11d1537001c10e4a9594de29e454786d70fb21bb40c9817302360b9c57c4a8f8dae1f6437686d30fd21c1c0c980fb238e2a3c59a4a7994de064c08b813b058607540b980870cca021436a86d70fd61f6439287850dda2a1c548903314f248ec5768a89087a086c2298061045e01fc52b4a79822a045c09d81d501f6471c0b9813d027e03d453c8a4f234e2a9a548c13b15d604f409f8a9114da469c53d9097160d2a1e07d91c702e6021436b87d90dda1b4c3f4870703aa2cd456f90af234e484a537d21502e6199c0ca80850da61b5c3f487d90e0e1bb45378a8715762b045784a8782e6199428d8a87206642dc55b4a87858605cc85b8ab494df03ec8e382c302e61d6404286d50fd61c9409d81171536045c09d80fb238e0b0c0b98759010a1b5c3ec86ed0daa1fac39286650a362acc8198aed027a04fc54a8a8714dd2ace08a817301ea2ad254dcaf1027a04fc54d8a75150f2a1c53d4a838cca2dc45bd90330a362dd23acd1630a362d0a161c2050cca199c56282c313322b14161875902e62a0c5598193232a2ac2559c173010a2a0c5628ab295072b1408a8ac885872a0c0b98afd010a1d640ea80fb02e61b543f586f7023e031c1618ab095fb2a0c0b9811b010a1d640b986d70fb21bb4559819315f303d45584ab38dae1f6437686d30fd21c1c0ea80fb242a05cc333819521f62b8c5598ac1834643c48ea4ab3811e199455d851b156e114457e838715652a0e1eb863915822a0c0c98b0e95932a0c0ea80fb21f62b1e0b980850dae1f6437680f5155d2a0e09d875903aa05cc572813d027e02145458a670daa469c53d87eb160608bc3928a82950f08bc10d4759840a2b1407d91c702e6021436b87d90dda1b4c3f487070eb22a1c547cac715bd2a1e3ac8173010a1b543f587250dee0754043808d05ce0474003821714d308bc14a4759a42a03ec8e38173010a1b543f587250dee021c09d91230eb2294c53482e72416049400380c5042e2a3c117803f00f129a656f813d150d1d66891813b159203ec8e38173010a1b643e587590daa1fac39286f703aa021c57c82e7166e04947f08009000e29a410b822f00f2483c1fd8a7295f304ec56480fb238e05cc04286d30fd21aec0ea8b3f15be0fec09f8a5f234e2be4906c0230095448e07d91c702e6021436a87eb0e4a045c0ea86d70fb21b643e58759166e3f8408a813b0dda448c90680f51545483609e80f514f1448e07d91c702e603d4553caab149e2a9c53d9097839a448a7f0c13f15be2b6c0e68237042d29a60b980430076482c5344b3781f605cc043808d03ae4832564c0fb238e05cc04286d70fb21bb436987e90e0e081490b909715be42bc56386d30fd21aec0ea80fb238e04ec09e91a7150e2be401d80231fc22b2459b5217840a05cc04286d50fd61c941739219042e08bc90b5219840a0b9c07d8173010a1b643e5875903aa021c04681c9241b084c15d920d0649) (ReplayFast.packedGroup 6 0x2cae24b8b07960e2a5628d8a9505822caa5cec2e71737199c49c4b97904e0c6c41c4a8981f6199c5148ac71441075610280fb0cca28ac59a8b13155602d4531909303aa2a247f7842115be026452f8b9380660162544c665092e159c07d8a2b016a19bc335866d167e164c04e8a5f00662a242408b7b883a0162544c033016a06ec03d4a7996f62b9433786650cd6163c5c98b768a3b298c1eb848f0a3a19ac337858f15122dec5788ba914f2029c86781d29513199428d8a890d1a2b945c9c56f1421147628e8b74971b03ec51280a7147d1b963e586e497170d0c0d14b8383061b6a07dc0fb04092dbe16080f295af1a3456b4b698eea1aea3e8c7d10ed21d9c1a54b6385b648248fe4b41816201fa59cc00100912cde117828a95c705fc0ba8ae315592c3e35d805081f7199407d88e69613072c91e4a8995122bf4583c68d14f12bf65bb848f16e12be604287850da929e6332866714f22d0a577c17f02fa2ac256ac37d08812ab60bf818116f52a86001804894e71ddc3c2c7eb0f0929b613980928ef302bc049404d810a1b4c3f486bb009a000c91e46d78fb21de41ef443994ce2a1c59a4121810a1b5c3ec87790da61fa435d811b87f644a207dc0fb024210e408d8095013e02840518ae314e609dc8658aef14cb1244049411b95422994550811b024210e40238a6d15f243ec0864aa182361994090811115f22ab457e8fef1542446c8a680850da61b5c3f487d90d761bb4583827b22c2012456a8aaa960f03ec8a24afd96522d5c55c817d22c243cc59f4aad95f203ec87a4a658d3e2be208dc49b0cca048407d811b0ace19bc3358af915fa164c30a8111222e2ab40638a6522312bf633285670cde19ac865859295f310e45588aeb818e2ba60be90b495c719945bb8fef15c92a3e0578ac094db19947f790cb16ed295e33284508237048424b811b1512295c30a8b4e94af03ec04886670872048424b8a8f023710e40908497092218dc08d8b7714ae1a7c2ef4a5781f6024433384390242124408d8b7706760d445b4411b8872046c52b869f0c2a2d1a08dc4390242125452b811b16ea43ec5b3411b823629b4045809114de1ddc14a87eb045e1c9410d411b82421254048843901f6199c08b811b15c62dd419f833b21960aec1a08aed23822ada571c11915b7021436b87d90ef229ba569c37d07b129b621c8a6d14ae471c34f8b34956744b45984a6d8872295c8e38ab31669295e090849714c510e609080fb0cca18ec33383150872025404f80a1012e028c5398a5705ce29b45448ac115a63fbc56e82db158e2a8a569c3150c76199c55c8b2905b62b1e16089389513124424b8b9694db048421c809f01460284539809501f62a245368ac184ea024a539c66515c23fbc5ab4a578cca29cc7f78adf150e295a539ca73150e2cfa544c4390146025c050812109222d5c5398a8716022cfa0e9c7250f0a074a536c3d714c718dc2ef44398cca048407d8a63092a159c2b48451070e0dd42268453206610e40bf80850da61b5c3f487d90d8e1e343bc86ed15822e0c0128ac714da2a245a78ac9229208cc0334ac9880e1292544c66508a20e1c226866d04ea2a2404980af201d2b1e5318665024212542288387206603ec2b3844d08a60dd421c817f010a1b4c3f4878d0dae1f643bc8ac11706009436a87eb0d3a1b1c2b481d1001a04548af8b9b158b10442524ac187b20ffc1fb8b8a95230d0c4be4a7580a2455c0d44a63887205fc04286d50dae1fac3ec87250f0a1bb40e98b17156d07560bf81d48e43022c354c091052910e60bf81210872199424a845106ea006481986670d5208b413980850dae1f643bc83e114c51aa6332849508a20dd421b91630d561aa221cc17f010a1b5c3ec86ed0872471c58b8aaa8d530f641ff8b40887305fc354843902fe021436b87d90dda1c84536cb1715511c8604286d70fb21bb436987e90e620c5431d866705b629b4390822b045e40c41454a6da3f603e45564a638da61fa439886bb0cce2d3c531822f045607649118b0694c7199414583430c2a2bac7f78b968e43072485c4439810a048407d866704e6477c5438229045a08bc0e4872114b610e45c94a5b8cde199433584970ace024c05e80b90b2510e636a87eb0d3a1b4c3f486c7160e29b401184388e43021436a87eb0d3a1b4c3f486c714b6008c91e8b2514ba0df43904a5b8daa1fac34e86d30fd21b1c5848a5b06fa007c390ca9100c51aa60bf86a88db70b0485446a996262aac0eac0c705824462090c6a90e4204840ea86db16f6443c8b08a628db729d40eac09701460752090c6a90e422d0c09086db16f629d60bf8a7482431aa45a18721014204841398b5a94eb29d4332903322562e7253ac66520662e741fb83fb171a3fb45d447218d521c8404f80a1012e2bc45ad8a7521962dec5438b4305ce2b0413a8ffd16d52b060508b5b012e29d45438b4316562ad60e8821d0d461c9a543c27323d11c863548ba5150e2dec3908a639656298c34f47218d521b6c5a181110cce45848b788ae8db703ec33391c704f6427c595822d067e0cec11781c905760d0410387210e321edc3f486db0e620214145817516b6432c5784a878d5205fc04286d50fd61c943c28a87238e074c5a14a878d5205fc04286d50fd61c945958a8716860b9c0e8821c950f)))) (q (q (ReplayFast.packedGroup 6 0x365255ccab9159a05fc5598ee51dbe36c466d82e7018e08cc5654ab382fe2acc56ecf151b822b5e17381d1018e418c10e4ab395660b9c0e8821d0e4e1f6438e9094956705fc6dc8ab3185d2b3677d8f431e46340c563c23322752ae67058e1f196a385c1199184956f2abc10e4ab3814242a2558c56709a214e2557d1bd0df52a8e1608dc117d636e465380a105ce074400f821d15131c9c3adc7d90d7e01223abc7b70eb50dc60bf917d212a1c743ec875686d30dc433c8368950f3bc4518c2c11b8d26660c190a890db065413b8667211a18ec16b81950cce09dc1a891b906751bd63f486f4905b026c11e802900c51b4e05291510ae2431c36946d9818603ca21cc26f07cf02bc14b43e585ba0a5a102c6672395074e07d8a30832b4854102819516c2065421c81d2832b0f940e9863b07ce065408182d5156106560e983e7032a21b21f3c19503a603ec5178665157226620cac1d3032a18ec1f286d902060b54558819503a6471c36c8671105a19b4543826f006602e402c81b315820f9c19c4a878172297613a82948db302e413a86d9052d20b6081882c94a700641e9482d8c760b548c546d981f60d8451843e5832a074c07d91c71456040c59941d3832a471c07d86710cda0f940e98a33168e1b6405b882d00b200d401b8033223e09a48a18a53104920b65a380fb146610ac56346d983a60f9455741d38cd619c41f2836f032a471c33381d316a62bb452e8b3c83a719ac33883e506de065436c81d3016e20b41738a871545297e0eb81fe905b02dc335867106de471c5988adf06860ce42108b9315be19c4337816d1512297a0e9c19507ca19ac338836f0db2471c55982e7150e074c416805907d20ce2416c66f0cca19ac043808b22e1074e0e9868d05ce2d6c4168af0950f199c01a8033223e294c41f46d9a38e03ec5438a2e87cb1b640ca80fb07ca28ca36cc1950db20f9605a8275238e19c4335866d0c720a5c14a836d07ca09bc019805914cf0fa427f46d981f6471c5808a2a810b021436c87cb0f6a155a36ad16704390f9616e918a832b08141f2819516c210e607d8103146506561f2819515ca05d45668b61168e2b940528b1d010a1b543f5872501f628cc55780b708722adc59a443981f628cc338866f03a20864117823314ce10e48984acd968e2b1e3098b7e956f02dc338866d0cce10ac85e8059002200cc138822a955f2d1c30a8b76949f00dc02c43e5832a199455783e51fde2adc8448195155e19941f28fef149d2ae67f789c6956f2adc5a24ab18cce0b9c8f84a4f956e040c4e3c0fb17450f9655783e501f6293a1f2cab1155e03ec1f289c714892ade07d8103145d2ac633581950ce20dac557810313312abe3358671032a0dbc31d82db20624602555c0c716dd2a8e52d8338952319c4336866721ba08a21f2c63b07c92a2609f884c950f03ec3338a2b144a29761738a90949f293c51d4a5b88420162527c10316cd271e0818b6a90db19c4335810306d520b63338a9087cb146c5b141d38cd619bc2c7866516622b7c5a18b3f0686146c2b789c6832b08140e9808d01f618dc3338a6307ca28cc0ca882d166906561f281d3163a2de407d8a3314c605cc0438195247621b42108b9301f628cc5338099010a1b543f5872500b2086401b8237160521b60e983e514c6065491d818d01f628cc043863714b62ddc5ba86710cde19b4533848702da116409f8860832b03ec519819502062d821f2ca6303a6023407d863b0c6e199c1f28a3b164a0b6c55b82c1173a2cf4416ca4f04590f9653181d3011a19c4337863b0c6e199c16d886d031a0f94543822d02da293c07d8a291442289452e8a1e87cb074c436818d0c760b6c531808707ca20b42108b930c760b6c1f286710cde199c0b68a8905ce40c441f897d231e294a544cb1314be2aac56f8a5d858204fc41a482d87ca06340438637105a296e0198aa90bb121b631d82db14c6074c04686370cce21b41168999149f2abc2ec486da1260b9c5838b9a905b19c4337866d0cce121c0b6882d05ce2e6c52782c116522b744368a5c949f199c5518ab910da293a416cb3f15be2c4c52f8aab08b204fc160882c90db04fc22c883a887304040b543e581f628ac1738a8883a7074c13983e5159a298c52d8ad687cb199c0e98273045a03ec1f28a33016a024c21c83d7155e2bf43088b7e8873074c10a83e50872477c581802916ea199c139822d03922dc41be8ab1018e003434e87eb0eee43a21f2c66703a609cc114822f150e477c0bf8a63152a0f944364aaf816a0044554c42300b121b607d886d14752a5605e8a83891e024a1f2c1d30cce09cc1168a63002202d404983e500b129e605e8a64933303ec3468a4490db03ec51f8a27143e00a422c851d813a0756899806683a7074c577820483a703ec338866f0cca19ac336820503aa0ce40e98a33016a2d84081851d10da159c2c9842100b200d401b8033223e294c1378b0314ce08dc412486d81f628cc1eb8665150629e42108059006a00cc88f8a5310d9147624b851c83a718ec16d866705ce074c5928ac7156d074e173863b05b619943338b9d165626641738a89173a199454a8567155e2aa40e980c70fd61bac07a4aaf816a0b9c337866b0cce0b0455781d320621fac4be86d506c202142c98aa30842026402c8033149d) (ReplayFast.packedGroup 6 0x1bec15d87f91546314c73c87cf1b9d2a8e0e882bb212a1c6c89b821d05ce300c6f887cf1b291fe60e882bb0ff2314c84a871b213644dc3618219045e44545808d6c8ff30aec0e890950e36426c89b86c3043a0864173822f180644545808d3c8dd31fc43fc86e91e8639a470f8f1505ce074410e872922022c746b081011e752a8606287b68dd31fc437d82bb0dd2373c7918e2d0ffb425438f902516d51fe637d810305b11fde89283da8fe31bec15d8e0b1df63b7c77282e702fe1fc466d8aaf0466086c394920516e20d0c72e87f581fe3bc23f8ce0b1df63b7c77286fb05761fc46138aa11b611fc677d8aa31dc91fbe0c29172898f026489a44c5898a131a3f5c17722191fa60518ac88fc3199c81b47d98172401236cc1770db11f5e0bb80f48f9f05dc91047cb808207e23e3c66520311f063f087d68e931f843a447a18fe21fba350c7d90d411e0e3ec87a08e2f1f6438b46e38fb21b8a357c7e90d5d1a663f486988ed31fa43c147678ed21d9a3aac7690ea91d0e3b487428e5f1da439747058ed21c123dfc7c10f7d1eb63e087ac8f371f043cd47038f821c0a3c5c7cf0f151e063e787808f731f3c3e3462d8ffa18b23aec75d0f711e9e3ae87a68f2b1d743ca47738eba1dca3dac7cb0f691e8e3e587a28e1b1f2c386469d8fd61a723b6c7eb0ed91c563f587148cd31fe433447f38fee19a23f7c7ef0cd11f4e3fa86688d4b1fcc334462d8fa618b2006c6a500191a86350800c8d3b1a7400646998d320032598c09f16612dc6173817f06492dbe0ba80a1004204f45984b6b818e43b258ec1751639198e322866296c719148084b61808a3ffa5adc0b71fd52d4e05d90088b8f191c2e342ff8cce0bfa32ec6450cb913c632484f08a6b199429a45378cca14da29cc6650a7114ce33285328b8b191c2e245cd8c8e17322e4c6470b91172e32385ca89ef192427b44f38c9213ca277c64909dd13d632484f48cc31914330465f8c8a197a182c66706090c06333830085fb199c17e486d886e21b25a2c0fb22a52d0e01b9000967f02dc85e4a4581f62912521c0fb148528fe07d8a3e947703ec51d4a3781f628da51ac0fb146928be07d8a2e945703ec5154a2981f628a2513c0fb144d289607d8a24944303ec5104a1f81f6287a511c0fb144528ce07d8a32949303ec52447238e46086259bc0a5166b450438cc6bb0fd21c648904b338c061a1a598d1dd00912cae11781f88d7f1c9c3ec86bf16012ca65eb814117852abe66d8d59046603140a0821b155e047258ec0c5027a047253ac571082229d2396c7cf0e592c4e37b81a2960f359c580c0a1228105a623e857e82cf05a43428166956f181c1344aa7954e04fc09e8c94954f33040a08d488f6f05fc173872b956e047237bc70d0e121f2c3f587290dee2a9a38ec695061a3f6237dc6fb0e3a3bec7a18e2d1e46373c0e88acd1cf202945808d03046604fc10c872b0f6e1b3c03180271ada2c0e0808f5c96033d747168acd018e05f456b803301562dcc1178231226201f4764854d149e04040b58683061e0b8c0fc81fb0b3a17c41de85c495af07448bf4acd82063d7238ec71d1c3e3b9478a8ad71b811c76374871d159a385c6dc8ce301362bb47308343027e2bf60bf8aab237e068a566c1d1159a3654653817f05ce026c119821d0e561edc36786fd1b8e040c6ce813f00c6000408e4acd83a2060c1608ad7196a08cc10c8acd0e4d2bc639386ed8fb21bb45554ad78582060c56b471d9dbe382c6d88cdb02fe0b9c063823304361cac3db86fd023a04fc0a08e5d01fa3562374caa30e3a385c3748db88e63181c24046e982fe02ac55586e90fd21c1c3988aed1cc202941a181a302762cdc8984aed82063c7238ec71d1b2a1c9457680a51be12bb6160818303a21c946f8834315da2b363ec8acd1c4d2bb6055870b0e4e068c10c813b045e44c2566c6ed0db22b0e0808d3c8e4b040c713471d83a20b9c10e87270e4a1f643f586ed0e3a1c2456180a5159a0b0484a4acd9b8e040c6ce4ac382fe2aac6e381031b3a0d0c0d1813d020234b2555c17f15552a8e76f8e0b1b6205fc5518ab3014a39746d880c705ce02ac10d8ac3050604ec8f38103150d2ace0639172954736c4063817f1dbe0b9c0558aa302762b32551cdb1018e05fc173811d0df21bdc3ec87eb0dda1c248ea8a8702062e2c72e46fb95461bec77d8f431c5a3c8c6298dcf018e05f45598ae51ada00ec0be80a103a22bbc911804900a22bb4764802507de02c40368f871f220fec2098f8d1f2a0e142e083ce95df031c0be915c95db02848b480a1009200947c38051045e01f423c8f9108223e4a572c0c715bf05f4050915d22812ace89d80a1045e08c4764803d00f202c47c880f51f261ba420887e9161d1bee5518ab31dbe382c6d882e702fe031c37d811d15be397409e8d5922e600ec10e821b0392073411781f91d352b7e09d80ad159b45cc561c21d04360734117913d1d351bee17386fb0f961ca410e821b039207341178ac31d352a860bf80a105ce475437487e90d7644143db872b15420872559cab3058236546dc8ab585ce2ad255cc0c51a592ace5598c031c3e36544ccc0a113312a8e5668ab9150e2a8c7728edf184e382c66d82e70142007c119821b0e561edc3678063027e050472e8acb81fe3562551c2c11546)) (q (ReplayFast.packedGroup 6 0x3d3e1358df08e672b2c0e88bb1183602943998c031c8242f469e803b1b2a390c0bb84110ae245a4028822f0d8201e438692068e67306c56581dd0e6600ec01e86be8e671ccc879822f00f201f40b290ed1e9e43440fd4f4f9e9e378430e8de49e9f02948828f4f221b104c2088fb8a20b02947db8fb515de43ee20a8050a1db433c0528da71daa43b476b50f382ea2dbe0528b3783a245a2399c175014a065c0e89169045e01e403e854d02d619e418781d1014a05d459b91690e66360c1428b6e966f2cdc6c04c1b959607445d886e9062a09ac6018df1219e03fc69e8b010d76456460d4f4f95de014260dd05904392ec6055803318362ec47728e1f1e2a07440818e69020235847a9813d018a1fec02c8f47084200bc26f86e51e9d2ec660d803301562ec470b81031cc205d40808d5d1e5e36e409e80c51e4e016281ec56d245d3c9e21390f31e4d2ec656581d11762040c6f881011a7a40f46ca80c3043205dc8b950f589be00bc3724acb9596382a60dcc1b1c3e3d4408181011cd235847a98175014e43d260dcc1b1c2e3cb40548103020239846ae8f2f02ea43d609e90dd8ae242e635790c498372ec47058e4103a2040c0808df11b2a05dc60d903d806602ac117823100f201f485c8dfc983702a48b44bb1808e077256bc4df01c11cce0cb85710b261c8e14289ce83bb09ac0ba8acb0dd2077401d87330112021c0558beb018e1c8c5f58ad7045e08c460d833f067a0c1c564d03903f128e609d80f08e671ba4565826b03ba00ec052817503a20404637873318da1c8c5f580c7147228ec01d81d115ae08bc03c807d0276058c0b2847d17611cce2b890670d5e436c3838219034a08bc56441dd82ea07440ee80ab17ae04f406290dd0e6507760528175032e07440ee8bd70e4604f4062872b21260b9460d803d0d9e0864117807900fa15340b5830f0e4607445eb80c502ea04f45cd872a8d470694351870a95d303d48f9811e8d9f05d4394870d0d9e068a0eec0a5032e07440198ae9207a086410e822f04620b9403c807d0a9a05ac34181dd1b4e43bc3fe50f3805e137c07090e50dbd40f60528ae582ea459a399c08701120cfc391c2bb0ffa2faa372c37701c21b9400646cf86820cda135cacb03a21ba418a826b01421ccc5728cc10466086439190db0d9e40f43ac50f181fe33ea740c049003e33ea729c1d121c64564103821d05760b9419a4ae58e6609ac0508acb03a22b9407f8cfb151308cc00f8a8895cb1ccc1358acb227608cc64a8ae5194d1cce399826b1596433c729803d014236740be80c71d1e2b5c1178e81016243b47464e819b3a01f4063817d21da3a3423c8e81004a2bf2876c0c702fa10448ae805097631a1c5d890dd85ca1caa6a8c2e502391cce1358acb0e661ba2583d15500951cce0c580a103a2354401e908921ba2c1c88a815b045e1ccc10c83410e4e455402880ad01f62d947ba816908223dca583d0dd2242426c3618b068c5b18b407050dd9aa200f405680a103a203fc890871b213644dc36182191602014486e822f1b06104403e84791b0135468678ec1219e03fc6a88ae51b4d43760508b01009200946ba50d18c06170424050cf814208c45d446bf8d7e08c46a890bd8e322c02316d17b098218b439c46bf814207445d482190d7e3542135c26b15960a1c89d416980f605a40e3503785ca024419a47c588fa01f2135cacb03a21f1481b8cc1181a08cc10c90db0d9e42f46608aa704d6352281bc1d1206e2f0c11982190e4e44745f590c782fa2c5a857c7670cd140de07e810319f608cc0e882190e4e447481b426b804e018a133c26b0d06099a3e2c7c5215e303485ec1011ce542be07e80ff188d1f1656587c5215e303285cc54d02d61a0c0eeca4f03f207ec0ee83bd0b8a2cfc24050af83a22ba4377913aa12f05f46ce5093846244ea574c03301560d04391822f22da01f42a6830f02d51f163e28ae8a11b0e1420d83d0a1171e342525089807a02b4131815f00f12ba65eb80c515d22faa831d02501e91f1684490628b631f142d85089845e45b40dc86eea0c72b2c0e882190e4e447408190379ace371c062817d01e92dde1aa8b76a06301e407880810162410280cc06320231d6c3655009a2aa0142399c28b0e461ccc001875aa00b05d409e802116613fae2e081fa9fc3440c3eb4fd9816211e403e4f9588223c1a7a1c38507a12ec61aa8336975307340118a89951208625cdc2e5066d2b2e5658b9a974b00a40e68ba380c62e768d98218973739740528175216e36c25c9c14100c642cc3654b8b8cd21d9c1a3438b87160e243214b7f80422de602490a716d52dde32d82e295973bc43f88c2701422b2c6d88b29804203140be8afda2ba0122551c7450e711fc60818ef08df71c5c39346e98df61fc43748aa28ff3050455046e98dd21fc459487f91e46338c7308e171b7204fc04d834315f92dd62118a4e96531bec3f887f91c2e1ba46718f2305b236e415d809b02fe040c8548c2e95bb03fc59447f98fe2074437486fb05761fe465a823323051fe60e887f90e4e456c10347f9843a086417382331a051ba63f886fb05761ba43fc4aa385761fe67a18e1f02fe2b72374c6e90fe21bec3fc8e17154630ba564c13b00f12a8e0508aa2955f12e40b484b495473c8c0bf82bb215236e23fcc7f10dd2) (q (ReplayFast.packedGroup 6 0xb0e7058edf0586397477d86bf04d6309c04f82e716260d040ba81dd015e161c8fb8e9a8b0f073436a42c38d7e07740578edf1c16161c0ad8d5905863bec592c27706ae0a5a161c0c505861eda35fc1dd015e3bc459581dd015e04ec70585871cba04f46ac803b00f208bc8d38e9b1dbe073477d91d30e4e447435f80c71b611afe3eb8db08b0f09ac61381dd1de23b7c7058b2516460d842c28f050146161c83f8efa8b0f469c74d81cd05ce087439391550d7d161605787d90532161c2c2825f04c21a1a35fd1a71d36008c02586bf1f2a3c126b0c1930669346e2a486869a2f2a6c35d80490002000c3db4a9b85ce1bd48ac8a9b15c934261ab827723590b0e0e481cd05863a6a572c2e702fe047235fc3ef015e2c945918361052e0a64048825f0d7d09ae70581dd04d63bc466d80b51dbe2b9477d8b2b86a21fc2572cae502023562572c141018a0b9c0bf87f9023a07240e686fd1d36436c01b8b2b04351fc613b829684d707747058edf0fe23974778826b15ca3bea678c32b0125333e13b819314f130e613b80b523391bee0e682190df607ca5d2c1a50e1a00323a5c4c90e952dde2b884a4962705d45894ae586a202d413b8291045e00cc8d6810100b23a6c6ac81cd005a031457280a704323c143938421084e1a8478183771df92b96572821884d70b9c0ba803302023564062813d0e5607240e68e9b04b607e20eec1dd04d63cea57ec6c90e1109ae0ee826b1e392b7e1c583d09597007c09f8b3095871b8c365426b83ba09ac71346e9882215c40289157034909ae0ee8dc704d616fe0ba9110846b029485a41dd8dd2077411a8ee51c3e3c5467885bf1cd205d404c8ac31872007c57e4ac781321b043868fe903452b0e0808cf11c3e39a409f80990e323584772817503a2031439582e9062a2ddc88180f51b811c6611b8ba48b7f3c546788103187211ee00f8097047f1c64024423583ba1ba4565847b014a08d470b8cb503a208cc10c872722aa16fc70b8cb503a22b0c0528143004e2b7a11ac235158e338c00f813f02ea029459880490d761af437a86c900c608fc33487551b72031c3e78fc502392e8e14f82ea958f0744563801f17452b1e0528ca7018e433c6678ac7004a342468b85c103f608bc8794d179a2e029465380c7221e346a563cfe1009108d611a8ac71b712ec62318064958f08d4671813f185e05d40528197020235740b38f2f158e3a9c6898a4f016e2ec2689c0c702ea3c9c5d8d0dd1e592b1e0f5823d04ce201a372c0b720191a8e2a484f0846b074411a86a317d604043728027194d1a8e11a81d11746329a11ac1d10d4608d45d88101158e325401787fb1a1108d60638175014a2f0c119813f04321cac1728234976304040e88175014a065c55386e5004e345486e8d168dcb05d40528c95046645a2351c0c703a2065c5d18bc302022a9c3518c95016e424c6678a4f0ff610846848d171a26137c3724ba3814a04fc56f46a383a205d40528197154e2b7c68a8d170ae21a8a56fc233174511ee56581dd08f6385c65a8df103a208cc04d82190e4e455408185bfa2ca300a23dc1dd04d6338c7308103185e026c6dc801f222d07763748bb1147607747728e1f1e2a30e42df8e6908f62b7c7a84dd7879e306e00c81fe970b43945bbc70703462dbe159873b0ec20d1256fc09f02ea2b7c57ecdc1018e2bf256fc0b1003a00947a3847900fa08bc89d447b813e05d423d8dc0955f15c40d247cb845e45fa23dc0c721ca1aec23d80508b7f387c78a80ff1b82358401085be8e6703d4377d025001916fe0be85bf018e07443fe82bb0dde457402746ef86a6062c5a883ef0dde04ec0af872b206e1afa377c733007e1bba399c0ad00f611e4377cf5308163d1a367c48f09651afe0568aae8b7f3d4405190911ea211ee2088f5283bb2ec451d86e903ba3b7c59d8e17185e028423d8d5d007636e40be80c701fe39843e782bb0d7e3cb405882bf15ee3a9c3678f3116ee09940fd80790b7e058c34346cf9b7202848ae8051082a3cba35fcdb91c2e05f435786bb00a21044797447b9c2e031456f8db884cb09941318686857f02c40b2847b00f508d639386cf223a0aec5b541dd8e6602c456581d117621ba418a8c1b014a077460190bd1a7a00ec6ca87cf02ee0afc5b7822f046a01f423c8e37004a012435d91591f6a08720eec73318362b2c5d88a3b0dd2077435f803b02ea02c43778b6f045e01e403e813b02c6059423c847d0f96375c012828516611f2e05287cf0576446c5c28b770d0d1bbe01d8175014a02c489d822f00fa11e43778dd71bca442490d46ef814a1bbc88d8fa68ddf02945778051243610547d246bf832e02c435f803d227608bc03c807d08f605ac18786ee8e671ccc0568095159607445d886e9062a3d3c76a8c031f7234f401d8d9502ee433c8b48dfd045e1f2c0fd801503b640c40b187e120b222ba7dcc1d1062a2c0435d90e322b2081c10c821d046a0a8c7dac2ed229e41f276ac733015a3d3c04a8acb0dd207740ba90cf21e608bc76a861d1f6a44240248051004a10447d28feb1dad3ed604a808701123ee4886910514e93b56879822f219e3b546f08fb5018e443c7db81fb0b823e8c88dc025222f2bbc024510f882a3f8402851058682014472986ba9fc33f8435d50ed870a0f32868c019079d) (ReplayFast.packedGroup 6 0x385c1408b291aba36e40be80c715ee338c00f804916f21aec35e82bb0dea1b24565806300ca047430082e5158e0cd40c58e6095ef36e4063817d06a209dc8d68af71d4d2ca670b8b291b711b5611d826b0daa0b0a565c13f01fe398236ace171e4605fc36d8db888f7072c91190a5040d0b0e11d8e1703ba30bc1618f1d04ee02d41a8810108f60a446dc8d5d19c608bc0be80c7004e2e4a23dc1011aba02d45958e61027a36e401980591a263cba161c23b1e460774617826b1e3a385c0808d5d0586338c0a081010206059c40c42c382023574062817f016a00cc08180591b7239845558f2f027a440c7938707155e3cb211dc26b03ba0744161847b04ee08ec36a8cb5003e389c1a88b351662012c35d915915952cd605e82968dab08ec71380af04ee0d448d68dfd04ee48045d4423b847605d40b9827703a21b5459a8cc1003e012435d90e322b2425410e82bb05ca0cfa59ac6d5166a08ec0b9827706ae309a36acb3504762e1436a8ed4970b05d40b9827724461aec72983571ce52cd611d817d02e609dc1a88e530d76488c024801f194e0d4413b91ad1b4d2b2e10c822f052508ee59a8d0903a2459c10c8b85062a0a0467d8e73159608ec7f44d09966a2e1413b83570316309e72986bb1d012e160e89167043208bc10e82e504ee0d4414880871ca60cd435d82bb00921ff400f8ca6966b2e1461386bb03a2456410c822f0d821c346848e731a2e2cd46b34d1784ee02bc01d8079027647e2684cc270d7607448ac8219045e02bc13b83510521309e057827724460f9c1a8919d1d812e161ab827707cd1b566848ec088f711ec71686d50306365236ac2c308f61b541354b319c82104472146e986ba1a1a36ace2d0db6365223dc2c304d6077423d80af017202f461386d51a0639e43748f909463012c3fcd1d700c91ba609f86e91f251b5661381d10da91cae65387f91a5911ee161826b08f607722c3d061068911ee0e8847b1b9e0b9c68b821d02761c9c8aa92230092369c00f872a88f7382c85482c1018e2bdc764858723ee11ec6814587868207442c38dcf05ce345c1b8821d027628c4393836122aa36749118acb1b4e1cae8d38ca68b0f0d0485482c11eba0d841b1835d1cf240146b68acb1a06161c117825b17523b222c3cb7301f600ec03c807d027605945988687004a11fc7c342c384d6077416185870e56300a595c0b516491cae05a82770e560a5a58bcb251be11cae1a88e268b0f161c04380b5015e02e45e18c0d027e2fac0ba827703a2031c39582e506760d446234add86a20cd22c3c5871656311a553cadd1d351fbe5c282908b0f161c59281d11daa1fbc5538b170326371c0638e731eea40f47bb4d19a206431258bcb2503a23b543f78aa71daa09dc0e886af219a1c1c89b821d04320b941178b17052243f46ce4aa7827e39ca3f7c27706a2336c14845879ab2074476a8587194e33ec063827706a20a4411782190e4e44745b582bb02022a9c39587ef05ca358468c45879daa2cac2c38dc704ee0744063872b05ca2c5c0c98f770fde29a65348218962f44bc88e8b6b05763b7c739458796563b540e88587045e0864393911d162e371a76fd0c306691fbe06387ee9dab05d484b4d599ab204ec74d81031b8d3a6e0c5835704ee07440be80c70e560b9419a82bb1d362daa6acc1031b8e07440be8d5919f53a6e3758291226e2e161178218858709ac0e881dd058602d405c8c0318a6309c36a42c384d60b0c7168c030e3336543928df105821c6436c8a878de2426c84a47199a7a0ba60808e26858709ac0e881dd05862a1c6138e6905d2314c36ac2e70da90ba61408e9b0e32309c0e88dcf018e1cac1748dcf018e39e46138b849d3707443fc91f51da939a60e8813f159b39e4173821d0e4e44745558d9c950f2c0c74d8acd03a21fe48fa8a86960707440a08de115672b340e882e7043a1c9c88e8aab150f03f469647f5950e4252161c26b05861fd474d826b1cd209ac0ee8edf16063b7c6e781d11eba309c0198ab3043208bc8b6807d0a9a05ac1ae82989dbf07443db91f5018a3b5669681011b8d1fd6161826b0fea3a6e62991f517d51fd6161826b0fea39a668191f5194d1fd6161826b02061fd40ad8e5d9eba07443db80c51acd0b0e13581d1058604ec13581d11bc21fd613581d10fea07448b6822f04321c9c88e81031eba2aac6e34e0b82fe05f46e742c38586378662982e7043a1c9c88e8aab17d51fd63fa8d02858707441618c27027607446acd16d19b708bc8b44c2782fe05d473c4b13955637823fac2e7043a2bc46534587827645b403c8c0d007604f45eb42c39a060b9c0bf86d484d70774705826b184e0b0c66d87f51cba05d404b801f0b0e02f47828f9521211afe22980648b0f07742c386be953702f425a47f583ba1afc1ab86f784ee46da35fc26b184e0b0c66d8097003e3b7c70581dd1df60b9c0bf87f515361bdc36386bb00c60194025822f08a60fbc7ca8f050d7e02f472e8b13034a0d042b48291012212ca35fc26b184e3b7c77d82c319b6025c3fa801f1c162a6c35d804b0d8e0194031822f1f2a3c141f7845302fe077405c8d5901220a4490e92050d7d356605c84b48feb382c1618cdb027e050472e87f51ab137962c081c68d7f0d041b08a8716e10b0e0ee80af0586161e13b91eb1de1))))) (q (q (q (ReplayFast.packedGroup 6 0x125c594827717ca008413d8db504fa08fc6d54be18316349c63f82771651048e15d864109fe03fc0818ed504fa09ec0918d231a4a2f2405082bb06a618d431d8641047e007401180251a4234ac80d838500360ab419b412385763b041a98123066d2ed6067813882470aac15682f705e20bd4172864109fe13f424b810306a6062c76a827d176a2f845f18d8d018a368458081c70ace1aec09d85170dea048a6d0c5810c2a36ea5f0c64109fa13fc5f0857d892e18d431d801b071a05840dd85830afa01e4805807a97c300f46d0872722aa2c045f0909317bd368610e8e5d03a23682558c3790d3a1af20b0c1c702c22ac2650c497071a40cc225801b0ab201cc0e34bb5976a328c6508b0103a21aec8ac821c9dab0d4c764c18b06793b061a9818b0576022419e4ea795d6320274dc1d1042d3a3602285c103fd3a0606181411cf305f49134e73808a006a734c59f0c8539862e586030c0a020272ec1cd04620862729c1771c8b420407c4e41831e0be413d8334853302bc03e4293853202241494e3da0961d8a0aec36d02ba1a1a71bc327054a0bf2347c31f1f963f4c3474e338a9a01dc0b84e2d86e6333c2c948038f7e200a713c5470b19385e34986869c17150c2774dfd819204c26f8c6910cb9379613d833c87ab132c27743cb8796004c1ea4de18fa61acc30f4dd3816201f26e7c03f08e2371e1c383cc9b4f0a743a182b29b3b1e6c3f94d998a7a132c2784d958f2e1f0c2d6862709c135b626584f49acf17e43524d61825a05ba6aec3c309e935661df8d49899213ca69ec29d06360b2268bc63d0b8e171402283890799344e26484f09a130f0c2e54d038ea2412c3f64cfb83820db2671c31505fd33062a0812d0a6932d62ce801a994f1e6c3f2865698a71e642714c478c96195a61cc27b067530be3ee8656984f16742cd801a981b141c27184e101aa0e640b8848b032e126c2bc4bc3825a2ea6268853497270c243434b85a3460d1a0dfc1bf0362024a5bcc0eb09e12dce8a786fe85df41f414f914f05dd2d9e8cb865296cb0a7c1774b6383b2089a59ed1970cad2cee0cf814896631f7c32b4b2b897e1492594c0ad01252c9600781f8962f411c0494b138d061a142404b038a7e14e257ec1a315fa018a57bc03f00f52bb62268451070e403a567c04103fd2b2e567817d15952b3e5678d91030a38ca567c18302fe061c6cc4acd81763792565c18102fe374a563c6c90eed2ae60518097014233ca36cc02701322ad436c91030d8d2ad60a180629567191c0ff4aab8136117401581d4954f151c0b84aa1804a0fdc544c3db0feb2da402547ef806601ea3e5c56309a214ca395c607091116462968fce8b17164433b858a8e4b018c57e81a48cc72d8c33181c68e3302d401c8ffe8df702840e88a888dab134429d85590a651a9e0648189029e04c21c8c09d0056118c03342e9852a024425a42c3817a0a52135c54b0d0d08ee1c8838f0c8507760ee826b0476025416182e9185e027c05180971cc23cb46718e17167a2cec3538ea7234e00f43e2857e8d4f1bec0e58f231b720b048568aaa85d30b0c11d8083012a0ba47308099014e338c79686a702023c72353ce611c2e3574062813d006601646dc8f271e5d0ba657682c38476020c04a826b03ba074416180fb013e028c04b82e9159e37c47208cb50d4e34f401d911502b61f1415f822f04be0d7c10c81690e4e062c07f915b0fea38b2353c0210d4e09dc1ab818b152a394c71e86bb009e0ffc72146a79c5a365416086a685d308ec16180970146027c13581dd05d2330468a90f10daa340c37dc3570ddb09dc59a46d583a20b9c10e8727223a2aac39542e984760b0c0ee82e90146027c36a8e8d1ce609dc1a88b348dab0254592458587160f32174c23b0586027c13581d1159a08ec161826b03ba0ba455a8f5c8aff05842bf835f86ce0d7c34342e981460ba455a8b7306c203ec04a86d50b0a01c414c46d596e602543e285850aff057c2bf82970532024403b84b685d307447c882e7043a1c9c88e8b12858708ec04a826b03ba0b0c60187191c5a0ba465a8099162d0ba617487251be2029c72087191c5a30e46fe8d3d005a389c61c8dfd006609dc04a8351201a1fec1488e451c6e08bc2d486fa858708ec04a826b03ba0b0c36a86ed0f962f0c04c8c0d188e2a9c5f547cb820203f43e547b7899213ba376c6d50dda311c5f580c704ee0d440e880830f6d1bb604a8b250202020c73980a71ee6040401d82bf0f8a1fbc13b81d11b8e031c37647ef869e0d645b38b650d0d1f1613087c48f9733ec04c8e728f6f42cc04a87270fdd1bb63e582908dab0254592810906a209dc8d742c38daa0b0c1358ac702023d748fa8dc68dab09ac16187b701aa1b54734813b0dd91ede0808ac68dab2acc5658c46858709ac0e8823b05861b545508ab915ee03143db8d03013239e257bcd490132325255cc1d1012a00cc02c8ab91ada39e47c980c5014e3e443fd84211f0e43d47c64ab983a247d455c87b6954309ac1618e5d04d6074416181030dab314c5508bd68587074457b82c305ce0874393911d15561b5257bc13b16062b2c376c1d10dda2b1a565c103158f07446f046ed99f645b411782190e4e3d743768dc68dab367409e8d2c858735b409e8e788477077411d82c30daa3c741a88277062a) (ReplayFast.packedGroup 6 0x3312676c40d0b522322657c03f00f932b646e88cf07462312610c6730cd6300e0f281e70c852fd632181e7205d2fae22584510a7e2ea25f1c03b17af02bc126807c97ab063c17c813097a302e40c58092979f0d841494bc981722ef60c68092973b09cc14a4b9b891e12d23fac2730fe92b1679582731e951fd612481d904491fc61d2901e8df712fc29046a188b21154648462da32e3f2a178c2851fd10b1628987a70d890a1e05d80ad192d05863fa83de824b007c22c80648247146c21d405f8466018c8d9821680bb19041a9818b0576040c07f84fd09fe125c7608be50736048c02d81612066049402e8c0317962fdc013805f1daa09f413b8bf517f2074404d8233173a019a02fc49708a6116422e8c0505e22ffa02ec10301fe190427e84ff1d820aec0c5835317ca048c02d8161092e0e6c8198125050e0a6c0be80c701ea1bac89b805d0006009c5e78bd70d42017c10c405d8316125c1cd82bb06a601741628bd71d020b9419a81dd84fa0772162c17d018e03d437590a10d921e1415d86a11d020504172806500d20cd404d827d04ee30ac6108237058a10f41c1862c8d4305f406380f50dd61e1489b8bcf087a42d4005809b043a2f441728277066901760c584970736114c02e8bd708b211745ec8bd505e3160420c84b280bb031c0be8e8105ca0cd413e827700ba30ac04d90b480bb03d43759137216a017404d8c210523074410c42878316125c1cd8beb17922f8c5ee802702820a1c7f78bec850f027422c80650d8e45643b4843d087e002c35781190439049632084ff0576062c1a984fd1d8203fc5f2812300b60584819801f012e0a1c17881250c2a0a4422c86a1009610443f88dc48523007c6e08d2d1bc609dc0a0841105211a8636287950d7a1b2404b801f00ca04ec0a081c71a6215a4562412585763b04091828703160d4c32084fd09fe03fc5f2805b02c20cf40c58353092e0e6c81980ff04fa09dc0928fef1b8504963508acd024a34b46dc90bd1b611a866978dbb217a36ca092c097003e04ec8088097003e125c032806308ba08cc6db8dbb08320492178c64109fe062c1a984fd092e0e6c07f8be500b6058437d82f10d411bee1a98be51daa09dc30a8d8e850f048c04b801f0316190427f84fd1d820aec1a98be501fe057c14386fb08b23b5413b80490d7a1b14364879500ca04ec0e38569094a104456bc6151c451bee0af818b06a62f9402d816120661bec19e4291852208bc8ec46fb84ee185470f4287857603fc32084fd09fe3b04091815f03160d4c24b839b17ca016c0b082870d411afe8eb80628d43062c5668e19067a09f413b8e0d0df63882178c18b092e0a1e0dd856685071efc3f941618316156417883370616071a0afc01f012e445a092c097003e2b342c084b302761afa091c18b0c8213fc27e84971d820e6c15d835317ca03fc081812302c205f406380f50dd6438414381250a2e0a0c6558ad70d42062c24b8b2904ee0e6c6b18acd0b02348c0af8073096d2b5e0c58497165232ac13b80f5204a1b0437987a70de2426c37590a115ae2c047f78bbd1eaa2e6c7a44cab814642d25decd21007e062c24b8b2904ee0e6c0af91211e2d2b5e010818b092e2ca413b827d01ea1bcc3d386eb214244741cd8ad717362ef401f8cab225e028c7738d2302bd32ae07a90250d8202840244bbd8d423b8a5cdc02109be102c070850d027615a40e34ad78d423ba2141c2bb03160d4c32084fd09fe125c760839b02c2048c0be80c701ea1bac87081250a2e03fc0818be5050e44dc88e8282824b2e6c09242838316125c594827704fa05f41cd82bb06a6040c1418c21185607445cd821c8507062c24b8b2904fa0e6c1a98103225e02a47f78c291862074410c8283117d1a660178ad6873709ec0494287818e05f407a86eb226e44740c5839b027639e4172833504fa09dc34c8be1177a2efc0e88219050e44ba5f0c0c702fa1a8605090b48d3303d437590a1191633d45e0802101c2137c67690b5157210645a9439b81ea4094360818b159a0cf413b839b191633d46798bc1004215f6051841100950e6e07a90250d820e6c5e280a921690e6e55c8b011d4d058609182bb06a6190427e8ec109fe03fc08190ef0556058417ac27d0425058687782f505762f940b08cab04ee2f82178c559038e15040b7416185560ab417882f505ca062c5f284970c762ca413b8d210afa007401f869902c22f2c5fb8c0717ea2ffc5f980c303a2137c11882170e4e1b8c38b87830d4203840f9813b0736071c650c5690a19058624b80a1194205842b48581195a012435d86c122b21e8c65781d1042e08c430a8dfe995f34d470d8e150816137c2864cad9c06433c6fb46999c262fe47028d371c4638740e880c30816013c35d869906f2328470f4cab995a32bc6408bb7217a32aa5f2c2f7066d2f8615d8ec8847f030c0638c8082470aec0c583530c8213f427f849701fe048c5f0823f194a1b8613b833c847f3b0432084ff09fa125c081835303160aec594827704f62f946e28021047e028c6e18acd027605446c780c51a46057c01f8dbf0816137c02786e101c1057e0c58acd02be05442c0863b1a4a09a46e9846d02c1349623e84b69a47062c56681511a43422401e86350c76190480d818b066e0ab42be423f8206190427f818b09fa)) (q (ReplayFast.packedGroup 6 0x1142921c5eb22fd43162f590c49b3b3674272524186660b527f0cfe10fb948fe00d82ad2477135432152398696468c32a5237802607fa70bc6451c2d42be8578348a46741c432b523189561622917c5e31a8940368068fcaa15b0a7406e90ad1f95489e1e3922583ee172a910d04b0569486e0c48092a4330f1c24552178bc648563d087dd23112166282850710b1484e1398296a41f1f74329520ba09a0ae2904c19f028d481e0448087045a00540985201819203c28fec7ed121547ee0c481c6975f2bcc5d7856f175547e627191f78c560ad28fac5f710e947ce3258b3ca1af17dc50e4b0781462c1a347c64f0d1d1c9604c8724a07b05ec81e4db382fe435a53ac0a314e92dae04f8b6a8237028c08d4ceb99d636ca8f8c4d109f947ae04f81a495b7028c56d50fd818a43f2867c029219d47a63248ee29c4f06ec7134bb1813a2ec28f3c0bd17352f4613b8bd09cf3031c73c4ab5804e2ad28ecc01f23b114de2a085369fd706447f551df832244f2886c02722193ed62a68fb49c430b847104a5d816a29728eec31b20c92f0e2a08bc2959b063456647c581621f12554c0b515511d6604b87588f8f03ec3e351d58cca199c09b8017026a023c228818f032914b60c8852ca3831a4432f4e37806638da2c8c1910b210afe01d82be8a6f04b429b51bd825a14d4320902ea373125c04951b3894215ca8d7c49b0b1146b60e2858ca33b005400781fea32f0054333830505fa41dc18584d10265465631f85daa323190416b4f4795123d1a8c7c04101e1460e2fc85f713f944d62fd891a99e744d46798df4a303150c27851738bca45ca8bfc5990bad277e05a829690af277c06e8856a2fb23248b9c5e911e1230e1d383a51185346600f8d188a5b03442965171a15603e23f7c0ab0fdd07f60ec81fca2df132c29a5167832237f28b1c6430716457e2d0801aa2bb0de422a843aa0870cfc19e8307205d40660ef90429a33025c80c4b6b82fa34645b54feb892a3faa8a9c80703de205a8a8c7150e3545362fe85aca29315340b847178d961c5c0f9514582a201ea270c4bf09c1450e3dd857885070a0c2bc514182e204ca89ec52f026508d60bb82349bdf05dc6f74afd81322bf289ac143027a32e2899c31520fd44c60bb91fea25b061407a512988d23fb4891cd990799447e2598dbb0799446e2a584f6a2230a141a5510f8daa04ca886c14301320192882c54b1a2543f6013814101c143d637186f8a1e7117403250f18b8a43be31e84f4a1cb152427b50dd85821f3a867c23d00cd43162cc85c48dd3155c3ae86f286c70d8c37442078396081a861c30b026542f63a182b88d6b1ad427050b38caa42b682e82b4a12f028459cc6af216a1aec59c509387f63dea844c4111ed941fe8389188a0f315647f6506781e2382e2648e0aa0c31564099505182ee06a281bc237185540c6015823303a90e061c08a2aa05721b451d4dc19b821fb2808c3ef0be5403e2a487b6a01b1f7439d8dbea01716642e350058c7a13fa7ffc5f30b32172a7f5c52f0acd3f9687182089fc31cec15c4fd38a92344a561c1431585357626485491ab93ee61608e529f6b181c03b848a97e30c648364bcd86fa10ea5e5c7dd17731cec1594bb7976e2f345d9813f17952ede5db8bb902822fc25dbc143027a2eda2dec5bd079d2b0e0328ac301c12a26005800315113dce1858f729f2b00940258f9187561db435e4f8d8d761dd41ec4ac7958e01927c3c6050d0d2dbe14e8b6e95430ddc5504f77863641941a28f758ece2012719c3111c653dce2a0812d02d53d76183836e9ea31504343479d8f3a1fb27a7c0110425046e360877b02353d1e34d82089e7718f432081e8844f08b411382a51e630c2417f4f2d86ee0fcc1ec4f2783960822583c4a5160e1e42791c4711e3b0e1c22446fd818a050408f452d8a5a04e208ed0770425017e17382330dfa0474000800700bd1bf637e910121b61b348e9800300c53c561858fe49e0b0614833439589a60e543214f03870e010c00d4efd8a5e3fe277dc18301e51f2e29f84450f953b9e0be80c7027a2ba271bc0ab00b106fe0df8ed48f530c1c71b41498f520522772c667060e1a1a771c4c90c853b7e34a902a9a8f188c3128d469dab151c2c74e1d83160e6a6e3c5991c391e2e2e385c5008a371a233c7d30f16119a764c3110c0e01dc1364ec187660f0400d4eb186360d1a753cc231dda0fdc7774ea187d2176a74bc0d5056d388634990789c3f3c8468082331e8138762f685c499bf08f466f4e1b850615d270cc1c5021138560e283729c1b12ac2c94e0581aa1392701c79b09c137fe2a684869bef045c8bb4d458f421f7432c4d399a8a34e409f8c8c9bdf464c0d443bb877612e26e1c2b51b831d0c3f386569b7f0a7415a4dbb8a86344a675c237046233aa6dcd01d22f536de3ee873b22f536ce66582331d6136c62f085c69b573a846d182c11d2d368625f84e29a8f138c15a879d8e861e72690c7d30f7216b265ec5990c8532ce6598d211a8e050465e4d8fa0a22002659ccb31bdd348e3a18d229b1b2d0c1b94d37853e415a69ac5530a4134b626885389a57007c02591d70eb12a8e32682a3056a2a8c1644d2783720db265bc143027a32da629cc530d4934966ce84e09a471f9c32a4cb39a76050c6594d21827a04fc6474cf38282) (q (ReplayFast.packedGroup 6 0x2b24185932d142212fc98882151fba09140f5805b0b8e172434083991c0a05ba988d31106014a9e2f085f11bc2127c4f346b586b64abc2f583c78c060c2c95383c70d691c8e3918886a55f0d6c82a92ae9a2f345c990c6750cb9345e2f58599218a171c68b8ec107d2075c2ed52afa64204b40888a11124a273c25f82850bf61fcc3d692af0a414ce62f59337841e1762999c33d209d4cc624a844a8f171e2c68b8538a657166499542ada10a4a9c15582ad1d810d6e1ad88f2a6530fa42195315853a415a1adc35b26524c54475532f8b321722995c3e90bad4c4618a9310a6531cf446f53218e7a281a653c64d194d4c5648992b6994f329c27052f982d605bc056807ca433004400c83cca10b4cb43f085c6997b191c65e4601923618044f850398cd21d0c98a82b29a6b244c90a4b17897e34d2564c9f90c0224923e5c9f50742279235ac30b265a180c2e285c7076e40e47cc435b86161ad4996854d0c060d6c1de85cb159201cc020816e86b74cbc35a904706164cb42a68603260a1cf458b84d10f9614e425c84471e762b2499585cb06b6373c0b64f3b8a9a180c0399218962f180c18586b5265a278456485cb265e0edc4f0932b06560ca4185932d162e4c6c1f6902f2032177a35ad32f0c0604b44f086b5266617141db93290f52171c1858f3b210a17624f0c54d0c06004c03983c724e51ad64f09333266217841db8129264212f41de83990e7a1ad497c88e11a4a23b428288cc8d6b0edc0949321077a1cf435a924fa49e4cda35ac4bd07321ad489a91f2a66f236c28588c4a663180c18585cb1e77478c0fc82ab05f936764b4850512a1278699883b7265e0ef40949321260a0d6c1aa85e113c212f41cc854d06163cec97c933702e203546ce4f3ba49e1ad635a865893c34cc417c83b702524c842e0812d0e7a3e6479d85d313c14cde0aa8e37021d27861de89e111b54cd614e864d058d4cc699893338b3a166c7cc5331a65e0c9c1948127025a153430185cb03f2421400c927300da024c1f685dea65f1a5c982532d8c7e167481a49a5934a26fa995c30b05fe0aac7cc49a58a1626924acc9590a122532994d2531f314c9e7dd8e950ade3efa992d31b05f94c8e0f4822301254c8632392f693330b044cc531fa6360bfa7ccc30b2636006c09490349cff4c7c7cc85711cfd4c7e2b6856b1cf54c7673e8f970ade3e6a98dc2ab055a006a98cc1b702e202ac0835317850a24aa98ac625167949ce9398488a627122405884b8a623244c49282f1139d428e07090a303494c3e1c3844aa3ef47dc290530d8bd61982985c5fb11fd4af607592bca6130a6c15952a78b8a4a9c2e65307811a064c827524d8c064932982c6470c063c526aec0d51ab94c0e80d81f886930c540cb8348a603037490452ff81ba42f297ec5e91a894bee3d08761069527864f092fb2352280a97dd243141d4be62fd892aa5ef199c00d82ab22c54bd64948925143207bc2f192f38c962ee2978c3c309dd4bbe1c3844e922717e42fd891293d7178c2f489ea925317ec2fb8928a5db272c48f8a1512c22dbe14281ef16dd3f7e1e1900e977346247ef87dd0c522ee27f0cfe10cb14bae2a584eea5d3067c2ba52e781aa344a972c0d51b314b8e43a85ff10494b5633392d4a5c307bc44343d58a7a0f5296fc9630636273296ec55323b94b6e0f78da6a5b3168432152d783de223281ad02f206a0bfa91cc5e71165195e0cf9238897712ec32b52d5854a47a2965c6a520964b2c6df52d380860f3a968c0d51b7d4886352862524414b3e152833105f94b360528b08a59703542784ce3a0da044467152c986363fa2963c6450cce0a9432152c583de2372961c1ef25430c6c5b74e0385024a823e4ce030f914b060f7887ca57f1a1424550758a9a41d295ec1b902e14ad63a192b49e2b199c78a52bb808a0f4295cc4bf1a4930be14e87d5185d4ade28391f2a56b189415952b3833e1ac2958c50712c94abe3468fe8a55b18c42eb52ab8022466a954c333073532d62e685c7078e32d2953c63f0fc14a9615282d6a4f7030c11a4fcba4f63f2a951c06d036e05b2950c197069513ee1f484faa53f141c59e529d83de4a6e14e82b2a37b150418591bca17b42f43344da79b4e19a294cc307054a0c9c17f5297a52e17fc2fe8912a52f24a430089fca52b141c949c0dd24954a460cf8b8aa51f0c6c5c5528d850209a2945c5072497351c92546b186361ac280ec7f3203a0ad43cd862b09c94a26058807aa50f07ac1595285a3ee1392941c0dd18a54a0633382a51cd149fe1c6849308952f2e5e59188a4fb0a9419982fca4f70a745e552798a9211a424684ef099a132c2284b938cce2e4a93bc48d09714946044808b24a149d614e8938a0bb417432c527388a212342454b31802e11423a8c7510c962cc2938c30d1c2d49be353858ca4db3ffc2e6526b802a005c116809108a149a6046808f24a1499e0c7833aa4cb02dc02c526381aa1fb2930c11116c948be2fb922ea4bf005409c42b7853a0ada92ec3bd1f69496e32286910d0d47868f08656a4b306b40494c0d8a9a1f743f287970f7e303292bc0dd24ab1fb482e9188a4a7079c0ec85c6a4a308b400c8450a49f141c28489e6a49b0ef46e3524b8cae47e63ee873b0f2e47e2924c0bb0971491e5e586588d631ac46df5245872a) (ReplayFast.packedGroup 6 0x1a9480f904b233d129e1228a0f088b1a4471e41b1854a0914185812d0362412481782ff094e4aa20d8c30b025a40bc81a81b104461112221d01515da110c80b4349869224a490b4349869224820d8c24506164c1c0d8858a86930d2412286911252242447f864f06361ae42a88e2686931cf412286911252151c32e83490bc21e643b287f183de1fc23b2c9ad0eca253a5b7c667048a151c324830b0d2a1a1c0e0859308ee1eda57ac1ef1771286e11e8d1892df1e2c95141e78e7a079a490c96f13aa0c6c4904a178112021c19e4a038cce39a2490d2211255160e122869503820c2c1938af48ab715448ee41e7a45e079a29bc31b0689138e1d38a1a83cf079c29b92af054a18d412285470616199c27186090d0e1a542ad8a0f12424ae42aec3a71401156e1228695054a19042a3830b025a330429c855d0ab6160c225816d2666004c044807c89c74abc12285471786138c0e08695141e38345018a1689c709145e192af054a18d42a3830b0cce48cc49084bf25721fcc1cc879b0f5a138c06a81bb02d6452408885211656154421b8b6f0cea120425592c696df151c343847d1da924864e6892112c64b7c5b75233a55e247496d895e8a6f09142a3830b0cce496c30482450616151c333925b0bea0a945e19055069214dc3cc496183de220a29bc5371396258418d92ec8f33270c48d895d050a4b0a29bc4bf258d0d262a381bb0a6d079e12281e706922f0c9198a01142e0e9c270879925eb4a5c352523383ce0d245074bc38ab22f0a1a4c2450a8e0c2c333860924b5079e1229233255e0d240f38a0f142e4bd42558a03940627ba97ac24525bb1a540e088d98a8e164a1a4d2af048a151c46c88e113aa285c25f86a50f4241f495c87990ec2414c1cc83a509c627bc06a84ab25ba4c5c1a452dd897e151c08885211656154421b858b02a2120a951c58b0b26157c33a8673248a4052919c24523820b7c46f82450d22197433389290c8a4a8c2559233097a4b1e69283a512194a8e12292878a8e1a448d7c1bb0b251d96142831b1eee1d942a891aea467190c8afc5cf09fd0ab6156907ca08f1e143c745378d223832222c30b048a04b48248093088a156c29b4a1b874a276a1a4c30b05fe0d240b5478b895a129c049462b8a9613c2122c62b048a2864315878b048a287482385070e7a282a315c62b0f16286c12292f48c5718ac320915f16f3152c5bc515f8c560a9496390470a0e42144ae92db1235411e9638245125247ca5facbf509e13e663218d0d8b3e457a315c62b11d523667cc90468c570c2c96388d92466141c2a98d0d0c9617fc0f786b90d4a1fcc18a904b0f5a0bfc15981110c561482671c7dd0fb61eac7e88ce30a4148ce91792c6923f192c91948d98e7a4a8c0f392c711b24b1c95181e7250e247a951c73d25ba4b1c7cc891f250e236628388d89f330c2c09684d11786150417f90350a7215942b183310032112c95180929cd339a496c8f98a5bb4b1c823873d123e17fc94392db0a0e255a823c30b025a2f0c2b28de483cf0c2c096902f0fc240d480c830b025a40bc0f3801905fe0cac2a08bc309a2158c29c9323208e112a216c3e908594b1e3c588f2a55f17fc49551b5a36a1292953c63f0bad4a1e2ff81ef207148864ea8b6f12dd30be3268c2ea33f137c15c50858bfe246a74bc2ad0e711e2e3c5824511d241543c589cf124a0c2c0f785ff0fa6369c3968967210a3f0a039c07322911e2e82a878a97eb035482b4b17822205aa442c5ef0cb91e2e12288ef048a1e2c94b830b117e22142a9919f0cd241f4397874320a607bc7e182152612154c17e902f062a044435c86230a4122165fa88e68f172214122830b12522fd439e89d3142a154c50587a120fa1ffc82991dd162e1e2c4b54885848a0c2c49488bf110a154c74b919f8f4241f43ff905323ba23fc39e891b162e1e2e088878a9d2f221445f82450a9a24a4142866920fa1cbc3a190530e7a237c58b811103de3f0c123821500b63a5a3c5c2a505be1e2a442cbf5110a22fc122830b12522fd4334872f03de369c7e18961210b085415282fd062a0bc274bc30b205e05bc14d8e969fbb43343c2915c9f4b477482d929a9c0b488435c4bf5825a15045fa84d10a7249fc27f4bf58a8204b4322830b09a22c0c2238bf51c0a4c6a5fac66717ea40d271ec2df0cbd3816074807302dd1f463e8861e8ecb0a147e387650689345e71e82b49a1b1cf448d490d929e4b6c4864a03874a4ae24f2d19f09f91f2e1d08fa91f4a116468647658d661d9235ac285116d0f1e269864286b742843bb42ada0a61482122c35b20aa0d6c39e830b1c0a09142a0812d078e4c8415644679d821712122ce05048a0d6c39e85990d6a1f2c995891308ce0444334874306164c8484285c705364a1a35ac35b0b321cf418592c70f961ad40948d168f97166430189e10b8e17141db8f9903ae1762233c7f30f5a1e843ff8a03162e27d44e589e5123e25843e5849d0636369c233823d1fd1280e50189c325ba25726f2d02f1bca0bfa702c5eb06b51e2e817901905ad0f061e085c8848b0d6c82a82448d6b0a949909084855b4cb4156878a848b1ad4564830b255e4cb41ad892513f2273c3d086690d4a1ffc3978799050a4a9c1228bc30aa247744b382a5267240d2122c925139e0a1439e8a0713f2)))) (q (q (ReplayFast.packedGroup 6 0x2f565fd86c094a7065c34a8a530d062f9c1b98dbb06de150c2c68193062a010c9d284770bea154409d805b019237f45ea832905c23f546d786051bae099a6d7d13f273d2f9e2b4834101324e5c88793a514a611dc2a18695032e163424880bd096a10645f393ad0d821c340d4817302f23734560810d06a23d1c6d74dcd86821c340d48179032e04341a88dcc97cf065c2b48be706a204325f3c34117ce05e485f510f832e36ec09d9397068215a426d93ab0192150c34a858d23be064488753ab82ee04fc04c93af27552fee3d1850c94a71a542a18099272e04fc0cb8dbb0b1a04ec3248ee522ce288c34383410ad2136c5fd93ad0d821c343d181a902f205dc9d8850d0276294a9d8c34d1b212fee34a854301324e5c09f81971b76163409d86491dca459c5118687068215a426d8c0717f605e49d7c1a90e161e0c2864bfb97fa0d345fd53ad803e012a9d5c099180e365c00f817726bb4d740d453a9810e023c25a53a7891a4c3a9d2c19727471a549d0c5430b254e7e487806113b54e660079398a73b0a8c176539b832204c29ccc017079d253e00c8017129d4e5e0cb86950a864e563fd85928da31dcc3685393806e07fc0fc86050b894e4605b842b097238dc258848d09112abe0538aaea63b39fc98e538f8b3217ac2e3538d83be09e4109538b816a46aa5bbc3f916ed4e261c3933094a7050c09f8d6922ce38a2100c04514a608029c3c0450401112624a84488f63155c08f90e10f614e160d9832f06d14e0e26a84fea133405c84c53818f7618442b948d58bf223526c7c64f1b1e4192827c30b05fe18d478a8607209d4dfe3038292a6fb0de4018800ca193062c864537b89f2300a9bcc15502654dde0c291fea6eb09e40495373818a05d408f4a318816117451853718ada05ec8f5536f80f6004c225536d86ee0fcc26f83a8a6d702c4246846d00f6004c224518da31a1d828b7c53d22dd4da6050804aa6cf027c8955365a0b61fb29b1d1dd1eea3f629b0c1cb0fed4d7e06e8dbea6bb455c025535b8a9213ba25dc50709754d661518317058d4d5e30290ef0b954cb61df8dc6a4631514918476580ee1d92913c607244d34263018d08a19f026c86751e7883e479a55ac09915694b7e29d92de894f150425351978c0a4cb2858c667216105a6058816895870aac8cb415d861e05722bfc0b10afd12160138ac28907121434084828fef1fdc104521f880e487a9aac71f0d8201240018208a6a700dc8345351851e0a34049534f81ba1fb29a6c0430799413682687ec970b2e1432a4d179a2e3f629a5c50b140d28062fc8a00a0e341c432c534984e209bc146822ca68f301c7188e0f0db6365a9a2cbc324754d0e27e93418c820b5299fc0ab00f94cf62cd83b90b89017e04d805ea197432c0ca533b8c7e0b5299cc30f03822a9a999c4bf09c926a62a8858c9297252c4d444cf8996133c09c444f889e0652996c59d03ea171a929d25304594c8609580e302dd4c5e1548138a623254400d5309803604a498f4de583163792983c1f903ae0b5a976cfd913094b7e2ac8ba8a2c713248b1509f945e427c50f52db853e4962963c23106894b0e2ac858c9e1f0ee426684f49d3f19e40b84cdf9e1e337c74f525fa4be089278fcf1f1e7e08cc67f52b9827205b2954c19305fd48ce3329232a4fb49f478c8cf5046e3aea951c27f012549f693e8231047a339293eccd304663aaa47ac31b063223d292cc31905d90e0651781950702289a919cbc32441129e09584a6a45f09cc114522189a2190a8e7c687239e05b290bc0450b89427e84f888b046628aa5d8c02b17613efe0c78138964b00545924a7d82da05c485880c914fa010c0ca8991870e006a4c2cfbf130a14244c84fbf8a0e3efa8cfc44f0b360e1c2e5438184060e02858c019002a199409c90b1011e256652b819487270e4c224494b92b2142c4a545198e9e1f5428c82eca293388c1a18df4a06b3a5463d8deb0f9e3c3269ec64f1a793f6618c834692a3150426c812b12a24cc429c49518a8214d44a6c12b0035252e4a5894d0a0e25424bfcbc30c852486490897e925f0c644974fc38042012a5dccbb9245a22427dfc50b13053b564e28319132d3b160c985009cd30224043833a9c4f3cfc76282311e3d2f0e1538bc29b3b00fc7ec4927921e249c282891c9a330b8c0874cf19f3a1a347df4bc38552006a259c49109652ee618d831f114125fe4bf831f12912dbe24e857895db135415486429407152c7e4801b01ce13c24f5c17102de06b409c49d180ee37fa4d7c64105a526a66ce895e934b26944d789c50a0a27424d2c9a50a12141c4d4496f8376162a4a7c2af071524ae4ba831f127d248618d8319127524362a3925a8fe3032c0668642836f06dc92c479983160cea3b2c54d0e551cb62b285348b0736dc8c444a789b214d2222c5610b150d261948cf083cf0d242c182450a8e079c1a486950382164c49484ab16de111432589eb121a142457a891a888b09142a383490d2a07042c9892909562dbc82a8a0f125627bc2f287f086930d242228649054a09146dd84c901de280a222c9290692129c90b8245088a24aa253c929242e09140f38349036224a4253876506160a942a38667050a07bc3e9872d1f86091c10a805b24fa0bf418a8331215e065c4b7476593aa07bc348865d0bc2) (q (ReplayFast.packedGroup 6 0x21ae24281bb09be46bc435902110ed21ae24281bb0c6613f406e84dd09be15642a891af0c8e18d433f902110d6462467185831079348e3268d232535121606a8485020d306e0228c1b07a14b1697088e8a1ef0374322881a8c5318a41594def8096455c0d54af395e619244414af38c8e19249624ae786de0b8a52cc09f009512168d7867d0ce618cc24284df14b22bcc5c787fb157a164c5d5913102ee44743858aaf02762b9c20e84fe95e718cc87b8ad895cf191432480dd10b221cc28489dc94b3191c324863315e62b9c01c908d09fd12168d786470c8a18cc2428af309fe108c2f9448594b24ee42b891af0c6613fc27e8def1c6e2b6453b8bab157a026405b84b30186114c2424def884610845d54ad98c8e19142f94aa58eea1e7a52cd1af0cfa19cc2b48593277629645798b3f15b1296605b93bd149e38dc02c8a59003a02640a18def15494eee33e86730b2615a48d786470c8a00b49dd93bd1c6e17cc53b8099028637bc55e53bda35e0fbc215850d0f3e440c8988abca777191c3228af3085617ca9dcc64911b54bce2fb92f296d32da456953b788da02c424684b4a76b07042c653b38c66159427e53b1971e011499f49dd93ba037442a53af8ad212da7fdcffb15a54eb623883d2a75711e457b4ac7813a2b4c22c8ac690ef191c32280dd10ed4e960c191fea43f028c90f539f8cfa19cc9bdc1b50ac216325c2c64d17094cfe32386491e8546be99f937b0a12141c8d7933f01ba191c2f18816a72f037440751af8cfa19cc9cb91af268a231a9cbc0d50c6613fc33e867f272e06ec0b88107084238da9cbc3e9118d4dee3228647268a4db68b988cca68b18cc533533f8c8e191432488dd0bc62382981c02f26d94bc62ec85df25af0fa42f94f639df2372c1608f62a51b0c5c7e28345042a4a32135c649062209aa954c7f100354a8e581920fa2ce14ca887cd95241d437632185df20ee4372181c2210605434600890d0a1bb09f41688212a14718142e350798a924bc2830d345003541460c892a8a06f13441c94f9181423e421c0c6710cda09a41c04f91814a02a46074f7581424872758c6810d0605b271fc01900220c2c9924af58c9617fc57a4e11899213fa6f7c0c302ee428a6f6c53b0a8e04ca6d7c6810d0a09b26cdc033267d32ee4ac83870329329e26484fc97e7141c6534a9b9b76150c02184ee8b2f0c7c15182ea873f32ec54d8bf2801708f400580050e361b2438a90cf03e617dc2cb839f1a41364e30185cc9b23152c27a4cbb82862fca658c02506f211747c88bfa980308dc22e888097f7025c02546dd82f2029c36e4abf9eea3ac252ac58901761632528ca55157e050c5284a55828204f452a4bf79932350409f8d4c97e732ec09e8cb097bf15642264a9b828237b239ad2d711e11c5e01b93028e1f00a411e8717219d0d763868734845708ac6dd84eb09fd08ae1ae809904560d042b481ab003e1c3a1aec5430d2a065c6dd858d0b262fec2ac8561070a0d042b4822b013206ac38486c90e16447427593970c923004072819700b6294c1c280430132006c1ae817717e50d761c2804300361244510937b20362f7c086835d15352fce07a8001018e018c5f3937b20362fdc11b8bf29803010c06492f702712fee5fd83410ad208ac04c81ab0e161e0c8aa9127032e1a542a18dbb0b264e5c26d83ef077e109420c93ad180203ac40b85e30a2a31a45698c6e9803143463d4bfb8a861a540cb858d20f2164a5fcd01b159d2f76063811e953700a4416903700c5294e187816c8eb7300c11245bd892a14bc78e422b845636ea1a6c517026508ae1159397027604fc52993a5032e1a541a085430c9216340c9834d1dca16f406490608e1f1d6c38545bd88ee010c04c85690b7a05dc85f434da72e08ac54d834d0e1d2a6e2a18695032e163409d91670c924e945298099272e04fc5f3822b00860d042b4868708ee16f40bb81a90e16447423b819309220fbc07c82bb067e022425a45bd87de365c5ee8a9b082a0e142de8d9a84574e5c115870f832e0432115c1970d2a150c2c68dbb0d2a065c3248543274a294c1f79397027604fc5f3849106ba0dbc183916702761a540cb86490a864e9452983ef272e04fc5f3849106ba0dbc02184eb061a1a0c2b4822b17f60ee43878bf9164a402a5fcc68317ce006c2ce901b0b8d1c3e2b48099272e04ec09f93a514a619242a1869507de2f9c248835d04562fec1a0870f17f238fc71885d302f24d1a5fcc695032e0dbc186813f01320d042b48bf90e1606a482881791b212fe62f0856909b61e0c69a850e8e1f02641eb8d930b822a6c6008177000206a4385870f22aa1cdc6d783ff17f22fcc6e6c23d051536be0248c0697f7010c1f7809906820f3c1c282e1153605dc0d4870b22aa2fec2f98d92845713ac0218695032e19242a193a514a60fbc04c9397027604fc5f3849106ba0dbc183830d06820ed41e184ad04560b842f9801b1b5e373420a8e3102f2375e83b93469b9b38d46cd90dd20ee38426d7c3ef0be645cc6044d939b260ffc1fe8c089b27301c2008e4c845715a400a80c10196300424886430ac2175411592a2980302646f78a9a97f745946004a9b97ba365c1ff8d9286bb0d7454d4be7a3aa288a54dc68708ee2a6a529c13f01324e5c2b484db221e294c5ee8d97275a) (ReplayFast.packedGroup 6 0x81e1038c8f031e32040c58c83013e2bac63f420798fe064c64382c102e603e4378909b0326321c1608173011a1b6c1039095014232146448c8b0fd709241614757980608b2222c46909690f961608c8e87bb0294050837f99064ffc5d941e382e6063c0f18c7e844f0284911419398fe064c1bf87eb044d0dfe63f81731766089c04f8c9901f240943608051082a0ffc64e82bd8ba6324a113cc830316323c0c6941683c708fc07a41938326078c2e98c9d07ca1fd20f1d3ff021231fc0c982bb19064f5437586f121c21d5c2808193059a0b3c15d93ff190602340c8823f03c6077c11341e3832232046478c89060a0b9c5b88ae5033e1584455419382e6023c043808d149a292c109938d0f9a00440e481e303c211146448c8500b2324c1f78c7f2832064c0c88c8f190208fc18282e701ea223c37586f31dc6159489b877f114e22a48e983dd097e08e41bf82bca8330234109808f088a14021efc6f30efe0f7a3f5c2bb011a084c0eb8c8503c600440b9808f010e1fac02c844507de324c9e380a7192e10ac2eb47eb8fd62ecaa0bc68d193542ee1248294800748f435780032175505604982770fe9504e0519090a8234e341f2c0b504ea0f9464652078f22447e8938f2c95bb184464b47f58c26322a003c183058244bc88c915b000e0832369c1cd041111ee0c28c7e85a30be42968193092e0e6c04a827b149a292c3698c8b016a1fd45d98c8505a2321c23d82bb15ba3232168d38d05a2340e2ea86428da7125c0c9839b19320be4369813b240d1df605b94110efa324c247911f0e361c7c89b902501f203d416080c7047e323c527818f073632140498c8904ee340c645511f9e4e293c642477da82202dc3be90e927ce0f8464a8c9106ea12342348039223d1df63bd877d204a426c07a8007041150461f78421084e324c648837727ce1fdc3bd800720c55036357878ca7fb02d404950a5a14a082a739c38b1ce51a869fe940d014e1c643508c9916ee2efc3c8540d8c2a322a389c3511919172605386ae888b075c642940d03be004402c8423193a078c20e85c9235e503c5608c910062108464481c9282208bc0f9871322b211140c58189191e474c6404445992e32646418571088a23a2a08c1d703be0044642940d00b2108c64e81e3083a17248d78a5d281f32246428c8b04ce08c4444540d83be07ac05980b7016a322c13381df191208c464c8c97190615c45268a4b1b4a162c443540b81160162a04c615192d501e8db940586c23232a01c0a3009550063d38512a7ff040c64653fd87f232629fdc18318fd3d3e7a78058a5574aac02c53f986fa0de46498c9127ef10749dc53f58c2632729f9c3fb1e8d4e9e23493a6a7e314bc81953ef8db631fa9f6cbb327d70ffc64c53e98c22184c64b8c8b04ee2a529f3c37707c1340e0e68231042e340c8ba53e584b636726fec31100d605c269cc4f116f237f2480c90118c20fec7d4490187e20fdc639439f873e34e247bc8f7128a0c7c4bd48f786360c6449b48f591ea23dc18f89009b4b13e483b4ca592860c7c4bc4c9f993e08dc1188ca4993f327c1198da4a7c7271406e884ea7c32f0c16a53df8d4235da9eed3dd1b02117464b53dd88c6115464a53dba04a4df252fc64714bd4f66375913723a54f5e0ad93d0a7ab05dc07c53d3808a0f4a695c0971a554f4601d80f0a72f19249cb53ad807e191c32493aca79f010c07853ad870e4eb29cbd39711894f36236927ea79719141718b6ca79300fc99f53c7a16a1aac34441b5836a162a9e2c1b50b194f0e0c8852702694f066598822926b0c6418d8934a77f033c098492f863624ba960d2c111794ef609f8724a77702d49dcc03900b14e1e1e88019270d4ec6008801907a14bee0cf9072a5e710642e252e1894215e2679c0dd20ad2fde6798bf6957f2afc8ee52d7877e1eda7f3c6071fcd489610985d885e317ec1784d17853e345a5e0c19f25f52efe8938ad297772efc9128bbb04622f02912c233046e305a8d7cc850b523242615c13f034930561838300977f2efc60a823d185532d63018cb4a31b006400b82aea1ef180c2e250ef8a920f0c8778d089607005c26b8b03273614ca808c1b901d638ca671c605079248925cfc26f015e01ea5bec59d03ea3422579c319157b46347ec48778cfa19cc2c944dd948e13745d5486ba3ae1d622c1c3fb080e160a3eac0dd1011160e9d88b9e89bb0fec5cf42b1a68a0ac2242c0a301422d52158c485235e160c0818ad9148e00848d784850c8a0ac42c184dd157a030c3ea8bab0146012c35d9103274a03dc5be82bb06a60b8a3eac63309fa13fc24b924889bb0ac424291af0c660fbc27f84fd092e160c08184dd148e10449248baa8b4b2b042ec45838c8e19142f98b6c89bb191c3229010856318cc27e855109fe125c24281c3036a07148d786470c6a19fc3228649056213742d28a0d1382024c2c18fa520fe264c4ad831505fa09e416d45a5a35e12140e281b5038618cc27e84ff092e154415884dd25e646bc24281c5036a070c0dd863309fa13fc24b85510562137432286490ad2191c28789c510ce1e7c7d280d7220603dc96b8abc89bb191432488e115e618d433f8649116e024c83f83150632229c10f82fc856312140dd91af09ba037443582b121ee46243ee86470c9648543ea85a510e9))) (q (ReplayFast.packedGroup 6 0x4fca090c6a90d0a1a040b08091193a048464b832504360c82192d38d231609ba10dc1871766027c342868101ee064c1078aa11922109423a84b11bda150c94c83cb0b824d22090c161193a061c5d9821b0241093e5268a4b064903e66498187176603e464b824f192a1254090c12119350c961b18c8c849f324c0c38bb301f2325c1fd837f15121a6c1048c8702c2327421b821b093103e60b08091193a061c5d98193149a2cd453c848d052a326c64a830d01f200940118c91190a10942e0825d1c2e17ca07cc22f166a03e4643824f190a1c4c89d8c88849f3c9c8a8824e81f30df41f087770ef644dc8128325057611ec07c8c7e864b466c9c6871c849f0df41178a4d1e4e072c9b0871b03e60fbc89b85a30be60864938824f191109ee52c8ada82c3061c5d9819302c2321c1928a6d012632241f2912121c61aec028818715aa2eca0b0c5e103262b041f68c93254e058464b84911936061c5d9840108f609ec8954161830e2ecc20080f7149a292c1bf8161190a075c7398c91040e00943bf86c5280505860c38bb30802008c0b04325830e2ecc0c98091064a0dc46498a9515b90dc62008f46864b061c13d8bb285a309cc85d418785a2061c07b85dd064a00dc0eb801b0b3e175a192c18705a2177464e8325192e1fec997837128221fd21b8c187193a0c9464b87fb235e32141688c9319220fd41bb83db0eee44dc05b8c89281e073413a8a6885a30b442478c97064b061c77d42d183260b446438325191602d45604325830e4fd2168c2d1193617440c38c9d0326184c645827727f90b460c38c9d27fe320c0c982d102f24fa464742d1830e32743fa8193016a29b49fe8c8904ee323c16882c118fd0b46890871f240a1c6c3c280b505a20d04890871b226e074418c8217045e0a4a168c0f703260dc41928c8105ca04e428b852f192a4fe422041e382ee0fe49e3418783c6322c0c3940883c71c6464893ff1906061c64b81e3193215c420186a119260b442c588c68d43061c64b8c9908060dfc9ff8c8318fe05dc1bb90d883c71c640c38c9727fe320c2118c930dee1a8464d86db1929061e0f181871915078e35585d303c51aae1ee8c7f27fe320c0bb8c930dca00e435593e719213bee3088c9c9cbb102c64c4e4198fe060c9f741e383c6321a5b8c02307ba012c35d9159032639747a38c8926ea321a572c4b50a8a12e213dc3dd19160dfc64b819307ca09ec53c8c9a84f731fc1ee8c8b06fe325c0c983e5152a324c13d84010ef61dfc81286c5225a00040274adba80a320a1f2cc7f07ba322c13a8c8704ee323c04183e484f7064c04a837f192e0f746458a950126324c246827b06fa3252543c7750ba643a4649477d8272320213dc40107b503de9c18adb176603dc15d8c7f149a292c3be8c870582323c646827b010605dc0be8c8319020d4c06780d11c8232240e8820921c61aec0289023150d09ee63f80f70efa321c64682c1191e0aec0c9827b15ca322c1a8833c95cb31fc56d8bb301820f74831935484f709dc13d8c8b19120f748b0477d81ee0aec00a85d323361df256dc3e905a2135427e4a8795aa327207bcc7f018203dc24b848f1936325c0c2837f223103de0078ae515b6325c07b9265176503de5438c8b07ba326407b90250d824d5464385d321f6327256dcae51df6326c1688bb315b6326407b902508221b045b84efb86fe31fc0608ee3830a4462572c3ef01ee40943608ae517662a1c6458b7187ba0142572c421192e185456dca87191503de63f80c101ed2a1e63f80c115b609d413b8273190e323c6448a871df52b6e63f80c10326024c04a80b9190605dc88c4ad5882a32623f5d3fb191d1c4e13987ea8def154428046db9922324c1bb83ef06fe064c24a86db19061bdc9fe8277191e05e486c46f7992632445d9837f15411b6e6498c9106fe4ffc5508bb28643501c641418788561b6c64d81930e32324459f8c850642321c0e5818719262a5413b85d18d1a323a0c3c18704110c8605e842b27164aac16e8c8c830f44949f341218242061c0bd8c8f19061c4c37b412186fe048210dc275052a08bc2e883d7149a292c24a8c9514de1ddc89b878515ca322456a8adb04360b941908119191e320429690dc95cb125464a8a6f0efe1b141fd837f04924834642471d9912072410c46db99320b4436d871d0efb4fd4645471d892202dc0c98ac10bb91b6e05b849105a2324c0c98b3f190a1b6c645871919222b041bb83f326c2321a36dc7fb05a2324c64883f327fe320c0528c7f02ee4f1a168c49705a2321c2e98c9d0c22325c64e8193016e1fec527937515824cbc8d7940e85a3078c64b93ff190631fc0bb83e5191e0dfc8b08aeb19120b4464043e5858245c410541e3a7fe320c63f81770ef9064e0f18c9706fe05cc0c98c8f031e31fc11fc23f2169064e63f8193190e078c64b800706ff028c053837e840f0fc48d841e3840e2ecc9ff8c830db61bcc63f8193190e4f540f183e48db71dfc36d820717660fbc2108427192646c464846db840e2ecc04380590026003c52786db193a1fec8d78c91275232d4464840919311b6e1038bb327fe320c5268a4b0e3a322c05286da8e3b10ac0478087011a0a5459a84b90e3a4ea236dc173243a409463f820717664ffc6418193190e1b6c11f818f1f72323a36dc17301e9) (q (ReplayFast.packedGroup 6 0x4b6274fc6e923fd39760fd81e89b5f07ec0ff81d91b5d393e0568af69c83106436746fd8dfa43d487e4e2d815a4512709c04120d130ae04c8c2a9bf309d45e44c67846648a2480c03f070e11c41e74445891a11121cdc2f9010e02247df925f019237f21acc18f073505860c880c902b205821a7c34f06b21a1a23dc47b12020ffc1fc83f318bd11ee23d8df90816100c6334df99f3e104462d447b88f63e826f6c5450c0612ac1de84809b6f178430f85f70bd6274a6dac3a70a0e443a6d1c2810936187a693ccfb0489200e40192e899f7181c78a4cf780d602fa53cc30f14f1339e0cf8abe99ab083c0f44cad8a86321a24cc6950a8e0c3c7168498855b045c1564b1781aa2c5a651c5991a11327e2a393b4993b183c1a24c9b8a8616225c9c607172532662fd86a4992f191c7c34c95a3463f6223dc47b1f65324e2f786609923295425a8588905b03740a342a18b261fec08340d78a7e180c22383b70911002e0e580290e36002c364869d105a433c15085f901ae415a647c17b02f241c2646ce6d1eaa06ec5664c8b8b4208b255dcabb193e328a644c4cb0ab213f211dd18d0475321e2648d1309de010c1e7838509fd3216326919899073fc43698bc3260d3206441850718fe22342f7887e98ff141444146d180560ea4368806498d31f4c33487b90e8618a42d74bf5853e1a145fa4bb39b1e1ffc402873b0e9e1d9c3f68fd91dce49625b8c74b12e52ce66db8c4695e338f44e24ae98a16311a56ec2bd0bb12b6e32e82e295ab05dc0d248d38c8e489c91948c9826204dc0c885329187230c46488d29577016c64f8da3047a36d254ac05b0466337a464ccad11860e844644a89847a08cc75148c3918632b203fc0ad00fd2a1e245853f08a2120a541c6951dc929e616e8d2694d315b4532c3d9154a1432526c40b26e2455c52c4a4b82da00ec0b549d193a2433c1198df893a337ec11b8e128987074457891d2866b062c0e38089066913062af858b091e14020f8c50509460e942fb85e5203e349414181ed03e2130426181a103364352499d20f1a59208606481328fef00ec94447f58192062409947eb815a1e1e01d807a8efb393c766856d1d951c7e1529240878316642f683c08e3b19dc2454713862205aa37bc4d307d613fa36dc6790d0a4dea369c041006e042a355c2cd041e476c65d923b1ce51aa686182fc8d43123484e469b8d3608cc11b8eb308c63ae234dc69b047a3c442318f168d373a8c2318ea8843b087467b8cd50462339a1b5c6750d060daa2e8c2a5262d126634a830f19f511ee480840718d111d630384b488d703743ce84e6888318142e5443fa0b64192200c7430bf619a21facf0d058237aa1f2c0c715d10f760718e3286ff181c1224321891202c403c42d18c0e274215ec63f05a50a1e23892ee84f703249bc424f861e0dba10ec21d1e3608dc75f421d847a08cc75641938cee3a7a0c3c37908790486057824d173903de0908c8b030e03dc63f81771906185414341878242322c63f8187212e2eca090cc7f01ee02e46418177012a061c59c8bb281f3022410940f381e6429c91140f781f2502413d8c95049e324c2478193057a0b443f5839b1912048464381d101ee448438d91370f0a087417284b508a610fc28b81190ef90b4607c8121190e061c5d983dd00050af61278c9301f2107c9fa427b81f20484643818717660f7413d8e41191d09ee1278c93091e061c5d980f90242321c0c9839b282a322464e83f52242324487180250d7639749b4424f8242321c07c818717660f749f58f46843712341fa41618a4e04ca090c0f927ea0af40908161012203e40c38bb3043632141908b708437075c7464161830e2ecc64883f7004a048413e8c8f01f20f740c38bb327f64242090c1930242325c4108c9504360584649421b8242325c0c98a8282c3048464b819302c2299464d4161830e2ecc9f580f907ba058464e818717662a1c587416181f2061c5d9847b1265048630a80f99916058464e80f90242174c64341218242325c1bf8c8b01f2064c1278a6d0436125c6428c9b1e4e426c13d424f8242325c1bf8c8b01f2064c644912122b6426c1278093092e326c13dcf0518fd093e1bf82770fd644ba10dc2d119150486645819302c2327407c848f0ba6321c0908a6d1912074420f84b915ca479c149937f045e44e410d4219a26e086210dc293149a1b4c84a8c8505760964646925b05c504860b08c9d01f2123c20f8a4b149a0dc40c98a6d19122b948f3845303a20a5413b824f191e11ac23b8c9519220de421e87870f12456c86d9095063e087207cc161193a324c07c8121043609ec25a8ae507ca114c0c38bb3049e11ac23b8c9519220fdc21e8a7307b50f961be8377192a0fd4648427b884a32441bb818717661094648802507de0f6c3bf86c504f50dc625a8ae50972181c76f421b8436058464e812101f2324c0c38bb307ca32541fa8c9107ee324c0b08c9d01f204841f28c9507ea32441bb837087eb109422243e599260df419083db0eee44dc14b829304e608bc1488c8886e31fdc9b081d1190a1c4c6444321830e4fb210dd1ab190d048664b80f903262b04643821b192503e6649809101f20a5c0908c870642086c64b4321830e2ecca028c83013e02440c98a79091a326c64a817b1575086e0c38bb306fe) (ReplayFast.packedGroup 6 0x5fc0be8dd08e0337d46cb927b1c451bfe0a387010dfe412c82991f69077065c4d44119814a04623cec79d1b41046617682eb023207345d243c590e21a14268898b0a6a1544696883b061a0c2418883c50a2e08bc424885910ce24bc439894312ce2fd449d49678aa2339a4a1c84112ba20da497c5510a2e26744ae896910e7134434284ef070e19fc3388c4090cf242c352904b24c6366242cc68509a214d441d830d06220f1411786a5209621644b3890a90b30c341848311078a20ec2a8887310b2219c76a894290b30c34184831109a20f1441d8551045e145c49788730a0a2164533898690b30c644a18a6710b1250e0cf85770c2a42ba439c6a5209628244ce934f10e524be4c7892f0c4a0c6435c862312862824941887292871e843dd8e1b25d2066c0d08867243a314c8808f0c925f1a94825896690931a14268898b0a6a15441e288490f42250c268883b061a24bc4bc8a67134925e6497868509a2262c29a85511a5a0c3418483c50cfe19c44bc913f25960c544968d9909de0e1c0218bc3130641a24bcd2e512f126c60698d0c92f30a7c1e2905692874e046a24849861a24bc1848979053e0c44424868513160f1433f8671128633cc4df494392f2134429a85511a5a366427780d5070e310414f8943056a0c7c8378738930741dc16d492f8d0a13444c585350aa20c241e2913f063222ac2688685131614d41e285510f421f7489f864b15d24a7c4c584d109fe0c643428d2d09a20c2433f8671071a0fa44c189f7125d262e1848311078a134408891f10aa2459c4c589b10c4a47cc27f8d9907d226124d8c30d06120f1441d831123e2459c4c5864b09a213fc6cc8b3d07d226924cdcbf123864b6a4c5c309062247c48b38551022220ec18683c5045e262a312c31920fa1ae48a7862524b1262e6cc898a931f26744858841033e386a4c5c7a10d4a41f43f987ff2096453c3818989133a242c4209301132d26264b38319239249624b3d3e30fd9234e61c826690c70264033485b862e4e72428c19f1fb120fe30886131cd520ee186830906220f1441d483d9ebe185479b483b8cf247c44388551117e145c41d883f12ba38f441a483b91d6067c5c58319115d158e06e8d36878b19e441e8e3d23e215642a8830906220f142fc830d10c6158c41d898f0c96214442d89b10a0e26d242dc5e11b821952428c9890a0e262a41dc98f10a220ec4d889891336216a428c9b51f66262a41dd2951075158e2b1883d09a221448cb86710d06371c65e82a91d81218e188856323e215641e2924d12cd21468f88559078a39c22b1d1f10ac615641848311107a0f142688685061a19e471e84ff10a234b41c688630c7e112c469896690c719e471e84d10ce232f44b348518aca158c2ac84d10cfe19c429793bf02623ab4007859917662b7c73484b91626460a421c85b10ba1414428483b9076210c431829f1c493e1e04d81d49ce30c444b34e258c963ecc6e1898901ba20ea4c7c86313e603744c74dc18fb63f445f84c9593624a4c42147518ea24b6a5d9c67f0ce2340c16d499b833e251a4b3c5f71f3d1cb626891fb0e5a071a4a3cc95188d200e40191dc90bf4134416483d878a0c44184830d128e20f44be887110be266c959883e907b251c1868311078a17e44b3883d063e26c442191f101ba154421fc43f0fd920f64a3830d06120f1441e8967063e0cdc438830d0cf2493483182e3134a3d824b3c9470a2e47c42a8895d862e0a8c5d991dc928f0c24447830d128e0c441e289671b8220d406e895c9b83345c67cc19f106926562c68993832e345a4b3c96710e315648f8483d878a0c44184830d0d0a19e441e485f907e03744ca483d8bee274c4b5899f10ea282c06e8d172566065c9618a18888f264c9af883c878b1344342831106120c3433f86710cf241c442f84470f6e344c32e84ff078a0354499902308e20a6c0658bf913220ad4601873b04ce1d8414085f7133e47344e944478ce219fc34283090622217c2238871188313444fbcea320d121c618682e310be1a141868309062217e433c89f7066e1d2c268822f1a2613bc7c391f124f20354238916710e227ec47589210c96142c6e18dc124e927ee49789ac90e33d847af8cf91c4a21c473880fd1882104469548718ae204fc43849f789a24a8c68949bb845a099a42fc3090d0a366406a86791f0e41c42fc8309131a17e4188830d0bee26dc42f8d17033e27da4c7c863131e26ec7d089faa0e31344342831106120f541dc83c31a2624cc99891f0a0d330ac68950638bd6197282dc2cb066d407e9b28bf09f734a4c41c4fb38632247a7d0c19f1a2d3e7e43a8a19143a4a545054f87a5be15649374d1588b611842328d1491934e7417590c72156448229cc8c90a713d1e067813698570394076801a960705d46154a4d804a29320f1c0a703c5111e2238b028703199c1c04951802a254253ec66714f9079e2d181e680bf05fc02f4c9f8d2a327a78dc0b525553c5e86f909e97f7007c5fd4f1184ee4322786c13d26e53c1616e93848fd7056c3f547f5829e1fd254dc4c915351de683d80c90ce24754337801712b22f440b882770ef13bee05893aa9dcf19248b142ab85564c8a766c30b26113afe18693489587077c5614951801e254253ec67114f93ab633292209c1b15147064ea3854e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3144248caa83530c646b84113826a044c0d48829128224fc06e879c83530c7c7188f971ae2315c01080a3063e0a8c88b8d8e822b01142e0908c822704d44ba883912ee03746a08bdb1a62361408a8113195503ce33c86db066e1a142c981970b12154409a80f304a220e4496890b053a19340d4891e84a32afc49d864b23c2183c59e40f3832e03cc9b180f31f660c6441b8963022e38c2079c0f3129220a4325891f053e06a66e180d501ba36ec49540f381e603fc6dd831f0d1e4f8c6b840f3863e3d82034c867172d017e18483c506221b6c09a805f1c5201a418483c506221b6c09a825f00be06a415d82511e2203ca128cd97197237d40eec0991ca506a618483c506221b6c09a805f00d2097c65c82591c0200a405e8569061a1a1433c822f066e38c4079858d1bea157c0bc872501322fdc0808ac1268d03ce02f8309078a0c4436d813500d238c412f8cb9061a2b3407f81031a82365c5658c07274a025c840406986120f1418886db026a017c7148309078a0c4436d813500be01a4603810302021c046a0406986120f1418886db026a017c0348d970576388c18680a101e638c41678e0f0f9e37d48548acd030a392a079c309078a0c4436d813500be01a46cb82bb03063912034c309078a0c4436d813500be388c2b4830d066e38c4714806922922b3407f8103159635046cb8c0723fe02848404069845e01a46fa80ff020635046cb8c071602429c9d2406982f206a202fc25100be19e434280690ad20f141178501091e40cc0ee824b04be09641ae80f308421fec3958c9086bb130c7c940f382222b2c3748727039a03cc8638de919522fbc04b835c81e71bac37991370eba474c0798f9a84a3017c0348569078a0c3428090330dda07767ac8f5304a2371202fc6790d0a01a49e2858d14aa04442b483c506120c3402f85010dde123c8198e1d03ba0cea377c6f11bd2060407987b51eea1bba378c17d218e1bcc812875d01e63dd463c81031efd1ba679a8dbd04a30604374405f8d0a19e4034858d0ad20f14188822f00be4dac12b826304a205fc26187270de23cd43748dbc8e4f3b6c6d486e98a361ba486346f1839a474c3939155223a089c86386ef97de040c6e444c39e5e3b5c6f181cd27b2431a128cf9b1f26060428d85570f6644748638dd080bf01a42b483c500be3e6c0c08dd10a02431c81986f31f261d74079c51b0aad017e33c868500d21634079809b00be2bac6e4405f813605fc33c868500d24f142c68a550ad20f1407f81030a02123c02f825106ba40cc6f18c6f17063c1a128cde918f22e0c785405f813605fc9ba903304a20d746c48f350282017a1aec51b010909465758de281e733fc0818ca917c22f1a034c06901e633fc2c080f3062219e44b4810c83530294145835d035103ce034858109860f141888729125e03cc6628d4d26d6095c131825f27a23bec7478e631caa39b40608e85039a008c558822681e715a4034872902ea027c0798ca9218e1bc488e902521361c2c36081a904a233d412c922319a50946184830d044e0d0c6698d0504a2476c19b8ce519ba0aec84a40f38b021ca402385690ac2157c083809f02ea130c1e2831106120c3433c8683045e4dac12b826304be1fdc9e88efb0162383406080931316261c377833704fa0aec71e8fff1b2640d40798eab1b521ff474e40f381e633b46ed46ef9ba23e4c7928ecb1f16431c1bc81cd00461bba4c5cf191d763d4c7a58dc5039a4f6c8634987813e05d41a181a9246a1c2c6d48979a23a431a497c0472389219e18c88668e5301a42c08569125e261c3949025218e25e24c3c58100d21c2c88e90c7062219e45f7896919511ca62b4858100d224bc39489799b3e05d409e81a5014a32a412f8dc48e531ca406a80690b0215842b483110cf205f4083897912d20444184830d045e33145fb81a5014a33d41258ce523a64744682497982fa0354088856912f233145fb81a5014a33d4125825919ca0734669497981aa041c188867912d31fbc7068e36925f0f144b490c7223a4094385892f12f204045e3825704c630cc0e68c1e92f303dc12b82631abe07346aa492f925e25a40be80c7130e04046a68979014a06924c3c311178e4dac1318efb18de307c9be8c6092f304441888bf726d6098c77d8d831aaa4df46bc492f925e040407b825f1ac924be5e3825f187901a62c084c30ad20f1418886850cf208bc4978069027e05d458187250e16009c00f911d218e25a6698810117dd01a62c085511b3e431c375902521c21b2485086c100d20404608875917f6114c1f789671d0a11741fb8e8f1ff23a2a4b3d03b279d01a66cf817d018e016c0888bf71a9a0a8408f90fd004e3a1425f806908ca11747f14943a1d64f82261c31106120c341178e0b194e16046dd9167153615a426181011c52382c2b48a9b1b76329c2c084c302023bec67f8dbb0202329c2c08569125f3724863911d0e162c0c73a4867863e20a2261cefb0cfe19c443384c31c2121ce04b91648987039426483851f32043482d8c2b20ee300c4398ca91a0a33942618cdc90e721244398bef1b3e007c9de4873a18e44743858b031cfa398c2618e5e90cf043477d916701ca13246cb8df5197205dc04c8e11070a219c82d867f0ce2375c6154867899219fc3388f9890b313248af91e89093) (ReplayFast.packedGroup 6 0x98c15a87390e86453c3f382cb04be0cec42742cba312242a131c25900be19c413182ad853647a2131c30d0cf219c433f86850612017c079822f04c6242c6dd80d520ae0ab44bd85e70bfa2dc44b84263861a0c241e2805f1b76035433c86710cfe1a1407982591c162a6c3f68739229e098c165833b939a045c8ba892104af47a412b8bc28597017c6dd80d5061a0a7c82b82ad05961d2c19d834b8bfa22d219dc5f9136d0b2e91c88bc855b178402f8e0b1b76465c13fc3b91855098e188830d1019097e32590b284b3017c70585950cf219c433f8685061a0c2407983991b7608bc2cc89d301aa17dc3e986690f721d0c2d685e323f9095e1c28e1081e7382c6dd80d5099237c48e084ff083613f42b085eb0ba6173c42c8cad0fe20a6c82d8e3d01fe0abc2c98c0309361e2c13f8281056a1cfc3598db680bf0c3445b830d06120c441e2804d00be03cc34286790b1a065c42688a10497045c06e885e842f309c0fb85cc8353465c2334113883e4bca079c6850cf216342c4884712ee0a7c07989cd0a12269c918821681e703744bb8df1238238f407f8103066e25049a7850109fa0c7c3a0841f097a2f4c3cd89a70816139202fc30d009a03cc33c8e3d00be0f1418881130352273442389bd0a120a7c4d384ab042f26cc2fc8cf283530c340d484bf138506a618689c3022619e40798e3d00be013418681a9042e14244ea4217861a26b20d4c551061a12ac0d485f9137106a6188830d055a2132089c30d061225f2079c3c506121544188830d12fa21340798941127e037408b84bf1d2e1fb2079c8b7063e037421f40db92f21c2a02fc679061a0c2407983370d0a164c0cb8551078a0c44341822f00be085c8e080ff0206036c41c897712ea06a406e84bf0e721d0482987030f36147c0a684e5086e016c22e901512e5036e1868311078a013434286790b26065c1848561066e04d42a88569101a044c49589bd0a1e092c08b87a301b638bc5fe86c10af9044e12b894101ba044a12bc31f01ba092e69d8d6f1a522f4c863841128021bca10bc90b109e27344e28949022e20b45b9917680bf15441888309061a017c8c4907f0fba01a4495873b24ae06a69af892c80bf06a41868309062215441e288a10496085c02f892a8497219c7af8617227d06a6186865105c503ce34286790b26065c1e2855106220c341178e3d01e606a210bd06d0ffe1d3c8ba805f022e26f20d4c90b109e27349f18113822e1bfa079c31106120c3445b884d12fa017e14f80dd19e6182c92a404d86220c2418686850cf208bc36d805f0b12164c2af81c301e638f402680930226242c0d48fb912e906a654d8dbb1c16384407f83850495044e341830d06120c441e286db00be19e434285890b26157c0e180f31c7a01340498551026a098c1ae8217123e044c0d48443123e0c541e2867f0ce2095c12f827f059a49120d4c91f062a1a0c80a825704be084413f4113878a0c4418691f3192a096408981a905ce095c03d803f1e56118479942599ff20e4c27f421795e227349f1879c835332546238d150fba1e5c08981a9108e138442241a9822e11ac4de41139c8e115c721404d8db619e4342805f0b12164c2af81c301e60c3418483c5062204d40898263042e0d74081804d067606a2026c0f302260d74342867900be164c08186db0b12157c0e1830d06120f14188813504c6085c15d804d18720c64165404d8db6017c34286790b12157c2c98197038603cc71e8113061a0c241e2831104c6085c1ae810307c61834341804d0502097c12c8f1105b618fc1a590330ec61d9c80a87df0cd228048c18db10cb1013636d813500990b2e7188f971ae237443698c56809b19e4342858909f2164c08182bb032e09fc165868b0c2632347118dc5187a3ba40be80a308260132345c68b18f639346f58d8b1f761b4e0518b7e8d1719fc33890228c1b0f141848311026a09f40d443e381e613fc32083e304220b6a1f1d00504fa177a1aec6db0cf21a1402f85890b26157c0e180f304c6085c085835d07c6130e27f934104fa46421f1c4c300260f8c02c44c386120c3412586d30066084416c8f1111a50d760e1809284c7070c54d8dbb1c16384407f8262822703cc33c868500be164c0e185890abe1b6c08980ff042e2a6c7058e1104c70e14049824b9786250a10bc30d061203fc18882171e220cec61c827d05ae0aa49e8918f04cd085e07f83110cfe19c499d82d915da4dd49e8918f1bf2099a089c0f30cf238f415d83c506121a1402f859306221b6c09a830d045e044c1ae824b1bce391c8638e810dd6347489b825704c63ccc10b8ed8863b03744cb424b845e130c125825f04b20c74062860d1ba236f4654809d028236ca306d0c71d021bac6728cd3226e085e0e68216863b38c46cb8cb9063a030c04e90b489870c2430a8f450d1618443068b6713410d76788833b187209f41ae8ad71c8d0d76062835d1bce3ccc3fe8f0886bb0d7430a8dc486bb05f486386eb226e42d40548ee91d363c62089cd411a6236140be90c7223a044c5ed81031ad1044e051912e81e71a1433c805f0b26065c2c4855106120f1418886db026a0c34117833701e6470407f81031b76044c0d4835d1a822f6c6b88d311b0a05fc05190b686bb2afc128c82701ba24c20d4c1a9063238c47cb8dd118ae)) (q (ReplayFast.packedGroup 6 0x4a4418b889683e30c44026881503e20c4402f881a83e319e4342830d06120c4440688850cba17ac405829f101e205c2fb81f120ae4b9c409419b8c9a42ca02fc25f00be49542f4825f053e017c18886850cfe19c40cd825705920bb47d082ef25ae0bac82b42ef89920bbc41542ed80be097c12b87ed0e821c0c0cd83c506220d7497d82ec86bb017c0cd83112516204a176d28b0fda1cec3b0885110c9095e0cd825f053e017c186835d20ae4a2c1768257069717dc4e042ed8bee26aa12bc05f04be1fb439c914f078a0c34188829f20ae1a1433f86710f6e344c3a5839307060d2c42589c9022e0bb418a825687271fb43a087030e72414c14f905706220c343268dc30bee212c4e489b7022e41cc0a5856d08be148a1c1c9450bfa24f212cc25909aa299a1aec30d0336097c14f805f0d0a415c1ae84c925ae41e42fc89a286bb4a2c4e1419b8336013418688ba8337013412f83c506ba066c08b88e286bb017c12f87ed0e72453c96d431d89920bbe75184c91a263844615838509dd0bae3a5918284af03b42648e1104ae0e1431f898318550ad63fd9390855302cc52742a38d0a4b9a02fc05f06220c3415180dd10190a8e06a86851a260c3402f88b6841b17dc4ad41a18bda402a02fc05f01ba03543428d1311bd017e02f80d50d0a344c188819b0a0e204a0cdc04d0622205202fc05f053e01341e28311045e066c18c864b128e3ecc6238b390ea205d43ee87e70e9e14643b382eb039e47340529168833721a44a387510336068406290d28233067c1ae40f3978236e433482ef050207ac382821504ce016c59d405f81aa1a1468983090622017c06e880a80bf0c24453404d878a0c4402f804d01e6083415a82a3062e0c7434286790f4204640cb858d0aa211ac7bb4119862e0462151c0d51b7619e434282a307c62bca151c317054615a40cb858d0aa247747bb8d8f0ffe02940bb91310e9e44749ce870b0552069215ac0f300be083418b82a3056a1ce439d8745229e1d849ce8d171a7a16fc8e6431d8d0a19e43b087ff068e20ec5f842c9862e0a8c55182b50e721d148a788c926690a862af858c841b19e4342805f01e608343588dbf032e1ce42c68fd10ab50866309860b1fd10836184805f009a03cc18880d51b76085c18d820d0aa2115c7bb420d8d0a19e42c6820d032e2e2a10bc31d1081083634286790b1a065c08cc60b170903ce02f80f306220f1402681190612223a08cc319042e154408c901f106e258c08b839325b504662b480d51b76046406e820d12be04f44cd4119853e0c644188837105e192c5f884bf01b2037c3ff8801100a1f0439d874f0f561d9c159851f1fb247341c18118842f0c6433c86850b1a065c68b80d51b76083441b82170c162e2a106c0dd06ba255a026c0f300be0f1418883090d0a19e402685510b1a329c0cb820d06360d1c3b087630e761d3c3a484430c9e0c6c151935911920b22106c939112a225c1258808809b0c24079830d066e47046f8865100be01342b483110d0a19fc33886790432136c2648dbb1c16329c27f91670ba6408c2f580cb055e2fe40e48c0301fe143c2c987a50f063bec84d870b04ce0a047bb820d245a396c7048b0319b10866184805f062208bc150831b23ba193c3ff88010e9e1d2423382a326b23f148bb8d8f03a2431c10c86ea88cf47743ff873b0887229c9af880a854303cc02f8309245a0c24079805f078a0c441508251053e1f544178957022e49641c9c7530eaa1eb4402906b0a410a8618480f312720e4c02f40f381e6384470583851b76039454d84c90cfe19c4751801a81e703cc33c8e3d04be017c1e28311061a0a842a884431fb24734233813d0c4a138406e88e089c30c64235c61920fd119e18c881b08af184c83f44438ec21d7c39d874f1fa22fc44c483e390f20aa608b83e28543097c02f83190db619e471e80f3078a0c44342858914aa16342809013032e123c15482a1087f0d741f1c0dd14090d7608b8af2855319e471e88790cf21a142c48501091e16340cb901314aa0c6436d82a1842e024c2f082110bb1085e1a391a3231103ce18683090db619e471e83c5062204d412f82bb00be15a43428683063210fc2c980f31a2e085c32082a920b613fc22b82a106ba463c235841f1ffd0d760838d7308462cfc7ff421786220f1402f825f0cf20f8c2a8830d0d0a0c2402686db087e03cc68b8593063204d415d85690886115c83f82a1042e0d74235810709c21084233446b862204048c793d108d6375462c8e351a0e04fc5b5446b86120c3423544e186120c340838d73016e38dc527846ba3a2234a233c56907de383421885130fde04043c180f71a861c2c581435d8db619e471e835d0be640147ea82ad8422177a10bc6850cf2164c341821706ba40141568441167e041a150d3cf0541085e10b85c488af0a7c15a873b0ec2184c8e644438cf219fc3388aed0886154480f44439c7a166440d88e121ae158a079c259055203ca21fc25f1326017a1f1c67904be017c342899487271fb439d8761239a183c702435d8cfe19c419dc4f920450b2e2f1917c855b0c4427f900509aa463c2204263802e004c078425f861222ba12cc109021a00d407840f385aa46ec16b405f8ce20c34184805f04b20ab433c867f0d0a0c441e280f31b7603547058a9b045e) (q (ReplayFast.packedGroup 6 0xe0c12f8d7c84f319d471b827884bf344474486d91bbd04de2499036825f468431c86330d0e05c4997864105fe16442c6812f026e40645c986cf04be45cc4f3425f8d1a4c7209bc5f5203216345c986cf05924854476412f89ee40641178b931186343c6ee8e870db235ea030c0d3001e00442e9812f026e01848e3938d059a340a09bc6830cf219c4342865d1a060b341578ee505c5018609780d30022441c08185d300c219b433a8d030cba0b3478d8ae680c304bc069801100c2124c8198a5709fa340c2b293f105d9018671b84e504de04bc0698011220e014c0078103020214842e981951a060b3478d8213011a13f40308aa702e2150435440618aa20b34109808d0536065413784f3265e04dc18081330a4e156424484b3252e018470b825f12961b6c10e82a30d4a415c825929d10ad097e93e825f09aa1f2c40e9293121d135648a9293103d097e48e862d11f50186030927d10fe135429c849d04be3eea29cc8f9120e200c40f44d5922e1f2c488406180c221fc63f892480c3087415188b30a7213544ec89dd00c203da29cd1531f4a20aa26ac19f107d0a8e20784091a162a247a44137859a0aba097c0d30022441c029800f1c6e040c08084e50a42174c997867b0cfe18d433e8171025e0a8c13782fd206604dc939869b14a2454c5828b11161a10249cb42a39c6e4e3416e90190cfe19ec13cc4e5047f4e2c138412f8cfa18d433f867b025e09e411f85390a6641448dc423f89264ecc9ba412f85fa14e493f91f10ab2401c24540d39c6e040c08084e50a42174c02c8089010e022c05b80b5047e005426a80f9220e13f45e189591766034c681867b0cfa21dc138848b0ace3fac09782290d360ac45d38bad0c3a2d6211fc5210202016404580b70ba602d404a8087011238dc08184e5265e006c0f081df041e099c11f84fd0aa21bbc3328d03125219ec32286730cfe2a1c171836f24fe1a6c18a82b105462e245d685a916191bbe133932f2066120c3788d030cfe19f48a086ee8de31a7c0ca46ef82ce1a6c52882b122a62c3234dca85152603dc5468c0114fd08fe0ef8267041e07846a4932f0c66134427c858b0d523f3c11f9043158508fe2c5833f0d720b8411f839384ce49f45fb8393104508fe56582670dd22aec11f869b15d61abc36389d080d3099c421915300d21a6c66546ed8b16099c678821d0dd323d473f93c08d73099c2c586b919e2087436dd24f124d1ae635c8bf71966252c18f86d3930a268235cc2cb10f11aa60b38245027114862e984e5007210741c2852102021aa2358c2311991148620e85211e3600e42e984e528160e14306933f09921aa407286b120ee006a358c69f19751aa63068d131fa61a0480583ce8c2f0134138460d87a20f34301900a8a4300e420e8059070a107401c933f17860b5410785d50c19139601b81d714be139402c80f90116185c2e985d50a420e145e186ab0afa420c9f0468b8bf236e2312cdeb1d2a347c36c8d8a8c2f075c01b84e501f2297c2df460da10615f2305c5d1088604e21efc3df01e9179e18482fc8b7f13fc80286390c8215f22d6cfc909e915f61e3906089cb075c01b90e709c9158e61584f289b319d42c944d789b2135a2adc1bb0a8e1c4a26bc4d70035148e30a8f3e89cb13940eb8521806e07fc2cc93928a3f18f44d844e58852139228cc88d050a2302287cfcd09fd139620e803703ae45fc0ff44e1819a32f40ff44bd806e07fa235cb350122085a233d18f279e172a22fc03d03fd115e0258bfb004203da221c6a9060910fe80985d887c7063c17b93be878b021c04784b88727454c034877c8707222444183a510fd0d767548cd104663ae21a5c6491a350bbe7bc8d011e423dac6008ec685930b24749856b264d03e607c805885db003c0298093042209f418082ae85d700d495442c98ada4c9a151d13f0d72193c4b6425f8c263d5212bd027218d085e05e84b8841b320448b41f1979a29cc569419d8a5a459c9e184f0833318fc2ec411980ee181c93940f3a55e287202fc1111579013602f80f3009a0c344ea404d8232013402f83c501e607c418488b10fda1ce439d914f0ec24b6c08b885114250466026805f06220f1407981f106121a1406a80dd0232067c151843f042d04666898a0881e707c402683c5061a1a1433c868304ae0bac0798199033a035406e8d1311b61a14186804d03e2095c175867901e61a0c1e281190331067608b820c833319742f58117053e22140ce87ed0e721d04829870320e6052c02d88bb0ada415c37d85210a4612f421b834b190e13f47fa848681e70bac0f88257009a0f141888309061a1a14338867901e606640cec0d501ba344c45b41999176045c71e879d0fda1ce43a0914f0e0645d4839831503320674495865f0cba132468984ff10b204042e98f47268d03ce12b81f105d6045c02680f3041b08348269208841b19e432e81170bd619e471e87ed0e72412c8a7885b05922592079c1f1009a1a1406a80dd1a26236c34280d51a2607c406e825705d6045c33c819f05da17ac71e80f304be0832176c6790cb90bae184830d1142013418488ab0cf219742f581f104ae2214184819f115a228c2fb84a30aa615da164c5f70d49097e18b874d10b5095e1e2830d117219e40f8804d078a0c2471e865d0bd6238c47285f71152) (ReplayFast.packedGroup 6 0x2542423c66f14f91f3e2cd87ce840b19c43368271040a09ba422c667247d210e0158a308f6306043d8484185022a522e4c17b0b9120fe2678d388b07104c2c1483b814248d241cc49517bd20de2fb896a9063004c03a804324e520be7d486151e950e2e321838b09d64d32416c2cf233120061f585de8aeb199440044438382151c99c80c914a5097e340866d0c861fc412f43b58a823dcc221819700e215d42a883b48a1f0efc70542cf859e143a415c6750cf209a2414c0eb1b75209e2a592d68533096c14c434b8bea0d2c8c148238d6a220a40fc6952349207634a81c51c190b3e16785be901f175c95685dd0c7a18dc08e41998c8204740cc480b8bfa27c22ffc8ff0bfe25aa0a5c307029520268428a0a84230f0c108474d8e9a3662402c6070695200e058826c900313447cc47fd9e2e32ea3fbcd0d0bb11f4e1888c968f9f0edc87b47cb8bf227c23e4c03d008205c23e0c1b702e109e61e190f68423152c2f0860304f2364c07382108f6b191c756859d26211eb62a3869520891e963028ede859b3f243d240578b7e015c16644d98d021362306d00b0d0219d49978593083245fa2dfc5e9119506a630281a889c3022457b42d5922647ca161c27505850b3628782cd059f178499542cd859a143c2f08599214607dc30285c5232e191c2df83eb07da006c5e182d509c20b3c2ec42cd8a1e1eb430685c30d021edc28785990bc2176430687ad03d61a0c2fa90190f6a320c16682cf05fa36e44c247b583d617d481c460d8bc2143c997860d070a45fa306c50f0f5a1784997866d0b32191c57687b50c1a2f0c77347b58a1e1784997804300720f242cc87ad0d0617d432885d920321ed4083810b032e0b7416782fd0cd21d9c8f992ed13491ed6166810a8f5b143c2cc85e12016171402281f90b324cda3d2cc2b230108462f0933d0c8e171431e863704211e76382819489c30b5c272810b03a61382300cac90a0e18023becbc323d11d8e08582a902111aae045808f038d0b5616a86ab05b51d7e29d86868eb70c3c95e41af835e0db23a9c109021a00d49324751838a4e823a6c4cb0a7a24ca394c03f02e11c9e32486650996190a382d02b1e2d1c063248fc912fd0cc6198833301251bfe026826e8b3f168431e859f185613c227ac26908be09b2108ce1309e9015e2f08a6707d218f428085db0ac2157c10880931faa015c99446fb84ee2b72377c2dd09311bb610785da8a1f194416585e107d2143a374c61306891b661f48e108d9f23744749295102d134e2698f9882970d2499241478e0636ec70580d5028e08ac0a546b98a8a164a354c3110d3701dc2a6816c8d1b154c55f424f8d2a070412746258d2a385224cc1c10932327a292c26d2036117a0a4c1490a49188e04490028c4304e452945d59b463ed22d3d29b1b7e07ac06a8e331c060da2290c3110a4110e621c8268837f023c9d481be8acb0d1410a82811d910bb61d382ed0c42188c3e4914c8a7316ac2d392468a43181c03b826e89c73ec47d3851b1c75135e1858f5089ab278c27189ec88870c2c6b043b5a37a330411084d685f30ed49ad413585f204d21c9c0b924250dce05e8ac083570a7406a90b2834f192c1b940838356020c0d343838a7a35b2135c60504d50c5e18b92c71f890dce2fb85e32331066e14e819a86d30c4403b833f8c0e09c2180c08300950bbe078810685db17f46da42eb82f60692164c4cb1f9d0a8e32182fb0eb509f625184a1130109e630183c30a9243c212fc0d125f1087632487f109d6384a0d9c59d03ae171a097c4590eb1034e01a805880d301a40a0813f1a9501a607b813d19850186034821101a602d49c5829500b200d403083ed26a206cc08440d380d2084415d8e3700c2139429085d3265e034c10e80b301fa062c33082cb0126123c24b8d6b1b9604bc7c180c31dc50876069869f00d2083c03085d509ca14842e9932f043a0bac330823f85962db210ec061021104be0978cfd015233a2097c09b013a3cf2069c12f0baa0184034820f07da0b54069863505d604220f0cd01028639da097c0690422018405983ed177a4d0a034c06109ca14842e9932f1e361984165812f00d20da40e28b5b04bd01a60308f1b00d2034c2728e37271a099c2ea827d0426004400a81e100b247a404380b3016e08746d2833f0b16042412280f0843b19cc33f8372825f3c6c71b85d309ca4e34290932f00c21984165821d04ce04bc07c80351ad63dac6a4823f1f01097e7be86151e8104be2e984e50a424cbc03080690cc20b2c9e58f1b01a638dc9c68267002241dc02c84d1016e40cc24182ee81a71a7c4ac40698122022c7a7406189ca14842e9932f0202040c71b80d30022003c029910700c219040978f1b271a084c133808d0122352426884f92066110c09c816704be0b8c32e8df10cea19dc1c98b5b09021ba43768069054627ec659425f82ce415435c8ae50972077634a858c825f040c08082bb05ba0b7c0978e3709ca14842e9932f27160b2c133821d0c4a35240ee825f047f137c441412f825e013480c412f85be0b7415d806101a600440298e370206040427285210ba64cbc097868104f208fc16441dd81ee34cc0ee8d4e85930b2c6a482c884f308bc80c412f85be0b7415d91071c6e040c08084e50a42174c097827920310b2e165936c8593)))) (q (q (ReplayFast.packedGroup 6 0xa94294929891c31814187854b0c8e199c47048e391c60e7406c48e592260362470c8e107720f24501822104d20d3c99248e38c9a0b3c46a919891c3152c220886526ad234e302859d184e01c475f48d181ba194e6a391f90ca52326214810c916b17b499744f78a8602d49dc805901da13da457c2e90b25228e82e935e90d721ac43944e19d7e138411642238446052a3afc6950ebd21760c28e9e85a32cd429882d08b9f173c802407f80fe2d042c9485b82064e5214cc03d0531147e31f851e876b22bc1da41198a9a046226ac5f710b50e861d084d4893f128c24f885c9143244c6a248618bee17ec481485b8bf6248a416c5fd0cd1209649a8ca4867b0bf419e880b85fa063c817462d88ee1822212c4250b251636316858c8fcb1aac9244489a4ee12220d5cc8503550e8e5cf826887430e8c1d08a0c863324ac18c831b126115762ae8a0e87430e841d289fe87470e8c1d289f289433f042504503871a140a3afc6650ebd1f8e73286151cf50d9e33b836714a5099e3ab82668f8700d480044d78cde199433681951976135a3c0c5f30f011efe1f592a68f5705dc5104781859629223a2c54d08f20f1495c4657817a18b624884b48bab146c63845958baa165420a8409081e317a269d23b09a6006a30fd3dd27be35d22eac5950baa102c2018c768bab31942088fac8b5f005c1e845a78946127c46845958b2a169c202840718f5169e639840d1f7512864ed84a113d10fd67ce83f5206912ae25585a68b5b504c848809719f9169e7b79093189516567d78fa9082631821b7d19b05ea0dba2adc04307a115562e093868a73026485f45379d32335c11b8edc8a5314a432144d789161132174c0bd05d112fe51f8a3507e228da255c4ab18920fe462244ab87fe422224ec0912295118607e8d8c88b719942a08c96882f0f240778382876b43bc1e185490c063c3c939803d0b5a2df403c808b01621144820439d8bf2255218bc5fb23310036006889c85db12ac92e4235a22a01e4256859283cf0b3c45041cf81aa35620d5d2b112b503661679214801b00340d581cf117e193416786550fce1d9c3ed8745053a42cc06a8d2303d643bc6429135063634f429b80d9046a0d1a0e7c2cf001a22d20d5c64d03560b3c32a87dd0e76003414e90b301aa073c0f382ed10ea4d7c6dd8a0a85db0a74167864d2166035432a87dd0e762bd4412935f1b76246a0f3c2ed059e193432a87df11de079c97a41cf801a06ac176829d059e193485980d50caa1f7439d81cf048a0c5c43a935f1fa6282a18bc2cf15ea249441292951fa6246a176c64d059e19543ee873b0e9e1f9c3b38316839f003494b882c8357274c0068909059e2bd2006c29d001a06ac32682cf2166073c40c80dd11bd073e32682cf053a42cc06a8fd2835700340d5864d059e19543ee873b0baa0bb20d5c1ab0c9a0b3c32a87dd0e76228a0d5c82d001a193416786550fba1cec0d585f905d906ae0e7864d059e19543ee873b1b7e0354006804d1a92175443089f90c9a06ac16786550fba181469181eb0e7636fc06a800d0ca2195c14082710fde393c68c42ed90c24d7c4f841cfa30620b20d5c1ab001a213432682cf053a42cc06a80dd1b76270a0d5c9cf0ca206ac006884d137219341678655053a4a5485987e30fca270c06a87810f7e35646a489ad0732142c5b7849d082e065c1718047021d06ae4dc89d30bfa20b2006c64d059e06ac32a87dd0fce1cec3b385a70019037e2fb8a18801b06ac32682cf0caa1f7439d92d10fce1d9c3ed8fd10e9e04ec006855b0ad2044442d85d5131a04b44fa831b23ba155429b8347014a42e2006c1ab0c9a0b3c32a87dd0fce1d9c3a783110ca21cf400686050baa27e44f88d2303d64a342ca898d09ae27d2006c73d0356193416786550fba1cec968800d13e2037c2fa89f90a0e27f432682cf0caa1f9c3b387e50f7e1f743a78311053a348c29c81eb17e64a342d740df801a27e439e89f10a0e18b2006c64d059e19543ef800d143217f4352400d835620b432682cf0caa1f7439d92d10e7a202c2fe85070bea193416786550fce1d9c3f287bf0fba1eac3a7873b0622348c6df80d901be07ac946899f076a0bb425f8bf3185e0e74230845b039e00342bc8b2b22022c722d7c2ed076a26320d5c64d059e16bc0dd81ab137217562fc882c8b5f0b3c39e89c3139e141c32686530fba1f8c359813b0fca1efc30f89b90622181c03b8c0d0c4e16bc4e984bf1396194446445af8f8617dc6ca85d50b5d187e25085f925c246cc30f817b218106ae0d58e328b2b141c25f8bf3185e0e642ca85ca8bab0e642ea48c98a9a01343328697192d22e62f6932a905b193441648b59226321226bc6050c8e135a459ce370e3209c2454c399115122be1e183829153180c7ff8d928bab07ac2ea48a3a5a236ea450c83724290c5e94d888b062e22ba44bc5f711dd202e4058a0a90ff16648f448798b823ed243bd23b1f3121a61b483930a41135e34b84d690cf09bc8e5827090cb03bc0738c2690bf3ed44c882d08bab17541b442ed859e284450a82ed13e921660358092837f02340df4843812e210a37dc2750df5135e33384d685db141c1764857812e319a2c1c3ef0b0521460538b76909f1f3c65a47518d2a1d42425c5a1266d04d60c78134836b15840da4849802e) (ReplayFast.packedGroup 6 0x1de631b8a490bb2466c3098a2e8eb7199c71b8059011602dc84384d68ea71efc269474d8cd24ad48cc472983d635747f0472183d60ab22dcc5b91179096632082588e3f07dc0fa801a860b4c6c182471d8d96449c10347138cea1c72005c1cb00160822380c4ff0a02134481646fb84de09c413989de8d4719e433a8293240629b41374689848a08a22f6c6950c8e17b20eec5590a76077232bc4f92035194e312904722b9189e8688e8c8c4b11543f4460da2061dd4344912c8c17024454546019bca3cc22d7c00f0b5d17b63018fd68ba30f0c6c945b9850a22222c9cb351d91161624486a486430c84258457d84420b622b1c26f072609c21eec7cf07ba152a034c0691be601a465b8d3e84ff09fc277455381423e522a5d197003607dc427449f893e2152294c63d19c63f22287ce3709050ee62a9905f1b410b362a182cd1f920ee427744f79946039a279c2371e2513a62da8104899f17142e380450af913362a68603239d132e2a68b32891317ec445445ba68213fa20bcd250c4e34821e0c06f017d0efe24484b0865f07bc44541af861e0cbc0d743b38d460f3c27943a3861e06e4039439b9c6e016401c848a8713088471f436d80720f421b2c73b0e9e0d921b5cb31027103a623b8479108e1eb2039c0e900e50d9e00c923686cb1fb458b9174837f06440df435f83f60ab2148d0db05210d5e03a83d0865b1da48454327a5ce36fa17cc19b12c90ba6026831285b316843be42d5899a0be2151d179054504d61cd813485a705c40648fbe835706ac6a242c98bee31a214fc29d053e223a15ec8dd23064ada156c2cf01ce192c8c1919884bf015c90a4203a31a0e520d0c6952359039e47180e711ca097c323859919c611041dc82030c0a467c5e181a121464b5443f804d032a22cc73481d3147643e439e886d15ee437a12fc25f0b32239422086050342039c4718647009a4864433803f07120f341d18269070a01ac156829684d70c4422d425f8b32239422086050342428c47180e70c8e199c15283090b0a0e2c459803f04de09c41c9810684071994265897e82bb03a439440ef8992158a073c8e301ce03bc1878599116a17b41e081a121460574122826b04061df41d986471786097c760426b8cea29e212cc20f05b505762f681c10c19041631e88651b2103be07380ef077e238c0ae8327020a2394302828f08821674135410581ce03bc1df88e302ba0c9c16781051a6903be0ae80e701de0d5c1a8825881df238c0ae8327057a03bc082c605061a041413442bd91c60b740ae8327065a039c0778605061a09c41348e4f1192494a077c0ef057a192c167860123310af6471815d064e0b3c4508605061a09a4568859d0882238c16e815d064e039c16788a10c0a0c3413882691c9e232415e426b9d7e1e1c6ac415d81ce238c0d086830cea17b42cc90a305ba0db40ae836a840b172c21485c681df039c28788e301de039a0aec0b90df60a52082c4410b3a2b42077c2dd038a0962073c8e30ca204140ae80e70c0a0a3c93693b911f1039e073810502ba081447180ef249d081696e8657193d057608288e30ca20574302828f24da2bdc9dc82d311f50576102815d020a238c908826b0b324b52102c15d020a150c34a88e305d21c8464d85931bf20d5c1b082d882bb039c92788e306be0416471810502ba0814470854b1e0a03ac0dc883f0e25081647180ef85ba03ac0dc80ef1b36043a0aec8e3020a3c140ae820504d73844312927f0e9908167828667054a4a641648cbc82bb0b74481410581ce493c471869505ba0d3c0e286850ea6164a073c20504d6238c328810501ce1814147926d27720f241dc815d233e2f0c1b2887e82bb181493683b90792238432386651092132c469897e81cf081416a810504d6039c47140ef8a961d6a073c721082e113407380af195e01f4077911a81cf48443908245245e039c0ae84cf0ba21de465e415da4221c842a5830f0c8e0d9c529816f037a0d5c865815d158226bc2dc84ee81cf152c187835106c2294c0b880e70c15105e20b84cb07724baa20bc41717861ed216ac26b040a041434a854b061e191c27b82d50c0a3b7c22d919f06cb06541a881d285ab08140e08695020a152c457826a820b194413582d5040a181493688e3051e4ee4167836505ba06e4082436581aa351432987ca86bf0b741b2420584d6238c2cc82d5051e110457b93b9040a0b4e302830d04de1664220864719c60ee43808bc31d7e4684393919f2056300c27482d2840b0b54302830d0b321104135828f15ee09bc9dc828d11c6191c4b39219207608b4102929905ba1c7c08281330a520d7a270c7f108cd0d960e28e190f860432135c8e30c8e1664270830f05aa18141348271088201c471b838911c20ee48d08bc30e4e4bbc483826b03a647a2135c36506a606541354907a3d228bc5138a2514521eac9664389879a0e241c292812342177a270c8e30b32191c16a8605061a09a4138844115ee00fc7278efb09c20ee45e18727274640b465347018cce088438044e1a4320f3427083892501240e0e287530ea11df61538cd4857b4684851919715a20af22dcc66d07720f242dc877c8c4b13244f24621a33e0652221c1c10a8e110c310434f85ba1892169c34f06c60b4a47cc1b911f123ee4b382dd021523e616e810c8a53)) (q (ReplayFast.packedGroup 6 0x1b1438687951606381c0b98eed0882114c22c83da8883094c0968ef3012a12920b9c33b18463bd400f825314b21b143ca86bd0d9204b4779857105a2021c2318bb10c4a44340b9432d9de2145c196915c876f46d45d8433b876e3bbc05a8ee105a204b47798b1916360cec1cb43b78156335c77a82d1025a3bcc2208eed076e114c22c93891de10ede0968ef30166396477a82d104a621443c8878f224e1e143648ff30156335c0598e59221a355c04a808700ca0edc09d813f0a2e131e4108e06888302cc72c80ab19ae04b47798463240e21421f8c12d1de61164778846327123bb21eece0707b716f477843b7812a021c8868065179a05ca1d1c775040d0b460968ef31dee0e5416843978c3a3be21cac56b1de90dc6117823d04663a645b18edc85a33bdc1688cd7072a3964059829186e20a4477843718166308c00f812d1de6094c583812d1de6022c229846306e10e560968ef304a6025404585c90f1a1294229845908c63bc41b8d30f1dd90dae129915517f50ce60028a5885db335c168c0af1dc204b40c542919846007c0968ef304a611645834253825a3bcc77a84111846092605a818f8c2a3b820b9cd5702e63bc20c5c6151de5061e0968ef30116114c22c930f1de105ce09d813f1c0e032489e412d816e02ec086412b8ada3bda094cfeb1c0d048e54f8a9d0d0d04660b7821524c1023e31b922701ae181404790a30b8a0ef408c91a708f238dc5178a3f0c3a292208cc671023201649dd8089152209b208cc6650c6e046481985d68233065438291db03a5023e337866701ae114c302822f011e04640fa82490b82094c568848b09362cfc51a8be7145e287c0158ae31f0d0466333808f2342035c338863b0c6e18e42298605045e0dbc1de83b711662f9c513811904e2287c815802908d21f1c51f81810a39046623c824d0255023e31b92270ce2199406b8605045e023c1378e61156e0a1c23c8719219628ac5138b8d025a07348b4408f8ce219bc33286370c0a1704047811904da1cac2459033091a0dcc2ef41198b82199406b8453045e469c08c81290d5a2cfc7f78195146a2f9c5158a3b148a1a7c1bc812314520a443c4412981ae469c09484e5025504a6332866f0b821814094412b938e28ba08cc0d70c0a08bc08c8173234e199433785c1090240cc0c3812b09ca271a0c3cb4f16ae2b845a58b4706ee0fc436e877f07b505ce8d3869f025504b63d58a248257199433785c1025312048198a628233469c3568b3f032a2f9c5158a2f144a05d4052869f0259023e302866f0b82035c3328453011e05cc08c801724e6256422891a70316120459f8a35145e289451d8187014a2be208cc6050b82035c117871f0232469c094812b02e618dc31c86ad167e0e5c5158a2f144a174c052812d966e28a2095c5c10cde12041c683388253062c0c686390a06065208cc08d0b8219c433780d708a61814136848b167e287c51a8be70056131c5128ffd03a5035e323831100ee063c08c8e330d36032406b8cfb1fce09ac2668fbf2162023404784d7045a164a06bc1191c660c4434d80c9031e01dc09485211d9207dc0fa871f184e217c901860b076e035c1b987652066177a094c66b023238cc188869b019201dc32381290e3e0edc06b8765072a0bec9348bb48253046471983110d3603240c78369025627846138441076e006c110812882570da4139831102321a6c335818f0c8e04b416887568253480c09c4119831e01dc2a683110c0a06b408c8f3b1f6a37fc1db836b02de21a40fa871f025204ac176926b012246dc764436b82323ed41db80e306d504660c7837107ba0dc48cb854b06e201dc2a683110c0a038c0b781290256219c08c83bd0ec606ec2a6818f00ee0c4430280ff02de21a438f83a3025604a408c83bd249211ac04892531d910f7643483a380ee153418885c10e3e4c8408c43718376063c03b854d0622191c00b87cf076e166c06b87650882123459f83a309960dc434b43a38cce27ac07f81d286e3063c2f8924910f221a21b5c18f0e3e21a20c7c1b9031d0bb61b580d71299063e03b83a31c660c4434d80c90e3e035c0fb81f507ba17043b285b70c8e063c1768feb071a14020c7c76506221a6c71980c91f6a12340c78ec90aca0dc492882fb09a51596333926920f5063e1479351042e0dc40c7869514f205fa1d1c64700ee0c443028521037238cc34d80c90746309c2e583bd076e211c00d87ad044207942ba81390e8a49a46ff43dd83720f7202fc05f01aa1fb439c873b229e1d842b28ba280bf153403b83111c6605bc0cb805e8433015c44d831b04311bc644b80d8897f11a47f690d107964e647818d988703027c6f7436f8c8e172c336864286a715042b342f5827e34020bfc0130eb6074c0bf836f00261d6c00b801906a640ac43682f486a7004c3ad817f14520dbc3338019145e12fc0ca833715a20d4c5158381144a451c0e88ff10f56336a25fc013002e006421b82f593222d1451a83f3148505fe1b780130eb6199400b8019238e466c17a8213145628bc5198195011a02448899033132241ec22684bf146a288c22993b702fe40c450f436f80261d6c33886650cd6199c1ba801700321de43be919b05ea084c2e98a2f0de228cc0468a370c2a444c4fd907b147e43641b78a231fde2ab23bec6371001) (q (ReplayFast.packedGroup 6 0x1c243648bb119ae055406d8e06808f011c086418b84ae081a0a2c0ab08a6118c3c38cd681c7051407181698be60b2c77c40e381aa03ac0a28ef502d2038c2fd86da81c708bc2fa80e3028a0e542d18eed1dea308c205926d0bf234ac66b818b04b61c7c77083750aa505a682b931505360b5c4a54145828a194477a80e31dda02ac32f8693200e3bcc20183951846487c35d86c122061e8c28985711cb236b40c690c7038e053c70341458ca202ac32f86750cee19e4349814501a7034c61141459dee3bd40718eed01562c6458d80250816051472c82950ad63bcc1df83c50076056c0b442959dea3bdc0718eed004a102c0a28e590a261e7c6d691f122060cea0a2c56d058a296208dd2011c0d038e14a80e31dde03ac77a82ab18460ffc1738453023640941a18ef3067239640a2877f0d8a2fec9eb8cd6828b0a540718eef008603ac56983d91de20dd423789910ab616740a282ec86730ffc4288791224e455419c83d8868711e42348cd703ca3bc2173c0e31dde0ffc07580ab269a0e1c77881e515a6335c3bd87eb15ee05543868e590276381c9b881751dee2abc2598ef28557010c0558058852b038c06684fe82371b041ff811b17f63bcc23c8cd68317032c58c8b1b0315038e02180eb16322c6c7a180e3279e032c0c5c5992475038e07180eb00863d0c1c283cd0686381c00d8c2701ae0dac0e485a303163bd40558295011a0244139827705563b74775930d05ce1b4a0c5ce9908a63b843878cd708f2062a1b5cef50156045477c93b91846105446288c70a0e19844664343815603ac0218f43070a0f3430180c9184e05140ead3b902190516064814f08cd03ae06a84db03aa3bcc77a86d91b5a0dc41d18c2301460d0c075810d10aa065c286879f0f46440c36090c717f64834905814486870dac7778343070a13b427581d51de60e8c61180a31dea1b646d6837116322c6c2b8856b1cb23bdc1db8e07218e4094360920d1d32195c83443b78086053c06492f722cd0d0e1d18c2303aa3bcc77a86d91b5a0dc426d8eed07aa487c35d9103076e15c41a143b797aa487a1d1c6d9072b02ac06943718156100c2088eed1846010c02c436b89920f5c27f43439cb20cee86387f51c0d0bb670382bfa18e36b2129c4830e6245b20eac1d50962094c1768ef107de3bb41bc84db0f6e0afc66b802b08ba0ea43b587730eea1b145698bfb1dde0bde2108c2285db075415dc0ab0575094e0ea80ab04a60aee24684b684a7094c2138c2307de07540558e411dde3bd426d8ef105763bdc24884b685770df453481e51cb21fac66b4291954a1442129c4b103ab02ac0ea8eef091e0eec8074225847a21aa0ead00f08d23bc423c8cd7044a396477a845309b636b412983fd1df239646d68177013202ac0868b610e323a647708029047a0752129c37d14d22b4c0f88ef70ef6145c2488567204a0644124d0c71c0d089677a900f08f211a466b8ef101fa308c0f2c3ff030f0df47c68bfa830303f472c417388b23fea097c453079504b61038eee819f0e8c3b540af88c61b42055c2ed015e3bdc0678e5902f604b4779856f04a602541ed84a50f261c340d2812f1aae033c72c80ab010e04ec09f84c6825f04b477980af1dee033c72c856f04a60254013814305463bb40c391b500c9033e0578ef702e6022c0438089165202e466b8ee10492355c14886f9025e08bc11980cf1dba381c0c081e5044a05040628d50825f0a4436580870112022c5948cd70166308c00f80ab025a3bcc04a8391025e019c7768ef108a63c72148c0870112022c5948cd701660dac6114249815602bc77b87f51c0e0604043808901162ca466b80b31846007c09682530b5906f68eb8390815702bc0b98641025a3bcc28b81bd0156381c29a86810d0a14fc1248cd7027e050472c8d5701723b84148804100863a641388eed047a118c440429182e6145c0de80ab1c0e092466b81411aae032c057916f1471092605781730a2e02ac8b78e07037a04ec0568e59027a355c06593d0815705cc0de813b07c602aa0dec12d1de602bc77b8395037a396405982490522335a0dec12d1de602bc77b809503790a8e23183b6849304b477980af1dee02540568e59037b15bc0bd85570eba1c440d24183818e36b2067c1730c7e19040448b19045e08cc15140af82e604b477980af1dda0924611921f0d761b0436291030ed21c343ca8ef51b5a06f48638eeb1c0e4e940c180cf1aae0aec72c82d18fea145c297915d1de10aee2b891eb0c4a04ec8ef8ef0849304b41248ef285470a8c76e40af9dea02ac05781730c8200e427f838526362f0c84340af8156308c6d680af1cb2094c0de90250d8248aa0dec0af1cb205dc0b98253025a3bcc04a93d50fae431c15d80011c0e2f941a082d0815f05cc129808b010e02245948cd717f61aec8818dad218e381c1f182f7037a499a055ceeb0156335c0578e5901660cec0c18dac8677308c00f8253012a4242057ceeb1dea02bc61180b51dc20d0c0bc80ab19ae04b477985710a7102be0bc80ab19ae094c04a801f22122962055c12d1de602ac05780ad18463b8472c834302f229d477a42d18ae24d720b9c2ed07b6022c168808902e639645e48ee10676308c12983711a550f6e22983f105a105ce19d8c23003e3bd41688253025a3bcc2b88a590d82) (ReplayFast.packedGroup 6 0x308a08dc02b1df63bcc05587871dea038c2b480a308220492063c3ef083a308c05182aa80fb36b40648e0702fa033406580c11dea038c2b48b19163603d488e90250e161b045818e5901fa308c5fd84150063408c77c402b9dea038c0158cd700fa046c77680311de6056c72c81551c0e05d42b4813b014e069438587110f2a449c20180c7025a3fe425284551de1031e0188ef30056335c0ad8e5902aa381c0ba80e30ad204ec05381a50e12438428b8bdd1b5901f608d8eed00623bcc0158cd702b639640aa8e0702ea038c2b4813b014e0694388879508a63bd420184a48063046c776802b19ae056c72c81551c0e05d4071813b0ad200c46118025013e069438591550096102c77a40318056335c0aa8e0702c604ec07180ab0062123c2108dad096a031c2b48b19163611b423e8ef10af63bdc28d87b0806300ac66b816301c62c6458d8eef006211f42bd85008063046c77683771dea00ac66b815b1cb205547038175007604ec07180ab00fa04a412d8bd71d323b7401881cd1e5a1ddc0c1869c825315a477080a5034a447c385411b8056335c0ad8e5902aa381c0ba813b01c602ac08d847904ae04a43fd8c2282533bbc2b4809f034a1c2c386915502523a6490683ff1de904a69f28f751dc1046e779811b1dde00ac66b815b1cb2038c2b4813b014e053c77a411b8156046c9fb8c22823700ac66b815b1cb20554703817501c615a409d8ef3014e06943859155023648aa092c4530949046e0948ef28057038c09d856900563bb408d8c23030239640bc8ef30252025c5fd81250d823bdc38682ea82f3075470381570302396408d8c2300563bb40718ef5012e04ec2b480ab0446095c77783ff17f61af436086c90e1a06949b881791dee3bac2488359199e3b7442b8ee084af10645cd4223803e025c58c8b1b08a611dc032857b0d9a3bdc386937083ab060472c811b1846007c04b805b01c6151c09d856901560444581816d0e161c2433c91550d922fec03283ef08a6163446c41818376038a095cef3184604a62088ef4823706040948ef301c600ac776811b01563bd409d8569032e04ac777814f87f236b40bb8ad5058a1c1a095c41d03a904a60158eed0156109c07e81d4823702640dd8e58805700ac04b80990302308a015c02b1de903ae247916a805736b4015813b01d61dec3668f2d176201947778ef308a611747788ff90a2e046c703817d07c9046e247813b01563bf40a78ef71cb2293417b84b481d704ec0718569204a1c348638ad51c0e053c72c40e381c60fbc11182571dda046c075813b0256114c2368cd70056061c61184211dde36b415d80650d961b1c88e860d218e04a477b42bb81c6088c1f780eb027604ac229811b08da335c12b8eed0056061c61184211dde3bd46d680991e5a39643bd814f204a09220c3cbfb012e1fe2095c2230576046a075c11b044602ac075846d0f0d03ae0758c2301c6088c210842b006a2c6458d9005232a3f3443b40eb99ae03ac0648e0701c60fbc5fd86bb22060afa075c2230236123407180eb231e0fbc66b8bfb0d7a1b240558e99096e114c69590cf045e14dc770921114d9046e77882571dda088c07183ef015636b408d841f08563bd47778c23004a0b440c38ad319ae1dec3bf8787204a1b1422990c714b207c47038e590a2e062413d411b9de2095c77680e307de3be477a811b007600d40208cd718463a642d48cb0823736b477882571dda088c07183ef023610847778ad30eee1dec3649025218e381c095813b029e055472c8cd700560264879412b81c60fbc11184211dde2b4c3bd9025218e381c12b8eed01fa39640bb80f5000204ac229845d0fde335a095c0e307de2b4c3bd87a30eee1db412b8eed06f207c41d58517034e208428981910255046e6d68ef104ae3bb407183ef01d6308c01282d105ce1aec88190c702350b9e0278c2285a3095c776802501c60fbc09d884319ae056c0aa8e591c0e2bbc52c42578446038c1f784270832308c7778dad04ae3bc40c38ad319ae1dec77d902502aa092212bcc231dde3bd41a182ba844736b416882571dda010c07582231dde0b9c0be8e07029e4802151c45919ad088e1518ef7031a095c77680431de6038c0558385083a125c61180a301262bac70380c9029e1a9c8fd822300350b9e77a8ef301c60fbc81482c50d760b9ca018c2285cf03f4168c2571dda3bd477980e31cb2043420e8eef03c636b2162c77522060f6400480f48557114c14d84a4824b029c00f8bfb0d7a1b04364870d00ca0494581845307b90a8e7798ef50ad6154412b8eed01c60aac72c8dad05a20b141518c22858b0fbc16242d1830a440c3d790c70aae381c28b87f4858b028c58742ab84ae3bb407181970aa20434151c41d0a010a6e804879084af3bd477980e307de095c77b829b1cb236b40bd80a70ad60a8c70380c7218e40f4379813b0f2a051425242a385460514a0684a4854704ec0aa82a319ad0a6e77982571dee3bd42b58dad0536061470387f50a2e155c07e87b31846455490f429b9de636b486390250d82487c14ac0fd1845095e12b8e5901fa095c72c8dad1de6308c90f86bb22061da4168824884af36b47798ef50ae2029c07183ef04ae051414a8e07019206448ef832d02650a5677980e303160fa4777425782ee3bcc77a813b155e))))) (q (q (q (ReplayFast.packedGroup 6 0x29c0548ee1049a469c6d68edd1d32073442e84c50291032e61180a3019101f6055800919ae11b4246936f0012335c03e8ef708da123477a81511cb2112c2b6802b1aae0dd41c3838d1dda3bbc26f83f314c901f629786a0801301f400480c18056042a004c0c1001210840699032801303040158d571de600240a08e071b5a032c9f88ef68197027406540d181a2477c8f8813281a303449f884fc81c302ac9fb40c19dea00ac777811b1dda030477983f901c1046e7778ef5023636b40158d5707e60424070812596a63bda08dcef500560fbc070849b01823bb46d68eef06ee00ac6ab819702123cb426f80270eee1dec3b687a307521434232857682134ddc8138f2c81c33bbc0158d57001204ec0a08e071b5a00ac6ab80e11dee03d629791df002e405a070c0c3030a0f7a069c02b1aae3bd405580d308d23bb426f91f10a2e00ac6ab852f1b5a381c0be86fc81a7124c25a40c98056355c611802100921aec057d10300cb4ddc6d640098056355c00480c31b5900260048ef30056355c0138ef5015e0e1c06480651846061c5fd91d908a61af411790a101c2136c07a80d3008a08041e685c1086503d60158d57004e3bcc0048ef5015e03240328c23030e114c93f40d3845e016c05580d3173a14da032c00901564fdc03240e3870e448c7fc40659de6002477a80af019200ac6ab802700ca114c07180e10dce1e9c9c48ef70ad61432071cef3015e00241c3806508a600e426d83cd0852184477c40659de63bbc0048ef5015e032404e802b1aae009c03280db8dae1b2a064c3f901923bba057cef500123bcc0158d57004e02ac7788459015e308c06d83ef2771036e004802b1aae009c7798ef51de211640578c2301562b1c9fb8eee815f10440c340099de63bb400484031de900267798eed0056355c77a8bb10d961b8c04e84df0d32002405740d398463a6450d8ee0819b11c40558af700564414055847115ee03342a08286819b02ac01580cd007e11c41c383d315ee32bc06982870c0a00ac26884a70a6a1c7c6138151040a043a069c471271103362388af7220a373a064c3ef015603349dc80c8819b0fbc1c380ab019a3fe429580d3088a3bca069c49b07de00ac0958d1300720f32066c3ef015611a49dc812a819700ac6ab80c3030a42d2064cc2301920fbc06584690255032e1c380ab1ff24b7c8b78ba91c820f341e586811de601149c780e7094103261f780ab1dea10447798fed08d214bc96f84b281830e1c01c8427225102160cb807d80560422023c02b1aae03143d885171fda3bb4018cf2d06b61a62015cdad01823bb402380c91c0e00c40158c23004a2bbc173402b808e021406d8eef0156038c060802b019201f466b92df0f0e40cc2a28252810b038c02380cd0062032c06d8eef16322c6c210902323823be416789ee8063033406580db1dde03047768ef516322c6c2048030808f03047768ef50156011c1f7840b01a5011e060802b01c602140238c23006a419a042c0851c0e3bd40718569218e1bcc81287a70d82143426d829500562fec9e88cd6810b03d477b8185023600ac06087f507aa03f4611851701e2038c2b4803b19ae025c042411b81ea036c77780e30156162c086803514b503d606d8eef01823bb401580ab0322477c4108ef10a2e03d472c810d02ee00d402c84211de6029c7ee40f581823bb407185690b0203f477986531845036e07180db0182382a06dcdad023602ac01580db19ae423c30383d701823bb40718b19163614042ac8561009a09ec2bd8e0703163bca06dc3d70056038c2b480f51de636b428085590ac216044108e5901b6381a08dc11b1b59036e06d8b02823700ac77a80c11dda0fcc071856923621dec81287a3218e144c70382ad0192463a07acef501823bb41f9802b01c615a40a2809d240e1292063c1e51de903060638ef301823bbc77a87fb18460ffc0638ef30ff6308c0158efb19ae010c5fd86bb0d82440c3d180f509b603c406482ec81eb3bd465080e2818f03047778ef5005602ac1fc80c70f221e348aa80f51de2046c66b8bfb184603f46d68e5902ee0b1208dc4710f0d031e0608eef018e049477a83f90936010c07185690252308c051811b094a335c2298bfb269a0f4c36084330f4617041568512825303047778ef501fa36b40f18e58824b3bd41fc802b01560e1c77880f50f22049461193b901fa0ec472c8af705462142092c0e30ad2028c08d82a3094903d677a83f9177d031e7778ef507f200ac07185690156031c1c382d51de22bdc66b809d02e5031e26d8eef1dea0fe407185690a1a1e7c3c187750f222b4c77885010ab212542248f2308a6335c04e84a481833bd401580e30ad2030407a8c23083a03f49e784db1b5a031c779858b06e214343cf81b50ab2440c4108248818f03d46118dad018200ac9e780e3018e335c07e8e5904562c6458d8125194e11dc644857b0ac20ba441082e51c0e04fc73c40f5818200ac07180f51de610648e093cf09d6049483c8168824b106424780ab096903d60638cd701c603d422984591de221c47fc40f59dea10445fd86c50f2a025c07185690949031e77a802b1df63bcc0638c230146104414d811a818f010c0558b7a818300ac0718569015603040648dad1c0e05f403e8cd70f0e3bec77980c701ea1bcc3ca811b2772) (ReplayFast.packedGroup 6 0x13da0e9d0630b7107361c292d2836b01dc1df8fb48363149413441a9809a201436c8c97190d06968f68270833f006c98d83028327074c841805883230e24122418f8e3a0e420c5c1d708bd061e04491ee830b0f2c1e8803f067d01ee2688fce80f301e403d804d156d060e2fb931483030374419417f82fe25620b4c169113105f633485b10e8618a2054cab90152026c5e2417b8fbe0b3c32a41198f421ffc3b086a50e920c6c9648347051204620bcc6771a2505d62a387d282e707ac06a90ef01cd05a667c889082b719d42b1819282ab1684376414f871a124c52b9022807700ec11a4149820211820a2c0450aa904fe1708498827b199c2cc86470c0a465c0708753108904b62fd92fc825719940bf844e825319dc335831c824b344c33b865c823f17e43a6411b80ae462208cc29d23ba369c81f810b82f62c22082c5fb0fe5025e04b86bf08ad03d668480e6805f17c401740f38a8a2e4a071c2510571038690b85c681a738ac17a8e76819f166c2e540cd86563d72065c87b03de226a064d153258a067c96040c78d0e18d417e40c584f20f0c082404782da292c0588046818314c47e740af8c8e1e92055c6030cca191c06b82450f5a06c400640a7895a41d2042cb39188e07ac3ee874f0a9a0c4403b81190a4101d602b807480fb151492d4075a3121f9c3b38c9c80cb00fc7a1403d80ca00f4494921480cb00f42f188bd0bc6086201ec88d052614640fd87351d5e0b8c0798669048636e446087670e5e1d0c10a88b105e2444412382b9054a0c540a182fd0616206a019c97f023900be1f4938307d2198432e86790cea1a4c01781010a02401427f85c70b8a06a43208103077a366c0c982df0b221f8440c8337177232ca017c3e91be2140421883bd0866124438084b6805702242d24009818200cc0708ef5007a3bcc01980091de200ac6ab8eed005e0de4201845509be0ea43b887a300ca108c77c82cf0a2101960158d571dda0024778803d1de6115477a84df0806019428789d680cb00ac6a4403d8ff636b477a8eed006610840558a4f1d3200f40158d57018600247788379005e021472c80750d3a1bac032407580123bc41bc845d0056355c26f802f00ea07b41d640758056355c0428e590ed6440c032d377024900ce77780091de20df401983e100123bc41be87770f0a10f2019c02b1aae36b40048ef11dde114c0328eed08ba335c0198c231d4e00bc8d8877b0efe4094362830123fd00ce0158d570186021472c80330fde38b409d8e071dea05f41f98699058a1b7a032cdad00ca3bcc2298eef010a3964055807519ae01f461184270a021604259407d8012031c77840759b5a01947798eef010a39640158d5716322c6c77d81511c0e05f403a8ee10ff6308c01080a11dea0ffc02582c50d7501d677d803f0f8a15fa032c4530056355c06180091de23bbc1be80851cb202ac22c845519ae3bb401f8caf1c5a381c0be806501523b84126825b1dea3b7474c9029039a1cca032c17d210205f401591ff1aad011e23e84751ba500f671b8cd68063145c22840098056002466b8047006600c401e8eed08e21074071403d80ea04ec0328e07007a3bdc0158d57018a3bd434c80af0dbd01d60048cd7008e00cc01e8ef71dea00ac6ab80ab00f611b42388ef31dda100c2b584df0a1a00ac6ab80af0f3d00c60048cd7008e00cc77a802b1aae02ac777803100f6114c23684711de601f477640319dea3bbc0158d5700ca381c062800919ae04ec01880cd1dd9011e01e8ef700ca381c0048cd71dea02ac61180c9019602847798ee1091a11b49e682991dde0ffc03a813b275e011a03ac02b1aae3bec1568eed09be0a44796403d8056042c053800919ae11c4776846d1de6114c77a802b1aae00f403e8eee807b029c0048cd7007a01d403b802b1aae3bd42388eed09be00bc2368ef308064394239845300ca381c06280cf1d32034c34c88530dce108c3b98ef90b520eba069cef30056355c09e8e59031a034c554818e81a700ac6ab813d1cb23a6477a8eed09be43940558ef90b9a198c2d482cf1419033e053800919ae00f403b846d1de602ac8d38b75072e3b8201ec02b1aae3bd40048cd7014e11c477684df005e11b4779840321ca114c0328e07018a02ac01e807902761a643738773075e168c0fd802b0012335c053847121ca3bb40558d5700ca381c062845308da3bcc01e807902763bd434c802f0806137c373877307520dec1d786df0dea154421b8e990b563f8c067403d8056355c77a84df005e100c019803d18463a6490f86bd0eda25841d740a7814e004c99840a7814e3bb424a802b1aae019470380c50012335c77a80ab00f604ec34c86df0dea113428b80cf823e05f46d640a78012033466b407d819e4c0a032c0651dee01f409d80f480fb3bd40048cd700ca3bdc24a852f1e463bb40158d571b5a030c34c86df0eea3cb49f88eee80cb01f4779800919ae3bd40158d570ad6034c08d81511cb205ec05381a50e164474032411b81a6002466b807d1de6032c77a802b1aae1fbc2388eed21ca137c40940d38012335c03e8ef301963bd42b5802b1aae04ec3f7845308e23bb401784df0806034c25287910ede1e0c1d781a70a29034e03e8ef31dea002466b813b086e032c3f784711dda100c0158d57005e114c8b6856b0222)) (q (ReplayFast.packedGroup 6 0x232c30e867b018e19fc32381fb09ea0724008826d06ce467402886bb21c6082402540978c8e19141f785f30b05019e021818a80970fbc596804b163e487c35d8775040e0fa4590404b8c8e192408a93ad27a62c84591807714de03c43bf8a810d8a3f0a00ec67b00ce479433e804303b22acc022848b0082007432381fb045e00f4063918301b602a40c5867b0cfa122c32386490c2a2c9c5388b87152e230c1f7804b04a2025c36181430e6e4a3c14540db818e2d545168a61169206f490f4067807a031c027806704922d72033c0c7009e2bec01e8b15039628b402184850c8a191c2f983ef241a3f9435d404f8086062c01e8043009e1854593404f8c8a013c01180430c8e3c9c38d90e30d921aec9b483ef22e608d42f98bab044a487c9e48b8e809f010c30a8b0a807b013c021818b049a063c11a8067009e010c01e80da846b010c323864507de17cc26e403d8c8a191c01e834103f618545ca8b0b00464da435d86c30eea1cdc569823517424eb453840db831e013c021861501b62e520c7c04f049a010c2e986151755019e027804300ce062e30a8a3c80cf013c02180670c2a2e52033c04f0086191c31886450bae17cc1f7806701b6185402740db818e12145508b8680cf031c33f867b048e09c49d6861516162e840118b6926d1013e0638043049a28b45ae85d3169a2d540338a6103162bec02180c716aa28b45a683fb119610bc9d68b5106fa013a033c0c716aa028c0c58afb00460fec323867f0c8a19ec02d82710e6a0ab4229806704824852033c0db00cd062e0638647048e062c0fd8b4914c208bc0c7424d818e184c021861116a9091e0228a5e8087091c126825b00850936021824708321784956424784ae010a112cb11018e2d74323867f0c8a19ec1388a770e6a0d7c22990ce80874d1412386470c8a17cc5238b11175a010c112404f80460fbc7c683ef009d089646580c70c8e192420583ff17022d341e5847908a6089453540438cfa19fc339867b1196093412a804302470ac4091424784a6091a12dc3e90bc210c2123d34515b2232c12b8a47049a091a12bc6470c8a0b2a12ac6470c9210647a14253808a031c323867f0c9219ec0fd836715660f4c23c81a484a342949b4424d882a102c5c74247971210345d6412f8956232a063c247025e031c31a82d706a20b6a123c2470ba618cc27f4247825e031c16e86470c8a18cc5b68a67059504be32386310c8a04bc1238a5d25e1091e323812f03f6031c32286490c660944123873501960d7c0d3864b231223743ed824d1fa20fbc1f484fb103a154496290650a0e12ec1918b9926ce2902128c6470c8a1784165824905864ca2126c6470c8a232c2f982cb0a122eb2097d345049a031c147828d0c8e19142f982cb16da0d841299351273e12e45d584a104a20fac12a812f175e23b212ac67d0cf60e6a128c8cb0c6209442ed42538c62094a126c0c70c8e18c432282cf268a17cc126935104a70fb42eb42519e361372126c6450c8e17cc4658649273e088c5d642498c8e18c432285e11d420b2a123c6470c8a18cc5888a670be504be46583ed0c8e19245e485950ab6041a063c0c7025e091c33d867f0c8a191c318827707ce0c9497840c7825e19141718b5f0cfa191c318867f0c5e19cc33d800d1242031c9c692f0848f480c32282e30c8e07ec57f92c101961b8418d8b5e825f18d4097827704ea0b6a121c453221904be59a83e713be18cc53386450c8e00f41178649119617cc1658bab14ee291c2038b8f025e21aa0bac54702e907b630792a082eb199c0f641739a4605cc0cd4053811e1a541358175049e0a64029423785424d4211ac09b1b9908ae22382508357069c0d542238a124d2a10ec5fb120908662d388ca800b337c00286b119d1085616789290355081612d82ac84030c3c1698a52830b4aec0c241fd9f9617e44a941f1859e17fc97188a3101107be7e5930a82170c2431186ab2436071c300833305fd02968ee831b053a1d9c3a186b7068a0d1c94d903f014a042a0f6c30b24b5078699e8c2b0b3a171410e85c683230ffc46541418a5207d42be408f8a8a023c05741339cd2135a084c1eb0e99034e40c929511bd034632384e0818709f445540958a5209fc27840618a7615640d040538c0a023c310403583223b32007c233047a3a92002ccdf108208dc75740019c6e34040078087012a02dc05a80b31efa3d04061805300c200d473b8dcb02ee3e042b88d01000204ec069882101a2145c7bc8459219a1e14364843b000a218a000c1770e4a2b54000919280c3003c02980b31cee02d471b8d011ad6018455a86cb223a44c46e540c39ee2003c05b8f7d1f02024e1fc88ca80c33d046808035845e08f470f91e31d8d003e02c93b9006a3dac6b5800f1f0601847b88f810212372a030c00f00b2004c030843e801f016401a8d6b27723dac5278ec70026003c71b809302663dc46e58f8100c2030c004869903963f9436f4133a7723dac7c0813187e6232a049cd6b1ed6340409d81e1028206347158f81026204cc8ef85170706149c7bc845d01263dc41f981f081270634331849701261b543968061254a0ca47b1894a83cb069425e412784aa07f2066c30f011a0cac09380cd02d605b48278be3182906fe0e085470d2a294c0df844283c701dc99c41d583d6) (q (ReplayFast.packedGroup 6 0x8d2011c547103e008c30280af0c7218dc08984fe8047008c64f85510a8e207c40e84a9095e20a409f8055055a0d9c07d913312b103ee187854703821f2434a812d01ea049c12e814b049e077410040558aba23c2011c3ef0ad204ec1a080fb01061c2c8aa922b027615a41a080fb01061c2c8938c9f0932151c40f881d03820fbc34a8239046e0154011841f18b62b4c41c8c5c84730fbc0e086950a8e1fec9d38425083231ac5698c7081f712642a3881f0d2a07042b4813b068203ec11c87fb084a304a11cc055181503ee34a881d07de20a40e08547045e0c3c09d834101f6476409680af047232fc07a82611ca220ec7334239827608bc1f791d90a8e057421283d3198e0d9c1308e57107639ba011c22f1d1231948ec83811a22008c07a8ed280ab040402a86e51afa377c7449131237e020a11bca351722015437241dd8382077211ac6950382151c11b824e82830a943338141197908ae30385450259089602680ee84472ffc28d8c5c840711ec21788ca803b007410141b1803a06c210ec01d047504a600e8128829f00740a74033803a00ca10ac01d0cad082600e84ce840f00741c541fd803a099a0ccc01d033107d600e8d2683e300745c941ef803a2a0a0f3c01d1f31078e00e8da4838b007473941bd803a21120dcc01d17f106ae00e894e8347007438b41a1803a3f9a0cdc01d26a5063e00e8aec831700741e34181803a473a0b9c01d25ed051e00e8ea28287007478a412d803a3b7a095c01d20ed047600e811c820b007460140f5803a0992079c01d204503be00e868681d3007432140b7a17a4c540654013816e03a40308013006e03bc02c902d1f9213f2077c0b700260184000853d006e02540fc40b780c2004c01b8001119600642ce81db03ea17a402c808b016e1c9c22890411a6903a60308013006e016405b87510019004e0008fdf1196004c074850b11d503a603081eb014b0b3c7e5864b073a4662009c00d003a150c0008061014a16ec2e180130d2a07143a88a831b760a8425a82cd210e076c095838a814b382c05284b111960fac23d40a58026018400084c91a920394277866f0e3e00740fc81db1f31004e000801100260f2407740618002039c03080a501ea13a42e840a58002039c030854d01ae0b3c32888cb014a22a412282230cb21f74074879709ce03543a7800d061e35140f7821d037205ac1b28111063e2d9411c88fe81d344d43d040a5803a003407386030f5a070431c86370c760dbc07492dc80c300040738ca3059e018446f88d110310186465850911bd00f629f88e6804f3f440524001801a018401e802701e614fc0008d1301aa40342ff91f280c300f401381a71196142c6cc80d5059e322417c4027807a232c01380610445009e01e8001004e232c2f481f100c206aa01ec8cb020a009c01e864b0446050c3de88e6807b009c0d38105000203cc46585450342154401e850912b6246432685e9062d00f600e81a7025a00f497e85f50d1e2a0c4304105803a069c0798173038a1a549d085490002009c7058d1308ee03545418105022f0b3c0cd410591ce23f44198937020a045c0a3412d834e403409688fc82e703cc2a481a711ce000446584c92352259426a92ca804f1cf400086510be6009c3c0801d034e08543d685f501b103ce1af8001834e232c0798001055a07ac0b9850b12ca16fc6914173855a07ac0d38c470fba07f43d04143834e259443790ad140d000646581730a1603cc0008143188e1f740c088370f410606465850b188e1f7439d8549064d05ce07981a711d1050e0d386ce80031cf407980010796194446584b10be6009c2ca4001803a232c079813b045e0d0432886070a9a01dc0dc90111c66088c00082cb0be61e047f3814306c60d54764938d07e9050e6268d011cee007c6478afc81e703cc09182cf23121f7439d8173030203540d3814312d5060600e85470cce048c0e08695061a2a9c13282ac82e703cc16781230a8e070434a830d02e603545538dfd040a093c18a849d20fe154425a858e82e703cc16791890fba1cec09181a724aa24dc0a1c721056d048e00e854703821a54186860700a2078c7f380770d521d7c41890b103fe219a079c01d059e1a5418681a701e6047c30380511fb61d7c47381e72312066c3ee873b0e9e37dc06a91810455047e0d382cf055a07ac691896a81e7069c43a400182020b2c2f98000804f38dc465800d059e069c0008101020603cc01385091415009e1a08d1f1bd6362c74a8027028602640bb8afd034608bc384835f0d92090a079c2cf0002040471b8fd31a92344c1568039277636ba06dc64f053a17f43d0831f105a1d1c16387552276165a063c3a5119502a631e9098812f0b3c08f4067859e05ca028c01d01e5013e0f580d51fa60ab2025c73b0ec21ba200ed3450c8e191456c82cb00960074080804f0cfa19fc339867b0245013e3238645009e01441658bac80a32b64027c0c716b20074027842b0c2a2e9a027c0c716b2184c5d6404b8c8e19142f986450c8e08fa021c403119500f60c0895a803b00f402180c70c8e191400e804b145a2cbc58a84852242438c35d805107de45cc2f98b5c8097191400e803d0086031c323867f0cf6013c0fd84f50392019c242804b164e082487186bb00a20fbc8b985f31755012e0638485012e) (ReplayFast.packedGroup 6 0x132427f80331b763f4c258811b1a924e6486881251a2619bc035807f0d0a19dc34084c90c564154089838501e60ecc1578039007e0d2c03386ff04e20bec1c9806920fa19a441a80271099019e2f0829300ce31a42dc8ebb1d7201e60548c1680cf4b0496280cb01921a32029c18d011d00ce36c811b20aa044c01980530d22150c6568ca703e206a42af833702fd014e26484ff01ca03b42648b7907d613f40298161033a05cc3db4053899213f482a811b00660fac61583ed01ca03b40268b790db2044c0cf833712b206e40828067011e014c03f927f0f6e181c480826e80cf0234043920300f207f2029c08f00fe019a01dcc6d0a3631d2019d0550526046c0fd80e501da13245bc86d920aa044c01d80330cc219740808677125213fc3db838502e60cdc5dc80531d9e30640538eca806700ec08d81fb01ca03b42648b790db2415408980e70f6e01f43ad916d020203f402c86e50b9e1bdc32f8089142e30ac019817318422ee43f1888b02d203246758daa81cf035408d81130a924a5c05b407d899201f427f400fa4fa2eec0c8800e80fb01f432f866b09922de436c803b20aa1edc0768113070a03cc086931b0c46039c3cc8bb9107901f608d86d909922de43db803b01ca03b464384fd09fe1bdc24b807d02e611c453d939b00cd01f608d86d909922de437b803b09fa13fc24b8c2b0f6e196c49481fb01da415408987fd01e6049c98d81051772014c445812324f900ee07280ed09922de436c811b20aa1a448e08e0b0a8632b401d885b194e03fc16a855f0d721ff423b807d02e60c4a093c49709922de436c811b20aa0734276846908ee0f14077806705e60c4a091cbbb01520d7208fc41b09fd046e83185eb0cea19ac0f0812480d32fdc5db80a900d1045e69b80c2822700040948e3c821313e4101409d874e05f204dc09d0136358a07dcc7d0baa302207accfd1e7a08f476140e79c421f92025cdbf0636012a02ac07500a9038e1fb88ca81b7101c46540d98826232a069c40b1195033e20788ca819b101446540c5881a232a057c4a3119502ae20488ca8153104446540a7882a232a052c5051195025e28b854e811f145c2b340858a2e04e2041c54111cd01fe29e88e680eb1344473406b8b82189a023c683008d00ae046802a80cf34b42b340478d02011a01dc03b00fd007e31d8198801f007c0078ce1046233ba007c00f09e501862f288ca80af38dc30b4053a58a4b049489152809f22ac9628db8803f3a9466682331d69000600088f2803738dc5a181e480274a6c8bd80e2801b022c33381328003006c00686f10002181446f932d0282004a000c0010a0e311c3ef801f11aa1a9200fc001252a1bc400d80d71031006e24480d8801b00040d3800d115a006c46e8507252a492c8f9881701aa007c0428928803f00340d3801b057a000200dc00d0036046c029401b834e003445687dd0e7645ec02787ec801b006c00f80570026046c3ee873b00c207ac15c80d5001a1f7c1da8d671149018627b80578036015a00fc01b003e015e0698000803f007c3a582cf01ce07ac0e78fe0803f000428588cb0db2007a014cd67119d007e01480008037000400d801f0053141c46f401f803e035c16784891a89007e07381eb0002006c00f8507114e1a2c467401f81ce07ac00f80570149007e32c87dd0e7645ec45285f923e5006e413801b01ce07ac009811b0fba1cec8bd80971149006e00086510c061d2c1e18211018a232c7ff850b0e5100360ea917a80031bc40008fdf0051000600688190052237c47586f10c06000408d87dd0f2e1cec02b80dd11a20ae4942850903d60e644658871019e006c6f6400d834e23bc475800102361f7c006801f0b09003600680d700532354014400d801a244c014c25f0001006e30180a90b95003600088eb001a02ac152830b0cce180c2a38599197a063c0c58029037601cc260801b041e09641989049014e04d42e081e880530a943338cbd0b324c1418586030ca2402c10481d902aa01ac27c896e801b000408d87df0d4a17ec43e918700e90006006806700020184475869503820b3c244829f0052383408482ac80c300040068067019a02bc14f8029103a0ab448980da8053232c03085e903d62f2a000c067001a00a40418001103a047a041c08f055a07ac14f82b30e86235433440298106069c014406781ea019c041c13b0105019e07a800d034e03ec014c8e911322054033802911b503ee333822b11c503d600680cd015e0c1c33385ed11c9036e0f580971022224c03392ff119d033644388990c9a05ec64c40af800220741af4083801a206400f88ea80d70a943d492cf10161e2c34b40638c0e121c1ab848080ab14cc47340538db20002014c0dd022d008e8f888e6803f070434a8547061e04fc414802300a6048c00f83a100020ab416e834f035e081412e8180803f014c011882902460f2c34a813f0382151c2b4822f061e04ec1a082cb0be63a245c88083025a1c2c38491550d92015499c8d110132018c014801f1da605246324055972238dc07a826118ca3b4c1138f4c80a7008c34a81c10a8e181405780d704d607bc0df805300d601c402a849d096a3fda02ac2dd0325008e45c813f0a8e207c25784a90dde207402a8023059e08bc47888b111ae036c44f405583821a542a380cd0692)))) (q (q (ReplayFast.packedGroup 6 0x22c0438089002a004412287f7109621641928cf6804b190401f86790cee19ac0b5816d016201b4103820309f204dc01d8074801b070c0148099010617d405680bb016604b401393b100d20224006802503d6076c0ec819d035e027e0258db90185009601280ad017202ec2e9812d004e4ec42f0800a801b022c00c8025005204b40138099010617d405680b9017602cc2e993b1002a004400684830c0e00c403a814703ce060498d804f11be02940034099804a02b405c80bb0ba604b401393b10bc2046c02681c303f6002a041c1c30052022c00c8025015a02e405d85d3025a009c9d881a50bc207ec543800b918608646858f491dfe002c7684069828605243898219001100a600c808b004a009c05680bb001a02cc0438015002200fc3fb884b0cea19e49c681b30256078c0c09325276201d40428beb007500960e187008047009c9d84007815e0452001c0030052009c003800901fe039c0a186b912ce0092001c003004e00a4003800901ce040451f8023007e009413180d10ab5000e01380028053009c00380090296040451f811d0046000c014889911b636fc3a0879b00d24ccc1cc802480d30494041807501de13f4185855112ba22aa014c027023a001c00480030046040451f802918e6379c04c80ef02c6055c03440999bce05940ac80699a3a057c723402981ce00240038101023a008c01f85e1004e052c51f80a5112a04fc6df873f20961acc7e38883034200a2001c5f501ce00240038675007e04b407f88df00d2000a012c009000e039c012814b01fe050c0cd812d000500960738009000e008c07f803f03de000e00481010406174c0128c5f1d06376477f8177013e000a012c009020203140128c0f185205dc0ba923d1f22026461d8bc5024e0484117913b186105d60e481cb159e3072012c0d3004a3a440bb910a818b2fb40698de6809704e40258fa91f1205f405281b8809704e40258f9701a63152025c17d018e0652011c0270012039c0a488df00463eec05288ea8047237c00380090296039c080804b014a31cc1dc80c509ce1e5c3dd85730aa2008a025c12500962262073c00901ce05d40a4932881cf001c080800880fb039c21c400181ce01f4000400d81ce0032085c0e702150806073882283df418c00041ed81ce1c8a0adc0e702b5079607386e083c3039c35141dd81ce16e20eac0e707cd074e073860a839f039c8db41cd81ce480a0e3d30d00010706073846a837f039c17441bb81ce21a20dcc0e7104906be073833c8353039c35541a781ce188a0d1c0e71771067e9218000833b38f4000419b81ce2b6a0ccc0e70669065607388f68327039c47a418f81ce277a0c6c0e72581060e073937e8303039c50b417d81ce0c620bdc90d000105d6442800082e7039c35a4169a18a00020b0d25b0001055607387d882970b7c00041498cb600020a1c6910001050607388bc827f039c45b413b81ce203209cc0e7066d04d607381c68267039c45f412d8bd60002094c0e71289049e0738292824b039c45d41238cbe000207bc0e710f902de01380f08157039c14981fb1d7100fe32e8000807307b46d34033925202da017c5ef0001001e00080070bde00040738d87004e001c00482df11be00bc01988bd03062242019c001005e012c44d85f700d210b2003c027000200240198d871b0a00fc6bf819117b2001c71b80f705be1c646b180391ab602ac07cc5c1183500e6000803901f217ac9d8403f804e000407380331b0e174c6ad85eb000e026c5ec838507a24aec1e5803f1aa6114c07b800b1e4e358c38d82930d9208bc3ac409b80020e142f5802706d9001e0048d851aee04c46bf80d317b2001c6b18e3701ee026c09181031a9634bc0bb8125071e0e346c0861f15321abc3638aab219e08bc0d18d52824b00040198d871b0a35dc0698bd91a5e01640458087011204c46bf85d31ab6001c6b18e3701ee026c54c85eb0016354c0fd919d1b5e01340cd87c100f62bac69f4123800e358c0198d871b0a35dc0698bd91c6e03dc0988d7f0ba6356c01b80ab8016354a003c0e71aee00240198d871b0a034c5ec8e3701ee04c46bf85d31ab602d40818d4b1a5e026414b8277000e35ba019c0ab0bc2184c6b193bb006502ae6bb80ab1b09047e00080e703a50476943800082371a0c95f41159f2e3d547848c731332379a089cdf1000103d6330800080130004649800101ce4c3432f86750cf2002471b801b0df60004073930d0012197c33a867900363b0c71b91c10cc23dec14992c501ea0294013820c8037006c0fd4009804e00043308f7b189206447b685d30012034c7b3930d022a3d0c761803f1e4e33f487186bb10e5041600c80fda63608842f340fb8bf217dc4a940eda3820002068c5b501a1039e82a8000819b4c4c25840679f9a047201dc06701ce033407680c500763012076cfa30a3638e2066c0d9019a088a073c0e701b2033463140e798ea03147d5406781f6138c06d806681c7039c0718c5101a63e3a071c13101c6315a073cf8b189e06447c240e5800205d40a184b081934c544b2407f98963da40718f6e80c302940638061082d01f652186370bd617bc51b8093147e12fc0ca90f90bbd01ae27a81d7105501a61cc901c80cf39247de851b1f6d00ce5ec8d85014e361a013c001099200cc0928d49023e) (q (ReplayFast.packedGroup 6 0x73c5608273005618fc2cf85a10b3217742f38033022205440ad81eb03fe01140d185e7007e050c33c86770cea41641f48015036a030c025403382de01c428f4031800a00fc33b80ff0cf24c640148675020600640a1803100e201dc019800f036602540cf81691c824ca48764033800a03fc014803102a201c428f85d8806300fc33b8679005219d400c826d271a17642cc859f003200fc33c80290cea09b49c685dd007e19e433a8029003209b49c685d90c7a299c002803f0cf219d40148271034a07fc022801904da19dc07f931903d6040c0a181b5077e460c1f681b7043e027a014c027005200fc0a1803301220fa40184033805200641f4880e8053006401f81430cd600a49248187091e019c2ee4029800a00fc0a18197024e040c0128029015e07b2014c127004a237c0f680a51f7615e43dd86190f41009601280291eae029c61d40298152033c61f4025987a3d5406c8f5a804708642bb401b8796230c41740198296001200bc0050296032c55f818c802b085c40184b8802312040d58062801f19e433a938d00d609d48c5807c801b031c2fb901c801707340f240098c0e122a002c1230cea19e4005800d00124e3400281c700d6074c5478324800b002c004938d01ea03b4013812700a6004400b80a50032174c0078005110d003e71b8015001e00ca00cc4e50ba6051401440178016049c004938d002e3c7c87f8e26802f03dc0938f3f0012183c08c887a8023009c441802701da236c02980f50bc202bc2fd81731bc100260298017002203b400c804d0011006609385230126185479c4017802e002c091867501ea00bc00c818f09ca015a00cc011001a002c00c81d306e604ba00cc011002a009c091867501ea03e40e383cb001a03b430b836900de04d408640178986004607a85d30015003600580f50ba60034762845a801b021c046800b01ea03b40138213038e00bc2e9801127620f14011400b80a6013c012800b008e00340e380f50bc203b401389291bc207b4100806103b900360238009024619d407681c7002a123c25c92490162003430b81ff0082043a00ac02900fd002e012804f024619e433b866b0cea03d407680271c6e0ad400487130016185c0d2826d0036293c01b82a90b6e022411681bd002e062c17d816d08ce0e7c00c400b801607ec01b801503f1002e07681230cea03d433b82b51c6e1c4c2f08027038e002a012c0ed01ea009404d870127710096076804f004a002402680ed004e123c1c281c72492156c08740258936148c30a8024809f03d409180ed004e014c0e08009009e011c07c81c70b5e4ec41e58127024619e433b80590376057442f405981da009c0aa93cf021d013e0e9804e80a700bc07a404f816a2d0c71b81e0809b1c048038500808f011c02180a91885011e7b480db189500ce6ce8008806313fc280805300e900a60148c4501a63d92014c1310322310a00ac011002a04b40f7867503661fda012c009015230d2011c05904050066057849e801f02a40498c44801b006401180310c0e003c15380250d061a04096800d010e00a49df806d02e203540194029804e0054008810701e201b4758400f804600c43038025025a07ec01180310c0e022400c8229004a060c014812d002a0044686800d05b207a42e9800f017e11fc101400f811202c4316800f0326038a00cc023006200a4341866d002a0044686800d010e006498d931f01d201342568046809b021c26c804786fe01ea018c029004600940968019002200c407e860880630094096801900220f3c01186750d0200340458031040612c452a804d0a5a011c00a8011016e041a026c025025a006400883cf006200a407180230cda051c0d1403180461a0433a866d004a04b40448031017a02c42588a5509f208540fe8608806300640138025025a00441e78029004619b42fa800d09b201340a38030809b009c2e9812d0c820b6c018c04b00d2041a014c181004619d40ce40238046083c00880191786052c16b4023804a04b40068015004e4ec40278029024e02fc011907527a2041a011c04f001a00940148127017e04b401880230ba613e42c58641002a0044686808901021a2472e40298032022c0118027001a00c427c804f0b1600940c0812d276201d431c8087011200540088105009a0214025802903aa2a1c8c1810d029203bc04b816700d3035408b402999ee0f0404b802901dd013e05e80b100d20094006812d0062008c2e9810d0292009c32080150022343404481fb020e07a407880e5045100ee26a804e804700940968023007501a602681a48077080c018818101c600ec0d1400fa71a1f34007403b8302190400a80111a1a022c04380890032177c9c681af060a38fc33c86850182164452a80cc8063009c0088015001a0bbc00c808b03022564012812d001a13f4014810701aa00c402680328063022c043817b06a603ba014c1490219009600a8011007e19ac012812b0fed009642580150022343401281df0bb100960138641004a00540088d0d001a00a40f4918f020d00a60458087007e050c03a808f004e19e433a8025005219dc0448019002206cc3e693b100fa00c4190803a8053021c03d4025801a00540088d0d004a00fc0a186790cea021c03a8085005202f405881a5048900a60438015010a00fc0a186790cea) (ReplayFast.packedGroup 5 0x400d8005001200bc0818001025a0f2c006800f0406174c7808fa918c2028c14081271ffa074c5e88ac5045e3e2c0e89185064645a2006c009025a00bc00088c2800f290c51f804314690006002800f001200bc081812d004e001c31c863b148628fc00080430ba6053c51a80650f39001e0028009004e007c00680070a8a003c0a485890aa2040c0cb801d000a052c09688df005e05242f080170022047c00a401d8c0e06fc0b04011818e004c39f87b90bee16ca003c005003e0034013800f0012040c0cb81550352069c0a58199004a237c017812d0022029400e82030ba6001a00ed3b10426001a008c607115620549a780dd04961d0401e87030022053400e805b150e306c9d889ba801b0014013800f001200bc09681970296008c46f80290056037406f800d019100a640a91f5015e02941414025800a00240078103004a237c403802f025a00a4962802b815e03740014029800a00bc09681490bc2005408f80c7204100960028009001e040c0cb88df000a00bc09681490bf61e843b09111031a005401b8061023d008e0028009005e009c0078103025a05240cb85450b1201442a88017004617ec00a8201050a4bfc09d401583f6049c00a80aa8047237c403892925fd007e002800f0012052400f811d03e9007e002801f001205240d0800f023a00bc09680af0075007e002800902920684002800f0012009c017812d0292065c08e81f51252237c3d0803b014a450a00ac0791d75003e0138009005e02ec00a80eb001d005600280bb001200bc0a48015091e2b9400f847503e2052c09c817f0449007e00f8009025a24a200fc00500122f3c017849b020604b42f08197003e00940fd80231d76034c60b4025800a007c0048bcf093604b42f0819703f6008c0028009005e040c51780bb002a123c5728b53025a052475e8eb3043611dc2d78eb701de015428d8dfb0312054c1a640238fa2063200fc201000a00240178149023e031c2f0832f20410056004802f001f2d4c2804001800a00bc5218001146a04c451b4009807e050c0148019002a069c0158005007e050c00c8029001e00cc0128015034e055433c8675020619dc3358197003e176408585a1015a02ec13881eb233a071421a80092306404c2a888df004600de97f8814804b00fc0a18015034e055400c80290cf219ac33a802b004a18f464581b0804b00140188015003200fc0a181a902aa040c01486790cd6065c00785db043a00cc1f481852492012c01280af0c362e2c0924033800a03fc0bc803e806300640d1402ba32e16649124015800a00a401f867901fe040c00c8677263206b401881d30016))) (q (ReplayFast.packedGroup 4 0x4b4000c019000a07ac000800b0bee17ec001889b001221ea001c019000a07ac000800b0bee00e400180090281000600281eb0002001e01c8132800703dc200929a8003001c0898245004e006444a800706160004089800503d60024001889b23060274449400b804e237c33490bd0e864a6c3ea4009827a001e00281eb0032001c3348db90e864a6c4474007800a07ac2fb8007001a00e40a04007800e002c0048004801b17dc00380310016006407d812900be24da004c0d70011001e00281fb164a001c2cc80e103f2075c3fb400b8032068c0138019000a07ac00987430cd21cec3b0860f068a04ca004c02703ee18140b4819f070a22e41e640078cea00fa002c009000a16648514005800a225c003400989120014003c1190265001600c889c80070d9c00c86071c6601dc0398acf006a002c0d24001804e0014000800f001200bc081812d0796080c2e9800d0022001c0018015024e3ff40e98bd104e608bc00b8c4f185a46141608be8802f02a489d8f28802b30dc0548f48800f3bfc0548c24800700140068009005e040c007812d00020f2c001861518bd000e0028011001a00240178103001e04b400083cb000e080c05080a90006008402493550d7640948718dd926ee082c5c18fab1f12042402e80f280230024017800f025a) (q (ReplayFast.packedGroup 1 0x227418d829d05e20464001903f0c1e161a001c5f70636072c3078f27068a1c6c3b087150e7607cc0168dbe8003001c00085e100060064164889a8007) (ReplayFast.packedGroup 0 0xc81330002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36282 : (runProg 6 (evenMask 217) (s36282,get4 s36282 0) p36282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h84 h90 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4173 u20 20) u53 53) u84 84) u117 117)
  have u67 := (R (R (R (R Z4174 u20 20) u53 53) u84 84) u117 117)
  have u5 := (R (R (R (R Z4175 u20 20) u53 53) u84 84) u117 117)
  have u69 := (R (R (R (R Z4176 u20 20) u53 53) u84 84) u117 117)
  have u26 := (R (R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90) u117 117)
  have u115 := (R (R (R (R (R Z5183 u20 20) u51 51) u53 53) u84 84) u117 117)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36282 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z5748 u53 53) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,Z6772,Z1828,Z1828⟩,⟨(R u62 Z2792 62),(R Z7316 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5062 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z6118,Z1182,Z1182⟩,⟨Z1971,Z6885,Z1971,Z1971⟩,⟨(R u126 Z3207 126),Z7462,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5222,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1497,(R Z6364 u28 28),Z1497,Z1497⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6999 u28 28),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3454,(R Z7608 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z5521,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z6602,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2489,Z7158,Z2489,Z2489⟩,⟨Z3656,(R (R Z7764 u28 28) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4929,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z5964 u75 75),Z1054,Z1054⟩,⟨Z1851,Z6807,Z1851,Z1851⟩,⟨(R u57 Z2939 57),Z7348,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5102 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6172 u75 75),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u56 Z2044 56),(R Z6904 u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3321,Z7503,Z3321,Z3321⟩⟩,⟨⟨(R Z623 u5 5),Z5290,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u63 Z1569 63),Z6422,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7039 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,(R Z7650 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z778,(R (R Z5582 u53 53) u117 117),Z778,Z778⟩,⟨Z1723,Z6654,Z1723,Z1723⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7202 u75 75),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3727,(R Z7799 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4977,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z6014 u108 108),Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),(R Z6839 u28 28),(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,⟨(R u121 Z2963 121),Z7383,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R (R Z5125 u20 20) u84 84),Z387,Z387⟩,⟨Z1358,Z6236,Z1358,Z1358⟩,⟨(R u57 Z2091 57),Z6940,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3355,(R Z7525 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z657,Z5435,Z657,Z657⟩,⟨Z1606,(R Z6480 u108 108),Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z7064 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,(R Z7695 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z800,Z5611,Z800,Z800⟩,⟨Z1754,Z6720,Z1754,Z1754⟩,⟨Z2602,(R Z7242 u75 75),Z2602,Z2602⟩,Z3763⟩⟩,⟨⟨⟨Z267,(R (R Z5008 u53 53) u117 117),Z267,Z267⟩,⟨Z1118,Z6058,Z1118,Z1118⟩,⟨Z1936,(R Z6859 u108 108),Z1936,Z1936⟩,⟨(R (R Z3121 u108 108) u123 123),Z7428,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5155 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),Z6308,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6975,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3413,(R Z7578 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z693,(R (R Z5484 u53 53) u117 117),Z693,Z693⟩,⟨Z1649,(R Z6536 u28 28),Z1649,Z1649⟩,⟨(R u107 Z2434 107),Z7122,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3615,(R (R Z7737 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5668 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1791 u3 3) u39 39) u43 43) u51 51),(R Z6751 u75 75),(R (R (R (R Z1791 u3 3) u39 39) u43 43) u51 51),(R (R (R (R Z1791 u3 3) u39 39) u43 43) u51 51)⟩,⟨Z2666,(R Z7278 u75 75),Z2666,Z2666⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4906 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z940 u3 3) u20 20) u23 23) u51 51),Z5772,(R (R (R (R Z940 u3 3) u20 20) u23 23) u51 51),(R (R (R (R Z940 u3 3) u20 20) u23 23) u51 51)⟩,⟨Z1832,Z6777,Z1832,Z1832⟩,⟨(R (R Z2821 u117 117) u120 120),Z7323,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5067 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),Z6128,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1975,Z6889,Z1975,Z1975⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7466,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R Z5243 u53 53) u117 117),(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨(R u126 Z1535 126),Z6380,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2256,Z7010,Z2256,Z2256⟩,⟨Z3470,(R Z7623 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z5532,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z6614 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),(R Z7167 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3668,Z7771,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4953,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5980,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1860,Z6813,Z1860,Z1860⟩,⟨(R u57 Z2946 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5107 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z6184 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R (R Z6913 u75 75) u108 108),Z2061,Z2061⟩,⟨Z3325,Z7507,Z3325,Z3325⟩⟩,⟨⟨Z631,(R (R Z5299 u53 53) u117 117),Z631,Z631⟩,⟨Z1581,Z6432,Z1581,Z1581⟩,⟨Z2328,(R Z7044 u75 75),Z2328,Z2328⟩,⟨Z3522,Z7662,Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),Z5591,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z6680,Z1734,Z1734⟩,⟨Z2576,(R (R Z7211 u75 75) u108 108),Z2576,Z2576⟩,⟨Z3733,(R Z7808 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z4984,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1103,Z6024,Z1103,Z1103⟩,⟨(R Z1919 u69 69),(R Z6843 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7390,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5132 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z6252,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6949 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5441,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6502,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z7076,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7707,Z3575,Z3575⟩⟩,⟨⟨Z811,Z5626,Z811,Z811⟩,⟨Z1758,(R Z6731 u75 75),Z1758,Z1758⟩,⟨Z2610,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2610,Z2610⟩,Z3782⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5029,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1124,Z6072,Z1124,Z1124⟩,⟨Z1951,(R Z6865 u108 108),Z1951,Z1951⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z7438,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5172 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1464,Z6320,Z1464,Z1464⟩,⟨Z2167,(R Z6982 u28 28),Z2167,Z2167⟩,⟨Z3422,(R Z7584 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z700,Z5492,Z700,Z700⟩,⟨Z1653,(R Z6552 u28 28),Z1653,Z1653⟩,⟨Z2454,(R (R Z7133 u28 28) u108 108),Z2454,Z2454⟩,⟨Z3620,(R (R Z7744 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z859,Z5691,Z859,Z859⟩,⟨(R u115 (R u107 Z1799 107) 115),(R Z6756 u75 75),(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨(R u56 Z2683 56),(R (R Z7287 u75 75) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4910 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z961 115),(R (R Z5819 u53 53) u117 117),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1836,(R Z6789 u108 108),Z1836,Z1836⟩,⟨(R u56 (R u55 Z2884 55) 56),Z7330,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5089 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z6144,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2012 71),Z6893,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),(R Z7479 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,Z5261,Z599,Z599⟩,⟨(R u126 Z1546 126),Z6394,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2266 u12 12) u43 43),Z7014,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3475,Z7635,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),Z5544,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6624,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u108 108),(R Z7179 u75 75),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3691,Z7782,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4958,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R Z5992 u28 28),Z1077,Z1077⟩,⟨(R Z1868 u108 108),Z6824,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2951 121),(R Z7366 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5113 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u26 Z1296 26),(R Z6200 u75 75),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2077 u120 120),(R Z6922 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,Z7513,Z3333,Z3333⟩⟩,⟨⟨(R Z646 u69 69),Z5421,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1590,Z6452,Z1590,Z1590⟩,⟨Z2339,(R (R Z7049 u75 75) u108 108),Z2339,Z2339⟩,⟨Z3545,Z7676,Z3545,Z3545⟩⟩,⟨⟨Z788,Z5598,Z788,Z788⟩,⟨Z1739,Z6704,Z1739,Z1739⟩,⟨(R Z2585 u58 58),(R Z7221 u75 75),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3752,Z7815,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z4991,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1107,Z6038,Z1107,Z1107⟩,⟨(R (R Z1923 u69 69) u117 117),Z6849,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3071,Z7403,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5141 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z6272,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6954,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3380,Z7541,Z3380,Z3380⟩⟩,⟨⟨Z680,Z5452,Z680,Z680⟩,⟨Z1637,Z6510,Z1637,Z1637⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,⟨Z3593,Z7718,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),Z5636,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z6737,Z1762,Z1762⟩,⟨(R u115 Z2643 115),(R (R Z7261 u75 75) u108 108),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3832⟩⟩,⟨⟨⟨Z290,(R (R Z5038 u53 53) u117 117),Z290,Z290⟩,⟨Z1128,Z6082,Z1128,Z1128⟩,⟨Z1957,Z6872,Z1957,Z1957⟩,⟨(R u126 Z3199 126),(R Z7444 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5181 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1474,Z6340,Z1474,Z1474⟩,⟨(R Z2185 u108 108),Z6986,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z704,Z5509,Z704,Z704⟩,⟨Z1657,Z6576,Z1657,Z1657⟩,⟨Z2472,(R Z7141 u108 108),Z2472,Z2472⟩,⟨Z3637,(R Z7752 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5713 u53 53) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1819,Z6764,Z1819,Z1819⟩,⟨Z2706,Z7301,Z2706,Z2706⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4917 u20 20) u53 53) u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R Z5839 u53 53) u117 117),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨Z1845,Z6797,Z1845,Z1845⟩,⟨(R u56 Z2891 56),Z7338,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5095 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6152,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2024 u119 119),(R Z6897 u108 108),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z615,Z5271,Z615,Z615⟩,⟨(R u63 Z1557 63),(R Z6410 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2308,Z7024,Z2308,Z2308⟩,⟨Z3498,(R Z7639 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z762,(R (R Z5562 u53 53) u117 117),Z762,Z762⟩,⟨Z1712,(R Z6638 u108 108),Z1712,Z1712⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7185 u75 75),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3710,Z7788,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4966,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,Z6006,Z1083,Z1083⟩,⟨Z1876,Z6833,Z1876,Z1876⟩,⟨(R u121 Z2959 121),Z7372,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5119 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6216 u75 75),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z6928 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3341,Z7517,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5427 u53 53) u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1602 u127 127),Z6468,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2346,(R Z7058 u28 28),Z2346,Z2346⟩,⟨Z3563,(R Z7690 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5604 u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1746,Z6716,Z1746,Z1746⟩,⟨Z2592,(R Z7232 u75 75),Z2592,Z2592⟩,⟨Z3757,(R Z7838 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5000,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1113,Z6046,Z1113,Z1113⟩,⟨Z1928,Z6854,Z1928,Z1928⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5149 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1392 u75 75) u123 123),Z6294,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u121 Z2128 121),Z6962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7557 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z685,Z5466,Z685,Z685⟩,⟨Z1641,(R Z6518 u108 108),Z1641,Z1641⟩,⟨(R u107 Z2428 107),Z7101,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3610,(R Z7727 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z5656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z6743,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R (R (R u115 Z2661 115) u119 119) u123 123),(R Z7267 u75 75),(R (R (R u115 Z2661 115) u119 119) u123 123),(R (R (R u115 Z2661 115) u119 119) u123 123)⟩,Z3854⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5052 u53 53) u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),(R Z6104 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z6878 u108 108),Z1963,Z1963⟩,⟨(R u126 Z3203 126),Z7455,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z5211,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨Z1487,Z6356,Z1487,Z1487⟩,⟨(R u107 Z2226 107),(R Z6992 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3445,(R Z7595 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z5514,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z6588 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7148 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,(R Z7757 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5734 u53 53) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,Z6768,Z1823,Z1823⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7308,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5764 u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,Z6773,Z1829,Z1829⟩,⟨(R u126 Z2815 126),Z7320,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5063 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,Z6120,Z1196,Z1196⟩,⟨Z1972,Z6886,Z1972,Z1972⟩,⟨(R u126 Z3208 126),Z7463,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z589 76),Z5229,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1498,Z6368,Z1498,Z1498⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z7003,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z5522,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z6604,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2490,(R Z7159 u108 108),Z2490,Z2490⟩,⟨Z3661,(R Z7766 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4930,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,Z5968,Z1060,Z1060⟩,⟨Z1854,(R Z6808 u28 28),Z1854,Z1854⟩,⟨(R u57 Z2940 57),(R Z7349 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5103 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z6176 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2047 56),(R Z6905 u75 75),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3322,Z7504,Z3322,Z3322⟩⟩,⟨⟨(R Z624 u5 5),Z5292,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u63 Z1572 63),Z6426,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7040 u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,Z7654,Z3517,Z3517⟩⟩,⟨⟨(R Z779 u12 12),Z5587,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z6656,Z1724,Z1724⟩,⟨Z2560,(R Z7203 u75 75),Z2560,Z2560⟩,⟨Z3729,Z7803,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4980,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R Z6016 u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1898,(R Z6840 u28 28),Z1898,Z1898⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7384 u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5127 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,Z6240,Z1360,Z1360⟩,⟨(R u57 Z2093 57),Z6941,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3357,(R Z7526 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z663,Z5436,Z663,Z663⟩,⟨Z1614,Z6484,Z1614,Z1614⟩,⟨(R u126 Z2386 126),Z7066,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5613 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1755,Z6725,Z1755,Z1755⟩,⟨Z2605,(R Z7243 u75 75),Z2605,Z2605⟩,Z3776⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5010,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1119,Z6060,Z1119,Z1119⟩,⟨Z1937,Z6860,Z1937,Z1937⟩,⟨(R Z3123 u108 108),(R Z7430 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5165 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6312 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6976,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3415,Z7580,Z3415,Z3415⟩⟩,⟨⟨Z695,Z5486,Z695,Z695⟩,⟨Z1650,(R Z6544 u28 28),Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z7123,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3616,(R Z7739 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),Z5670,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),(R Z6752 u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2677 56),(R (R Z7279 u75 75) u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4907 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z942 u3 3) u20 20) u23 23) u51 51),(R (R Z5775 u53 53) u117 117),(R (R (R (R Z942 u3 3) u20 20) u23 23) u51 51),(R (R (R (R Z942 u3 3) u20 20) u23 23) u51 51)⟩,⟨Z1833,Z6785,Z1833,Z1833⟩,⟨(R u56 (R u55 Z2879 55) 56),Z7326,(R u56 (R u55 Z2879 55) 56),(R u56 (R u55 Z2879 55) 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5069 u20 20) u53 53) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1203 u20 20) u23 23),Z6136,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z1976,Z6890,Z1976,Z1976⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7470 u108 108),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),Z5245,(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R u126 Z1536 126),Z6382,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2259,Z7011,Z2259,Z2259⟩,⟨Z3471,(R Z7627 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z5535,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6616 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u108 108),(R Z7168 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3675,(R Z7772 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4954,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5984,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1863,Z6818,Z1863,Z1863⟩,⟨(R u57 Z2947 57),(R Z7360 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5108 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z6188 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6919,Z2067,Z2067⟩,⟨Z3326,(R Z7508 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z632,(R (R Z5308 u53 53) u117 117),Z632,Z632⟩,⟨Z1582,Z6440,Z1582,Z1582⟩,⟨Z2330,(R Z7045 u75 75),Z2330,Z2330⟩,⟨Z3524,(R Z7663 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z784 u12 12),Z5592,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1735,Z6682,Z1735,Z1735⟩,⟨Z2579,(R Z7216 u75 75),Z2579,Z2579⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4985,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1104,Z6030,Z1104,Z1104⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6844 u28 28) u108 108),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7392 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z6256 u28 28),Z1368,Z1368⟩,⟨(R u121 Z2115 121),Z6950,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R Z7535 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5444,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6504,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z7077,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7708 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5628 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6732,Z1759,Z1759⟩,⟨Z2611,(R (R Z7255 u28 28) u75 75),Z2611,Z2611⟩,Z3823⟩⟩,⟨⟨⟨Z287,Z5030,Z287,Z287⟩,⟨Z1125,Z6074,Z1125,Z1125⟩,⟨Z1953,Z6867,Z1953,Z1953⟩,⟨(R u126 Z3195 126),Z7439,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5174 u20 20) u53 53) u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6324,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2171,Z6983,Z2171,Z2171⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z701,(R (R Z5495 u53 53) u117 117),Z701,Z701⟩,⟨Z1654,(R Z6560 u28 28),Z1654,Z1654⟩,⟨Z2459,(R Z7135 u28 28),Z2459,Z2459⟩,⟨Z3632,(R Z7746 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z864,(R (R Z5694 u53 53) u117 117),Z864,Z864⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z6758 u75 75),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨(R u115 Z2694 115),(R (R Z7288 u75 75) u108 108),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4911 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5821,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1837,Z6791,Z1837,Z1837⟩,⟨(R u56 (R u55 Z2885 55) 56),Z7332,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5091 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6146,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),Z7481,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z603,(R (R Z5264 u53 53) u117 117),Z603,Z603⟩,⟨(R Z1547 u90 90),Z6404,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7016,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3488,Z7636,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z751 71),Z5545,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u108 108),(R Z7181 u75 75),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3692,(R Z7783 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4960,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z5996,Z1079,Z1079⟩,⟨(R Z1869 u108 108),(R Z6825 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2952 121),Z7367,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5115 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6204 u75 75),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2078,Z6923,Z2078,Z2078⟩,⟨Z3335,Z7514,Z3335,Z3335⟩⟩,⟨⟨(R Z647 u69 69),Z5423,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1591,(R Z6456 u28 28),Z1591,Z1591⟩,⟨Z2342,(R Z7051 u75 75),Z2342,Z2342⟩,⟨Z3547,(R Z7678 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z790 76),Z5600,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,Z6713,Z1741,Z1741⟩,⟨(R Z2586 u58 58),(R Z7222 u75 75),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3753,(R Z7823 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4992,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨(R (R Z3092 u58 58) u64 64),Z7405,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5142 u20 20) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1389 u123 123),Z6276,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6955 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,Z7544,Z3382,Z3382⟩⟩,⟨⟨Z681,Z5458,Z681,Z681⟩,⟨Z1638,Z6512,Z1638,Z1638⟩,⟨(R u63 Z2404 63),Z7090,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3595,(R Z7719 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5639 u53 53) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,Z6739,Z1763,Z1763⟩,⟨(R u115 Z2649 115),(R Z7262 u75 75),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3833⟩⟩,⟨⟨⟨Z291,Z5040,Z291,Z291⟩,⟨(R u71 Z1158 71),Z6084,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,(R Z6874 u108 108),Z1960,Z1960⟩,⟨(R u126 Z3200 126),(R Z7447 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z5188 u20 20) u53 53) u84 84) u117 117),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1479,Z6342,Z1479,Z1479⟩,⟨(R Z2186 u108 108),Z6987,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z705,Z5510,Z705,Z705⟩,⟨Z1658,Z6578,Z1658,Z1658⟩,⟨(R (R Z2475 u46 46) u64 64),Z7143,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3641,(R Z7754 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z887 u20 20),Z5715,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,Z6765,Z1820,Z1820⟩,⟨(R (R Z2718 u84 84) u120 120),Z7302,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4919 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1047 u5 5) u23 23) u53 53),(R (R Z5848 u53 53) u117 117),(R (R (R Z1047 u5 5) u23 23) u53 53),(R (R (R Z1047 u5 5) u23 23) u53 53)⟩,⟨Z1847,Z6800,Z1847,Z1847⟩,⟨(R u56 Z2894 56),(R Z7339 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5096 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z6160,Z1235,Z1235⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,⟨Z3318,Z7495,Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R Z5273 u53 53) u117 117),Z618,Z618⟩,⟨(R u63 Z1560 63),(R Z6412 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2310,Z7025,Z2310,Z2310⟩,⟨Z3500,Z7641,Z3500,Z3500⟩⟩,⟨⟨Z768,(R (R Z5568 u53 53) u117 117),Z768,Z768⟩,⟨Z1715,(R Z6640 u108 108),Z1715,Z1715⟩,⟨(R u121 Z2541 121),(R Z7186 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7791 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4968,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,Z6008,Z1086,Z1086⟩,⟨(R (R Z1893 u5 5) u39 39),Z6834,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2960 121),Z7375,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5120 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R Z6224 u75 75),Z1341,Z1341⟩,⟨(R Z2082 u120 120),(R Z6936 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3351,(R Z7518 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z652,Z5429,Z652,Z652⟩,⟨(R Z1603 u127 127),Z6470,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2377 126),Z7059,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7691 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z797 76),Z5606,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1749,Z6717,Z1749,Z1749⟩,⟨Z2596,(R Z7233 u75 75),Z2596,Z2596⟩,⟨Z3759,(R Z7844 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z5002,Z247,Z247⟩,⟨Z1114,Z6048,Z1114,Z1114⟩,⟨Z1930,Z6856,Z1930,Z1930⟩,⟨Z3115,Z7414,Z3115,Z3115⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z5150 u20 20) u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1393 u75 75) u123 123),Z6296,(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,⟨Z3388,(R Z7561 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z689,Z5467,Z689,Z689⟩,⟨Z1642,Z6524,Z1642,Z1642⟩,⟨Z2429,Z7102,Z2429,Z2429⟩,⟨Z3611,(R Z7728 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z5661,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R Z6744 u108 108),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R (R u115 Z2663 115) u123 123),(R (R Z7268 u75 75) u108 108),(R (R u115 Z2663 115) u123 123),(R (R u115 Z2663 115) u123 123)⟩,Z3858⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5058 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),Z6108,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,(R Z6879 u108 108),Z1965,Z1965⟩,⟨(R u126 Z3204 126),Z7456,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z5212,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1490,Z6358,Z1490,Z1490⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6995 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z5515,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z6592,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,Z7149,Z2482,Z2482⟩,⟨Z3647,(R (R Z7759 u28 28) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5736,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,(R Z6769 u28 28),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7309,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5766,Z917,Z917⟩,⟨Z1830,Z6774,Z1830,Z1830⟩,⟨(R u126 Z2816 126),Z7321,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),(R (R Z5065 u20 20) u84 84),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39)⟩,⟨(R u56 Z1197 56),Z6122,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1973,Z6887,Z1973,Z1973⟩,⟨(R u126 Z3209 126),(R Z7464 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z5231 u53 53) u117 117),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1499,Z6370,Z1499,Z1499⟩,⟨Z2253,(R Z7005 u108 108),Z2253,Z2253⟩,⟨Z3458,Z7618,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z5525,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,(R Z7163 u108 108),Z2495,Z2495⟩,⟨Z3663,Z7769,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4933 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),Z5972,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1856,Z6810,Z1856,Z1856⟩,⟨(R u57 Z2941 57),(R Z7353 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5104 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R Z6178 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u39 39),(R Z6906 u75 75),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3323,Z7505,Z3323,Z3323⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5294 u53 53) u117 117),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1574 u23 23),Z6428,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7041 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,(R Z7656 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),Z5588,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,Z6664,Z1726,Z1726⟩,⟨Z2567,(R Z7204 u75 75),Z2567,Z2567⟩,⟨Z3730,(R Z7804 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4981,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),Z6020,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1899,(R Z6841 u28 28),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7386,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5128 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z6244,Z1361,Z1361⟩,⟨(R u57 Z2100 57),(R Z6942 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,(R (R Z7527 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),Z5437,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6496 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z7072 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,(R Z7701 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z803 76),Z5615,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1756,Z6726,Z1756,Z1756⟩,⟨Z2607,(R (R Z7244 u75 75) u108 108),Z2607,Z2607⟩,Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5013,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1121,(R Z6064 u28 28),Z1121,Z1121⟩,⟨Z1943,Z6861,Z1943,Z1943⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7435,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5166 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,Z6316,Z1447,Z1447⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6978 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩,⟨⟨Z696,Z5488,Z696,Z696⟩,⟨Z1651,(R Z6546 u28 28),Z1651,Z1651⟩,⟨(R u107 Z2440 107),(R Z7124 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3617,(R Z7741 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5683 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),(R Z6753 u75 75),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2678 56),(R Z7281 u75 75),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4908 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z943 u3 3) u23 23) u51 51),Z5777,(R (R (R Z943 u3 3) u23 23) u51 51),(R (R (R Z943 u3 3) u23 23) u51 51)⟩,⟨Z1834,Z6787,Z1834,Z1834⟩,⟨(R u56 (R u55 Z2881 55) 56),Z7327,(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5071 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z6138,Z1210,Z1210⟩,⟨(R u71 Z2007 71),(R Z6891 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7474,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R Z5254 u53 53) u117 117),(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨(R u126 Z1541 126),(R Z6386 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7012 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3472,(R Z7628 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5538 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6620,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u108 108),(R Z7176 u75 75),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,Z7776,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5986,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1865 u108 108),Z6821,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7364,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5109 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z6192 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6920,Z2071,Z2071⟩,⟨Z3328,Z7510,Z3328,Z3328⟩⟩,⟨⟨Z635,Z5418,Z635,Z635⟩,⟨Z1584,Z6442,Z1584,Z1584⟩,⟨Z2334,(R Z7047 u75 75),Z2334,Z2334⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5594 u53 53) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1737,(R Z6694 u108 108),Z1737,Z1737⟩,⟨(R Z2581 u58 58),(R (R Z7217 u28 28) u75 75),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3739,Z7810,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4987 u53 53) u117 117),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1105,Z6032,Z1105,Z1105⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6846 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3022 57),(R Z7393 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5136 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z6260,Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6952,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7536,Z3376,Z3376⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5447,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1633,Z6506,Z1633,Z1633⟩,⟨(R u126 Z2394 126),(R Z7078 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,Z7710,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z6733,Z1760,Z1760⟩,⟨Z2612,(R Z7258 u75 75),Z2612,Z2612⟩,Z3829⟩⟩,⟨⟨⟨Z288,(R (R Z5032 u53 53) u117 117),Z288,Z288⟩,⟨Z1126,Z6076,Z1126,Z1126⟩,⟨Z1954,Z6869,Z1954,Z1954⟩,⟨(R u126 Z3197 126),(R Z7440 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5176 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6328,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2180,Z6984,Z2180,Z2180⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z702,Z5497,Z702,Z702⟩,⟨Z1655,(R Z6562 u28 28),Z1655,Z1655⟩,⟨Z2461,Z7139,Z2461,Z2461⟩,⟨Z3633,(R Z7749 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z873 26),Z5696,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z6759 u75 75),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨(R u115 Z2695 115),(R Z7297 u28 28),(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4914 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5824 u53 53) u117 117),Z1023,Z1023⟩,⟨Z1838,Z6794,Z1838,Z1838⟩,⟨(R u56 (R u55 Z2888 55) 56),Z7335,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨Z334,(R (R Z5092 u20 20) u84 84),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),Z6148,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),(R Z7484 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z606,Z5266,Z606,Z606⟩,⟨Z1553,Z6406,Z1553,Z1553⟩,⟨(R Z2268 u12 12),Z7022,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3489,Z7637,Z3489,Z3489⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5547 u53 53) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),Z6634,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z7182 u75 75),Z2507,Z2507⟩,⟨Z3696,Z7785,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4962 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,Z6000,Z1080,Z1080⟩,⟨(R Z1870 u108 108),(R Z6829 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2953 121),Z7368,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5116 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6208 u75 75),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z6926,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u69 69),Z5424,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1600,Z6460,Z1600,Z1600⟩,⟨Z2344,Z7056,Z2344,Z2344⟩,⟨Z3548,(R Z7682 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z791 76),Z5601,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,(R Z6714 u75 75),Z1743,Z1743⟩,⟨Z2589,(R Z7227 u75 75),Z2589,Z2589⟩,⟨Z3754,(R Z7833 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4995,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1109,Z6042,Z1109,Z1109⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7407 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R (R (R Z5144 u20 20) u53 53) u84 84) u117 117),Z440,Z440⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z6280 u108 108),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6957,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,Z7552,Z3384,Z3384⟩⟩,⟨⟨Z683,(R (R Z5460 u53 53) u117 117),Z683,Z683⟩,⟨Z1639,Z6514,Z1639,Z1639⟩,⟨(R u63 Z2417 63),(R Z7091 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3596,(R Z7723 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5648 u53 53) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1764,Z6740,Z1764,Z1764⟩,⟨(R u115 Z2655 115),(R Z7263 u75 75),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3835⟩⟩,⟨⟨⟨Z292,(R (R Z5043 u53 53) u117 117),Z292,Z292⟩,⟨(R u71 Z1161 71),Z6092,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1961,Z6875,Z1961,Z1961⟩,⟨(R u126 Z3201 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5208,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1484,Z6344,Z1484,Z1484⟩,⟨Z2187,(R Z6988 u108 108),Z2187,Z2187⟩,⟨Z3441,(R (R Z7593 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z5511,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6580,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z7146,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3642,(R (R Z7755 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R Z5728 u53 53) u117 117),Z897,Z897⟩,⟨Z1821,Z6766,Z1821,Z1821⟩,⟨Z2772,(R Z7303 u108 108),Z2772,Z2772⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z4925,Z35,Z35⟩,⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R Z5858 u53 53) u117 117),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,⟨(R u56 Z2897 56),Z7345,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5098 u20 20) u53 53) u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6162,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2041,Z6899,Z2041,Z2041⟩,⟨Z3319,(R Z7497 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z620 u5 5),Z5275,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u63 Z1563 63),Z6416,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2313,(R Z7027 u108 108),Z2313,Z2313⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z773,Z5570,Z773,Z773⟩,⟨Z1717,Z6644,Z1717,Z1717⟩,⟨(R u121 Z2542 121),(R Z7196 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7792 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4973,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6010,Z1088,Z1088⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),(R Z6835 u108 108),(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,⟨(R u121 Z2961 121),Z7377,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5121 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R Z6226 u75 75),Z1353,Z1353⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨Z3352,Z7519,Z3352,Z3352⟩⟩,⟨⟨Z653,Z5432,Z653,Z653⟩,⟨(R Z1604 u127 127),Z6472,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),Z7062,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R Z7692 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z798,Z5609,Z798,Z798⟩,⟨Z1750,Z6718,Z1750,Z1750⟩,⟨Z2598,(R (R Z7234 u75 75) u108 108),Z2598,Z2598⟩,⟨Z3760,Z7846,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z263,Z5005,Z263,Z263⟩,⟨Z1115,Z6052,Z1115,Z1115⟩,⟨Z1931,Z6857,Z1931,Z1931⟩,⟨(R (R Z3118 u108 108) u123 123),Z7417,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5151 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u76 Z1426 76),Z6300,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2140,(R Z6967 u108 108),Z2140,Z2140⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z691,(R (R Z5469 u53 53) u117 117),Z691,Z691⟩,⟨Z1643,Z6526,Z1643,Z1643⟩,⟨Z2431,Z7112,Z2431,Z2431⟩,⟨Z3613,(R Z7735 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z5665,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1789 u3 3) u43 43) u51 51),(R Z6748 u75 75),(R (R (R Z1789 u3 3) u43 43) u51 51),(R (R (R Z1789 u3 3) u43 43) u51 51)⟩,⟨(R (R (R u115 Z2664 115) u119 119) u123 123),(R Z7269 u75 75),(R (R (R u115 Z2664 115) u119 119) u123 123),(R (R (R u115 Z2664 115) u119 119) u123 123)⟩,Z3859⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5060 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),Z6112,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,Z6881,Z1966,Z1966⟩,⟨(R u126 Z3205 126),(R Z7457 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5216,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1495,Z6360,Z1495,Z1495⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6996 u28 28),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3447,Z7606,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5517 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6594,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,Z7150,Z2484,Z2484⟩,⟨Z3649,(R Z7761 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5739 u53 53) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,Z6770,Z1826,Z1826⟩,⟨(R u62 Z2789 62),Z7314,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4904 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5770 u53 53) u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1831,(R Z6775 u108 108),Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R Z7322 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5066 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1198 56),Z6124,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z1974,Z6888,Z1974,Z1974⟩,⟨(R u126 Z3210 126),Z7465,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),Z5236,(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨(R u126 Z1530 126),Z6376,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2254,Z7007,Z2254,Z2254⟩,⟨Z3469,(R Z7619 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z5530,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,Z7165,Z2500,Z2500⟩,⟨Z3665,Z7770,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4952,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5976,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1857,Z6812,Z1857,Z1857⟩,⟨(R u57 Z2945 57),(R Z7356 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5105 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z6180 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6911 u75 75),Z2058,Z2058⟩,⟨Z3324,Z7506,Z3324,Z3324⟩⟩,⟨⟨Z628,Z5296,Z628,Z628⟩,⟨Z1580,Z6430,Z1580,Z1580⟩,⟨Z2325,(R Z7042 u75 75),Z2325,Z2325⟩,⟨Z3521,Z7661,Z3521,Z3521⟩⟩,⟨⟨(R Z781 u12 12),Z5590,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1729,(R Z6674 u108 108),Z1729,Z1729⟩,⟨Z2572,(R Z7209 u75 75),Z2572,Z2572⟩,⟨Z3732,Z7806,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4983,Z141,Z141⟩,⟨(R Z1102 u30 30),Z6022,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1902,(R Z6842 u28 28),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7388 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5131 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z6248,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2102 57),Z6944,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,(R Z7529 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5439 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6500,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),Z7073,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z7706,Z3574,Z3574⟩⟩,⟨⟨Z808,Z5625,Z808,Z808⟩,⟨Z1757,(R Z6727 u108 108),Z1757,Z1757⟩,⟨Z2608,(R (R Z7251 u28 28) u75 75),Z2608,Z2608⟩,Z3780⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5019,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1123,Z6068,Z1123,Z1123⟩,⟨(R Z1950 u46 46),Z6864,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7436,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z473,(R (R (R (R Z5168 u20 20) u53 53) u84 84) u117 117),Z473,Z473⟩,⟨Z1461,Z6318,Z1461,Z1461⟩,⟨(R (R Z2162 u46 46) u58 58),Z6980,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3420,Z7583,Z3420,Z3420⟩⟩,⟨⟨Z699,(R (R Z5490 u53 53) u117 117),Z699,Z699⟩,⟨Z1652,(R Z6548 u28 28),Z1652,Z1652⟩,⟨(R Z2451 u127 127),(R Z7131 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,(R Z7743 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5689 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u115 Z1797 115),(R Z6755 u75 75),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2680,(R (R Z7283 u75 75) u108 108),Z2680,Z2680⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4909 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z958 115),(R (R Z5784 u53 53) u117 117),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1835,Z6788,Z1835,Z1835⟩,⟨(R u56 (R u55 Z2882 55) 56),(R Z7328 u108 108),(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5088 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z6140,Z1222,Z1222⟩,⟨(R u71 Z2010 71),Z6892,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7475 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5256,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u126 Z1542 126),Z6392,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2265 u12 12) u43 43),Z7013,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3473,(R Z7633 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z745 71),Z5540,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z6622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2504,(R Z7177 u75 75),Z2504,Z2504⟩,⟨Z3690,(R Z7778 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4956,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5988,Z1076,Z1076⟩,⟨(R Z1866 u108 108),Z6823,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2950 121),Z7365,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5111 u20 20) u53 53) u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R (R Z6196 u28 28) u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2074,Z6921,Z2074,Z2074⟩,⟨Z3331,(R Z7512 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z644,Z5419,Z644,Z644⟩,⟨Z1585,Z6450,Z1585,Z1585⟩,⟨Z2336,(R Z7048 u75 75),Z2336,Z2336⟩,⟨Z3534,(R Z7674 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z787,Z5596,Z787,Z787⟩,⟨Z1738,Z6702,Z1738,Z1738⟩,⟨(R Z2582 u58 58),(R Z7218 u75 75),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3750,(R Z7813 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4989,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1106,(R Z6036 u75 75),Z1106,Z1106⟩,⟨(R (R Z1922 u69 69) u117 117),Z6848,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7402,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5138 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z6270,Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6953,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7537,Z3378,Z3378⟩⟩,⟨⟨Z679,(R (R Z5450 u53 53) u117 117),Z679,Z679⟩,⟨Z1634,Z6508,Z1634,Z1634⟩,⟨Z2396,Z7080,Z2396,Z2396⟩,⟨Z3591,Z7712,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5634 u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,Z6736,Z1761,Z1761⟩,⟨(R u115 Z2642 115),(R Z7259 u75 75),(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3830⟩⟩,⟨⟨⟨Z289,Z5036,Z289,Z289⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨Z1956,(R Z6870 u108 108),Z1956,Z1956⟩,⟨(R u126 Z3198 126),Z7442,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,(R (R (R (R Z5179 u20 20) u53 53) u84 84) u117 117),Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),Z6332,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2183 u108 108),Z6985,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z703,(R (R Z5504 u53 53) u117 117),Z703,Z703⟩,⟨Z1656,Z6572,Z1656,Z1656⟩,⟨Z2463,Z7140,Z2463,Z2463⟩,⟨Z3635,(R (R Z7750 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5703 u53 53) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1818,(R (R Z6760 u75 75) u108 108),Z1818,Z1818⟩,⟨(R u115 Z2700 115),Z7298,(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4915 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5833 u53 53) u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1844,Z6795,Z1844,Z1844⟩,⟨(R u56 Z2890 56),Z7337,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5094 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6150,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6896,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7489,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z609,Z5270,Z609,Z609⟩,⟨Z1554,Z6408,Z1554,Z1554⟩,⟨Z2295,(R Z7023 u108 108),Z2295,Z2295⟩,⟨Z3491,Z7638,Z3491,Z3491⟩⟩,⟨⟨Z758,Z5549,Z758,Z758⟩,⟨Z1706,Z6636,Z1706,Z1706⟩,⟨(R u57 Z2515 57),(R (R Z7184 u75 75) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,(R Z7787 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4964,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z6004,Z1082,Z1082⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z7371,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5117 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6212 u75 75),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2080 u120 120),Z6927,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩,⟨⟨(R Z650 u69 69),Z5425,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1601 u127 127),Z6464,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2345,Z7057,Z2345,Z2345⟩,⟨Z3550,(R Z7688 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z795 76),Z5602,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,Z6715,Z1744,Z1744⟩,⟨Z2590,(R Z7230 u75 75),Z2590,Z2590⟩,⟨Z3756,Z7835,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4996,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1110,Z6044,Z1110,Z1110⟩,⟨Z1927,(R Z6852 u108 108),Z1927,Z1927⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7409,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5146 u20 20) u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1391 u75 75) u123 123),Z6284,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u121 Z2126 121),(R Z6961 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7553 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z684,Z5465,Z684,Z684⟩,⟨Z1640,Z6516,Z1640,Z1640⟩,⟨(R (R Z2423 u39 39) u43 43),(R Z7097 u28 28),(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,⟨Z3609,Z7725,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z5653,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6742,Z1765,Z1765⟩,⟨(R (R (R u115 Z2660 115) u119 119) u123 123),(R Z7266 u75 75),(R (R (R u115 Z2660 115) u119 119) u123 123),(R (R (R u115 Z2660 115) u119 119) u123 123)⟩,Z3837⟩⟩,⟨⟨⟨Z293,Z5045,Z293,Z293⟩,⟨(R u71 Z1163 71),Z6094,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,Z6876,Z1962,Z1962⟩,⟨(R u126 Z3202 126),(R Z7451 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z5209,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1485,Z6352,Z1485,Z1485⟩,⟨(R Z2188 u108 108),Z6990,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z5513,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6584,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7147,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z7756 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z909,Z5732,Z909,Z909⟩,⟨Z1822,Z6767,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7307,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4926,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,Z5956,Z1051,Z1051⟩,⟨Z1850,(R Z6802 u108 108),Z1850,Z1850⟩,⟨(R (R u56 Z2904 56) u64 64),Z7347,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5100 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6164,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u56 Z2042 56),(R Z6903 u75 75),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3320,(R Z7502 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5288 u53 53) u117 117),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u63 Z1566 63),Z6418,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7032 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7648 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z5573 u53 53) u117 117),Z774,Z774⟩,⟨Z1718,Z6646,Z1718,Z1718⟩,⟨(R u121 (R u115 Z2547 115) 121),(R (R Z7198 u75 75) u108 108),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3725,Z7798,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4975 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,Z6012,Z1092,Z1092⟩,⟨(R (R (R Z1895 u5 5) u39 39) u53 53),Z6837,(R (R (R Z1895 u5 5) u39 39) u53 53),(R (R (R Z1895 u5 5) u39 39) u53 53)⟩,⟨(R u121 Z2962 121),(R Z7379 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R (R (R (R Z5123 u20 20) u53 53) u84 84) u117 117),Z386,Z386⟩,⟨Z1355,Z6234,Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z6938,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7520,Z3353,Z3353⟩⟩,⟨⟨Z654,Z5433,Z654,Z654⟩,⟨(R Z1605 u127 127),Z6476,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2382 126),Z7063,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,(R (R Z7693 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z799,Z5610,Z799,Z799⟩,⟨Z1752,Z6719,Z1752,Z1752⟩,⟨Z2599,(R Z7240 u75 75),Z2599,Z2599⟩,⟨Z3762,(R Z7849 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z266,Z5006,Z266,Z266⟩,⟨Z1116,Z6056,Z1116,Z1116⟩,⟨Z1934,Z6858,Z1934,Z1934⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7419 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u76 Z1430 76),Z6304,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2151,(R Z6972 u28 28),Z2151,Z2151⟩,⟨Z3412,Z7572,Z3412,Z3412⟩⟩,⟨⟨Z692,Z5471,Z692,Z692⟩,⟨Z1646,(R Z6534 u28 28),Z1646,Z1646⟩,⟨(R u107 Z2432 107),(R Z7114 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z5666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1790 u3 3) u39 39) u43 43) u51 51),(R Z6750 u75 75),(R (R (R (R Z1790 u3 3) u39 39) u43 43) u51 51),(R (R (R (R Z1790 u3 3) u39 39) u43 43) u51 51)⟩,⟨(R (R (R u115 Z2665 115) u119 119) u123 123),(R Z7270 u75 75),(R (R (R u115 Z2665 115) u119 119) u123 123),(R (R (R u115 Z2665 115) u119 119) u123 123)⟩,Z3860⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5061 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1177 u119 119),Z6114,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z1969,(R Z6884 u75 75),Z1969,Z1969⟩,⟨(R u126 Z3206 126),Z7458,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5218 u53 53) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1496,(R Z6362 u28 28),Z1496,Z1496⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R Z6997 u28 28) u108 108),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3451,Z7607,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z5519,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),Z6596,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z7153,Z2488,Z2488⟩,⟨Z3651,(R (R Z7763 u28 28) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5741,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z6771,Z1827,Z1827⟩,⟨(R u62 Z2790 62),Z7315,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36282 ok36282)
