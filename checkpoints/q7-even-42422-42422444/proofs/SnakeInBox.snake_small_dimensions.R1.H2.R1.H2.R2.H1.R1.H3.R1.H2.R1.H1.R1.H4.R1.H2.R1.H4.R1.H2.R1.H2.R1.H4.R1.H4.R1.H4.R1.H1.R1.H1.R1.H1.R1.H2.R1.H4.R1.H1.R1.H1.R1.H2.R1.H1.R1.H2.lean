import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s12524 : Store4 := (node (node (node (node (node (lf 155653) (lf 55531042054213) (lf 3539285) (lf 9372062982216054931510)) (node (lf 774698310208405636) (lf 48933972254741) (lf 1035927978913873974) (lf 8486529204579442917448)) (node (lf 4228128799) (lf 66527500755017) (lf 11543347244) (lf 972878683709308936)) (node (lf 1581201) (lf 17114587327) (lf 15435874400) (lf 972878685722574886))) (node (node (lf 1335443) (lf 48933703852103) (lf 3482023) (lf 6040420410)) (node (lf 5436088337) (lf 53332287332377) (lf 15301640216) (lf 126450951569484)) (node (lf 14966841503) (lf 974947) (lf 125356540198966) (lf 101164465569804)) (node (lf 101717107957911) (lf 3162391) (lf 819749697295401004) (lf 107757508804676))) (node (node (lf 13221601413) (lf 14497161352) (lf 3473789) (lf 126450951569466)) (node (lf 1220629) (lf 139652943691934) (lf 5637619736) (lf 126450683084890)) (node (lf 15235080355) (lf 8121147495) (lf 12885524544) (lf 999880487445512212)) (node (lf 11585104749883086422042) (lf 3391797) (lf 1026915279752134700) (lf 11585104749883086422042))) (node (node (lf 79174032212100) (lf 5302214727) (lf 13422878792) (lf 1035937872303718472)) (node (lf 48930482233353) (lf 1876069) (lf 6443139096) (lf 8191020976244990836744)) (node (lf 58827831877675) (lf 206716307161192) (lf 868428) (lf 999881587628425238)) (node (lf 21475369022) (lf 3342661) (lf 8412616117599299239990) (lf 21475369022)))) (node (node (node (lf 548883) (lf 125907571875973) (lf 3408225) (lf 105559156588602)) (node (lf 1302673) (lf 1531272257522401300) (lf 9329000524) (lf 9371981927318366765128)) (node (lf 6375596059) (lf 13355992207901063921706) (lf 125355869110316) (lf 882780299124572168)) (node (lf 3959873587) (lf 3178761) (lf 126459138850916) (lf 909828291207708714))) (node (node (lf 1089541) (lf 57729259986953) (lf 3375481) (lf 139646433067066)) (node (lf 10805715081) (lf 66526963769417) (lf 17046683672) (lf 7114276948)) (node (lf 10625756950164884619280) (lf 1007667) (lf 139650191573046) (lf 828744804740546580)) (node (lf 9076653869361651925158) (lf 3293463) (lf 864785693569187884) (lf 972885278631592004))) (node (node (lf 73735) (lf 13826089098) (lf 3383707) (lf 900825485033406528)) (node (lf 84022336846697872777953286) (lf 1585320401457315920) (lf 105558753935384) (lf 139646433312858)) (node (lf 125905692565667) (lf 17114800375) (lf 12885770304) (lf 999880488116797460)) (node (lf 69823350956087) (lf 3522869) (lf 9371972904725949218860) (lf 69823350956087))) (node (node (lf 106507) (lf 1695947) (lf 1106016) (lf 1035937872303784008)) (node (lf 10671579283) (lf 125909316706469) (lf 139646433132568) (lf 8191029983444245594120)) (node (lf 11476942986) (lf 16712122584) (lf 786516) (lf 828753601639006240)) (node (lf 106115691389089) (lf 3260743) (lf 100061195894838) (lf 106115691389089)))) (node (node (node (lf 1204357) (lf 125357547602052) (lf 3424613) (lf 109956263641146)) (node (lf 1302663) (lf 16577667223) (lf 9329000544) (lf 7114227788)) (node (lf 10805829783) (lf 7315742765) (lf 139649520484396) (lf 972852292208869384)) (node (lf 20669939748) (lf 3293449) (lf 15435907174) (lf 909831590682116158))) (node (node (lf 4630585349) (lf 48933166948361) (lf 3506553) (lf 7114227770)) (node (lf 1543675923) (lf 16711885001) (lf 1026915279751708696) (lf 136347495694420)) (node (lf 1335331) (lf 13651140118577370775602) (lf 737338) (lf 828753600833699860)) (node (lf 136902151184567) (lf 3178785) (lf 94564443062316) (lf 136902151184567))) (node (node (lf 1122439) (lf 44535388921869) (lf 109960223064088) (lf 1026926274868314176)) (node (lf 12282224791) (lf 6913040483) (lf 109958276907032) (lf 1144050653250650208)) (node (lf 125355399856260) (lf 2089207) (lf 13422461000) (lf 828753600967917590)) (node (lf 140200686117047) (lf 3473723) (lf 900819985864540214) (lf 140200686117047))) (node (node (lf 1155211) (lf 12396576851988690042896) (lf 16644137080) (lf 109957605965896)) (node (lf 10403094669) (lf 15369535652) (lf 139646433181720) (lf 8191075019440519381000)) (node (lf 11611185293) (lf 1007723) (lf 17046683732) (lf 855785095276511268)) (node (lf 5033746499) (lf 3211601) (lf 1035927976699134006) (lf 5033746499)))) (node (node (node (lf 1597575) (lf 44535120453701) (lf 3342697) (lf 1026930672914726970)) (node (lf 1140957193) (lf 135254830104726) (lf 622616) (lf 125351037239372)) (node (lf 12819095707) (lf 2089191) (lf 12214435894) (lf 972852293282758664)) (node (lf 1499191) (lf 3326221) (lf 17046683754) (lf 972885284000301124))) (node (node (lf 10000343173) (lf 57730333745161) (lf 3375485) (lf 139646433181754)) (node (lf 12013707411) (lf 12765696388194831515674) (lf 900819985864507416) (lf 1144040757645852756)) (node (lf 11476967587) (lf 1859763) (lf 868410) (lf 8191210134026410508308)) (node (lf 16644571321) (lf 3162407) (lf 1144008871808434220) (lf 16644571321))) (node (node (lf 9739988966106397196292) (lf 1695823) (lf 136348502523928) (lf 1116998268757950528)) (node (lf 18143619768329) (lf 15369789635) (lf 6443073560) (lf 828743704423596040)) (node (lf 100066766635142) (lf 2023607) (lf 139651399532616) (lf 8191210135125922136086)) (node (lf 139650863194294) (lf 3440961) (lf 8486367065097252634678) (lf 139650863194294))) (node (node (lf 9887797105876965343236) (lf 1728707) (lf 94567328858156) (lf 1035937872303882312)) (node (lf 1220749) (lf 16577781927) (lf 1035953265466703896) (lf 8191102041038283653128)) (node (lf 4228243495) (lf 2089087) (lf 868442) (lf 882806693175001126)) (node (lf 1017928978064244931) (lf 3391829) (lf 100062672404534) (lf 1017928978064244931))))) (node (node (node (node (lf 286725) (lf 55531042086981) (lf 3359067) (lf 900825483422728250)) (node (lf 81605370723245044590002182) (lf 1531272257522516036) (lf 100064887128118) (lf 1026930673317609544)) (node (lf 6375612447) (lf 66527500738633) (lf 11543412780) (lf 101164197412872)) (node (lf 12886311056) (lf 140204243140798) (lf 868448) (lf 999900283486847014))) (node (node (lf 1597587) (lf 57729796874311) (lf 3359091) (lf 126450682921018)) (node (lf 9731940489) (lf 66526426865737) (lf 15435874328) (lf 1144040757645852748)) (node (lf 8191210140627843104918) (lf 974931) (lf 126456051843126) (lf 909828289194442764)) (node (lf 105015777091735) (lf 3211543) (lf 94563100737580) (lf 972885277557702724))) (node (node (lf 11074183301) (lf 58829979623499) (lf 3506557) (lf 1144050653250650170)) (node (lf 5704458261) (lf 53332690018385) (lf 6442926104) (lf 7114326106)) (node (lf 1351717) (lf 8121147447) (lf 12885639232) (lf 81370840350740)) (node (lf 1564735) (lf 3424565) (lf 94565114314796) (lf 1564735))) (node (node (lf 900799099506311300) (lf 6375989323) (lf 1106004) (lf 109957203263560)) (node (lf 1269787) (lf 57731139018789) (lf 126450682986520) (lf 666607518621007880)) (node (lf 94569476931722) (lf 206716307161176) (lf 16643981388) (lf 828753601236353050)) (node (lf 175926223028256) (lf 3162439) (lf 8486403093894271664182) (lf 175926223028256)))) (node (node (node (lf 77978150488493595035746308) (lf 125357748953282) (lf 3490145) (lf 105559559241786)) (node (lf 1695889) (lf 14564352151) (lf 9328918612) (lf 1117002666804592712)) (node (lf 4228112407) (lf 109412288167125515646877738) (lf 126455380754476) (lf 7969876220142187741192)) (node (lf 12282388643) (lf 3211529) (lf 15301689444) (lf 972878685991010346))) (node (node (lf 872488965) (lf 48933703852101) (lf 3408249) (lf 6040485946)) (node (lf 1187977) (lf 53332287234073) (lf 94561892663320) (lf 136347495645268)) (node (lf 12953329823) (lf 811091) (lf 12885426234) (lf 828750302298767380)) (node (lf 9076653869361651925142) (lf 3195163) (lf 900814489111822380) (lf 118753162035270))) (node (node (lf 188423) (lf 13624688778) (lf 1105944) (lf 9150485886046581620800)) (node (lf 10256524826167014998022) (lf 1585320401457315872) (lf 105559559241752) (lf 125351439925344)) (node (lf 125905692565637) (lf 16712130791) (lf 136352327729216) (lf 7010456384819777716246)) (node (lf 69823216705591) (lf 3359031) (lf 1035922479409578028) (lf 69823216705591))) (node (node (lf 221195) (lf 1827023) (lf 1138784) (lf 109958277005384)) (node (lf 86871821664394) (lf 15369781444) (lf 125351037190168) (lf 675614717875765256)) (node (lf 1417261) (lf 16712122552) (lf 15301640276) (lf 972865486348402720)) (node (lf 12953575585) (lf 3342663) (lf 1035927976699068470) (lf 12953575585)))) (node (node (node (lf 1335429) (lf 125357748953220) (lf 3457381) (lf 109956800512058)) (node (lf 1695903) (lf 14967005335) (lf 12214255640) (lf 136347495596108)) (node (lf 12819112095) (lf 7315693645) (lf 12214288438) (lf 999873890375745544)) (node (lf 20669939732) (lf 3326217) (lf 136354877866086) (lf 104465953325118))) (node (node (lf 1409392645) (lf 57729259970569) (lf 3539321) (lf 139646433132602)) (node (lf 1812111379) (lf 16644776136) (lf 1035922479140667416) (lf 139646433230932)) (node (lf 2617548835) (lf 2023651) (lf 786490) (lf 8191102047635353419796)) (node (lf 12886417590) (lf 3244321) (lf 1026915279751970860) (lf 12886417590))) (node (node (lf 1237127) (lf 42336231399437) (lf 9060319256) (lf 1116998268757901376)) (node (lf 819742003734659206) (lf 7181475939) (lf 1117002666804314136) (lf 1117018059967381604)) (node (lf 125355869642884) (lf 17114783927) (lf 13422510152) (lf 8191102048734865047574)) (node (lf 140200686117023) (lf 3309887) (lf 1116992771199549494) (lf 140200686117023))) (node (node (lf 1269899) (lf 12396644407632502259728) (lf 819749699509993516) (lf 1026930672914874440)) (node (lf 10805747853) (lf 1892455) (lf 126450683084824) (lf 720650714149552136)) (node (lf 95119165653132) (lf 1007707) (lf 786522) (lf 101166076461092)) (node (lf 13624713411) (lf 3244369) (lf 100062672355382) (lf 13624713411)))) (node (node (node (lf 1204363) (lf 48933166964805) (lf 3441003) (lf 109958276907066)) (node (lf 5435957261) (lf 1777753) (lf 688152) (lf 7114326092)) (node (lf 14966579355) (lf 1892559) (lf 12214501430) (lf 999873891047030792)) (node (lf 34638307581975) (lf 3162383) (lf 139654620758136) (lf 972888582535184458))) (node (node (lf 11074084997) (lf 119310502109321) (lf 3391869) (lf 125351037239354)) (node (lf 10403111059) (lf 1826911) (lf 100062001020952) (lf 139646433312852)) (node (lf 12013838499) (lf 1728691) (lf 16643981370) (lf 855765300040679444)) (node (lf 34638576050203) (lf 3309863) (lf 1026915279752036396) (lf 34638576050203))) (node (node (lf 79791760533807327459983364) (lf 5436465227) (lf 11543863340) (lf 1116998268757999680)) (node (lf 48930482233367) (lf 15369789603) (lf 125351037075480) (lf 666607516339306504)) (node (lf 126455045701766) (lf 2039929) (lf 737356) (lf 972859988790263830)) (node (lf 139650863194270) (lf 3506497) (lf 9150449851752004452406) (lf 139650863194270))) (node (node (lf 9887797121270329483274) (lf 1728659) (lf 94567328907308) (lf 109958277103688)) (node (lf 87971266199692) (lf 135255434215590) (lf 125351439925272) (lf 828755799051681800)) (node (lf 12953428113) (lf 1720444884832141406) (lf 16643981402) (lf 101166210400294)) (node (lf 1613893) (lf 3424597) (lf 1035927976699232310) (lf 1613893))))) (node (node (node (node (lf 548869) (lf 97926090784102505085681668) (lf 3440987) (lf 105558217064506)) (node (lf 1187979) (lf 1531272257522515988) (lf 9328754746) (lf 9150611991234194735176)) (node (lf 2080595991) (lf 1621361843598295112) (lf 11543461932) (lf 8191210127429340741640)) (node (lf 450611) (lf 3195139) (lf 16643981408) (lf 101166210678822))) (node (node (lf 1597603) (lf 44535120453641) (lf 3391859) (lf 7114162234)) (node (lf 10805715085) (lf 48933972287513) (lf 868376) (lf 139646433312844)) (node (lf 1318945) (lf 974899) (lf 12214681654) (lf 972878683977744396)) (node (lf 101717107859607) (lf 3227927) (lf 94564040261676) (lf 107759119417412))) (node (node (lf 13221666949) (lf 99739700883462732043010058) (lf 3539325) (lf 900825484228100160)) (node (lf 10182981044251920580612) (lf 53332689952801) (lf 7114014744) (lf 136347495694426)) (node (lf 6778363941) (lf 8523800631) (lf 125357211287616) (lf 7969903248337021779988)) (node (lf 35738356244535) (lf 3473717) (lf 1026915280154820652) (lf 35738356244535))) (node (node (lf 109960357789828) (lf 6375989319) (lf 1138772) (lf 109957605916744)) (node (lf 10404224882845061103626) (lf 13134568226422340206660) (lf 7114227736) (lf 828744803935240200)) (node (lf 11544125578) (lf 206716307046488) (lf 17046683724) (lf 972878684917268506)) (node (lf 21475368992) (lf 3211591) (lf 9150485880549023481910) (lf 21475368992)))) (node (node (node (lf 1106053) (lf 109964384813188) (lf 3514795) (lf 1026926274868150330)) (node (lf 1302667) (lf 16577716441) (lf 9329000532) (lf 9372062992111659581512)) (node (lf 6375596055) (lf 7315742821) (lf 11543593004) (lf 882780300735184904)) (node (lf 12282388627) (lf 3227913) (lf 136354743648356) (lf 101166479114282))) (node (node (lf 1409359877) (lf 57729796874309) (lf 3424633) (lf 6443139130)) (node (lf 1319057) (lf 66526963769369) (lf 900814488306286616) (lf 125351037239380)) (node (lf 12953329809) (lf 811059) (lf 13422362682) (lf 8191075026037589147668)) (node (lf 9076626847213796245654) (lf 3244315) (lf 94563637755948) (lf 6979977286))) (node (node (lf 319495) (lf 113263322349706) (lf 1138712) (lf 1035933474257207360)) (node (lf 10256632912558071889926) (lf 1585320401054597152) (lf 109956800512024) (lf 1144040757645852768)) (node (lf 94569074278532) (lf 2040055) (lf 139650862661696) (lf 8191048005539336503318)) (node (lf 96111964126363120197550110) (lf 3359035) (lf 1116987273641803820) (lf 96111964126363120197550110))) (node (node (lf 352267) (lf 53331750395977) (lf 15436144742) (lf 1117002666804412488)) (node (lf 10805797005) (lf 15369781412) (lf 126450683035672) (lf 828750301493461000)) (node (lf 1351139264859291684) (lf 136905708208312) (lf 15435874388) (lf 87967910117408)) (node (lf 12953526433) (lf 3195211) (lf 100062672289846) (lf 12953526433)))) (node (node (node (lf 1597573) (lf 12027628456416746422278) (lf 3506533) (lf 109957203165242)) (node (lf 927828394321723526) (lf 135254830153938) (lf 475160) (lf 125351037190220)) (node (lf 14966595743) (lf 7315693613) (lf 105565330604086) (lf 74773770584072)) (node (lf 169328146415636) (lf 3195149) (lf 139653412798566) (lf 972881985465417790))) (node (node (lf 4630618117) (lf 48933703852041) (lf 3187075) (lf 126450683035706)) (node (lf 1812127763) (lf 52232909840411) (lf 94565113888792) (lf 125351439925332)) (node (lf 2886000675) (lf 2023603) (lf 15301640250) (lf 855785094202769428)) (node (lf 136352328261814) (lf 3277089) (lf 1035922479140929580) (lf 136352328261814))) (node (node (lf 1368199) (lf 44535388872717) (lf 9328820248) (lf 1144019866924777536)) (node (lf 18143619768341) (lf 7181492323) (lf 1144024264971190296) (lf 1144039658134257764)) (node (lf 10846928735012479320070) (lf 2023655) (lf 13422559304) (lf 855785094336987158)) (node (lf 140200551833759) (lf 3350935) (lf 1144014369366425654) (lf 140200551833759))) (node (node (lf 1400971) (lf 1728595) (lf 94567328743468) (lf 109958277054536)) (node (lf 1319061) (lf 57731273252903) (lf 7114326040) (lf 828753600028393480)) (node (lf 3154468903) (lf 1007675) (lf 15301640282) (lf 828755801064947750)) (node (lf 14161584323) (lf 3342673) (lf 1144014369366638646) (lf 14161584323)))) (node (node (node (lf 1335435) (lf 57729259987013) (lf 3457387) (lf 1117002666804314170)) (node (lf 2214731785) (lf 53332287332425) (lf 737304) (lf 136347495694412)) (node (lf 12819095703) (lf 2089167) (lf 12214550582) (lf 828753600296828940)) (node (lf 11437512784544503578646) (lf 3211535) (lf 7379517379178834346028) (lf 12348883024))) (node (node (lf 13221568645) (lf 14497161412) (lf 3416479) (lf 125351439925306)) (node (lf 12013723795) (lf 69825498701915) (lf 1035927976698888216) (lf 1144050653250650196)) (node (lf 15235063971) (lf 135255098540210) (lf 17046683706) (lf 81369229738004)) (node (lf 32439015923739) (lf 3326247) (lf 94565114216492) (lf 32439015923739))) (node (node (lf 9740205138888510980100) (lf 5436465223) (lf 12214919222) (lf 9372062987713613070400)) (node (lf 18143619751945) (lf 15504007363) (lf 136347495530520) (lf 666607517010395144)) (node (lf 1035927981061849222) (lf 66528440295513) (lf 15301640268) (lf 999881586957139990)) (node (lf 1144019871287656606) (lf 3522881) (lf 900819986669961270) (lf 1144019871287656606))) (node (node (lf 9887797121270128132100) (lf 48933972369429) (lf 100064886947894) (lf 1117002666804510792)) (node (lf 2214846491) (lf 66527500755045) (lf 1144039658134208536) (lf 855785093397463048)) (node (lf 1581229) (lf 1720444884832141374) (lf 17046683738) (lf 909828290939273254)) (node (lf 46734412161093) (lf 3473749) (lf 8486529194683838267446) (lf 46734412161093))))) (node (node (node (node (lf 286739) (lf 125907571876035) (lf 3318163) (lf 105558753935418)) (node (lf 1187975) (lf 1531270608053633044) (lf 9328918604) (lf 1035937872572366920)) (node (lf 4228112411) (lf 13355992207901063921738) (lf 11543511084) (lf 882780298453483528)) (node (lf 483379) (lf 3449251) (lf 17046683744) (lf 91266445000742))) (node (node (lf 7158066364012550996100) (lf 48933166964745) (lf 3252619) (lf 136347495530554)) (node (lf 1187981) (lf 66526426865689) (lf 16643981336) (lf 125351037190228)) (node (lf 53330676293657) (lf 1007699) (lf 136351656640566) (lf 101164465848332)) (node (lf 100617327796375) (lf 3277079) (lf 94565114003500) (lf 107759119499332))) (node (node (lf 13221798021) (lf 99740291179273090748661770) (lf 3359103) (lf 900825484630753344)) (node (lf 10000416900) (lf 53332287299617) (lf 139646432919576) (lf 125351439925338)) (node (lf 10773348923200854310916) (lf 7986798647) (lf 126456722931776) (lf 81370840432660)) (node (lf 69823350956091) (lf 3506485) (lf 9150611975841031946284) (lf 69823350956091))) (node (node (lf 109960827576454) (lf 14966972619) (lf 1138778) (lf 1026930672914825288)) (node (lf 10404368998033136959498) (lf 13134568226422340206628) (lf 136347495596056) (lf 675614715594063880)) (node (lf 94569476931722) (lf 136905775325369) (lf 737364) (lf 8191210137324945391642)) (node (lf 12953575609) (lf 3227975) (lf 9371846809433940754486) (lf 12953575609)))) (node (node (node (lf 1138821) (lf 1026930679425286276) (lf 3391845) (lf 1116998268757737530)) (node (lf 1695883) (lf 14967054487) (lf 9328918618) (lf 125351037141068)) (node (lf 6375858207) (lf 7315742797) (lf 136350985551916) (lf 74772159971336)) (node (lf 100067571941522) (lf 3260681) (lf 139653278580836) (lf 104465953243198))) (node (node (lf 2483101701) (lf 44535120437257) (lf 3449251) (lf 125351037141050)) (node (lf 1204243) (lf 66526426767385) (lf 94563637493784) (lf 126450683084884)) (node (lf 105563922088080) (lf 679987) (lf 622650) (lf 720657311219318804)) (node (lf 9076653868811560468630) (lf 3293467) (lf 94564040409132) (lf 9076653868811560468630))) (node (node (lf 581639) (lf 44535388921925) (lf 100064886702104) (lf 105559559405632)) (node (lf 12282159251) (lf 1859683) (lf 109957605818392) (lf 139646433312864)) (node (lf 125355869642914) (lf 16712130743) (lf 13422395464) (lf 828750302432985110)) (node (lf 106115691372703) (lf 3440955) (lf 1144008871808679980) (lf 106115691372703))) (node (node (lf 614411) (lf 101553310987325458780586000) (lf 16644104312) (lf 1144024264971288648)) (node (lf 1319067) (lf 125909249589412) (lf 7114276888) (lf 720650711867850760)) (node (lf 11611234469) (lf 1040507) (lf 16643981396) (lf 7453250307880231714852)) (node (lf 4765294659) (lf 3457357) (lf 100062001266742) (lf 4765294659)))) (node (node (node (lf 1204359) (lf 1646665) (lf 3539301) (lf 109957605818426)) (node (lf 1187857) (lf 135254427451542) (lf 13422362648) (lf 7114276940)) (node (lf 10671579287) (lf 7315497005) (lf 109963377180726) (lf 74773770665992)) (node (lf 20669825044) (lf 3244301) (lf 16643981418) (lf 104465953521726))) (node (node (lf 9463472261) (lf 57729796874249) (lf 3219847) (lf 7114276922)) (node (lf 10134659219) (lf 12765696389844703002698) (lf 1144008871808172056) (lf 1144039658134208596)) (node (lf 11208532131) (lf 1859795) (lf 15435874362) (lf 972878684514615316)) (node (lf 136352328261814) (lf 3309861) (lf 94565114150956) (lf 136352328261814))) (node (node (lf 1122313) (lf 12249124497688531386436) (lf 9060483096) (lf 105560230543424)) (node (lf 13745439023113) (lf 15504023779) (lf 5637767192) (lf 1144050653250650218)) (node (lf 127005875298467) (lf 16577781943) (lf 13422641224) (lf 972878684648833046)) (node (lf 105565935550622) (lf 3408193) (lf 7379562420672666271798) (lf 105565935550622))) (node (node (lf 1663115) (lf 6107603027) (lf 94567328809004) (lf 1117002666804461640)) (node (lf 1319053) (lf 15504007335) (lf 136347495694360) (lf 747672310303211528)) (node (lf 4228243499) (lf 25502367852) (lf 15435874394) (lf 855785095410728998)) (node (lf 15235326147) (lf 3375445) (lf 1026920777310224438) (lf 15235326147)))) (node (node (node (lf 1597579) (lf 40136939708425) (lf 3285391) (lf 1144024264971190330)) (node (lf 5435957257) (lf 66526963769429) (lf 786456) (lf 125351439925324)) (node (lf 14966579351) (lf 17047535822) (lf 12214599734) (lf 855785093665898508)) (node (lf 101717107957927) (lf 3227925) (lf 819749695282135084) (lf 118759604682840))) (node (node (lf 11074117765) (lf 13490487432) (lf 3441021) (lf 1144039658134208570)) (node (lf 7748434236364146507923) (lf 17114587295) (lf 100062672109592) (lf 125351037239386)) (node (lf 12013854883) (lf 8523817079) (lf 109964048269376) (lf 972858889278636052)) (node (lf 11585104751532957909034) (lf 3457325) (lf 94565114265644) (lf 11585104751532957909034))) (node (node (lf 9740205143287027277830) (lf 6376005711) (lf 1138746) (lf 109957203198024)) (node (lf 48930482233365) (lf 15504007331) (lf 139646433067032) (lf 7969660047360073564168)) (node (lf 58826892337187) (lf 1693419988264484952) (lf 15435874380) (lf 82470351978518)) (node (lf 1581121) (lf 3547567) (lf 900819987475267638) (lf 1581121))) (node (node (lf 11610988677) (lf 46734814781461) (lf 100064887046198) (lf 1144024264971386952)) (node (lf 2214846487) (lf 57731273498697) (lf 139646433312792) (lf 101164197134344)) (node (lf 1417361) (lf 14093884496544902398014) (lf 15301640288) (lf 101166210482214)) (node (lf 55530505183301) (lf 3490133) (lf 9371981917422762115126) (lf 55530505183301))))))
set_option maxRecDepth 524288 in
private def p12524 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c18b8488803b21142398477068611ec00e827708f1007614f807700e20d8c215843107f2102c00e8283024a0b3423a8255049e1c8a241c3c908660d8a00ec07100e603ec060884108f1003e038800f00ea00740a8817288ff101c1e2447d830a064a227c355052d10ee1ba848308fe113c41f843b08f90f0e1e187f4891720cc215443b853e10ec19883ff1019115622a847d09161ff43df448986221222422c1ed048d210e150884184ee0a1241fc0c308f91dbe121876e907b0a1441dc19307a30f24200424780e2006c0078073018e03ea0e0c31102c20704123841307a120e61c2840705c920de16b833c8eb31d64123483586ea0f7a241c311090520ce3f087f490632064141482f80820202416c13702b520ae05681ed030520a605681130129209e0568115012920963fe87b28883110406648238056094403c48218086031a1cdc39b04e10e7e205843a818b0e7c062481f808e009a40ec11903ad1f6e3eb83d88837072c3d987b50fb5103616882e684270d3c1b5420b881a106a00ac20b002a084a40dc1f3041920661ff843a902f0fe420782e506560a0a40ac3590531204e1ac81aa856f0e1420982b683eb0cdc17682eb008e07d41064811867e0d8a407c42b06c52036216828506460d8a405c2db05b2009a404c80103c51d9e1a883828eb3104c1c2474d8ffa0d7a3a5c7fd06c510162028449885a0d8a15cc2770571111603880a50129043e008814c8213043c0828108821f043c3a5810d0ecd043e0858107021e1d32084c109020e1d621f2c39507c9110e0ba8048888305d402d443f822207ac097439d884a03ea036c06d02ee0e7221ec02b045e095402d83f5901201e2139c23500b60e4c1fa827287d7014c1f5406b8376041c035443782421f1a21ac2c704dd10be0f780cc884f061c0df442384aa01e2210c23b00c9107e163812887cf001406641bd837a0f9a133c267009910761c68048816b041405a87e288330ddc1ee81e2882307dc0fa833c86ff02a4185c0390f850c2613b81fd05050c1e1ac81a8800f097c00340cb81fe032a02ec36f06fd0126024805c80b7012402d42b786e20c2a123c371061103961b8830680fb0dcc15b406b80d60392034c06900f9039e03580e6842b01bc12340cd809e0852025c04b01990916037824480f301a403c407b80d201ea1bdc36f06f506fe1ba81be85730dcc15c41c186ea07021bec36f06f901860298060881b10bc20843df887a108a1cfc427073d020e21a808287bb0f7c1ee43c987be0f22205c40d08150ffe20683fe8827108420e43ef88420fba203c421082504d6224813487ab0f5420c43f587aa0fd21f0c3d507c10ede20383b6876b107c1da400b886e002a1bbc44506ed10ee2218376884710ec1bb438588820dda198c43f06ed04d6211833080170e14005404d809a04d2040c0710101056602a8158849701dc125415d80aa05720adc05502b505a603a816882c701d40b140d380a6034a033c05100cd018e02880628fdb0d2c1b447d980a600dc3ec47eb80a61fb21dfc421077d1f4615887c8884b00dc05187c287db008c10843eb822202520b2c07502c90f4e01d87c4877700ec3e840c9809a03220bac3e3071104d60ba8134875b10dc1f6424980ee09221d4c17f0129093603b824c8007066c00140cb80920364065439b871a0fca041c39b0105055621e84250661017e0e3851280b3012402f4007858a09ca001c04900b2101c1dd8155000e000c3f5405980920e441d48058819302d4082806d0376066c07280c9074a0eb20b3c13902cd0736083806b03990ebe1ea83ea839b073407283d3080e0eba1cec1bb01060e74072416f900207920b3c07502de059a404c38d072d032605a80c88fd301543f443c1887a0f02403c1c703c120161fa83d50731200e05381710305200621683d88fff0d843fec377085610f421d47fb8112024403047f9867e0d82216c42f08590fe621e83f88fef061c0c9463d85fa18f23fac18703211fce13582c08fe304dc0a641a380a604740d180d2871b109c1c647e38096032a3dec7e306c10f061e08190872b10dc1ca43e786620ddc3de84228773109c1f3405980b200040644061807201821d2c42707490e8621a83a084cf099c1dc43ab886e0eaa1f1c43507c50e761d5843707391fbe04481828fdb02dc06947eb819201641d08267886a0e220a9c07704cd053e0a7801302a503ae03980ea826b04d40aa40eb817603aa3f4c13702b1019602880648fcf00543f2c025029910e621c83768fb302a4030414180e603aa09fc13f02820cf21e6c7d907991f8e21587e1887a0f021c3c42d070e0f640f047df827a009a1bfc34506fd1f7609381e2879711241e542c985920fe421e84088fb70dbc1bf47cb83260f0e1bb87cb07850fee21783fa87ef0fdc201c44908051f6622484288faf10bc1e147d5830202523e9c011004608323e8c051015601821b6c34d06d91f3e1f483a7883e0e9a3e6c37708221f2e217843e827b04ec09e833c84cf099c12647c9869a0da23e3c26b01291f1605487c380a201823e0c37703c210ec21e83d68f7f0d0c15683628f7b112421c47bb86c20b9c215840f887a103a3dcc16d06ee0efc21084408f6f0dcc12182b88f6b10a4223c449088d1ece1a183628f630d8c19281908f5f0dd40c481c5037d) (ReplayFast.packedGroup 6 0xf6c2e1407d848601f234dc3710d91170e394830f062216ba2d8c5c3061e0c442d845c38d360c5c2e146b38ada0c042a846458c8a134a352c29f05460a9c267443188020ffc1e484310f6119f61a183410be1191615082a50cf913de35982a90cdd139e32782a90c89134e27b84d3053a139a2ffc33f06860d042ff45f9810a023409782468b9f0dcc1b885f8880710e420187b68b73173c18783110b71173e2e783170d491ca62df83170d2d1b261b783730d911bce1b986f2878307cc125432d8f7610ac19683c0851b0c941464723828a141a38dc1450a1d14fe181853e8e27051428246a3867e0d04351445d86aa1172347c30f061a1a3a382c38706c11bfe18a83de887710ec20a42b984060ae237cc7cd09190a1606182848def0c4c10188308de709dc418469f830a0554407446d818611b2144c83b05110d1e14d8482826b06141a381348b8b0d6441b43c786820f1a1bbc29f0e9506460c28190832f065c1bb45b3861a16ca2dbc5c5062a0c4c2db45c58b8a0c5c34f45b386220c3c2d94489853e11b6244846c878f0bf41b04287878e0f241ff8377064e0a1a00bc313002d0ade18782b68de3206414446ef847a00f412046eb86e20b4c1868412812302441b143a586a20cf208cc11903b507961d281e4884f030c0c9416f82de0d8a1a2c34503920df2202c3cd084d01f619f829f080a01f2374c33706660a52236c36308561f841fc846c8dcf0cbc14242b185620d92371c36f0dc51b9640c8286856f0b5415b4091812210aa03ec27700f90fde13d833c857309dc15c83f70505112613d80cf10290f6622483d88dc70f7c21587f8856f0dc415b447b86de0f7c215847a8dc310ac1af46dd86e20c3436e446d88da0a1236ec2d3056d1b6e1b7843f867e1d2a20dc7fd06c9018e04f8062820f0d1420d406d820e01b200bc2fd002d001604f8004846302b421f4227844e08c2211c09b084510f604d843c800f0284003449186720bea1c0c26b02420e04160445d867a104416fc2df004d114e056812e881f0c4c172401786820b442078360801b005c229821f044a08a400687a688a7005c006805108a5102e13b828287b709dc1ed437b86f61ed41b1400d842e0064006820c87b70fe414143a588160f6a0cdc3b30251043607f808781621f8a029c10d0fc5005e10b801700a608bc11b8019001a08343d24053802e085c00c800d0f5a08cc10687a0802f014402986e7002e1bfc04386ef01fe02c406a87e3074a0ecc38780a102520b140cd408783da021a229c45d0446114a10dc3550531005e00b800d018e086a22bc33706660a620cbc3c9032d08c611887a304721e92118c23108ad089e10f8229044e1ea2241c34906d111f63de847c8903120c3fb446d865e064a22ec70d04321c5a22bc22f0f55086e10d80510db61cf411b87428437115c112821a88af014422b86dc88a70874384445185ae0bb211ac33706660a5a001c179000502463f08196810f0244043812e8337114c11a82170336112c22880f5056611b2228c44b08a608d422882170336014c22e80d705661d6a22ec45108a608d410b819b05661cfa22cc33f06f5114e0cd845305520aac22c4453842e066c228805105661c42228c2250446088410b819b00a20acc38c424583e20912158c3c10855066e22e87c903361144158845288af014424844538122021c0978051002e0034063846108ae114c24080d509231b8c11186da8903014c02886eb04461b9a22bc053046e08943af80d90ed9114e02886f304461bba228c19b08a2114c22b445188a21f2222ec7c908ba1204228c2b108a1120622e84570336114e136845287cb0f9403c445d8f920ac422e41b1869e06c41b5445d8336014400b800d08c20b3422e82250446031c248846288bb11740288017001a031c23180c30db5117602a8053046e1e1c22e875e88ff030c144446d80a608943ad80d90ed50a3623f81908337066c3e4420f81aa1b920f4c1e901b2037439441e98e56035c3a7419b8562066c146820f08da11820cdc34d06d60ac4225834d00a60a6419b805505f6066c00b800d018e07a438280d701b21cb20f4c05300a21ba437086f083371bdc048808700a2005c006812f03d206c4063819b0e261c6c37c848083371c1406b87390e921d040cd848185ea1202382c0530ec21d7411484608dc3035437046f980a60144374819b0e091bde02a805300a2005c00686f90ea6035c063873288db112c00b800d08c6031c061873d043708a43a3420f88c201540288019001a1c3c38b86f7043a0bd4384846d0436083a248c0c30dc511760d8845d0896005c00680d901ae066c063872f03d21cea1e8c3d10fed10761a4836a8437015422a4005871e0fa411280cd000a016a0f7c1ef04360332031c26f083a0fca01bc03700c5108601e8420891f07cc12640638146018a209c38508260392207c42b081e0b92246c2d305c9122619183251079121e1a981d1070511ee19f835e88f30b5c175447785da0bac023881a80fb0af403e4475840e082401343ed80220fb2239c6f50ef2087c3bd445585ae0bea1cfc17d003b117c00e8471108a0b361a6836a80ef0e7c165401d908a0074166807700ea121c247849102c2090c3c4443b87fe0a0a166c01d08760dd422a829f0599115622a831109190b361ba87b30856)) (q (ReplayFast.packedGroup 6 0x44c22942af813e0122155c3710c510aa615584cd0d4a0abc15484e08c5f0a9c15686ac89a719440e3862e88ef134c23b462986e60dd431b4059871a0162139c09f04e5189640282708beb0024066446b82b606ba232c5f50c66071432a41e5824e079416542e7861e0b9a1e6c7b3079a1eba22fc3c308bd11362358467089a117c23281870d91183e038807502e5182e0158305096e0f541c9460981ae1cd21edc18707b518060d982cc89230cd4248404b8162012a0c8c3430f7a06422f2c7230afd05d60ba83ee878f1ff41e3428d862a0a321f2c09b07de09441f2410b8216021a2eec2d11071001604f80048bab0c3437c445d86861172271c6af055a138a279c29f054e13ca2e9c0ab048107860e281e0851b051414645c3902e1b82129c253004d16de13588268b570d4415f838288b30af422c44f78f1e0bd43bb44b781320122259c1ff081d0f86015805a87330f841cc441f80760bac0a840c78142107a01cc039018d10d61108434891b07cc0a9432d896e0c64259428d865a0c84146432d865a0d8217dc35505ae11e422882090fe20bea16ec2dd05f5110609f815c87df09840f880cc874f070c1f7410d81aa0432072c30d01c9032e186848c800b08bc018805a800303640028225074e032c00480010881134601d87de82f705ec04a44ad8fa619aa106c04504191176404836088630c7404a442383a602521edc5b703c5017615e805c8613010402280fa844f089c38585ab0e310a5e067829685f3033c0d6425388c219fa0b8c65305e104be17c833c824310ac1ed85ac81df04840ed401f86ae0bea00cc2db02920bb2001c0ef000611440a4814b05ae11e40fa82b30fa6083400c801f08b9000e00181b901de05c415984310286052c03284ad025e094c1558309067e108c084868d0b35094e3cd87250e021e7c3cc82530466153a097c24b0492008c410812e895b1f4c335831f025f024c097860288ef174c32e44318bb6083a184c4f7061210ac1b183650d460d0421885c30d65108e14e881108561f843fa860b0c120af42ea42c986b20b22107c16902e505b60b0816c83d307a4376820f0db10fde1ba83c287a70c5c1888624860f0d541fb424d810a060a0efc24d05b211da0dfc1b90351059e0b081be828300f403240ef80060504077868908f10506001845101df19140c140c98116060a059c0350845000e0be814100060f4c07780f5025607b40f5869b0192077c05940c9895a0aac35283070d6102ce0878167056603240cc80b282770ce409d86d681671d943c5873701661e52064c7e901a61c043b287810f161cdc3ca875701ae03220a0c17d02810c1e0a184d10b5a05843dc421b822e02ec06941418006043c410800302e203ec08781410126045c08d81f504360c7a087c021021d04b602382ea8007177407780f5025604b40b8817d08a2000c27b82ab095a134418886e302131a94359400383da019c159845105da0bc419c82db0fa607ac0ad8307063e034c13581090eae1c043c087250e6e1e5406b8099000517760b8845105da0bc416c87d3041a0c7c04980450c05130614f84c086131f841fc87f50c6618e430f83090c5105c630782f102e200fc2ee40b382ee06ec05945dd8c1e053416d82ea8ba7190c0e286008a830c5c2a041e3838e078a2d5c21d0e2114562ee85df053e179222ec35508ba0a5c17d81a7031d134e2e984d283930724215848b0fc216aa0e4c7b30a5100b6016805a80bf072402f85148b37166c358c5690552184a307c0410c1e029c040468d838e1c1233fc35907ed19962ff874a88c3062c23041a183420cf232dc29105160cf2322c08b063d12b625682aa8c1f05c432d4461831a009a0e4c1c9039614aa006c00d08c1133626784cd055a1992267c2a7053e133a1bec33f06f90dee19f837a85070c8c14145db85b60bb2269c60f0396176a155c64509a60aac358465b8082194e10682d905d9095e18782568c2f0d6413d818d0679166e151829f0c2d10c62cd86b30862192e205857c89ef1a3433f84f689cf0d6419d81a8853b139c3258653053a196a273c4e705460a7c324468d8d1a1af414e86d08cff0a8c14f867e8cd7011406345d38392071c2e9460781a22052097c08b012604ba302c11303b5180e0a080fa83f309e40fc45d58c061824302826d0c0d16ae0c885d4895f122c3fc44ad895e0a8c15384ac895f16ac15784ae89a319ac15182a709a119ae33582af09c91cee10086f88e73090437787c28e6706e40d640e585a6039235dc36f06e21aea1c3c3870f65100e0d9836a80f70e5403d41cd8406080432f40b381660732173c37108050a3614682e68e5f0d5419e82df85ba0b7a396c2a7093d173618a830d0b991cae17e85808d3f0d0c34f45bd862a0c342de4427830a109a394c1450a211b9e15080c306621f2c1fd86e6832f030c0cb46f986e21be22dbc7db032516ce2d985b68513030c14446d785d6011c0a6437d86c61ed41be42ab855619b2164c279067909b60fe826d053a0b2420546c9818620ec421469188ea0baa344c0470bdb1f9410645a186de0dc436b43fd854e11b21f7c2bb0705095e13b8243053a07f4136828304ae0fbc1fe459f8b3e0c5c18785a08b3f17b4188859e8b5b16b418b830f0b7916b634883110b59004e00980250419170e0fe868887b7) (ReplayFast.packedGroup 6 0xe9c20c411b823615fc19f85350a8a15ac403829f07b1046e17e872b0a6e128c0f1854681030bf4189855e8023004404040e381c6163a083c44d020e0c7408cc0e5056d041e00f817d01a300ec083858f102210ac21487e1088e034422c8574820f038c1b782fd01c604642b685370946030c083411985fa0c5428540e385fa1652068c5e50e561fd431d403b82ea0bf431784a080730b8c296401f803e0c6434d817d0b66038c01d80d10ff608fc1f6803881a3007c18c869b02fa16cc06880e3838e0cc421f40d180760c6401c801107da112411f82c101161f0a01cc66b007208fa01dc03b003e05f42d9831902320d6c159803b063208fc21280d10fe6045431440d186b60acc01d801f063205f411f829b089a0c6c27081cf01a204ac09180e3025e15c408d857d0b32094c2b2411b837a18fc36a85c906420c940e04119847a071c19886da807700ec00f817d063204641608089022a046c41780fa823300ec077c44d0116024c141403b802a0d5c01d8241052a09e4108403b803e0c6c01d827502fa0a6c18c869b03f616cc077833f106215c2077c69b035100ee2268607056d007e18d801f02ae046415d817905e61134077833b031a069c0cf844f02d20c6414d869b06f60fec0d5808902361fbc01d87c303d213fc26384e909e213f426f830d05a500ee03f830902e600ec11f41ab889a13841a381e9065a131c27e8729062a0f0a077c179023203bc22680d1051e174c04a40ef86ae0d6c0dc81ab063203ba00fc11906ae05e41ad801f09221ccc22680cf051e1bbc16f41a98b661d2a097c5b30db504661ab81a902320cec0d38298823306a40ab817902d20bdc1ad81b9063211340e1812f05160544409860503b60464184823f00761fbc212817283871134377815083530c64248801f0dd20a6c1ad81b906ae06a40e1837d0ae211b425441e9847e19ac0f442e3860614d20bcc319038e0dbc1988178838f10c42ac417989e60cfc1be81c705c605e41bb853288630c0c2c74331899a0a8e18182a30ad50b8e26983030c250af619b801e853b09ac24341bd8d6e13f4237863e832b09e4218410788f60cc437887d705c6065202ec4cd020e06f44088429088e14b40e5855500ba154a083c1070196114c2f385e10a2a204421586ff02fa16720dec0cb0ab1041e2348475037a120414e8649020e0af432344818aa2133c1a241bd88d211d430c81bd0db60c4c30844758196187c337834309aa11be153848088d3032c2f385d10bae177c0f184b888c70f7c1654461823a0a62211c31d0845003600685c682a300340a84043801a010a222c00d0b8510ee00684e2886f0034268418b801a062a16fc00d05bd10c6006872e884700342114413801a202a0bdc00d02f5103e006843087f700342db43c7801a11821d4c00d08e90e66006882686bb00344144347801a0ea2173c00d08890b260068436856f00343ea4283801a1f1a04ac00d0129009e0068026839b080c1648321064610ec20741bd8b361872065c54f0aa2032c0de855304060c4c1a341bd863219cc340868305aa090c18784530825032e2a78453019619cc3318677039a0c4c198842d07f619c414f82828197118c0de8313019619b415b853e81970c6406582e706ba1a2a173c31308a60b4c1cc40cb84060c4c06584530bba1a1a065c24301950ade22983c6837b118c22986670d0a09dc341830f04860b9c18c868106820b540de82b688c7186430a861b06bb090c37542d385a6090c13b82031062175417386dd06ba06f21a3c3470de5114e1ba83710c35112e0f58452801b112c3e8800c8897118c234844b08de030c24444818186120220fc25d01990ca618787fe85930c4c26e428786820d0c291420b850e064c194832f0dc9075616d813705d903960ea85aa8197032c10580e485731b2c0b0863a84a7090c15c41518592094a01dc03b02a20b5c20f407b80f60fc22e6c6090df9171e03a87c6868b1ecc3da8344842300f410845c38b6e0e0a075c0eb01f5146e14f851a89c7138c00c8474896717342e383110da5102617f82d1096509b615e826c87a30da414d83d087af030c1e84113822616aa165c40907ae049c3ee83a7059514fe18c866889c7138c17544f38a7e1512271c80b02960bc2268c0190d210f461e88840827f0ce409f41798a6a0c3429c417782f205dc3ba41e3824e078a0b6c31102d909161308244896f097431943e181320f8216ec02b096d045e1aa82dc81d7045c075405180a21342021c0430fbd1376101829f0b850e6617e868683c7078c40084dc86970d2c22a87e908a106560c38194827f04fc0d640d98ed21d4406c86f4840b0d0c3ff415586ea06240aa4035806a08141cc807889bb0ab4408448b89162042000c25d0001136607f812883170ce40c6818b0d21135e186873a8847108c2d5843085070a0c1b1441183ae0e0a1dbc29f0e99019601d806487230c4c1868696855f0abc19f857c855f0c641a086c082eb13cc271413389ae136414f84dc80ab0154099414786720ccc0d44133826e1042024c175009100be099802f055e051c1db8390827f04fc0ad4291807a1f0a0d0c0d305160a440d0412f85ee04ba003c3b907e6001a02dc09d01c2016a319c219085d18a608d80fa83df09741f983b903dd138602880ab01291046208881e88a7))) (q (q (ReplayFast.packedGroup 6 0x1160a082ec805f008c0be802f0b9e114400f859f008900be011817d08a20aac1a1801f06c2011423e842b0b5a00bc0ba83f901a207ec13f805081a303442d6840b0b5e0c3c2df4049867e0dbc3fc87ff0856044c37f83130a0100be02483d3005d044e28483170ab9042618e834681830d4c27380c1035d03e61bf82408077058401d40e9855a1302022c41b008a1ffa06dc2a7098503462d683170622102c34b40c184f60a4c0d18382817f0d0427c404586820d0c022409386de05ba048c5cd0ea902061838195004d01ee37a877b044a1dfa03bc385080e0804172832b1061017e1a0833f029901460aa82cf05dd00be18785a2804700bc0118051097e0a9c2f94051804600bc02884e5053e13d2011c05f004600ba02fc01f005e01441b8835b02660c3c1024051803e0144017805f055a0a9c316405f86860d8421483cb031207140ce80db08b90146017805109920a7c2654051805e0a9c156864e805f00bc2928051003e0d0c1af843307ba00bc0f0853880a31524017c02f092600bc028830f07fa17a2028c01f00a100be00f807b00be0d6c0db802f06b606dc00f8076805f114400f82ed066e0ccc220802f0622009203dc143032100be17082170f3e0bc43b9878508421c0c017879c80ef0acc3cf405f80be007c1a1835f08561f841b88825061e1a3c21384da80bf0d0c18683710e9501461b8841a80930f4c2d3403d853e073201cc0a10071000604e800080770dc43ac403984ba10d2012c01f0556106a011c51b01a1007e00f816b0072085c009835b089a05f40da8051004a10ec00c802302ba092c01d809304b20c740ee803d0286200c024805f00ca0722024c7930f221c7c128809b00f609c201ec0130126077417082f102f207ec00985ff06c610ac1fc803d00be192c232403d842e1e543c987770ee208ec01786fc807700e400f844d004a10ec028801302fa00ec04080e902f200f40a18803022603ec0608287012100f6074801905da083c07c803c8077014418f4025803e01440be81730026062c024803b0049017600c805582b2046a028c01f007205fc02e801f063205f409e837d02120e1c2a6403d866e0ce419980bf023e04741c1402580ee06a4097855d06c60c3c219805107ba078200fc1c100aa00940098183011205e41a8841105760aac009803d06821d2c00f85b103ca126418784a4807b00f441283df0bf6176416584bc830707040c141c38b56103a0e0c055037b11340d5c181084506a61918343068219f40d485ea80930dd41b8863d009104be009874b06460d0c1a0867d025e06a637b85fc80ab01542dc869b004a004c032866480ab05e402a40d189760a9c2f7405581a2004c01285ff00aa1b6c1b181430b5a10ac178846d07f207ec0d3c40b0939062e29a82fd0a6d034601280d082e7151417e854682df0dc435d829f0d9d053635c829f0d9901162fd829f0be100f6022803c8213004c294402580720c6417d85b30d3600e40098109053608f41208211004a056408b406580ca161a09ec01300be153429e81c50a51017e009805e825f004c28c41238b7a16ec18886b482370d5422a410980261b6c3a583430a51019614f857080bb0a6c39c405180261492024c37506e21902022c317061e172a01ec6a10bd616d4326803d0c4500e602480390d6600e400980510212114c02285570aa60b5413b869e80a3114c2f186870cf2198414f830f1049012601c86b300720c0409185910abe095c2bb40458026145a01cc03906b60c64001403d82c20f3201cc319038e0cc401c803d02fa13cc1a280130a4100f61ad80130606017201cc1c706b6004c01c82a300b900e6009835b00ba0c0c01c803d0b1614240e58161080a204201ec0130a2e0c0c290401f8a82140418785a88027046c009805106a6007c1ad844d01ca0c740c58095030202ac11f8209007a06e4097403d889a033c20983a505160902014c3a908f1004e08d805100ca1acc18e80e5089a025404b801f06b6042400981df027a05c40148045007a0acc0b980c30e8a1b7c39f8229009104f6028831d01ca011c040814c80cb007c08d8051063a0bc417582d903be0cdc359835306b611340848065056605cc0b782270186010c2a784890e8a19c4121867a82370c6402841078aa60f5c2964055827a1b6c2d6848b01860f4c255405186b6007c08380550236014418f413d867e024208dc055003e041c0d3813d063d0146226818b06b201440dc812f019e10ec064405181161ce41ac817d021e1f9c08d828b00a104f6049808b089a0a0c2244051889a04f402883a9047d069e22682f10bb60ea20bcc1790ad20ab424d4179853e1cb208dc44d0316046c0f3812e80ab007c083847908a211340c5805482eb16c414f85ac82df0d6414b415781260c7a08dc44d02ae0bac02383c7023606ba0abc33902dd050619c815682770ce409d406580ca05041784173892e0c04251416f85b611aa0abc333025d04ee09d82ec825f046c0d6412b86b6000a091c3010b01046e0ea815a820f0d6c001801e80ab0b5c1ab844d0b8a185c02a82bc81c70c4c1ef4081889a0d1a03bc2ab05fa02042c8856d0a6e157c1698576803f041c00f803b0236038c1a98077094215fc2a28589024e0d040b740778236038c01d82fd0e5614dc25185470b22049c186837500ee) (ReplayFast.packedGroup 6 0xe8c1d580e7056a1e0c08a826b05cd00c608280010e62001c0434021800e00c4081877f01420b1409483b30042002438e877b006a00dc03d4035800a1df40f883b9083e1dfa010c77b042e00c43bf8103000a1df400381f1006a1de40108781083e0fa41da80c6806b00143be81f100621dfc16280a104c6093c13783f30772107a010c21700621dfc16280a10206001c11d8021033500c6002877d0062096c3bf403180621e0401c81470dea002401a871c80731e0c01580530eee015c02d805902ee003408f875100621e04003877f058e00e43bd405b809e1dea02cc0530eee00c43c08101000a1df403780830762001c02d405781421dfa029c02b0f06002438e8071059100d610b803680631e0c01a8031001201ec01b871c80631e0c3bd80050efa00040188730806b1dec002877d00021cc410b8031851e0fbc3a887cf021900163bf83c10ef2001c01a8389000a00c437a40358782018c3bc403180ae00263bf809b00021cc4019800700621e04029877904560a040598035072e0024062405380621e043bf80010e6200cc3bd822104ba0184128877d03e6054c3bf877b04ba1e04003802b0f060b0c13982910de900c63bf80010e6200cc018877b00a610843bc405384ba095410c806080631dfc00087310066001c37a843d0ef201ec0298251006100e607f84d900720ec2029c3e101320fd2000c0010f0201b43bf8053058e03e43b4405380021e141b6801f0b0900e61f183a1019a00243f140218dea001c02c40018efe00ac0298021000e00043bc8005071e0ed43b480a1087a1c74078876301fa04a416280390f0500063b4800100ce1d42000c06d0ef608ec00086f480a71dfc036821700ea1de411d877f0dea027c3bd800701e61c741f0838907160e54411877d00ce1d44029848d0f0501d603a837f0de901d600380f300e901b6166806c80eb10f438e406d85661e041b682a880b7031c3bf402186161bd2003c77f0042001c07b876880630f043be4021800e1da401880210ea21bd406b80f50e6100c602d877900560a42010c71d000e1da4088807501a6006c018809b0ef6013c00387690222086c3b180d3015e0084118877700da05a43ba40758e3a01d43988033000e1da43c2844d00561dec11183e50efa09a41f5407580b61de405f866a80cf02dc33540618136189403c405b8056016c10b822f00ce1bd202dc71d04aa001c3b480610896016a030c0070ed200c412a809b0c4a02ca02dc77700e601d43b1877503761212018c25f07f61e0a003c02b00621bd4003875101aa0c2c398403584aa00d2003c78500621bd402d80070efd016e01886f500561e0406f80610e61001e210828f0ef61de43c1821d000e12da02bc4250e3900c602b812501c21e040a080eb0ef6037439880d9016e0274335877908e600c4221842e805700ac02d406387c612dc3bd405b814e1c7201cc14b0ef500ae042808b00c600ac1cc8768805700e437a802b014a1e0403181490efe016c1c5839501461de40548096814700e437a80a50f0200ac0a4805b07160e54059877e80731dec051871d014a1e04031877f01561de401c80a984a2053201cc77f04ba02a43b480a50f02052401c83f307e20ee41ca83e701461c7404bc09700f102ae054876901461c743bf825503de00e2052c0ab014a1c743bf877b04ba1bd40568063014a1c743bf82510efa09542468778829b12343be40a58efe018c3bd80a30dea02943b4814b851e00043a840ad82921dfc04b839b05b9018e03187830efe0b14056876880c71e0c3bd80a70e3a05343b480a900c6052c3be406381521bd4015877f04be0524031877f011609540a7414d829a02ac37a414d8efe097c0a48097011605341f9826f04a209543be814f891e1de20a6c057024a05243bf83b9071a0f8406c80dd0e6202dc25b866b0ef1052e37a802b0efe097c0a4825100c505263bf877b04461e120a3c2390f09050614780d8827f004c146413d83a616aa099c3750f8104be38d858c8257030c15082cb0fc20fe40c9832f050904860a58149004d01060238041041d047600f8360823302240eb405387420f8c13285f500a5044e055806681d71dec132878281d30ea40ad80bf86b202fa06dc2eb05da011c0a840d1828a065a067c4990406126a05fc18d05f1024e1ba8371098901fe024802280a303a406d862c80930b840be802f829e00760be8025005e007c00e829d06320594124804902320aac2d9845b028a117a024c2ab004a16cc024841b0ffe0ab405f401d82fa00bc00e81aa809317942e086990d7e1b2c15c876e808b06140c38512807b15942b8803d0b0d00be0be801f004a0124288828d0b1d0096228807f004a183c21d82ed008a00bc1ad833301250096178802f004a01fc022835b05da082412683530126104a012c1fb003e0144012407f819e176c107807f02e1033e00f82f106b60aa40fd802586ca04840124093819e06e4089405f86ea0dc4318405180be05d404987fe808b11440be8051005e03440f381eb048e060417885db008a20bc1d480b701d50346017835905da060417885db01a2056c19c882f03da06bc07580cf0cd5044e19b813e81a30bb42ed815b028d01460be802f02560d4c0e884510bb606040ad805105e20bb40f6882f095a0ce407581ae80a307440ad814705d9)) (q (ReplayFast.packedGroup 6 0x94013402b805615e42bd801708560c3441a402b8af6005c215836f01c61882014c57b000a15f400f8029095e050c00e40298af600142be801f02fa0cfc1b786370a66169418883b70c55009e2bd801f0d8e1fe42158695061e20d200dc43307ba201a00cc0010bed004600f86e3061e1882004c6c90065001e00380170856002402183f900320dd4028801080330f7c09183fd0032011c18684b4803312c418884fa80230c9c02f82850125002600285f902fe00e2003c023000b05f401b813d005e003c0bd808b081d000600381b1000200dc3f78004800f000401b834b02ae00163f987d1059a00140d8800110561f241b38181006e0d2c0fa829902ae0042002c001006e03241268601069e084c09d800508aa0c7a002c1a503aa115c06d4001800e0ccc000817d06d606cc2fc8004800f0bac0be87d1069a1f240fa87d3059a06cc00082990c0e0682002c44905b20064090802700820bc2001c17d0046000400c805d08e2000c0ec811906a2103c01d833704f609e409082ec800706d40ae80230ece001a000c0190002000c002808d02ae0b5c0158080800b000c002831b058100160018001003205f40028003003205f400d802303b2056c004401b8032000c000817d02b6076c0144005869a1f241b5815b051e06cc0ed81ae800705f402182bf004606cc20e8471021100060008003063a0afc1a340038002006400d8043031d0006000808d011e0b02000c17d009606e4001843b0002001405c80bd0046076423b80910065012e19c802b066a05f41b581b3078e067c08b80ef063d00ee15f84610b5500de0218319037a008c1a881b306d6164c2cb850f05aa00ec29d4017802e004c1b287f900c9005e01b8341002e0c642c0401780260d9401b8341053e0c642b6400b802e0c643898577002e141418a83790016012c206841707921fd4298404b85fe15da00bc37905c2003c18e804b01120394211801680970b840078346802f159c005801704021f2414d847f08020f24213851c802f15f41a480170afa002c26b82ff063213b2024c2a50511002e2be800b037a012433b86470ce20d24331812b006501261a887d10cb20124019403b862200ea024c6c502561aaa00bc6c30cae1aa409584ee8017002c23381aa8017002c06586150cbe00940a183f7061e19d2005c00b0c420c6431a8341003e0aac19486368017005c1ba800b0286009434a86bf003e1b1c187841b053e1a9a005c7f5079210cc00582af0239002e00b8187003e008c15882ad001613aa00bc0490c420c6431a8017040618aa024c01f06ea0e443ff841b055e0a7c2b34047809204fc0114043889a00e4053831d06a6012c072800b0086011c17681f70fa60834301404781ca0c7402383470bd9010e1a9831d089a0bc4124804d007203940058109021e012c053860303ea010a026c2d903f1002e226800a80631f2c0c3853a80171f4400581d103720002005c00b06720b6c16b87d106a6070c0ad8181037d002e175800b0fa200c4176400b85d2002a018c209040e0f1c1ac82e901b60cf409b800103720744018401184361fac069801101f5012e1ae8444807f1fd42994039863a039404a403780260d8201ac343085a0472019c035006605e4253403380661284067849b09320c4c10580330942126418980350536120c254836f0872126c13e87ed06d2128c1a782d1026a124a01ac4990066128401b87d1004200d41b78039062601dc24d4035806e12a424c87d10042126c01a8033094207fc204841507fe069a01cc0370fa2127c010849b007e00e4254403f806612843e8802105fe00d201cc49904da127201bc4a70066128424c83130db612a40678017006b0c642514033893e00cc25287d10042126c24c8257093900ce2538025028605e424d849f006612a418c84a306820d8c21587e10fea1252019c4a70932129403e849c80630cec0604021892e15440108106805b05143fa83c5077e05b2015c12d05d900a61ac81be8043155415085508003008408d87d1000200b401480130b260bd4015872100420014014801300020664170821700621bec02683bd07aa0c12018c02900260b8410b860a805300b401080010332001410b8703005600a4393402d800a0084005844d017e0d6401f8413086e1f9c1e381ad0cb60902015c0050042046c005844d027203a411f40298f1a099c16e4021889a008416b800b026e015430b8028804320b4005400d83020e7c211400b804a1f442b785630b2e0c3c1b885850dce129a002c3bb05e20bb4104823b046a1f140028413016e02ec1ce40058776006c0024009836a001e2c9847709ee1e5a002c2f105da08241488085082500060a480210ed2002438e877f0016000404f800c800300143be877b07de0ebc1c980210ed2002438e800b00021cc4003802d001b1f6437a400b806200043988751016200143be877b03e2098402780210ed201bc01a83a3075a0e541228215001a1e0c15a876301da1c740198069001605ac098815f02c61dd2006c751006a0e8c1d580210ed20454015800d0eea000439880b1006e1d8c03583810eed00de010876900e60fea01ac75100021cc40108769000e012c05a810b03321d8c3bb81eb103900c63a8877f000a1df4010876904a21c740768763020a000439880b100421da4002877d0062) (q (ReplayFast.packedGroup 4 0xf44299400f8d9204ac0c3860c801b0dcc006850d0066160c2a4831508c500361868373006600340c3802d0a061b24283400d8a66118c2954007800a000c0038029005d0016001817f001e00e2001c003069200342014003803600140018036800b00141898031005205f400e8017003207140994031800a0c4c017c3f7003900260c38008800b00142c6402b800a00c2014c005025d009e00285a0804b00143494023800a1a7200fc0050c4d0076002853a803700142b14019800a152a00bc0050a4d004e002856e802300142cb4007800a010c259400580260044003858f0a6a00142b5829f0916050c408801d00361512009c179004a050c003869b003e0d9421587e10fea14bc29e833f0ffe0c3c29c4005802215fc002801708561f840128143007d001601180050026141c28f85330b0e01140e58035079e059c2c1401382fa008a008c07f000e004c00886e30079004618683130ac1002e01385430ab600a40108011006600ac000800b0d4e00640fe81850091002e008855b0066002c189857d06de05f42b380d10a0900ae00881b10a86009e2b98033024e009c2b380c307b614c2013c0110afa002c01340298fa20042013c011000215d2008c57b0022001c2be4011805215ec01185790af60044015857b002e10ac3f087f50286) (ReplayFast.packedGroup 3 0x70002044c00a823f0012000c002800a80071c243d3800f0f4100060008002800f1f440014005800a001c38740098012005c00680290e0d0026004870d00421c52005c7ad003a1c5a004c01900361e92001c0130016000c01380090055002e06180328013002c0048011003d0026004801100490026004802300230c3c008402184320082014c2230041007610f8020803708940104019845e008200bc2370041003e1148020801b08b40104007843a0082002c2330041000e00180430016000c1a98005000e06c41b4829b001a15ac01980c3001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12524 : (runProg 6 (evenMask 217) (s12524,get4 s12524 0) p12524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s12524 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1726,Z3715,Z5508⟩,⟨(R Z296 u102 102),Z2151,Z4350,Z5693⟩,⟨(R u7 Z713 7),Z2674,(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z6844 u28 28)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R u119 Z3257 119),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z7593 u28 28)⟩⟩,⟨⟨(R u65 Z31 65),Z1823,Z3830,(R (R (R Z5534 u93 93) u102 102) u109 109)⟩,⟨(R u7 Z343 7),Z2255,(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z5743 u102 102) u117 117)⟩,⟨(R u71 Z751 71),(R u57 Z2939 57),(R (R Z5096 u20 20) u84 84),(R (R Z6994 u28 28) u99 99)⟩,⟨Z1370,Z3422,(R Z5218 u117 117),(R (R Z7798 u99 99) u104 104)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1869 u99 99) u104 104) u116 116),Z3877,(R (R Z5577 u93 93) u117 117)⟩,⟨Z440,(R (R Z2451 u109 109) u112 112),(R (R (R Z4816 u76 76) u93 93) u106 106),(R (R Z5818 u109 109) u112 112)⟩,⟨(R u65 Z853 65),(R u57 Z3020 57),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z7155 u99 99)⟩,⟨(R Z1472 u30 30),Z3564,(R Z5292 u112 112),(R Z1472 u30 30)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u7 Z1990 7),(R (R Z4142 u20 20) u84 84),(R Z5658 u102 102)⟩,⟨Z564,Z2560,(R (R (R Z4861 u76 76) u106 106) u112 112),Z6745⟩,⟨Z1032,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R Z7290 u116 116)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3641,Z5448,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1754,Z3759,(R (R Z5513 u93 93) u109 109)⟩,⟨(R u71 Z320 71),(R (R Z2162 u46 46) u58 58),(R (R Z4540 u102 102) u117 117),Z5701⟩,⟨(R u7 Z720 7),(R Z2741 u55 55),(R (R Z5067 u20 20) u84 84),(R Z6858 u104 104)⟩,⟨(R u57 Z1248 57),Z3351,(R (R Z5178 u20 20) u84 84),(R Z7646 u28 28)⟩⟩,⟨⟨Z35,Z1828,Z3858,(R (R Z5541 u93 93) u102 102)⟩,⟨(R u71 Z365 71),Z2259,(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R (R Z5764 u106 106) u109 109) u117 117)⟩,⟨(R Z780 u14 14),(R u57 Z2944 57),(R (R Z5101 u20 20) u84 84),(R Z7043 u28 28)⟩,⟨Z1389,Z3428,(R Z5243 u117 117),(R Z7813 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1921 u102 102) u109 109) u117 117),Z3881,(R Z5591 u112 112)⟩,⟨Z514,(R (R Z2475 u46 46) u64 64),(R (R Z4828 u76 76) u106 106),(R (R Z5834 u109 109) u117 117)⟩,⟨Z897,(R u121 Z3045 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z7170 u116 116)⟩,⟨Z1560,Z3570,Z5302,Z1560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u119 (R u71 Z2019 71) 119),(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z5667 u106 106)⟩,⟨(R u78 Z626 78),Z2596,(R (R Z4867 u76 76) u106 106),Z6761⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112),(R Z7413 u28 28)⟩,⟨Z1638,Z3647,(R (R Z5454 u102 102) u106 106),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1763 u102 102) u106 106),Z3778,(R (R Z5521 u93 93) u102 102)⟩,⟨(R u71 Z327 71),(R u107 Z2225 107),(R (R Z4660 u112 112) u117 117),(R (R (R Z5713 u102 102) u106 106) u117 117)⟩,⟨(R u71 Z736 71),(R u62 Z2781 62),(R (R Z5072 u20 20) u84 84),(R Z6865 u99 99)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3357,(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z7735 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),Z1833,Z3863,(R (R (R Z5547 u93 93) u106 106) u117 117)⟩,⟨(R u1 Z389 1),(R u107 Z2276 107),(R Z4778 u76 76),(R (R Z5772 u106 106) u112 112)⟩,⟨Z811,(R (R u57 Z2948 57) u58 58),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R Z7097 u28 28)⟩,⟨Z1427,Z3469,(R (R Z5261 u102 102) u112 112),Z1427⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1928,(R Z4002 u76 76),(R Z5611 u106 106)⟩,⟨(R u107 Z538 107),(R u57 Z2509 57),(R (R Z4845 u76 76) u117 117),(R Z5852 u112 112)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 (R u107 Z3056 107) 121),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z7217 u28 28)⟩,⟨Z1586,Z3594,(R Z5419 u93 93),Z1586⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z2053 u56 56),(R (R Z4184 u20 20) u84 84),(R (R Z5680 u109 109) u112 112)⟩,⟨(R u78 Z683 78),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4882 u76 76) u109 109),Z6790⟩,⟨(R u88 Z1114 88),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z7522 u28 28)⟩,⟨(R u1 Z1672 1),Z3690,(R Z5468 u106 106),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1819,Z3800,(R Z5526 u93 93)⟩,⟨(R u7 Z335 7),(R u107 (R Z2241 u99 99) 107),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R (R Z5732 u102 102) u112 112)⟩,⟨(R u71 Z745 71),(R u120 (R u119 Z2856 119) 120),(R (R (R Z5091 u20 20) u84 84) u102 102),(R Z6879 u116 116)⟩,⟨Z1341,Z3380,(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z7744 u28 28)⟩⟩,⟨⟨(R u65 Z63 65),Z1838,Z3873,(R (R Z5565 u93 93) u109 109)⟩,⟨(R u65 Z421 65),(R Z2320 u46 46),(R Z4801 u76 76),(R Z5782 u106 106)⟩,⟨(R u65 Z843 65),(R u121 Z2962 121),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z7142⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3498,(R Z5267 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R Z162 u20 20),Z1977,(R Z4042 u76 76),(R Z5630 u109 109)⟩,⟨Z551,(R u121 Z2541 121),(R (R (R Z4852 u76 76) u102 102) u112 112),(R Z6738 u28 28)⟩,⟨(R (R Z964 u84 84) u87 87),(R u121 (R u107 Z3060 107) 121),(R (R Z5137 u20 20) u84 84),Z7262⟩,⟨(R (R Z1601 u87 87) u93 93),Z3616,Z5438,(R (R Z1601 u87 87) u93 93)⟩⟩,⟨⟨(R Z269 u14 14),(R u121 (R u107 Z2123 107) 121),(R Z4224 u109 109),(R Z5688 u112 112)⟩,⟨(R u110 (R u78 Z696 78) 110),(R u119 Z2657 119),(R Z4889 u76 76),Z6815⟩,⟨(R u7 Z1146 7),Z3211,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z7589 u28 28)⟩,⟨(R Z1706 u99 99),Z3708,(R (R Z5484 u109 109) u117 117),(R Z1706 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1729,Z3733,(R Z5509 u93 93)⟩,⟨(R u7 Z317 7),(R (R Z2157 u46 46) u58 58),(R Z4356 u117 117),(R Z5694 u117 117)⟩,⟨(R u7 Z714 7),Z2680,(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z6846 u28 28) u116 116)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R Z3260 u125 125) u128 128),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R Z7594 u28 28)⟩⟩,⟨⟨(R u65 Z32 65),Z1824,Z3833,(R (R Z5537 u93 93) u102 102)⟩,⟨(R u71 Z361 71),Z2256,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z5746 u102 102)⟩,⟨Z754,(R u57 Z2940 57),(R (R Z5097 u20 20) u84 84),(R Z6995 u28 28)⟩,⟨Z1373,Z3424,(R (R Z5224 u93 93) u102 102),(R Z7799 u99 99)⟩⟩,⟨⟨(R u65 Z69 65),Z1879,Z3878,(R Z5586 u93 93)⟩,⟨(R u26 Z456 26),Z2459,(R (R (R Z4819 u76 76) u93 93) u112 112),(R (R (R Z5819 u109 109) u112 112) u117 117)⟩,⟨Z864,(R u57 Z3022 57),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z7156 u99 99) u116 116)⟩,⟨Z1553,Z3566,(R (R Z5294 u112 112) u117 117),Z1553⟩⟩,⟨⟨(R Z190 u84 84),(R u7 Z1992 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z5664 u106 106) u109 109)⟩,⟨Z599,Z2576,(R (R Z4863 u76 76) u106 106),(R Z6746 u116 116)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z7322 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3642,Z5449,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R Z1759 u102 102) u106 106),Z3762,(R (R Z5514 u93 93) u112 112)⟩,⟨(R u71 Z322 71),(R u107 Z2219 107),(R (R Z4564 u106 106) u112 112),(R Z5703 u117 117)⟩,⟨(R u7 Z722 7),Z2744,(R (R Z5068 u20 20) u84 84),Z6859⟩,⟨(R u121 Z1276 121),Z3352,(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z7648 u28 28)⟩⟩,⟨⟨(R u1 Z36 1),Z1829,Z3859,(R (R (R Z5543 u93 93) u106 106) u109 109)⟩,⟨(R u88 (R u71 Z366 71) 88),Z2260,(R (R Z4770 u76 76) u93 93),(R (R Z5766 u106 106) u109 109)⟩,⟨(R u78 Z787 78),(R u57 Z2945 57),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z7072 u28 28)⟩,⟨Z1390,Z3443,(R Z5248 u106 106),(R (R Z7823 u99 99) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z3978 u20 20) u76 76) u84 84),Z5596⟩,⟨(R Z515 u43 43),(R (R Z2477 u46 46) u64 64),(R (R Z4831 u76 76) u112 112),(R (R Z5839 u112 112) u117 117)⟩,⟨Z909,(R u121 Z3046 121),(R (R Z5125 u20 20) u84 84),Z7179⟩,⟨Z1566,Z3572,(R Z5303 u117 117),Z1566⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u119 (R u71 Z2023 71) 119),(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z5668 u106 106) u117 117)⟩,⟨(R (R Z651 u93 93) u109 109),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4877 u76 76) u109 109),(R Z6762 u116 116)⟩,⟨Z1076,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z7470 u99 99)⟩,⟨(R u88 Z1640 88),Z3651,(R Z5459 u102 102),(R u88 Z1640 88)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1764 u102 102) u106 106),Z3780,(R (R Z5522 u93 93) u106 106)⟩,⟨(R u71 Z331 71),(R u107 Z2228 107),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R Z5715 u102 102) u106 106)⟩,⟨(R u71 Z739 71),(R u62 Z2789 62),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z6866 u99 99)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3359,(R (R Z5185 u20 20) u84 84),(R (R Z7736 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z40 1),Z1834,Z3864,(R (R Z5550 u93 93) u106 106)⟩,⟨(R u1 Z392 1),(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z4779 u76 76),(R (R Z5773 u106 106) u112 112)⟩,⟨(R u1 Z814 1),(R u121 Z2955 121),(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112),Z7104⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3471,(R Z5262 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1931,(R (R Z4006 u76 76) u102 102),(R Z5615 u106 106)⟩,⟨(R Z540 u76 76),(R u57 Z2512 57),(R Z4847 u76 76),(R Z5858 u117 117)⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z3057 121),(R (R (R Z5130 u20 20) u84 84) u109 109),Z7224⟩,⟨Z1589,Z3611,(R Z5429 u93 93),Z1589⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z2055 u56 56),Z4196,(R Z5681 u109 109)⟩,⟨(R u78 Z689 78),Z2613,(R (R Z4884 u76 76) u112 112),(R Z6791 u116 116)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),(R (R Z7529 u28 28) u116 116)⟩,⟨(R u65 Z1692 65),Z3691,(R (R Z5469 u106 106) u117 117),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1820,Z3805,(R (R Z5528 u93 93) u117 117)⟩,⟨(R u7 Z338 7),Z2242,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R (R (R Z5734 u102 102) u112 112) u117 117)⟩,⟨(R u71 Z746 71),(R u120 (R u119 Z2857 119) 120),(R (R (R Z5092 u20 20) u84 84) u106 106),(R Z6881 u116 116)⟩,⟨Z1358,Z3382,(R (R Z5192 u20 20) u84 84),(R Z7755 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),Z1859,Z3874,(R (R Z5566 u93 93) u112 112)⟩,⟨(R u65 Z424 65),Z2401,(R (R Z4806 u76 76) u112 112),(R (R Z5785 u106 106) u117 117)⟩,⟨(R u65 Z845 65),(R u121 Z2963 121),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z7143 u116 116)⟩,⟨Z1461,Z3505,(R Z5271 u106 106),Z1461⟩⟩,⟨⟨Z163,(R u7 Z1981 7),(R (R Z4124 u20 20) u84 84),(R Z5636 u112 112)⟩,⟨Z553,(R u121 Z2542 121),(R (R Z4853 u76 76) u102 102),(R Z6741 u99 99)⟩,⟨(R (R Z966 u84 84) u87 87),Z3071,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R Z7274 u99 99)⟩,⟨(R (R Z1603 u87 87) u93 93),Z3618,Z5441,(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨(R Z271 u14 14),(R u121 (R u107 Z2125 107) 121),(R Z4228 u112 112),(R (R Z5689 u112 112) u117 117)⟩,⟨(R (R u78 Z699 78) u94 94),(R (R Z2663 u99 99) u116 116),(R (R Z4890 u76 76) u117 117),(R Z6819 u28 28)⟩,⟨(R u88 Z1222 88),(R (R Z3232 u55 55) u64 64),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z7590 u28 28) u99 99)⟩,⟨Z1712,Z3710,(R Z5489 u112 112),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1734,Z3737,(R (R Z5510 u93 93) u102 102)⟩,⟨(R u71 Z318 71),(R (R Z2159 u46 46) u58 58),(R (R Z4380 u93 93) u102 102),Z5696⟩,⟨(R u7 Z716 7),(R (R Z2692 u20 20) u56 56),(R (R (R Z5065 u20 20) u84 84) u109 109),Z6853⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3319,(R (R (R Z5176 u20 20) u84 84) u112 112),(R (R Z7595 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z33 65),Z1825,Z3835,(R (R (R Z5538 u93 93) u102 102) u117 117)⟩,⟨(R u71 Z362 71),Z2257,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R (R Z5749 u102 102) u117 117)⟩,⟨Z758,(R u57 Z2941 57),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z6997 u28 28)⟩,⟨Z1375,Z3425,(R (R Z5227 u93 93) u109 109),(R (R Z7801 u99 99) u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1893,Z3879,(R Z5588 u106 106)⟩,⟨(R Z462 u14 14),Z2463,(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z5821 u109 109) u112 112)⟩,⟨(R u26 Z882 26),(R u57 Z3031 57),(R (R Z5121 u20 20) u84 84),Z7159⟩,⟨Z1554,Z3568,(R Z5299 u117 117),Z1554⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u7 Z1995 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z5665 u106 106) u112 112)⟩,⟨(R Z620 u14 14),(R Z2581 u58 58),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z6754 u28 28)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z7358 u28 28)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3644,Z5452,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1760 u102 102) u106 106),Z3763,(R Z5515 u93 93)⟩,⟨(R u71 Z324 71),(R u107 Z2221 107),(R (R Z4576 u106 106) u117 117),Z5707⟩,⟨(R u7 Z723 7),(R u62 Z2777 62),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z6861 u116 116)⟩,⟨(R u121 Z1277 121),Z3353,(R (R Z5181 u20 20) u84 84),(R (R Z7650 u28 28) u116 116)⟩⟩,⟨⟨(R u1 Z37 1),Z1830,Z3860,(R (R (R Z5544 u93 93) u106 106) u112 112)⟩,⟨(R u88 (R u71 Z368 71) 88),Z2261,(R Z4772 u76 76),(R (R Z5768 u106 106) u112 112)⟩,⟨(R u78 Z798 78),(R u57 Z2946 57),(R (R (R Z5103 u20 20) u84 84) u93 93),Z7079⟩,⟨Z1391,Z3445,(R (R Z5258 u102 102) u106 106),(R (R (R Z7825 u99 99) u104 104) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1923 u109 109) u117 117),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z5603 u102 102)⟩,⟨(R Z517 u43 43),(R (R Z2480 u46 46) u64 64),(R (R Z4839 u76 76) u106 106),(R Z5846 u112 112)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 (R u107 Z3047 107) 121),(R (R Z5126 u20 20) u84 84),Z7185⟩,⟨Z1574,Z3589,(R Z5308 u117 117),Z1574⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2041,(R (R Z4170 u20 20) u84 84),(R Z5670 u106 106)⟩,⟨(R u78 Z680 78),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4878 u76 76) u109 109),(R Z6783 u28 28)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z3121 u116 116) u122 122),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z7472 u99 99) u116 116)⟩,⟨(R u88 Z1649 88),Z3663,(R (R Z5460 u102 102) u117 117),(R u88 Z1649 88)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1787 u43 43),Z3782,(R (R Z5524 u93 93) u109 109)⟩,⟨(R (R u71 Z333 71) u87 87),(R u107 (R Z2236 u99 99) 107),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R (R Z5726 u102 102) u109 109)⟩,⟨(R u71 Z740 71),(R u62 Z2790 62),(R (R Z5089 u20 20) u84 84),(R (R Z6867 u99 99) u116 116)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3373,(R (R Z5186 u20 20) u84 84),(R Z7737 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),Z1836,Z3866,(R (R Z5561 u93 93) u109 109)⟩,⟨(R u1 Z398 1),Z2310,(R (R Z4780 u76 76) u117 117),(R (R Z5775 u106 106) u117 117)⟩,⟨(R u1 Z823 1),(R u121 Z2957 121),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z7128 u28 28)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3472,(R Z5263 u102 102),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1937,(R (R Z4012 u76 76) u106 106),(R Z5616 u106 106)⟩,⟨Z547,(R u57 Z2518 57),(R Z4848 u76 76),(R Z5859 u117 117)⟩,⟨(R Z938 u20 20),(R u121 (R u107 Z3058 107) 121),(R (R (R Z5131 u20 20) u84 84) u112 112),(R Z7248 u28 28)⟩,⟨Z1598,Z3613,(R Z5430 u93 93),Z1598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2083,(R Z4212 u102 102),(R (R Z5683 u109 109) u117 117)⟩,⟨(R u110 (R u78 Z691 78) 110),Z2623,(R (R (R Z4885 u76 76) u112 112) u117 117),(R Z6808 u28 28)⟩,⟨(R u7 Z1141 7),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z7568 u28 28)⟩,⟨(R u65 Z1694 65),Z3696,(R Z5472 u106 106),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1821,Z3806,(R Z5530 u93 93)⟩,⟨(R u7 Z339 7),Z2253,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R Z5736 u102 102) u112 112)⟩,⟨(R u71 Z748 71),(R u120 (R u119 Z2859 119) 120),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z6961 u28 28)⟩,⟨(R Z1364 u28 28),Z3384,Z5210,(R (R (R Z7761 u28 28) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1865 u99 99) u104 104) u116 116),Z3875,(R (R Z5573 u93 93) u117 117)⟩,⟨(R u65 Z427 65),Z2404,(R Z4808 u76 76),(R Z5788 u106 106)⟩,⟨(R u65 Z847 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5114 u20 20) u84 84) u93 93),(R (R Z7153 u99 99) u104 104)⟩,⟨Z1464,Z3506,(R (R Z5273 u106 106) u117 117),Z1464⟩⟩,⟨⟨(R Z164 u20 20),(R u7 Z1984 7),(R (R Z4130 u20 20) u84 84),Z5652⟩,⟨Z557,(R u121 Z2547 121),(R (R Z4857 u76 76) u102 102),(R Z6743 u104 104)⟩,⟨(R Z967 u84 84),Z3079,(R (R (R Z5142 u20 20) u84 84) u102 102),(R Z7275 u99 99)⟩,⟨(R Z1604 u87 87),Z3619,(R Z5444 u106 106),(R Z1604 u87 87)⟩⟩,⟨⟨(R Z272 u14 14),Z2140,(R Z4332 u106 106),(R Z5691 u112 112)⟩,⟨(R u7 Z707 7),Z2668,(R Z4893 u76 76),(R Z6839 u28 28)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z3233 u55 55) u64 64),(R (R (R Z5171 u20 20) u84 84) u109 109),(R Z7591 u28 28)⟩,⟨Z1723,Z3712,Z5494,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1741,Z3756,(R (R Z5511 u93 93) u106 106)⟩,⟨(R u71 Z319 71),(R (R Z2161 u46 46) u58 58),(R (R Z4528 u102 102) u112 112),(R Z5698 u117 117)⟩,⟨(R u7 Z719 7),(R Z2740 u55 55),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z6856 u99 99)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3333,(R (R (R Z5177 u20 20) u84 84) u112 112),(R (R Z7616 u99 99) u116 116)⟩⟩,⟨⟨(R u65 Z34 65),Z1827,Z3854,(R (R Z5540 u93 93) u102 102)⟩,⟨(R u88 (R u71 Z363 71) 88),Z2258,(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z5762 u106 106) u109 109)⟩,⟨Z777,(R u57 Z2943 57),(R (R Z5100 u20 20) u84 84),(R (R Z6999 u28 28) u116 116)⟩,⟨Z1381,Z3427,(R (R Z5231 u93 93) u117 117),(R (R Z7810 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1894,Z3880,(R Z5590 u109 109)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z2472,(R (R Z4825 u76 76) u93 93),(R (R Z5824 u109 109) u117 117)⟩,⟨(R Z887 u20 20),(R u57 Z3033 57),(R (R Z5122 u20 20) u84 84),(R (R Z7165 u104 104) u116 116)⟩,⟨Z1557,Z3569,Z5301,Z1557⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R u71 Z2018 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z5666 u106 106)⟩,⟨(R Z621 u14 14),(R Z2582 u58 58),(R (R Z4866 u76 76) u106 106),(R Z6757 u99 99)⟩,⟨(R (R Z1074 u93 93) u117 117),Z3107,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z7367⟩,⟨(R u88 Z1637 88),Z3645,Z5453,(R u88 Z1637 88)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1762 u106 106),Z3776,(R Z5519 u93 93)⟩,⟨(R u71 Z326 71),(R u107 Z2222 107),(R (R Z4624 u109 109) u112 112),(R (R Z5711 u102 102) u106 106)⟩,⟨(R u7 Z725 7),(R u62 Z2780 62),(R (R Z5071 u20 20) u84 84),(R (R Z6864 u99 99) u104 104)⟩,⟨(R (R Z1282 u90 90) u93 93),Z3355,(R (R Z5182 u20 20) u84 84),(R (R Z7734 u28 28) u99 99)⟩⟩,⟨⟨(R u1 Z38 1),Z1831,Z3861,(R (R Z5545 u93 93) u106 106)⟩,⟨Z387,Z2262,(R (R Z4774 u76 76) u106 106),(R (R Z5769 u106 106) u112 112)⟩,⟨(R (R Z809 u76 76) u112 112),(R u57 Z2947 57),(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),(R Z7080 u116 116)⟩,⟨Z1393,Z3447,(R (R Z5260 u102 102) u109 109),Z1393⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1925,(R Z3992 u76 76),(R (R Z5610 u106 106) u112 112)⟩,⟨(R u107 Z535 107),Z2507,(R (R Z4842 u76 76) u112 112),(R (R Z5849 u112 112) u117 117)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z3048 121),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z7192 u28 28)⟩,⟨Z1585,Z3593,(R Z5309 u117 117),Z1585⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2052,(R (R Z4182 u20 20) u84 84),(R Z5671 u106 106)⟩,⟨(R u110 (R u78 Z682 78) 110),(R (R Z2611 u118 118) u122 122),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z6786 u99 99)⟩,⟨(R u88 Z1103 88),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5155 u20 20) u84 84) u106 106),Z7506⟩,⟨(R u1 Z1663 1),Z3675,(R (R Z5466 u106 106) u112 112),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1818,Z3783,(R (R Z5525 u93 93) u112 112)⟩,⟨Z334,(R u107 (R Z2239 u99 99) 107),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩,⟨(R u71 Z742 71),(R u62 Z2792 62),(R (R Z5090 u20 20) u84 84),(R (R Z6876 u104 104) u116 116)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3375,(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z7739 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z62 65),Z1837,Z3868,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R u65 Z415 65),(R Z2316 u46 46),(R Z4783 u76 76),(R Z5778 u106 106)⟩,⟨(R u65 Z840 65),(R u121 Z2961 121),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z7133 u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3495,(R (R Z5264 u102 102) u117 117),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨Z141,(R Z1945 u46 46),(R (R Z4022 u76 76) u112 112),(R (R Z5628 u109 109) u117 117)⟩,⟨Z548,(R u121 Z2535 121),(R (R (R Z4849 u76 76) u102 102) u106 106),(R Z5871 u117 117)⟩,⟨Z958,(R u121 Z3059 121),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z7253 u28 28)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3615,Z5431,(R (R Z1600 u87 87) u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z2089 57),(R Z4216 u106 106),(R Z5685 u109 109)⟩,⟨(R u110 (R u78 Z693 78) 110),(R u119 Z2652 119),(R (R Z4887 u76 76) u112 112),(R Z6813 u104 104)⟩,⟨(R u7 Z1143 7),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z7588 u28 28)⟩,⟨(R u65 Z1695 65),Z3707,(R Z5482 u109 109),(R u65 Z1695 65)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1822,Z3823,(R Z5531 u93 93)⟩,⟨(R u7 Z341 7),Z2254,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R (R Z5739 u102 102) u117 117)⟩,⟨(R u71 Z749 71),(R u119 (R (R Z2877 u87 87) u117 117) 119),(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z6992 u28 28)⟩,⟨Z1369,Z3415,(R Z5211 u102 102),(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1867 u99 99) u104 104) u116 116),Z3876,(R Z5576 u93 93)⟩,⟨Z436,(R u107 Z2446 107),(R (R Z4809 u76 76) u117 117),(R (R Z5817 u109 109) u112 112)⟩,⟨(R u65 Z851 65),(R u57 Z3019 57),(R (R Z5115 u20 20) u84 84),(R Z7154 u99 99)⟩,⟨(R Z1469 u30 30),Z3531,(R (R Z5288 u109 109) u117 117),(R Z1469 u30 30)⟩⟩,⟨⟨(R Z166 u20 20),(R u7 Z1986 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z5655 u102 102) u109 109)⟩,⟨Z559,(R u121 Z2548 121),(R (R Z4858 u76 76) u102 102),Z6744⟩,⟨Z1030,(R (R Z3092 u58 58) u64 64),(R (R (R Z5143 u20 20) u84 84) u102 102),(R (R Z7276 u99 99) u116 116)⟩,⟨Z1606,Z3620,(R Z5447 u112 112),Z1606⟩⟩,⟨⟨(R u78 Z290 78),Z2145,(R Z4344 u112 112),(R Z5692 u112 112)⟩,⟨(R u7 Z710 7),Z2669,(R (R Z4900 u76 76) u117 117),(R (R Z6841 u28 28) u99 99)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z3234 u64 64),(R (R (R Z5172 u20 20) u84 84) u112 112),(R (R Z7592 u28 28) u104 104)⟩,⟨Z1724,Z3713,Z5502,Z1724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12524 ok12524)
