import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 909831588668850202) (lf 90117)) (node (lf 1368103) (lf 864776897476165660) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 1026926274868150330) (lf 1695943) (lf 1695943)) (node (lf 202317723713644) (lf 1130500272620437512) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 614411) (lf 136347495235595) (lf 855780697632538666) (lf 614411)) (node (lf 3154468903) (lf 1035927976698888232) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 126456722931776) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 16845832224) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1026930675263766600) (lf 127556502880324) (lf 1220629)) (node (lf 1581241) (lf 819749697295401004) (lf 1581241) (lf 1581241)) (node (lf 6376087631) (lf 1008916274808094792) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 138003609010270) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477261) (lf 1117018059967332363) (lf 33537319477261) (lf 33537319477261)) (node (lf 125908377182341) (lf 9150666019036560490540) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394310) (lf 8855446078252865290324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342675) (lf 828755799320117260) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1204363) (lf 85764591550475) (lf 15570763808) (lf 1204363)) (node (lf 26940786663433) (lf 125354795368476) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429406408) (lf 15301640250) (lf 131956429406408) (lf 131956429406408)) (node (lf 974931) (lf 1130500272888872972) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 864791188308672523) (lf 1071957878195994672) (lf 139275)) (node (lf 132503030833297) (lf 1026926274868150312) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 963875880487796800) (lf 66526963769431) (lf 66526963769431)) (node (lf 25636487262) (lf 138004279885860) (lf 25636487262) (lf 25636487262))) (node (node (lf 14295474325) (lf 868363) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 125358553464916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7305541231908302716936) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 1008892084880736284) (lf 2214846491) (lf 2214846491)) (node (lf 118210990497987) (lf 109963377180726) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117024664621465828) (lf 1008923971389489238) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 127552744783884) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 981870490002604060) (lf 828759099465662500) (lf 4630814725)) (node (lf 1417261) (lf 8486466129995403804700) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1117010363385823290) (lf 14698602707) (lf 14698602707)) (node (lf 1126035161941164210) (lf 1130525562193559572) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 109960223064122) (lf 15570813112) (lf 1695879)) (node (lf 12013838485) (lf 963886874261880872) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287405265141786) (lf 1035933474525855808) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 1130511270018580522) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 1117009264881107028) (lf 12416376969) (lf 12416376969)) (node (lf 140750441922736) (lf 117659287601196) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007363) (lf 131956025983066) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 104465953783816) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 774704904928591900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 136351656640566) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 8855464095949909688410) (lf 7315742821) (lf 7315742821)) (node (lf 3359079) (lf 891795194289324054) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 94560953106443) (lf 882806693175001126) (lf 1122439)) (node (lf 130304007577771) (lf 9150611967044938924060) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 131948912394298) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 1130493676758532122) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 12885426183) (lf 130854232637528) (lf 1204243)) (node (lf 135802102669479) (lf 1117012562409111592) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 8412670170690432434248) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 12752191605) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 119853881704459) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8265105209906579554348) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 136355548954736) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408193) (lf 1044957168468213768) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 963856087936090140) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519692063694858) (lf 981884781439172662) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211023) (lf 1035953265735155812) (lf 7584211023) (lf 7584211023)) (node (lf 3359091) (lf 1071984264730230806) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 1071961175254482970) (lf 286739)) (node (lf 88858040197222780681601030) (lf 7822320292945868685340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 13422362682) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074417) (lf 1130514566271811592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1663115) (lf 864785690750451723) (lf 891813892698193962) (lf 1663115)) (node (lf 35737416622121) (lf 116553870164008) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068439) (lf 7896161332227578953792) (lf 135804653068439) (lf 135804653068439)) (node (lf 761917) (lf 138003608223776) (lf 761917) (lf 761917))) (node (node (lf 10182981046450943836164) (lf 1117002667811340360) (lf 127556637098054) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 900814488306401324) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025195679) (lf 1026930673317609544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 1130534361507938372) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280084) (lf 131948912394251) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 954863182198292534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 9150611997831264501844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 1044931879968833548) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 111063425695776) (lf 1597587)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 16643981370) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 679987) (lf 1130514566540247052) (lf 679987) (lf 679987))) (node (node (lf 385031) (lf 12214255627) (lf 882802289893998640) (lf 385031)) (node (lf 131953275011216) (lf 1116998268757737512) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426865737) (lf 8412697187890150195264) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248952545) (lf 101166210785318) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256777031044682629126) (lf 16107266160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886466718) (lf 8265006130714777223212) (lf 12886466718) (lf 12886466718)) (node (lf 1585320401457348640) (lf 136353669906516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457321) (lf 891787497707929608) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 1116978477548240924) (lf 6375596059) (lf 6375596059)) (node (lf 127008023060679) (lf 8265042165009354391606) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621449416) (lf 8855464093750886432854) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 101165002129428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 104465954013220) (lf 13221568645)) (node (lf 59926672416811) (lf 8265123215508996046876) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569875) (lf 1080983764853276730) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1130494776001740822) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 119852807700491) (lf 107764488273988) (lf 1140957193)) (node (lf 101167016476820) (lf 1035944469373550632) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245001371) (lf 116561655005256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 1130525563669954602) (lf 3514795) (lf 3514795))) (node (node (lf 12349259924) (lf 1008923970718318603) (lf 12349259924) (lf 12349259924)) (node (lf 5033730115) (lf 126455380754476) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 15033253984) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359031) (lf 999900281473581064) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 8486457137089800208438) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1080983764853407834) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 855775198732140566) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 1105960) (lf 999900283486847014) (lf 1122313)) (node (lf 97318390243469) (lf 9150666010240467468316) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 7822320312737077985344) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 138001058578458) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 954868679756480523) (lf 891820491110137924) (lf 5570224147)) (node (lf 135802505322663) (lf 1035953265466703912) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 8043744296414825070664) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 12348989528) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 1026943867054456843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530236715075) (lf 8265123224305089069100) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 8486466160781729382484) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1044917586317459468) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 1035913683047759900) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 9150593966940080570422) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449960495) (lf 1117019159479009382) (lf 7449960495) (lf 7449960495)) (node (lf 3506547) (lf 84668301180954) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 101166210138144) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8412616103305648078876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 1008916274136809530) (lf 16040845519) (lf 16040845519)) (node (lf 17248952553) (lf 1130534357481406472) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652990688889487364) (lf 11543085067) (lf 909831589742592042) (lf 9887652990688889487364)) (node (lf 35737416572945) (lf 126450682773544) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951382) (lf 8486457142587358347328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056413) (lf 1130496975964553252) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 14630469643) (lf 1044957172897398858) (lf 117108525670547)) (node (lf 1414163272302936090) (lf 981879282807029804) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8265145767599913156766) (lf 8855473093253559795784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522845) (lf 1130534361642156102) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 1117024657037197323) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 100062672142390) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659657) (lf 1080980466318524500) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490135) (lf 101164465717260) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 127556502716448) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1026937269984591930) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1130485979774369812) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 8781541988576371720240) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 14227767336) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 9150566950839874437184) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1130514568285077542) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 963886877550231636) (lf 12282224791) (lf 12282224791)) (node (lf 35738221944865) (lf 8855301941074556616748) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589668572) (lf 126458199326806) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244331) (lf 6494001586253917896712) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 116560447045686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 1117010363385987158) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 101165002588180) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 1080949681536499740) (lf 1071984265669754916) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 8855419025868775440412) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51133264076869) (lf 123152416636986) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 138001461198870) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 9329000506) (lf 108863999901766) (lf 3288473609)) (node (lf 30239992635415) (lf 1008923970718318632) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 125357748158536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 138001058758704) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 7896161321232462676012) (lf 6644392003) (lf 6644392003)) (node (lf 13134604253569890156580) (lf 15301689444) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359035) (lf 8191237149027105013768) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 7896026204447548293148) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 8043744286519220420662) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8855464099248444571744) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 891813891356016662) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205152083120300038) (lf 119852807553035) (lf 104464745431078) (lf 9740205152083120300038)) (node (lf 792728653582860428) (lf 963864884028997672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 8412616123096857378880) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161204) (lf 1130514567479771162) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 981890277923356683) (lf 999910180702109770) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1080990361923141672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8855401035659521736776) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 16846225592) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 1080987063388209163) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 8486511174787770613804) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643239) (lf 8412697198885266473044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 855768600991186956) (lf 3211591) (lf 3211591))) (node (node (lf 11611185315) (lf 7379562406379015110684) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1116992771199942710) (lf 1695823) (lf 1695823)) (node (lf 131957436235982) (lf 16845881461) (lf 131957436235982) (lf 131957436235982)) (node (lf 3424633) (lf 7305676349792728727578) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 12752191520) (lf 1597573)) (node (lf 1035927981061849222) (lf 116558702215196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079625) (lf 14227767354) (lf 16175079625) (lf 16175079625)) (node (lf 9445818464107210014896) (lf 137998104789004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 891813893100847152) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 12885426216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 8043744292016778559552) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754267504860) (lf 1130511269615927332) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1220741) (lf 15301640203) (lf 1220741) (lf 1220741)) (node (lf 4094124077) (lf 94565114003500) (lf 4094124077) (lf 4094124077)) (node (lf 1004422578034032798) (lf 9150666034429723279432) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 1130534361910591562) (lf 3277089) (lf 3277089))) (node (node (lf 120956816408716) (lf 10469310492) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217785703672605851654) (lf 7822284278442500816950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 981902373625217110) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342681) (lf 127556100653068) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 828753601907441700) (lf 1409392645)) (node (lf 94569476931722) (lf 9150539909450900865052) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 1008923970718318650) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 1130496974890811412) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 100062672109579) (lf 108864403341382) (lf 1695889)) (node (lf 12282388643) (lf 15301640232) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145171) (lf 1008922874092453972) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 8265042159511796252716) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 123159932829786) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7305676339897124077576) (lf 3391789) (lf 3391789))) (node (node (lf 999903581552459926) (lf 8043555121041219354652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 125356540198966) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 8855446081551400173658) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424613) (lf 127556100718612) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 7305703377987562766374) (lf 73735)) (node (lf 90673421238057828838834188) (lf 9150593952646429409308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632852) (lf 1080989262411497530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 1130525562327777302) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 136348770959418) (lf 999910180299456586) (lf 1187981)) (node (lf 101717107957927) (lf 1026940568519524392) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 136352864600136) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1130514568956166192) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1008926172627337306) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 954857686116761644) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 131956831289446) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 1044943974328483848) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 864776894657544220) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 9150621011627589025888) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408241) (lf 127556100734998) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 126453166161960) (lf 8191246172719034187814) (lf 1138699)) (node (lf 1062946280693858444) (lf 94565113888808) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 117660629778496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 137999715434528) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 105560230330379) (lf 8191246189211708604484) (lf 14161207443)) (node (lf 16711622839) (lf 7084369473998944649260) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 981894677043822664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 138001998397510) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 125353654567012) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 9150566961834990714964) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 104463000141836) (lf 3162443) (lf 3162443))) (node (node (lf 15369347237) (lf 8043645193033766928412) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 954868679756480570) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 137997836353544) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539321) (lf 104465953931290) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 104463940124698) (lf 155653)) (node (lf 30239321546787) (lf 8855301932278463594524) (lf 30239321546787) (lf 30239321546787)) (node (lf 1827023) (lf 105560230330426) (lf 1827023) (lf 1827023)) (node (lf 1657386792662171696) (lf 138001058430984) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1155211) (lf 136348770959400) (lf 7305703380186586021930) (lf 1155211)) (node (lf 7449468971) (lf 1116992771199516712) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 12885770304) (lf 118211661586583) (lf 118211661586583)) (node (lf 958525) (lf 16845881376) (lf 958525) (lf 958525))) (node (node (lf 46731190509587) (lf 109960223342664) (lf 8191264204709729747014) (lf 46731190509587)) (node (lf 16711688377) (lf 8855256905078282829868) (lf 16711688377) (lf 16711688377)) (node (lf 6376087583) (lf 8855446071655795523656) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 16846225598) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521677) (lf 126453166194790) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026937276696404162) (lf 864791188308705334) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266394278) (lf 9150593983432754987092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 855777397084340236) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 774704900767711243) (lf 130854232637472) (lf 1335435)) (node (lf 26940786647049) (lf 126454307012636) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159128375440) (lf 15435874362) (lf 123159128375440) (lf 123159128375440)) (node (lf 974899) (lf 138001058463756) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 864791193341919286) (lf 104465416519728) (lf 385041)) (node (lf 132504104607889) (lf 1035933474257109032) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 8855401031261475225664) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018097) (lf 1130534359360454692) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408773) (lf 1138794) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372703) (lf 7822284272944942678060) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332555800609) (lf 126458065109076) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227943) (lf 7305577260705321746440) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 1026906483658653724) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 7822320307239519846454) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080992019110461640) (lf 8855446079352376918102) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539291) (lf 828747003763834900) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 1008892084880637963) (lf 855780697229885476) (lf 9463472261)) (node (lf 26941055131685) (lf 963856089278496796) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1026940568519524410) (lf 14430134467) (lf 14430134467)) (node (lf 991349) (lf 1130488178931875862) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 475147) (lf 130854635896942) (lf 1695903)) (node (lf 12416491669) (lf 981901273039798312) (lf 12416491669) (lf 12416491669)) (node (lf 122610379350219) (lf 1080969471202246720) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 1130512369530224682) (lf 3326211) (lf 3326211))) (node (node (lf 12416360585) (lf 1117009263874179083) (lf 12416360585) (lf 12416360585)) (node (lf 140750441873584) (lf 119858310889516) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007331) (lf 136354072559706) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 882806691161735176) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884652048) (lf 8855211860285916020764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 7896161326730020814902) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 9150612001129799385178) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 127553415413782) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 3892641803) (lf 891813892429758502) (lf 1237127)) (node (lf 95119232770189) (lf 1035913683316555804) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963908) (lf 136347495776314) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130743) (lf 1130494776270176282) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 12886007872) (lf 127558248497246) (lf 1543675923)) (node (lf 105015642841255) (lf 1026943867054456872) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 954873079279550536) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 16845881528) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 119856096428122) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 963864885371519020) (lf 15235375299) (lf 15235375299)) (node (lf 1044961022799544484) (lf 8043744303011894837332) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440961) (lf 1071984263790706696) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 981870486714007580) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 8855419040162426601526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 8855473108646722584676) (lf 7449960551) (lf 7449960551)) (node (lf 3391859) (lf 101165404782618) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 1044942876024799258) (lf 548883)) (node (lf 88859811084653856798556166) (lf 7896107269240841109532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 954873077803057210) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 137997836812296) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155085) (lf 900814492534374444) (lf 101166478983210) (lf 1155085)) (node (lf 35737416605737) (lf 119852807700520) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804116066455) (lf 8043735284817523802176) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 16846225440) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1220755) (lf 14228185172) (lf 1044957172628963398) (lf 1220755)) (node (lf 32439015923739) (lf 11543199788) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162959) (lf 8855464086054305038408) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375389) (lf 1130514570432561222) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 131950724382826) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276696404100) (lf 963870381587251254) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870067985174806694) (lf 1035944469642133588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 104465953816588) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 85765799510027) (lf 12751405088) (lf 1597603)) (node (lf 58827026571307) (lf 7896161312436369653788) (lf 58827026571307) (lf 58827026571307)) (node (lf 131956429357200) (lf 963886874261880890) (lf 131956429357200) (lf 131956429357200)) (node (lf 13651122103079349665842) (lf 1130525561656688652) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385055) (lf 12214951990) (lf 7453376415266868084784) (lf 385055)) (node (lf 131954281685136) (lf 13422362664) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526963769417) (lf 8486484164185122619456) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 138001058676774) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256777044239291965446) (lf 16644104312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935550622) (lf 8412580083304722071596) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401323098144) (lf 119861129461846) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522857) (lf 828752500516749320) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 6715389547731715719196) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 8412616117599299239990) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030211084363) (lf 1035945569153761366) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342687) (lf 104463537012756) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 1035913685262712860) (lf 127555698196516) (lf 10000375941)) (node (lf 24741897609229) (lf 8412697168098940895260) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 1117012562409111610) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 1130496975025029142) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 119856096297018) (lf 999906881764573252) (lf 2214731789)) (node (lf 11946721428) (lf 116555346772008) (lf 11946721428) (lf 11946721428)) (node (lf 9224371956933029675210) (lf 117661166649416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 138004279935018) (lf 3547567) (lf 3547567))) (node (node (lf 101165137297544) (lf 1008923973604081750) (lf 101165137297544) (lf 101165137297544)) (node (lf 5570601027) (lf 11543593004) (lf 5570601027) (lf 5570601027)) (node (lf 59930162274341) (lf 131956428636256) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 127555697967112) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 7379517370382741323804) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 954863183674900534) (lf 13490512009) (lf 13490512009)) (node (lf 16175177957) (lf 1117012562409242714) (lf 16175177957) (lf 16175177957)) (node (lf 3441003) (lf 1044928582104989718) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740061023700435124228) (lf 327691) (lf 127555698212902) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 94561892663336) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960574849172) (lf 7896107289032050409536) (lf 120960574849172) (lf 120960574849172)) (node (lf 1117028512710705334) (lf 138001461231642) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5570256915) (lf 954868683447631936) (lf 107764890927172) (lf 5570256915)) (node (lf 135802505322647) (lf 125351439925288) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 16845832280) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615114) (lf 1035951068926492768) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021443) (lf 8412697176895033917484) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 963886875604074580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 55528088969251) (lf 85769020981276) (lf 55528088969251) (lf 55528088969251)) (node (lf 119860593516682) (lf 1026920777712959542) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449927759) (lf 9150666050922397696102) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 891803990382395424) (lf 1138821)) (node (lf 127005875298467) (lf 900805694495195164) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101190345) (lf 1026930672914726970) (lf 15101190345) (lf 15101190345)) (node (lf 141303419314353) (lf 1130484879725854732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9887652997286160605194) (lf 11543863340) (lf 8781541985277836836906) (lf 9887652997286160605194)) (node (lf 62126769446953) (lf 7114014760) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 954868681233039424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105581) (lf 1130500274499485732) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 14630871130) (lf 130857453863000) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 1008900880973905964) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008928926708973726) (lf 9150620998433449492552) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 138002265997386) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 774704900767809564) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1080963973643714614) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 1117009263874359380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178841) (lf 127555697999884) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 999907975236206624) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 1035944469373550650) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 1130488178797658132) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 127555160703024) (lf 1187979)) (node (lf 1499315) (lf 14362001448) (lf 1499315) (lf 1499315)) (node (lf 52233044189211) (lf 8412724209487914467392) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 137999850078246) (lf 3187075) (lf 3187075))) (node (node (lf 14429708439) (lf 963886877818667092) (lf 14429708439) (lf 14429708439)) (node (lf 175926223011888) (lf 9150449846254446313516) (lf 175926223011888) (lf 175926223011888)) (node (lf 1859683) (lf 14362165334) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 828753600028393480) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 117659958689846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164705535475786) (lf 9150666042126304673878) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3514795) (lf 127555698065428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1080949679992307723) (lf 828755801064947750) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 9150566931048665137180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133264076821) (lf 1080987063388209210) (lf 51133264076821) (lf 51133264076821)) (node (lf 974951) (lf 1130511268676403222) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 131948912001035) (lf 999907981276201030) (lf 3288604689)) (node (lf 1396180759362289702) (lf 1026938369496236072) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956382669815962) (lf 126457259802696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 104465416757296) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 1117010364392734806) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277955) (lf 8043735273822407524396) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 131956697071716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 1044942874816839688) (lf 3391803) (lf 3391803))) (node (node (lf 3422904355) (lf 8043600157037493141532) (lf 3422904355) (lf 3422904355)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929895) (lf 9150612004428334268512) (lf 62129856929895) (lf 62129856929895)) (node (lf 3285391) (lf 127555698081814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 123151745089547) (lf 1071961176059789350) (lf 13490004101)) (node (lf 1062946280693907620) (lf 981879282806915112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 8855337980866691924032) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 1130525562596212762) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 981890281211904064) (lf 15570813016) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 131948912394280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 9150548940839411433544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 130854232694894) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 1117015860944044043) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1008900881645305900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 8486484175180238897236) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 7453178237092054122508) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565667) (lf 105563585773596) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 9150666024534118629430) (lf 5302214727) (lf 5302214727)) (node (lf 16108085478) (lf 1130480481410842632) (lf 16108085478) (lf 16108085478)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 85771235328007) (lf 108863999754272) (lf 1204359)) (node (lf 126456052375686) (lf 117658213859356) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101141137) (lf 14362001466) (lf 15101141137) (lf 15101141137)) (node (lf 958563) (lf 1130493675819008012) (lf 958563) (lf 958563))) (node (node (lf 702640716170477700) (lf 1080958477897957420) (lf 101166881636400) (lf 702640716170477700)) (node (lf 91882494649641645491159056) (lf 954868679756480552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 8265105220901695832128) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640652382) (lf 1130512369127571492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408773) (lf 15301959780) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 1080958476085575724) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 117661971955796) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 138004280361054) (lf 3293473) (lf 3293473))) (node (node (lf 990878240020267148) (lf 954848888546983964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 8043645207327418089526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388489) (lf 9150566962934502342742) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359067) (lf 7305793435686459179020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 963856091224653852) (lf 7305658340891777351716) (lf 2483134469)) (node (lf 11544125578) (lf 8043744272225569259548) (lf 11544125578) (lf 11544125578)) (node (lf 14698586323) (lf 1026938369496236090) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138001461182484) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 100064887128118) (lf 111063426596938) (lf 1302667)) (node (lf 12282388627) (lf 868392) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 1026926275271098432) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3252619) (lf 1130500274902138922) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 116555346771979) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115624272048) (lf 900814490588217388) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 125358956118106) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 828759097586614280) (lf 3457325) (lf 3457325))) (node (node (lf 35736342749213) (lf 8264916049926136627228) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 126456051843126) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164155175485482) (lf 9150593986731289870426) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457381) (lf 127553281654804) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 792724799788285990) (lf 188423)) (node (lf 90673421238059478307602444) (lf 8486529180390187106332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726246480931749908) (lf 1117018059967332410) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 138004279771158) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 900825483422728199) (lf 127556906319946) (lf 11879456905)) (node (lf 105015777091751) (lf 1035947767908483112) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869853) (lf 7896161336625625464904) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1130525564072607792) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 1035947770123173978) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 8855392013067104190508) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 136354877866086) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 8781541966586139164680) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 900805692213379100) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 1080987063388291168) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 8191246163922941165590) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 9329000488) (lf 8781541983078813581350) (lf 106507)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 119859653066816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477880) (lf 137999849668640) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 1080969471201902603) (lf 1044943978355015748) (lf 12013756563)) (node (lf 12953526455) (lf 100067101294636) (lf 12953526455) (lf 12953526455)) (node (lf 6510338127) (lf 8855419050058031251528) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 111063426048074) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025429) (lf 1080989262411497483) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377215173) (lf 1035922479409578028) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 8412724220483030745172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 1044925282898968588) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 8265006121918684200988) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 963875879145439290) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 1130493675550572552) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 882806692369694746) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 999903581216423962) (lf 286725)) (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 1958095) (lf 1080969471201902650) (lf 1958095) (lf 1958095)) (node (lf 202317723697200) (lf 138001461084168) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 1269899) (lf 819749693805658123) (lf 1044931881982099498) (lf 1269899)) (node (lf 7449468967) (lf 105557411708968) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 131954281152576) (lf 135804653068487) (lf 135804653068487)) (node (lf 893021) (lf 138001997414432) (lf 893021) (lf 893021))) (node (node (lf 46731190509573) (lf 109960491778120) (lf 8781560015069509140550) (lf 46731190509573)) (node (lf 2039993) (lf 9150404810258172526636) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 9150593976835685220424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 130854635348078) (lf 3195163) (lf 3195163))) (node (node (lf 33537050976269) (lf 1080990363735162982) (lf 33537050976269) (lf 33537050976269)) (node (lf 954873085387358340) (lf 900819985864540214) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8781695141208057757862) (lf 1026937270387376212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 7453250294686092181516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 107764890763296) (lf 1597579)) (node (lf 1333091880732508196) (lf 10469851164) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 131955221397648) (lf 868410) (lf 131955221397648) (lf 131955221397648)) (node (lf 811091) (lf 138001461116940) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 900819990092513334) (lf 1071961176730878000) (lf 647185)) (node (lf 105564995944592) (lf 105560230330408) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 9150548936441364922432) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 1130496976098770982) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 7896071249239915102252) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348696) (lf 14227947604) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 828747002958528520) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 1035913683047612444) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 7896107283534492270646) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 9150593984532266614870) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211615) (lf 855768601528057876) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 1008892087766876188) (lf 7305703376888051138596) (lf 10000343173)) (node (lf 33538393350187) (lf 8855401011470265925660) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 1035947767908483130) (lf 14430134419) (lf 14430134419)) (node (lf 958565) (lf 137998775877654) (lf 958565) (lf 958565))) (node (node (lf 927828394321723526) (lf 1138746) (lf 891820490707484740) (lf 927828394321723526)) (node (lf 12349489316) (lf 1008922871206674472) (lf 12349489316) (lf 12349489316)) (node (lf 122610379350171) (lf 1116998268758081600) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 1130514568553513002) (lf 3449251) (lf 3449251))) (node (node (lf 101165137297544) (lf 1117009265149542484) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 123156845821996) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 125359358771296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260721) (lf 891813890416492552) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820304) (lf 9150359765465805717532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128106595147973) (lf 8043735279319965663286) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194661) (lf 1035947768177016922) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 6494001593950499291158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 105562444922920) (lf 909828290939273254) (lf 1368199)) (node (lf 130303739125925) (lf 8855473069064303984668) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960574963860) (lf 1117024657037197370) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781975) (lf 1130496975293464602) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 12885426187) (lf 1071978769453793374) (lf 1812111379)) (node (lf 105015642841239) (lf 1035951066443415592) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 8855392028460266979400) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 138001998348358) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 1080983766665396314) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 8855401020266358947884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 8265105231896812109908) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473729) (lf 828743704692031500) (lf 3473729) (lf 3473729))) (node (node (lf 15235113123) (lf 1008892084880883740) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 8486511180285328752694) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 1117018059967381604) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424627) (lf 104463939665946) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 7453376403172240179226) (lf 548899)) (node (lf 88859811120682653817520134) (lf 8043681221830785957916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972615) (lf 963880277192015930) (lf 14966972615) (lf 14966972615)) (node (lf 16175177961) (lf 1130525561388253192) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 999900283755282474) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 123151745237032) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951430) (lf 8265096213702441074752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 138004682096672) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 14362402902) (lf 8781650087062056714310) (lf 14295408787)) (node (lf 1414163272303001642) (lf 954857684640153644) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123710025162911) (lf 9150611991234194735176) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473693) (lf 1130525565549002822) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663780156267462668) (lf 136348770959466) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 981884780365168694) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 8855473099850629562452) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359063) (lf 891813890684928012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298443) (lf 130854635290656) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 8043735265026314502172) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 981901273039798330) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 138004279689228) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 954863185889493046) (lf 891809489148756016) (lf 647199)) (node (lf 1466419) (lf 109958276907048) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565960) (lf 981890278997311552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248821441) (lf 138001461329958) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284126) (lf 8486367059599694495788) (lf 12819284126) (lf 12819284126)) (node (lf 15101321437) (lf 123159664394326) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 7305649318299359805448) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 774704901707366428) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 8855337975369133785142) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030211084331) (lf 9150621006130030886998) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408225) (lf 828753600833699860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 882809991575666724) (lf 11074117765)) (node (lf 26941055082509) (lf 8486484144393913319452) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1026943867054456890) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1130500273559961622) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 125351036928011) (lf 127556503666756) (lf 3288473613)) (node (lf 12349374612) (lf 1117009263874179112) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675162) (lf 119860189937736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 1130534359763107882) (lf 3383707) (lf 3383707))) (node (node (lf 12349259912) (lf 1035945571368353878) (lf 12349259912) (lf 12349259912)) (node (lf 5033746499) (lf 131952938975276) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 136354475212896) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424567) (lf 127556100620296) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 8855392018564662329398) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177901) (lf 9150666044325327929434) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 828759098526138390) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 116553870016523) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8043681241621995257920) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1130511268944838682) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 963875882433953856) (lf 999907981678854214) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1117018059967332392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 8412679177889687191624) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 138003608961118) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 123152416636939) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 981879283881033772) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 8855401042256591503444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 6272586616372495335436) (lf 3195205) (lf 3195205))) (node (node (lf 55528357437477) (lf 1080949679992553500) (lf 55528357437477) (lf 55528357437477)) (node (lf 119860392116362) (lf 8855464076158700388406) (lf 119860392116362) (lf 119860392116362)) (node (lf 110620845065368920025317422) (lf 1117024657037197418) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375481) (lf 828755800259641370) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 91265370996768) (lf 1204357)) (node (lf 100066766635142) (lf 8855337961075482624028) (lf 100066766635142) (lf 100066766635142)) (node (lf 16174932169) (lf 1080973869248479290) (lf 16174932169) (lf 16174932169)) (node (lf 16175145137) (lf 1130485979237498892) (lf 16175145137) (lf 16175145137))) (node (node (lf 95118293082253) (lf 963864884028997643) (lf 1044957170749915178) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 131948912001064) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568553853078) (lf 8855392024062220468288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105565) (lf 138001058660388) (lf 2105565) (lf 2105565))) (node (node (lf 1286293) (lf 15033491552) (lf 1071984269562069086) (lf 1286293)) (node (lf 1414162721943142426) (lf 1026915279751823404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 1080973869248757832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 1130525565817438282) (lf 3211553) (lf 3211553))) (node (node (lf 86321998758028) (lf 85765799608348) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687883331) (lf 1116992771199549494) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404873) (lf 9150666041026793046100) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227993) (lf 909831587729326092) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 15569977376) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1080980466318344250) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 137998641659924) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1071984266475061296) (lf 1187975)) (node (lf 1466531) (lf 14630469672) (lf 1466531) (lf 1466531)) (node (lf 51133398278171) (lf 8486511185782886891584) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 1130525563401519142) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 981901276059746388) (lf 14429905047) (lf 14429905047)) (node (lf 175926223011872) (lf 109962706092076) (lf 175926223011872) (lf 175926223011872)) (node (lf 6913040483) (lf 131955757547606) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 7822194192156302082076) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 119858981978166) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13355938164705535475754) (lf 8412724223781565628506) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375461) (lf 882809990501924884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1080949681804935196) (lf 1044928583178731558) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 8412724189696705167388) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933972254741) (lf 1117015860944044090) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 1130512368188047382) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 131950724382778) (lf 127556637884486) (lf 9731940489)) (node (lf 1396180759362289686) (lf 1117010363385823272) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1810525) (lf 13422641224) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 138001461411888) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 1117010364661170262) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 8265096202707324796972) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 136354743648356) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440955) (lf 7453376393276635529224) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 8486466144289054965814) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 1035951066711900256) (lf 7584211051) (lf 7584211051)) (node (lf 3342703) (lf 1071957876451164182) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490069641) (lf 125351036780555) (lf 7305793449980110340134) (lf 13490069641)) (node (lf 1062946280693907596) (lf 1008900880973791272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470487) (lf 9150485886046581620800) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307144792) (lf 138004279803930) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403111059) (lf 1008911876090232843) (lf 1071978769856446558) (lf 10403111059)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 6510338139) (lf 8265123239698251857992) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 138004682702958) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 1117015862219309152) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 8855446056262632734764) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 981901274113589332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 693631314334793740) (lf 3260743) (lf 3260743))) (node (node (lf 15369281699) (lf 7822284264148849655836) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 900825483422728250) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235982) (lf 1130485978969063432) (lf 131957436235982) (lf 131957436235982)) (node (lf 3473785) (lf 765696604954247194) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 9329000455) (lf 12348751904) (lf 1335431)) (node (lf 26940786663461) (lf 119857237147676) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174882961) (lf 14630469690) (lf 16174882961) (lf 16174882961)) (node (lf 958547) (lf 1130494775330652172) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 1116987273641295883) (lf 999900284157935664) (lf 774698310208405636)) (node (lf 106114751766673) (lf 963875879145439272) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 8412679173491640680512) (lf 66526426882133) (lf 66526426882133)) (node (lf 25636552814) (lf 1130514568150859812) (lf 25636552814) (lf 25636552814))) (node (node (lf 1745045) (lf 15436144742) (lf 1745045) (lf 1745045)) (node (lf 4362575917) (lf 1116987273641410604) (lf 4362575917) (lf 4362575917)) (node (lf 53332690051161) (lf 119860995244116) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178789) (lf 1130534363252768862) (lf 3178789) (lf 3178789))) (node (node (lf 120956816359564) (lf 963856087935942684) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 864791191127326774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 8412724221582542372950) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 1044942875085275148) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 963856087935844363) (lf 1044926384021225508) (lf 4630618117)) (node (lf 94569476931722) (lf 8265105201110486532124) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 117654858416186) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1130512368053829652) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1080963975456096310) (lf 12752191576) (lf 1695883)) (node (lf 12416606373) (lf 16107044904) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287955624935450) (lf 8855464081656258527296) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260675) (lf 138001058709546) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 116557561544788) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231119024) (lf 9150485875051465343020) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 126458467762266) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7305703361494888349704) (lf 3506477) (lf 3506477))) (node (node (lf 35736342732817) (lf 8412490002516081475612) (lf 35736342732817) (lf 35736342732817)) (node (lf 40136939708425) (lf 12214681654) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8486529214475047567450) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 6272586621870053474326) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 1044931881713664038) (lf 319495)) (node (lf 97318390292645) (lf 1026906484061798428) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 126450951569466) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 1130534358420930582) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 900825483422728203) (lf 122058139484248) (lf 1187977)) (node (lf 105015777091735) (lf 119853881704488) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 8043735289215570313288) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 138004279984176) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 1035947770391609434) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 9150539918246993887276) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 16107044970) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 999873890375893000) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 10469457948) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 8412697182392592056374) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856897103) (lf 1117015860944126048) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457393) (lf 1044946174291296278) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 131950724382760) (lf 8781650069469870669862) (lf 221195)) (node (lf 3288719399) (lf 100059450884136) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 123158187999296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708339384) (lf 138000118136864) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161240211) (lf 1116998268757737483) (lf 8781541999571487998020) (lf 14161240211)) (node (lf 136902151184567) (lf 8043600165833586163756) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338079) (lf 9150566955237920948296) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 138002266832970) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 1080989264223535204) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 8855473077860397006892) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 8486511196778003169364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 828753600296828940) (lf 3244363) (lf 3244363))) (node (node (lf 15369281669) (lf 8412580074508629049372) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 981890277923356730) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 1130494775062216712) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 909828290133966874) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 127556100767770) (lf 548869)) (node (lf 56628540153895) (lf 109961632350236) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 1116998268757737530) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1130512367248523272) (lf 16175194345) (lf 16175194345))) (node (node (lf 1400971) (lf 94561892663307) (lf 104465954062378) (lf 1400971)) (node (lf 1450033) (lf 475176) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 136352327729216) (lf 122609976533143) (lf 122609976533143)) (node (lf 892989) (lf 138002265882656) (lf 892989) (lf 892989))) (node (node (lf 1243008891726479364) (lf 1080973870792310856) (lf 999907975236354118) (lf 1243008891726479364)) (node (lf 16711688377) (lf 864785690750566444) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 8486529204579442917448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 138004682752110) (lf 3244315) (lf 3244315))) (node (node (lf 85835946946058649289785356) (lf 1117019160485757030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 12214288438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 8855464092651374805076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 1044928581433901068) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 819740897712504843) (lf 108864402407456) (lf 1335443)) (node (lf 1333091880732491784) (lf 131951865233436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 131956429406352) (lf 16107044922) (lf 131956429406352) (lf 131956429406352)) (node (lf 811059) (lf 1130512367516958732) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 12214919222) (lf 7305793455477668479024) (lf 385035)) (node (lf 131954281685164) (lf 1080969471201902632) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769429) (lf 8265123235300205346880) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 1130500274633703462) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 16107044875) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886466742) (lf 8043645201829859950636) (lf 12886466742) (lf 12886466742)) (node (lf 12986944728738600517664) (lf 131955623329876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309863) (lf 7305604282303086018568) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1080949679992406044) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 8043681236124437119030) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465800) (lf 1026938369899003990) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277151) (lf 693635712381304852) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 1044931881579446308) (lf 11074084997)) (node (lf 26941055131661) (lf 9150548916650155622428) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 119853881704506) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1130493676490096662) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 116557561364538) (lf 909834889216999492) (lf 1187857)) (node (lf 12349489300) (lf 1026937269984591912) (lf 12349489300) (lf 12349489300)) (node (lf 122610245066907) (lf 9150666030031676768320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 138000118513706) (lf 3482023) (lf 3482023))) (node (node (lf 10067542152) (lf 981902375571374166) (lf 10067542152) (lf 10067542152)) (node (lf 4765294659) (lf 125355869110316) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 126458870415456) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 101164197281800) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516225552) (lf 819740897981153308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 8265096208204882935862) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 8855473103149164445786) (lf 7584194605) (lf 7584194605)) (node (lf 3359083) (lf 828753600967917590) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 109960223064104) (lf 101166210547750) (lf 1630343)) (node (lf 130303739125901) (lf 1080949679992946716) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112082825364) (lf 109964048269376) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 1130500273828397082) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 12886040640) (lf 130857454469230) (lf 1812127763)) (node (lf 105015642742935) (lf 1117015860944044072) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 9150539933640156676168) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 138002266783818) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 1117012562409111563) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 8412679184486756958292) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3506497) (lf 855765302456254476) (lf 3506497) (lf 3506497))) (node (node (lf 8338730055520019054755) (lf 1026906483658801180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 8855446061760190873654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 9150666049822886068324) (lf 7449960527) (lf 7449960527)) (node (lf 3473779) (lf 891797393312579610) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 792724797103849504) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8265042150715703230492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714439) (lf 981894675969933370) (lf 16040714439) (lf 16040714439)) (node (lf 16175177905) (lf 138004279656456) (lf 16175177905) (lf 16175177905))) (node (node (lf 9887580933094851559428) (lf 11543085063) (lf 127555698245674) (lf 9887580933094851559428)) (node (lf 62126769446957) (lf 125351036928040) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917328870719638) (lf 8412670166292385923136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056429) (lf 1130494776941264932) (lf 2056429) (lf 2056429))) (node (node (lf 10537312403) (lf 14362001419) (lf 127556905533514) (lf 10537312403)) (node (lf 1414163272303001626) (lf 963864884029112364) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1008928926708973774) (lf 1035937872572366920) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 138004280164422) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1117024658043895920) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1026920777309962294) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 9150621005030519259220) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424599) (lf 909828289194442764) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 864776899690758172) (lf 891820483057057824) (lf 1089541)) (node (lf 58827831861283) (lf 8265096193911231774748) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 1008922871206674490) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1130534357749841932) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 963870381587218443) (lf 8191246178216592326704) (lf 647215)) (node (lf 3959873587) (lf 1117002666804314152) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498056) (lf 8855419045659984740416) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1157561459784024256) (lf 1130512369261789222) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14429642899) (lf 16644137080) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 864785693569187884) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 125358687682646) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 1044925282630533128) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930565173291) (lf 1080981565830152278) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440993) (lf 104465953882132) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 85771235967004) (lf 8781541981979301953572) (lf 13221601413)) (node (lf 59926672416781) (lf 981870487788011548) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 1035951066443415610) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 138001058545686) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 7114014731) (lf 909835988728627270) (lf 2214731785)) (node (lf 1499191) (lf 981902372551442472) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 123158724870216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 101166881873968) (lf 3178761) (lf 3178761))) (node (node (lf 12349243528) (lf 117657073172566) (lf 12349243528) (lf 12349243528)) (node (lf 5570650179) (lf 136350985551916) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418382426148) (lf 126459138850916) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522871) (lf 7305793433487435923464) (lf 3522871) (lf 3522871))) (node (node (lf 3422855203) (lf 7822239228152575868956) (lf 3422855203) (lf 3422855203)) (node (lf 15638012101) (lf 9150539923744552026166) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 1026943867457142880) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 104465953898518) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760605864921497911300) (lf 117656804573224) (lf 891817190964641830) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 11543085096) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 8265042170506912530496) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 1130512368456482842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 963875879145439243) (lf 127556637933638) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 126450951569448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 963880278534307912) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 15570763893) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 123154631311456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021381) (lf 8855419034664868462636) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400238163494748198) (lf 9150548947436481200212) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 828747003226963980) (lf 3162439) (lf 3162439))) (node (node (lf 10773096719422698307588) (lf 1116978477548388380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982089117834) (lf 9150611981338590085174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 137998776573974) (lf 132507192058063) (lf 132507192058063)) (node (lf 3408249) (lf 855777398023864346) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 891809487940616224) (lf 1335429)) (node (lf 126455045701766) (lf 9150485866255372320796) (lf 126455045701766) (lf 126455045701766)) (node (lf 16175079631) (lf 1117002666804314170) (lf 16175079631) (lf 16175079631)) (node (lf 17248952497) (lf 1130488178260787212) (lf 17248952497) (lf 17248952497))) (node (node (lf 95118293049477) (lf 981879282806915083) (lf 104465954111536) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 136347495383080) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 9150539929242110165056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 138001461313572) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 15033524320) (lf 14295474325) (lf 14295474325)) (node (lf 4362575931) (lf 1035922479140782124) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926440472734) (lf 1117002666804592712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 138004280197194) (lf 3244321) (lf 3244321))) (node (node (lf 120956816408724) (lf 864776894657396764) (lf 120956816408724) (lf 120956816408724)) (node (lf 98530627489893313900199942) (lf 105565330604086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 8412697199984778100822) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277145) (lf 104463000600588) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8855392004271011168284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102157552558725185994768402) (lf 1117009263874179130) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 1026920777309929483) (lf 107764891713604) (lf 1302673)) (node (lf 1466515) (lf 15033172008) (lf 1466515) (lf 1466515)) (node (lf 52232909905947) (lf 1008911876761583680) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 138004279902246) (lf 3219847) (lf 3219847))) (node (node (lf 118208171532435) (lf 981901276328181844) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187618913386528) (lf 7822320301741961707564) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181475939) (lf 136353804124246) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 1044926382142177288) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 7895981168451274506268) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 123157516910646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355938164705535279146) (lf 1008926170412744794) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391845) (lf 909831588266197012) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548142599) (lf 828759099599880230) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 1008892085552283676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 125351439925306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974903) (lf 1130514567211335702) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 136347495383051) (lf 1071965575314260038) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1008926169741606952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 131954818023496) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 1130512369932877872) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 1008926169741606923) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 15435907174) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 8191246156226359771144) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 8486322014807327686684) (lf 11476967587) (lf 11476967587)) (node (lf 1044945627757707400) (lf 963870382929657910) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856929871) (lf 8855473106447699329120) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375473) (lf 882809990636142614) (lf 3375473) (lf 3375473)))) (node (node (node (lf 900799099506311300) (lf 125353654517800) (lf 7453376409769309945894) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 1035922479140667432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 116561118134336) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200477928) (lf 1130534358689366042) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 7453376426261984362564) (lf 12013723795)) (node (lf 1515703) (lf 819749694074175532) (lf 1515703) (lf 1515703)) (node (lf 6510338135) (lf 8412697192288196706376) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 138001864179780) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521691) (lf 125351439925259) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571876035) (lf 9150593961442522431532) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 8855419056655101018196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 101164465258508) (lf 3342663) (lf 3342663))) (node (node (lf 11611185285) (lf 7896071240443822080028) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 12885426234) (lf 7449731147) (lf 7449731147)) (node (lf 16108085454) (lf 1130488177992351752) (lf 16108085454) (lf 16108085454)) (node (lf 3506553) (lf 1044928582373425178) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 85770966990876) (lf 122058139484192) (lf 1597575)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079569) (lf 15033172026) (lf 16175079569) (lf 16175079569)) (node (lf 974947) (lf 1130496974353940492) (lf 974947) (lf 974947))) (node (node (lf 774704907479523466) (lf 1116987274916986924) (lf 127555698294832) (lf 774704907479523466)) (node (lf 132504104607917) (lf 981890277923356712) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 8486466149786613104704) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636552798) (lf 1130525563267301412) (lf 25636552798) (lf 25636552798))) (node (node (lf 10537312389) (lf 15435874315) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 7379562415175108132908) (lf 4362575901) (lf 4362575901)) (node (lf 53332690051105) (lf 123159530176596) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162407) (lf 138004683096174) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 981870486713860124) (lf 1302559) (lf 1302559)) (node (lf 113812943986883) (lf 9150449851752004452406) (lf 113812943986883) (lf 113812943986883)) (node (lf 136905372803273) (lf 8486511197877514797142) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440987) (lf 7453376395475658784780) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 981870486713761803) (lf 1044928583044513828) (lf 4630683653)) (node (lf 11476942986) (lf 8412679153700431380508) (lf 11476942986) (lf 11476942986)) (node (lf 14295916691) (lf 1080981565829988410) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130514567077117972) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 105557411708939) (lf 122058542874718) (lf 1302663)) (node (lf 12416606357) (lf 16643981352) (lf 12416606357) (lf 12416606357)) (node (lf 12765561280206010400794) (lf 9150611986836148224064) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 138001461362730) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 1080980468130512980) (lf 12416376981) (lf 12416376981)) (node (lf 140750441922744) (lf 116559775957036) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789603) (lf 14630600794) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 1044931879700398088) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 8486276978811053899804) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 131953610063926) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194667) (lf 1026940568922259546) (lf 7584194667) (lf 7584194667)) (node (lf 3539301) (lf 1044919786011836438) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 94560953106439) (lf 104465954029606) (lf 581639)) (node (lf 97318390292621) (lf 8855464061865049227292) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1080990361923141690) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 137999044313114) (lf 16712130791) (lf 16712130791))) (node (node (lf 1450129) (lf 900825487919087680) (lf 15570763864) (lf 1450129)) (node (lf 101717107859607) (lf 1080983764853276712) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 8265096218100487585864) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1130534360165761072) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 119853881704455) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 8043744281021662281772) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 16643981418) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375425) (lf 127552476348424) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 954848888547131420) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094792527882) (lf 8486484158687564480566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856897071) (lf 9150666047623862812768) (lf 62129856897071) (lf 62129856897071)) (node (lf 3482023) (lf 127553415872534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 136348502523944) (lf 1071984265803972646) (lf 352267)) (node (lf 7449485359) (lf 1026920777309929512) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 125357211287616) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754200363192) (lf 138000520839200) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 999906875724726340) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8264961094718503436332) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 8412724213885960978504) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 16845881432) (lf 3293463) (lf 3293463))) (node (node (lf 33537319477269) (lf 1117018060974129252) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907571875973) (lf 1116987273641803820) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 1008922871877861460) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 7305658327697637818380) (lf 3293515) (lf 3293515))) (node (node (lf 1026915284114751620) (lf 8486367050803601473564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695947) (lf 1008911876090232890) (lf 1695947) (lf 1695947)) (node (lf 62129856946225) (lf 1130496974085505032) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375485) (lf 127555698114586) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p34985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82a928c083249f1a041f5524d8d1a18e431682f106860c9a925c34d249311dc1ce52438d02490a923d1bb248b009c11f5243890e1462914c68107ee0fec76c91751dad48862d8834d09720f8a8edc08523b51d1e3a3920b23ca3bd491092291d7948b607080e71e123992914cef50e8e4884346807f24520d0c1938329059e0b9c0cf81b7035e48b235fc0e70d7d2a56579822d152949060358003024d48f60239154a4533bd43a392211da1489e044922587fe0312910d20b23ca0194348868105b60cb410a80bb0186067c0db81af005607240ea819907de48849128e7f1cce38847498ebb1db63b640ba84b9049626e2912c05b246a489491492270486091c70d522984fe3a1c7148e711e2a034c0ba83fd23e5489634881990d02387c7488e651cfa3b14764824d02ea12e44dc5221836602ec8f292251c951d1e032922103aa48a477a868d0e8e067c0db81b3035e0d0c19382cf24791afe35f80b0a47f1fac37d523d8106487c91a922d1da12a9e55285d5154d48b613f8e4f1d0239a402d80e701a6049c916923b8df648e63f586e88d7f1afc37547478d1a46fa360c6c10e8d48de2d88e56a46b01f403f8e64a46739940d38e4aa4471fec37b5221a442019431c9223042947ce02d91f2a46301ac8e9c0b123a61b3a917c477025948b67278eed00b60ff4058522b80ca48a616d82148e131f4c3845227850601fc34083f70b622db4119872f0d6e1b9c05880d31cbe12e47445225804e3c240158681018606dc0d983ef1c9a391c7218e571cb2090c2d884b916d9488631c922124470b6c1624e999d3237ec1de8e9a94ef29e42f18a76a443005c3478083243e09cc8e4809ca43f077411f521d87860e1a90dc32f0381486619c921785b60c9a35fc6bf0dfa049a90ac27d00ba02c48ec86e9065e1aec1938723059e0822909c32f059e0c9a908c1a7024d45b614a916d0411483e3fe8704a41b039c25c8160a4171a3c13a82792413021c0eb823ea40f1fec3b752058ffa1b9a901c71303854786073805b23c1480606991fea3831a348e051ff838202c48e98712a3fb1a048fdc08502d547e631c862d00c6019417891caa3ef02dc15251f58d661b3c03551f381ce02c48f0c6e50dce1ba435986b70d761c4c38286fb0386058427981289e1306bc8dd43918442034c8f0805d03821c4c38b86b30d761b9438f86d30162082c038806b0ad20e4401b8f110a263c228f8c7d30e4947be093806b23db1bdc3fd86cea3d70c0419351e98e2a1bce3fe86f29deb47a41808ef4a3d30c9c17b8ef4a3cf203c3f051e5810e08ea3e4c8030f91478e39380b10d821bb28edc68123b547860cf86810342068c73b8e5d23bf02148ed51dd83a208228edc0f502dd476614a91d7816247563a091d38ff61b928e8c04b0131473e34083f907ea473678891751e31472e05f832ca39302dc19651c780ca47160ea8214a38701940ea82168fbb205430186c78d8e1f728e0c0db237f0d0c19451318c961a74898866ea36f019c1a991b6a37b01248a451bb8d0246e6042816ea267192c89951b78c6e18b41d883b3081a12423a7c0c306511b2e255918083c31b2c3a741df83be078432051b58b2e19da364c6c90fed46ce3af8334a36304d417851af82b206228d6c64b0d3d46368c687508d8b1fc43628763066546ae15982c6a257198c89542fd8cc61a9c17e867aa3171a8c8c551a9826a124a8d3c1d900591b36366875ea34b195c34f51a38ebe1d264078748a3430c14163519f822e065a8cec439233713b408b8464a3330c048cbc11d058d465633086a723270c0c33d47e58fca18aa3c3c7f30f0d4646163805103fd463e3d087b30eb11e6e407879aa31b203c3f6518b8b2619da8c4c59f0ced461e362874d05a91e36407878ca30b0a8c06251838d4a19da3ebc69b0c02203440787d6a30319bc3d7c52508571fc43f987ae8843108405c842aa2ff157c8bec69708c545ee32b82d2a2f3191c24d842f08ad45de00a8029070908e604381d7047145d6044840706b60fba8b9c6a50cfd45c635286a90b5145be14b916d8e3e1fec3a0516b816e02e428a516980ce0ec433283aea2cf1f4c37e5165817a030401651638c8a15548b0c68b0f721fcc40241d983b2076c320448f8cca123c03384070761457e0338407075d457620880c4a2b718bc31d8490a2b31a9c33f51578cbe19f28aac06107aa01da8a9c4030851454603080db00ed0f4e03083d300ed453e08581f1005930f631684911879125624a8631091d14be297852d0d31453670484b91c19452e044835507cd144e200806707860d4c1d8450f8a26030c287514980c203741e88076a28f100c28a43e787fe0f9a8a2c68b066620044018760a28707f40fa802ca283203c3ff513f8c8619c42a7913d8fde1ede40187b6a27718fc31881ad035e0bba89cc4d7097544de209841b018944d6321864b0b161744899c6710d3a44c63f6912f901e2032896c6a522570bfc33d512981fa05a26c0d1291b0212746d151298942129c6b646738c8619443395127a24e0c5c18f89eca24f280c18d8c04a24b0c7c1908b30a247280c18e89c2a24310f421f802ca23f0abc18b830ca23b447425084a318dd447663584ab1935446e88d8ba509562f4a88dc4a109462ea288ccca51972127c63a5117840e0892337c6430cdd) (ReplayFast.packedGroup 6 0x3aee3d487349d273a4c9048ebaa6130b74406425d83ae0972983c3ef1db11dde3ae8776a60b035c9818ea505063ab475c83390c120aaa981c08304be08ea980c6090bed49ae93580b0a5ff1b9c058529f8d024a7c093808501c205b297ec087243d4bee0b8817524ea388a12ec08704ba08f297cd29703814bde0ea922aa5eb0164064808d00da4bce94a86dea5e3039c09344f389ae10d427984baa5df06bc19452eda59a089439487f4a59b190c96652e98bde18d431692e882d702143488681054a02dc06b816b237603bc0ce52eb863a0a2c19b52e988021602973c31706654b96347823f04ed4b8e0e992d900d20bdc8ed86390c5a051495082eea5c320443a9c8030ea54b7e02c80cf03460704093923f0e2d104e340850f08261462969c6910c5a1a3431b92d28dc71cd43d486e2a5bb398496dc0d704d20a9296cc1d305ee39a293ac08301ae09a493a52d78fe21d8a96ac1e9059537c63388ca18d161fbc40188008e531f7c3944c63802a010c0ce816c987b1a3434885310c5a18dc2488e491cf63ad475984710a4236825cec13f067d22e630585f68d931b243c547518856149a0e9c1d30ea1203619c832683a71a040e98c470c6e47ac9638df1024a0c1463192cd0fda203c40691ad09e213fc61e41d383a6328445c8b9ca59b192c3384ca183a622e41938ee3258e04946f88657060a331465084f1235a4b344064ca18d0232b431686371e0213fc2488ca0a55f18e495752d38a4211c427884910a623682967ce371d4d4b2e18082c4a57b20443cec8030f392fc61e4842491730c043a8c639257a3b8a0e9c32f062e0c9c9638df1024a3b8c0e982af061e1d443ad880f0ed61fb440c88b9060a2fc26e5c29306652fc68d286811b9618b431b84f109fe12446d848b98ca219c20e9c68117c222e455d832f064e4b1c09283170c5a18dc9658bf1259e0c3c18881d305624b4c3b4876b103246b427884ff09222f5a969c05b06660cd41458289034608cc09392d1a47e1cc2967c64b065e0c9c6f88751259b203c3f68670a5970cbc19383051dc546ce53b8751101e46ca3f8c7f30fe14b2637680b0a58f39ac962d1db1ca14b0e08082c6a583476c73447918f221ecc40b478590061e1295fc115058d4af616392a11cd14aee1f78efca57308fc75f46cd86661b343a852b78caa13dc34f52b5a5163bf2959cefd07ee3c1a958c08504754ab60d7832ca3b706b48ed51c1810a1a048e052a9810a1a0401880331c4a38ec8e0c0ef031e05b253bc2af061d29c620286070bed2186407880d2359217e8f282870d0218e431a862d23d629c477a874704fe47045358a7314f2218442f8a770baa179c2c1858b22ea4aa495692ab255f4a8416352ad82b64a1c8eb52ab9cca16c473852a98c7246fc91e82c4a3830a1c538874723d63aac10e82211d2a380c778923d237f02dc8e04a71a3d60a1c3468a71237d45368a68df6a54f056c2818e7294e347ac8f282870d0218b434686370186067c0d781b3036e17ec91a8343249a15f41938497059e4a9c7728eed255229cc27f8a70a5530fe414482911c9e39a423b80e725254a9e3408b27164a13fc77652a5880a0312917c27b04fa3a92916c05b1d923b0c91681ab245d3abe1fc83f51d5d4a8e06a9268a54303bc78451d1816e02ec8e84e13a5424a8c70981731c2d4a8e0be81751c654a8671a8e5f02f2386294ed29d06594a169428e430342391294fc12701ce038c71945eb80ba1bac39280b10bd6084294dc23301624814397472d8ff61cb28f5c2f723d5386e94d8e1b1c3d4a7617a83288d771a0476291751d851ace02e827f01621ba435d87230dca1acc3a0925323ba0b3c193832f0bb60a6a90ac087047608fc12081c924294a6e12682471d214a660d982dd06594a5e38b92958fd61b4a941c6811c1245d470351ff80ba08849414e379dea09fc3a392952532491c94b81b323b60b7473183271cf60cbc0d08141027e37f471b805902e647fa94bc747248e4a647249297034639ea923c07900fa01fc7318ea5035e491a94cc0d31cf54a5e3a38e4900b63bd494a827f01621b9437486b30d761c4c37d8e7b251e016c340812702520b3c2368327065e071c28d850f09ee3ad294ac68107ee0fec757ceb122ea3aba949c05b016248ec096528f81c2039c9475291901e1d42947cf091cc54a36061832ca5171a04944c08907d54a1e06980d11bf14a160d181a71cbd386e1218e1aa50700cc03552819d6215ac785527f8ffa1b728ebd1d7052d49f63408e631ce215ac8ba8e6ea28318ac34591410fc149ee34f92798d1645044065277a25e1ed28f3c54f0c56479c3da5275809a0262939c08124ea01740d992431d9206a493980b123b21ba419786bb064e1c8c167820ea4eb034c73e52738366490c76484b90352020402e91db04821adc05880c701a203346ff8e1f24ca49a235bc08100ba1b9c37486b70d761dec391820b001a0f72938c07f00ba074492982330e431c84937c7fd0e5d48e691c8722a4871034921516f9d62382492980d122dd49b60d081750162023c935c6e50ff61b6a934c08300860262933c5d518b949963489263827a065a930c691008601140cd525187fe494292fc3f707f63c2a92ec6e90161496e05883990dd249663f58772a4af017402f8eaea4ab072411f525383a2)) (q (ReplayFast.packedGroup 6 0x387237fc0cf016e02ec02c86ff00d600bc0188e1d24ea02647538263245d1bfe0538e6300fa0cbc06780b705123a9c93a82a51c3a09042f2c031248105ae757816a841b029c0cf80c3016e02ec34085eb0bca399c971820d1cc209741558e750c1239dc1f592aa841b033c053819f0186016410f81cb23de1bfc14287a91cee1c9c10645e5833e17ac74880cf00b201f497886f70dfa1fec3e986cf0dd61c942f28e211e3e00c410f806a8bd7033c110827d23dd179602c819f25e21bf43e987250dee1fec36786db1d22033c06185e50bd647bc0358285000a00d490d820d841a3a862b485fa8bd7033c05b8059043e0a941558241258a17ac142921b0c123b2c12e8ea0a58b01f405d81c9000a08fc70f924182ea02322f5c07d033e1c9406182110ad217ec2f5921b9d9a097475145e580b2067c97886fd0fa61ccc39286eb00fa033c06180b703a20a0405882110ad20a942fd824104664c342f281b71e0d3a46067819f016e016490d807d25e21bdc37e87fb0fa61b3c37587250e664904110821f1e3e4c0c15282ab25b609047488ea103a20a043048233016208442f28ea29e3f067c0618e9303a20a040588211245215a42fd8ede9c6b0cbc0538691033238d490d807d0d22029c0cc8059033e486c97886f70ff61b3c37e87d30e4a490410f82210df61fac38380e702e23c7c0b084b925523b6c0db8ed4a5534b6c74f81b71d2d4906067819f018601648f7806b04fa0a041428005006a3a4c10693030ad217ec766521b819e029c0cf921b23de09f41408e672606399290dc0a70442087c9204f1f82e2033c053819f00b21a0478f87d30dfa1c64978812b038639c4236851b22ea143c73784771ce53c7e06786d524363c7a920d2dd1ccd486e3928691014e066406180bb0d020fac01a80051d3a4904110921aa483033c0cf80c300b247bc10682850ad23bf42fd8ef49e3f1a44053819900b201ac110821f1e3e3a7490dd2db1db13c7e06180bb249d38d60538171033e030c05d80590d02398c03e80e725e21bec3f5870702c238d41f58eb09c6b12e40b5ceb5036e3ab2053c1af014e3ab406180bb0d024bf499586dd239e05aa36ec07f00f6020470f822ba4a23b120b5d2fd035e3afc0d792a904564cac78f92c5035e067c06180bf01760164340816b02da009c01480e107de049c37e87d30dd61dd40588283042e3bf478385690afa492c77c422b80d2033c94380c9045639fa0b5c06902d649040d7816b264a05c49958f1f258a067c02c80b10dca1ba471a87fb0fd61b7438986fb048e04ac90d8e7ea64b09ec76a416b82e24cac0d7819f018601640b5822b1c6a02c414188b91e0d38d678f92c5033e016437286e90ff61fac38986fb024e04ac0718e35243713dc0e151c185ee0bba71ace19238238d2115c15125c6030c0678e1924a24c94743416b82e24bf40a892e3035e067c02c86910d1a022c064819d0dba0904115824b01621b943fd871302d6486c97ac2c3067d1b76064932b1e3e4b140d7819f018602fc02c808d25ea1b7c36e83b90fd61ff437d86e7025602c4236847705063be4783857d07694cae0d881af1e014ca606183f307ee3c3478e930f8afa17ea78fcf1f03620b3c0538eb525fa3b240a892e3018602fc05d8681042a3c6c015925507de3c742d88f149e3f029c0d78f1f1d593abe3408eae9e3f030c05d86811e3e473e1fa83fd07f2473c2fd857d07d63c2a78fd2fd258a06bc78f87730eea1fac3e986e90dfa3afc98782831e0e4c9e92a8f02a64b16c445c8e8c9d33030c05d805900d21a0474e917507de3a6c1a2835508ee3a641cb4f1f9e3e0b3c0d780c3017e02ec340821500564aea78fd2fd059e4b140a892e3017e016478f85b104363b2c2b4857924963b0a991c0bf23893c7e16792c5017e016410d856924964c8c78885791e3d4c8e2be92551e1d4c861118ea0a63f0ef41cc531d8ad2085a98dce5b24ab030c2ba85fa814f06bc8ed80a71ca1490606792871cfd029e92081af014e088476a5249a4aa39f28f7c0590dfe1ea43938209001200148f75241a492029a37fc0590dae1bfc920523987fa473a107d239041d49260a892e3035e087c9248e97262a3c0a745ce8b0c123a3298cce8722ea3a12924c21f065e492273cce7d04ba39e298bc0b7019e032473c8e8b1c3209a4988c61505514926924815125c606c40d7819f018602ec02c86811d063a5c067825d1d7e4c343e986fd0e32049c0e080e1262149260a892e3036206bc0cf80c30176016434092c5014e3a0c7808221043e081410380cf1daa3a5c781825d1d7e01fc30a85f71e0e0ff42d880b11dfa1ba48ba83ef0fd63be41a2877324914c5612e8ebf018602dc05d86810556182478385b107d63bf2962c1af25894c4e9818e14a5631a041fa83f91cae45d472a40a7835e02ec02c868125523a0c067806b0d9e1b443fd87fd0dca1bdc36e930f014e09f41408ed51d7e4ac4981823f04823894013808d262305c40b6530f835e3a0c06781b11e02067c02c8681261e38ec071812908ee3be48ba8efd01020fd4058530f835e3a0c06781b11e02067c06180bb00b24704712807b01620fd49278efca437067c05b868f04ee39e490d82a4a61b0a040e8807f0dd61c9405882110ad217942fd91cf1e394c2e91f8706a40b003c05892050d69) (q (ReplayFast.packedGroup 6 0x3bf425c85b107c1399e71b81b31c9b033c7414e379c66000c053819f017601647218e491cb201f470e92b11c6e392c11f802b03ae391c10f8e671cba0a147398e5b01a203249898e4c9ce7030c05f862d0c6e15a42b58e5509220eda733c003014e390c7198e590176030c71b8e4b047e39240eb8e47043e4ac470e807d033e01642fd85f70ad239cc72d827d1ccd396e8f1820a9c6f000c7198e592562392470e80a71c8601f40cf80c300b20a0471b8e5d0bf617dc2b48e5b04161c9c3d486ed016239ce0688e678c16393272dc2211c9a388c72d4e37800639241408e331cb24ac40538e4300fa067c02c8e371cae12e42d88e45019e02c437387fd0ef60f8271bc0a71c8601f40cf80c301760164340917507de39541a283550ad6394c1de83990ee61fac37480b1019e3912719c003036e38be0da8e509c47030c9804e1d817607240e8823f1c9505ae34083f707f64c62001c00302d63a0a2eec5b11d7d05ae0018e211d1238740b580a70186397c71185dd1c5e09f414082851cfe39f474691e5053e17da717c0a71cbe01f40cf80c30176016474083391cfe03447178e8d0bf617dc2b485fd05361d0c3f587230416494c9244e2f9cfe0ff490a86b31cf9388e0538e5f00fa067c05b80590442087c7408e7f1cf2203419c8e229c3b000c0538e211c3a397a710c1b71d05387603e832f02d6000c0cf80b700b23a2470e8221043e38841938e7f1cf2388e16782ab262e0a0474583fd0d7d38860cf80b700b24ae476a8e971e060a94155825d25b6182498a82411d7e3894783828101920ff494d4e1d80063a2419785dd1d051d161d883b900dd17ae40187e30c551776073816b000601643408327059e177474384b9156917760cf80c301761a048ba83ef1d0a00ac23b823f025a39f437e828123e247721c8c24104610e3e30a82aa841b1bec978416b9cf6000e0b5838f000608341c882cf101a3aaa1c8c20d02d60e3c00181b71d6a3abc9479247014e398c067819f0186016497892df0dfa05d43e98e1d0dd64c0c0588ea5050622e475c420d871e05ac00181251d4e493471b807194e23ada001c1b7019e029c0cf80c301760164340820d0bd6388c71087170e321fac3e986b90da61bec39186eb0e8a000c0358221040a080c7338edb00fa039c058800f07ea0d149834003819e067c06180590002000c09480710442081476d80b107ea4a2c76c407188da033c06180bf00b201c41dc83911d263b6c140925308ee15a41da8ed6872300c40028001005e033c0cf80c300b209f4717829b0162082c0b885fd0bba17dc1c84e218bd60834067819f00b207040b88e330dee1bf43fd87d30d9e1d0437587251ce601ac0178001000a00c47108e2f833e030c05b80bb04fa0a5414d80b1041609042fe85dd013217dc7174e21816e02ec04d8e209ce7033c053819f00b208841028e671dba01f4058922914e23b7a719c19f019e07040b881c71c461a3410682cf064e17ac1a181b7014e02dc05d80591c66039c0ba812909ee38ac74f804d013538ce7308e7309ee04a407182c31c65388e2f580cf014e067c05d8059043e3a4436786d30ff61fac37b87170e86071c0e08e231cce09f414a8241048608ec7324e2382e206dc0cf80e702e605d409484f71db638ac720827d052a09048e845eb841a0b3c0db80cf014e067c02c880d1cd23bb407385eb1d2a3a4436787fb0dee04a42388eea8bd7029c734807d019e067c06180bb00b2097497d8ebd23c20a0405883f5249e3b9a106c0a7033e17ac7118e671cd20ce41064e23833e17ac067805900fa039c97892df0dee1bf40b881750ff61f4c10686cf0dd61c947488f1f0672388a748c059043e00d40354e239c4649d474a438f82d6033c053819f00b20e3c75685eb1cd63b5407392f125be1bdc0b881750ff6486c71286cf00da49d401a8e96871f05ac1c78eac9ceb4a543a146ff81ce01f473a815e871f029c067819f018602fc02c86910d1a39ac95c807d01ce4aa40b8819703323a440e0804b06821c5c38c93030fd61f4c75f86b90da61bec3758281025202c423686ff00da003c1dc838f068a0ebc77c46ff816e02ec01a8e9704d202720b5c32f02d60b3c19386ff1d224aa690d80a71cd6039c09281b9019e067c02c8681258a01b436787fb0dee04a4236850f0a364aa2962c0b7017600bc018809b1c494aa60538e6b019e067c02c806d0da61fac38b92a903854ae605d81c903a24ae290dc3b924363bdc1e08efea437029c73580e7019e067c06180b700b2486c09486f70ff61c4c95481c30a36108a954c0b7017649060b981751c763894025809aa437030c05f846d1dfe11cc9208ef89d23029c16783271cd6039c067819f018602fc02c81712436070c38b87eb0da61bec7488129077211b477f847307823be477b924186a60eba90dc0a7059e0c9c73580e7024a06e40cf80590d02146c287846d02521bdc3fd86cf1d220ee428d91ef818602dc2114e918d22029c0cc82cf064e04940dc84f1019e01640368071006a08849548ed49ceb1a0438387050fd61ff437d8715025238d60e1846d0a36143a37fc32f02d60b3c1938eac82d70cbc06780a7033e02dc02c8e35041a398c03e92f10dee1bf43fd87d30db61b3c375816b01621bfc747803500d6088c75b8ea71d560a9498282412482) (ReplayFast.packedGroup 6 0x3bac78f8cc3154e029c00192fd246a067c02c91910e8602c48ea838d0d0218b431b849703723b7c77a47439e3e0834053800325fa48d40cf86e70ffa1c140b080e70e8639428c8ceeb1e3e330c55380a700064bf491a819f00b205748c880b11d8247560db91cf9d7e0a0c7834ec180064bf4053819f018602ec02c868103723bd41418e4b1d9211dc25c8edd1d8a1bf41f787d3068a0d543ba8397077a3b028c8c19f0d021b9437487fb0fd61c4c37d8e3309e206dc71ace211c5e38d476e4e338dd21fac37d86e50ff61c4c78f820d0006029c0cf8059037248647408e331ca7070490992f09c673c7c6618003018602fc05d86811cb212e472b83ef1c660d547294f1f99862a9c053800325fa48d40cf8059024a06cc7178ebf1e0e0a0c05886e70ffa1dec78792211df93c3e053800325fa48d4661819f00b22a9c7838ebf050602c406180bf01761a041f78e3306aa3bda775c15902aa17840db8aa70bc23bd40d9838d00064bf4340862d0c6e125c7518edf8506392c76484770bd23662751c5e10366083400192191986029c97e9235033e016405886e90fd61bec7278edd08ee3bb22f0c17119862a9c10680a700064bf491a819f00b23afc7838e83050605cc0ba80b11c763894373927523a21ff474b82410d6a1cbc2f04e99814e000c97e9235046208d40e68ea31d3e16c474c4e6d99862a9c00180a7018602fc05d86811d6e0fbc71983551cd938e673e81731c71391e7258e151c8e47441c8c1cd07213b7602c81289d73030c05b80bb0d020fac04d8e29097238aa75bc00325fa029c9718eafa55639da749c5b107c538ce37487eb0ee60d140158059077a4c741cc4e2d859e0852661caa707f6301677a8f06954f083406188b8952b38847444a79a4323bb23a1d2191c9d0836001820d1daa1d1c92a8edc8d7f45d478a45e180064bf475f80a7246a030c05d80590d0200d40e6800f04660d142d892ba841b000c97e80c301761a04346868f041a17dc3a383411d222a5455385e105263c1c75f8ee31e061afc01581d507de09cc77e85b114f11afe00180a71cd64bf491a819f017e016410b82150af20b3c16f8ef91ca20fec35f45e1841a000c06185f70e8e1a341a08a95154e4bf474880a700064bf491a819f00b239ac78385e101621d0c8ec4aa7818617dc147828d154e3c1a54ac68d0006030c10685f70e8e0d0497e8e2d152a3014661822d1d7d2a5697e828b152a3afa716c00325fa030c10685f70e8e3a440618f071c5a0fdc95a4e2d814e39ac00192fd246a067c02c91d701621d0e11186e91d2e3a4c3f593231ca21bec16792f0841b029c00192fd246a067c05f80590d1a1a3c7198e2d0e8e1864748874304e609d40ea9251042e08542bc82cf1cce02c437487eb1cd608347174e67a4be3c441f98f189c5f38bc78047438bfa000c97e87431ccd3a2e0018e79a5fa3afa3a1c059006a088c03586d30fd61d0c14b82431d7d399e00180a71cce06d474b8003017e18e431681d523820852733c0bf03723abc74f4e378dca02c2716c00324aa38b49908ef105ee4c8a716ce371cf2091c0019255018617ec2be85fd014e4bf491a819f00b23c3c7338e2d07e6494478b4e79800649547454e378006495497e8ecb0d1e000c97e8eb704ea494471985fd04f638dc0db8e789c6f000c06185fb0afa495405392fd246a067c02c8e371e1a3c541f991d69d6f217c73cd327000538ce00180c301761a048e784f10bfa029c00192fd246a067c05f80591c661d1c0dc8e911cf2088c7494eaf8c72075410b82150b1a0b7c8c84e939d263a5a73cd2fd1cf2075410a82df1dc538ce27880a700064bf491a819f00b2495471b8e3303723a4473c8e939dc60b7c9914e91a64a3afa73cd1d71d7e090c74b4e3389e2000c92a8e37014e4bf491a819f00b239e490b832f1d2209ec71980b09d23000c745d2fd1d9539e600181b325fa1a341a18327059e39e413d8ebc9cf3029c00192fd246a067c02c80b10dd21fac37d931b25e239a2733d2fd1d9609ec05886e50ff61d0414d8f03065e485c7784e378006029c9908ef126460b7c16d81b8800738dc0d980031d5939868fa86e49c67475414d43e19dba15cc76b40039cc2030c1f085fb0ad238dc0d98e330006067c02c92c71d064ae4780807d019e39cc72d82211ccd39ce34083f507f23bf48ba8ef89cc30f8471b81b31cc209f4733ced51c47388c7814e619c6e06cc75643e19c6e06cc1f085e59e0e0a1475643e19c6e06cc7838e37036638cc7808e671c6e06cc2f283e11cc23ab473c8e730442087c7494e7983664ae2739c3fd033e016403e80b10dca1fec3a081b31cb602ec75f8ed5047609042ed82969cc338dc0d980a71cd50f8671b81b3014e0f8473545e587fa399c053819f018602ec02c86810bca4b8c7318e61246a399495580b10b6245d41f786e924fa39bc1a283550fd639b43b9931e9cc3029c0cf80c3017e02ec02c823f2606097401581c91c2e398403d8031043e02c472d86e50ad215ac3fd8e6f0e8b1b3c3a245e587fa399c0cf805900fa02c437287fb0d9e0f842f28e7b1d2239e22f2c3fd1cce067c02c807d01620f8437287fb0db638dc0d9807d01763afc11d93030482179471243e187fa399c0cf805900fa02c437387fd0ef638dc0d980c301761a041f5807d07fa)))) (q (q (ReplayFast.packedGroup 6 0x33c7444a798ad63172359caa70e8a3c7478a83f71e02082476485b10d661c9e75a8a790e8d1ace55387451e3a0824764807d02a21bb476d82210d664a9c54946ed8006389c194420980fa000c02c8087243e3ad411f832d050a07240eb82cf1d3e087c10487270f521bb471880b08e8b38fc3a24e41a59e3aaa71fc0890d0238f61ff83ea8dff022434083ff01be1bfc1f74e358baa176c933815914c538ce37d8003065a0b3c9168e4b25323af2053c0890006031c06480a7047e00749124cc3806202423a2caa709723c643a28ec5050648e40d4807d00b2330c05880cf1d0d330e55384b91e321d1476282830352000c02c86e90fd61bec3918efd065a0ca41678e3519863ac23a2caa709723c6491c81a900fa38f471987449c7b03440648ed9260638a23a2c059010e487c11f8eb1003a00ac0e481d7050a3a74058821f006a1b9472d87fb0ad21d149404e3580b247741108ee706723b62719c0bd154e12e478c9239035201f402c921f047e3ac40eb82851d3a02c410f80351cc1102e205928a954f101455385f70c0e3c6a718c1a11d11389e19c8eec99870b9c978816a954f12e420285f70c0e4a2c78b4391810e08fc00e868f010e08ec11f80c503ae0e4237fc01f01891b4e121885e8d7f4a2477e45e1880a18d43168a71065a17ec17385868723036413c4235810e08fc015868108160fba115c4050c6a18b4043921f041b17dc2fd86070b0d057e2fb930f0c163b5a0abd2511c55029e7648e1f097208aa001c0a701a2033c0018e7f02ae486474041579c9a029e00180a701861a042f081571cde45d49878eb682af055c2f080a700064bf491a819f01860164340820d036e06d40ae8aa7046a057c8ba83910e0a1ff437392b301610e460b080e71ca108d6553820d036e030c340823507221ae68ba92b287234a2c733423582e208d455380c30006178410681b702ba06d40ab80a725fa48d40cf80590d0202c437286e70ff61ff4367877b1e0e3be48ba8e511d063bf490d8e93000e01b211acaa70186000c2f0820d036e05740da92fd1c4e1bfa106c00325fa08d455380c30bc2057477a8283041a486475e4235954e000c10685e10d7e055c05392fd246a067c02c80b1046a48640d98ef5014e000c97e9235033e016405886e70ffa1dec0ab868107221ae48ba86d30016039c7498e568da71ae41c8868122ea029c00192fd246a067c02c80b10dd21fac37d86e70ffa1dec37287fb0d9e055c7278edd08da1b4c7498ee68da7030c05f8059068a001c1d783b900d91ae62f08ee48723000c97e8ebc846b1b9c3fe877b0e0a48d40cf8681046a05840058ebf1df23c1c8ba8e931df908d605b80bb02e2490474142318dde02c20b5ce590972395a0abc5e10006030c3408235036e05740ab815f22ea4c3c959415f836e178477c415d9cf20a0c77c930f1e0d055e0ab8235036a06dc2f080a700064bf491a819f0186016434080b10dce1ff4382872f1df245d4987816b02ba057c00480e7046e48dc72e415d846a055c37487eb0df61b943fd8713036e13c40cf868102ba38d20b5c1b71d15055e11a81b507222a9c0ab816b1d19055e00192fd0bc2389c057815702b205c410680a7246a067c06180bf00b205cc0ba8cc307ee4a2c72b8e3f1c523c2c93a91d11d3a090401a81cd04621cc43f586b90da61bec007806d1dba0d141dc846d075d330e0ac8cc307b63092713c6bb07ee3b321c8c235036e000c97e8aa7239e08d40da8aa702b2178410680a700064bf491a819f00b21a0405886e50dce1fec3fe86cf0e5e1bfc1c891751c4205640b881b5036e0834053800325fa48d40b981751c4e3c1c71980a700064bf491a8059046e001490d806c9c4f38c470a92751c8d0e460b88e8502e605d471e8e2724ea47441c88e9a8dff029c00192fd246a067c02c80b10dd21fac37d85e1017e3b0c72592f1059e086c2bc8eca846b178410680a700064bf491a819f00b21bfc35f8e41037239b477a828301621b9437487fb0fd61c4c37d82351d3239647298e889d3308d400192fd0bc21bfc0538e41037239b477a8283041a1afc91a819f0d0212e474c91751d0e47cc72b4e998bc2029c00192fd246a067c74291f31ca908d6053800325fa48d410685e10d7e067c02c86ff1c8206e47368ef5050602c437387fd0e5e1a040b881591d3208d47864e9982b205c4053800325fa48d410685e10d7e067c02c86ff1c8206e47368ef5050602c437487eb0df61dcc37387fd0e5e1a0425c8ea322ea3a1c72b817302ea38fc714927523a2090474c4ea382ae067c72a84ff1db939b61068003014e06e490c85e101864c3c7724e418bc206cc3a146bf81861a0445c92391e1a4ca435f42359d1245d40b981751e2a390471585b123a2090411a4cc38d0247323a1c6811df23c048ba84b91df91bfe35d84b91d911786053800325fa48d40cf8059154e330c2f08e771cca39b414180b08bc32a9c00192fd0d021d0c2f08c470dfe06dc75f8f071e1e38ce2d88efc8dff1a043a185e1188e3c7c553838d041a029c31a862d03723bd42f185d5188a312430a85808bc31d0c78f819f00b2178471981b71c421bfc7284e339e3e330c55380a700064bf491a819f00b206e477a8e3301620a0c76080e71c9538ce71985e19e3e330c55381570bc206dc7608ea28e87) (ReplayFast.packedGroup 6 0x39063038f0284570e341158ebe9c53057c37f91eb1da1389e8ba8efc8edf0884720423b84763afa37fc15f1da91bb63bb83968bd31a046e485e31b8d179e2f28e271de9083e05e823f04760724120916c82bf001c0018681050e083c03285e907e21bb40af8c0501be03142f389628ddb0fc41c686ff1172399a2f4c20f0006393c10792fd00ca0a1c003815100061a4434085e91c8e0ca4196832f059e0b9c376815f1dea1dbc06f86ff018a020c4b181990b62210474381751c511dbe0018e7d1c96037c07380c525be020c0ba8e1e8ddb01f402c86ed0ede0a0c05886e90fd61bec2008e549c8f17a41078065050e001c0018e5702be301406f86ff1c8d395e2008ef88edf10142008f108ddb100476145e9841e4bf4003807d00061a041c68e81065a0b3c1738e8511723bd472b80e70bd21bb428c876f08da0a0c9494e859d02083c001832d05ce0b3c97e8007080a3bd472b85e908061bb22f4c38d0c5a18dc27884970bd1395e740820f00060cb417392fd000e01f402c8e4b0dfe0a0c72b80b11cc21ae437345e980fa1a0407384771b3217a49494e81841e4bf4003807d0006016474288b91d013a1610792fd000e01f40018059080a3a068e780b10dce1ff43bd8ebf180a1bfc7308efc9cf7124c28c4e55a5e23952730c34d1d251bb63768ec892bb1a044ae4db79b6e13dc6cc4e19853e02724aecd990bc60e6a399c1a91e01083e00186390c5a3864194832d06720bc410787331dea48e41fb86ff1cce490c78a420f9c32000c194833923f2001c340820f12ba037c37f88b9018a3ac477a808712c616c4752495d9c32001c10788b91dea000c194833923f21a044ae8ee522ea037c77380c5010e258c2d88ebc92bb083c70c800306520ce48fc80070d0218d4316838d0d663bd42c5856b12ba037c0624e318c8644ca107c20f080638c2107ce1900060ca419c820f08023b92104c2091d91394e001832906723a02107c4051c323bd4001832906723aac0018e19065a0b3c1948339065e01f402c82850ad602c410786e5043e1fec7408e950e264bec0e0420f841e02c2718c1a91c61386606f800700061a0470c88b9180a256c77c806722ea391e77e80c50bbb1a0404385dd12c5256e6028ead0d0218d4316838d0ad6162c4ad895d0189386675680070d0218d43168401080a3be42c58c050ad637142ea8dc714f3185478147458d020fc49448e668e670fc445c47278ee21ae63fe877a8bc3021c062415d82ba17da11bc0870476083615080c482bb1824781415b8ee21ff43bd83dc814f38949818ebe800f000c0538007018e033c06880c91d0639fc70c832901060ce42018e52800f000c346820d02ba001c194832d05b60d0a003c15d041a4bf40038e470d023be48ba930f1d224acc0ad415d841a000c034815d24320cb4173814c82bb0a1c7238007041a057c94592b302b908360038681014e000c7238519041a08dc2f09243249a000c94e45e18c5a18dc24992991dc908de1068681014e000c72385190c7218b4194832d067246c2106c2370ba2001c3408ef90d72083211bce47180a22e411b83db80060ca4346929d068508de0538e470d02000c28c85151172001c28d846d00fa3ab477c8ed51d0645d49218391245e068477e8e511d7e056c1ed80e703a23b7437b86fd0ff61f4c38987330386056411b415d82ba056a106c5e502b7001c05386810006391c28c846d00fa016477c92431ca2039c0d38153816248ec0944007814e1a040018e470a3211b403e805902a6056c1068c050e8e0fec76a8eff1d0609fc1df81a101621b9437487fb0fd61b3c3b9806d000e0e5a106c38d0d02029c00185190c5a18dc2fd857509261784781415b82a60e3472380a700fa016431a862d041a30142c583fb0e4e389c3b987eb0dd202c40d0815b1cfe39ec2b58221152108361c68e470c6a18b41064153871a1a0405380031c8e146403e80590c5a18dc0a9928b11723014733876f0506393c0588a790e8a3bf2727c15103424a147418a9385ce0cb253cc34d00ca11b400180590dd21fac3b9839d0ad2085c01180df15251dbe97e86810a3218b431b8ebf0e8b0cb4173849282a70e3472380a700fa000c02c86b3180a0fec73087270ee61fac37480b10342054c37f8e8682a70e3472386b3180a0fec03e80031cc2016405387270ee61fac37480b102a6056c0d0876f0ff61b6c1ec8a790e8a00c4047472787f60e3434080030a3211b402c8e4f068a0d3473692810e4e0e6a736c68107df02241f74e6185060a142f283291d4a0ce404380df1ca747e40624e4f87f61a04001851908da01641cb839d077e15ac7594e478806029a578caf10bc62bca71fce3f0bb6318271fd26718bd389e13f82851d4d2a9e61285e318452a4e03280c494f30e3431a862d0d66162c7438e8d1cf616c453c47459cfa4c0c70c46b38c6a18b435943e180b215a472d822107c11c9e1df8f128e3b204434d46b38bee17ec304858687d7022420483ea83df021c37287fb0e3a08ec11f82410392075c7478035044607ba0abc4030a31029e3408aa70e8a1acc8ba8f0d014e055c7808e310ddb3c74393828307f601f402c81d10dda15ac5498e5a82af03240ab40a7954e1d1478e86810d6645d478683fb1d92029c1048f00814f029c3594a9384423b6a359c7450d66)) (q (ReplayFast.packedGroup 6 0x18d431683cb07aa1064053415b8dd602c2053c5870be101c6735815b0176000c0388e05014e3afc11b823e814f029c9598c050bca056c75692b91dfa000c7028071033e02dc05f85b1039206e471083cb05b601740018e0500fa389406580b10dce1ff439780770466011c1258e96839302dc0da839c814f388c0ad407180fa056c0cf80c324ae1acc73385e51dfa3ab46028ef925720d342b581c91ca2039c03885b11d7e029c12e8e970076003c35a87fd0dce1dc4058924b01962a52038c62d1d5a030c3598c051df215ac0018e050c6a162c348807118ba05645318ee30827050c0cb41c99d5a030c3598c051df215ac31686350b161a4434081251c5e3a0c25c80710b623afc053930302ea0664526415b9cd6056c043823f000638140e4823788263c0a0e4c15b0452029c12e8e9700763ab402e823725663bf403e85e5010e08fc0e48ef9069a177472880e7034e003c35a87fd0dce02c40658e828bbb3ab411b8c051df215ac31686350b16000c702815b26061a4409e819b1c26288a209c0db003a005c205c3cd00ed0f9e06f840101890f6e06f8403018908de735815b046e103c2088087047e000c340862d0c6e381477e8f011df20f6c25c8e51092e11dc6954237810e08fc00e82370bed0f6e013801d0c7218b431b814105da123409d415fa4d602420adc0030d1e056c75f815f00ce381477e8c0501b616c41e58077008a011c02192611c2609dc74b8e25049627021cec0031c0a0e3403386810e860f2c03b8045008649847098a4e82bf3afc0ad83e70c5a057c00186350c6e162c7028efd1d5a3be4602806101b615ac2d8807118ba12e40ac8f0114c6498403b849308250b6e021807682b739ac0af815b081e17ec2b98f0282b718e431682f3246a1a0431b92570d660f6c1f884971dfa3ab477c8f011ca20d3423b84b917a22b3c103815b0739057e75f81ef07ce0b6c2059243071a05bc3408efd1d061d0c60285b1079649940af8a4f02ea3892205c62d0c6a162c0b780db0d223bf47568ef9180a256c2b585b118ba05649318a6287cf3abc96c42db82de0b6c0a08ee685b718b40f786351d7e05bc16d92430b163ab477c8c050ad616c40388c5d02b2499453142db88023bf478084b900e216c4602416f800638120afc04301b6018c03b400789723bb2001c15f02de000c19682db255e001a1edc4110d65001e0af816f00060cb416d80071cd108ae97792ad06720bc20b7c16f07b6057a0b7c15f000e000c31c862d06520cb419c92c105e1057e00380030d0239ac042816f005208ac00392c71cd61a04042800302de038400d802702be0f9c971808108163ab497e8ebf1d2216c460286bb0bba016435b80b08d770fc41f9930f1df11ade02c86e90fd61bec71681268817001c963840b0bbb068c741440b82be3b5400392c71cd61a04042800302de03bc71d83e723fe1b3c3fd86f70dca09f404080e100b202c409483f107ea11b428c8f00841f083c72e43e7819e034473f415f800e4b8c001868103de39ac602808502de00a40af85b104570f9c77e420f8b62392a104d2070d9d07be20288b882bf001c00186811cd63afc057c085248a05ba003c007019e034473f80af000e033c72940af9c9a001a038cead180a1a0431a862d0b163be42b58dc4800f057c1ed8006801b08b456e4007800e00343408070801b001c1f8800d261e102c77c83f31df9003637f800d000e02b405783f10006016434081ef1ce63ab47808ef904421464243846d1ca2039c76e86f70dfa1fec3e986cf0e4a01ac92980370ad239520f7c00707e21a041f986be80e330141fb8e270e890036003815f00063afc1f88390800f057c0038e29001a01c477a87470bce07bc3b7805900d21a0431a862d15162b742f1822d0b62175456d916f22ea162a0f7c15f001a01c43a385e71dea38a4003807d02a2000c02c86810c6a18b40f783911d4a088456e85e315b6162c1c686bb24e648cc35b80b083df00340af80710e8e179c77a807d00b2100c0f780b1035208220f7c003001a0cb41678329065e38a4200840302be01c43a385e70dd21fac71981ef00b208841074071801a000c1968a7100e20b6c778407180e238a4115827b0006003419682cf06520cbc02c822123ba1c7c3fd8741053617f41f0c4050bed08ae001815f080a29c41c88eca801b38a40af800700fa01643408e4f04564bf474880b10dce1ff4382872f0ef60f847238e57180a3be48ba8efd0bba16c4749800b001a058411981710482091c71280d9013d395e72383e11c9e01f402c815f04564bf474880b10dce1ff43bd80070d0230147308efd1c7b022471e4e479cf208aa1f0c22b080a17ec2ba8f028457393c714800700fa0164340822b0bca02c437386e90ffa1fac3bd872307c2391c77c8ead180a45d41108efd24a63a4c2b483491cab144c77b4e4787c2057c0018e571ca90f86727807d00b208ac2f280b10dd21fac3918e2907c23ab460282210ad6494a1f0c62d045618d41c6858b0bca393c714800700fa01643408ead1d7e301411080870ad6371472d81c90baa08f412091d68457393c0af807d0456101474093251d5a07441f08e469d0310140af80031cab0e4475f4e4f83423a0a115c22b02be4c94714807d00b202c475686e90fd61c8c20280590442494c2b48e478be2) (q (ReplayFast.packedGroup 6 0x26204fc083013d01de03080768d6f02148944169810a05a20b3c08502cd05b6042816c89a71a0426943b380ce0eca1dac06707690ebe03383ae800f0f64003423f810e08fa359c003250517c632f918a8bd30d6c8af45e5808e45422eec0dd2479104e0018e108817000c70643f18006382a1f1c0031c110ede0018e06873b000c7004351800637fa1a7c0031bf90c2e0018dfa852f000c6fc425d800637d2115c0031be5083e0018df683df4be403541b98fbe1cea0b5c6610ced029e03383b68127145428b844109a1001e03886390c5a001c8ed822a800f01c4040869101260cb48e491cb064e02ec061819f036606dc003825d2606479411f819904820a7c00b85f71dea07bc18580a703724b62053c071012647248e5832d01860c9c00391e5053e17dc05d823f002e02040cf81b3036e0974981824103de0c2c77a80a702d507be001820f1be9029e0388093065a06dc40680a6800f024c0f78007052e01c4406832d03661a045f082f3008606dc8e591c915ba0d3c1858dc5040e30f2185c6350c5a160c205858a852f07bc96c807101260a5a003c1ef25b201c4049832d036e06cc40686910d0218b434686370332001c527830b092214c46db400780e20cb40db8006869f010c038832d018602ec19391c91c3217da0f7c09300e220340f78ebc86173a240ba8e2a852f0cb40db880d000d029e0038e688127029c316863901260a5c17841b98d0206e471f81591c6a299a14bc63903a704f416341b98bd2176c6e2416b8baa17a2053c2f301270b3c049807106720ca405b80bb0d22029c0b58043028606e20b5c6910332050c7098a24814f01c419c8329016e000c15586151c1d024e0b5807106720ca40db80bb26124a1405380810d22074c12e930323ca08fc0cc8241002e083c0a1929f1c261bdc37d87fb0fd61b6c38380931cbe483454a40938482020414b80931c2d0a5e04080e702c23ae4049c0cb0125083e0018df71bf245346fd8df301ce00ec0ba80cb011a058436d820b8ff61c0a0e9c07106720ca40e981b7041607be2d881ef1de9082e34886810d1a399473e8ec90972050c2988ec7032e38e42908a4883a7000c6ff85b103de38420b5c07106720ca40db80b72612029c14380810d0239247218def1c3a39640b583f5054a09041058e4b03a60a046568233188e0c5c398873506160ccc3f587a90ec21c8c3bf880304220f8c3f18653069e0d44315420b80e24c2419c8329036e390c0b58e450d221a0498181991c2a05d450e41d383de083a038c0711dc502c603d80cd049a00ec046407183a601c40a88003052e4bf474892c71c0a3bf47418ed500b6068c0a1808101a638ec0718eff016206c47808413073902c60388151258e3a0c0e98ed501a63bf404080031c0a082c0d1805b25fa3a4403280850d2247f40ce80d500ee45241e583b907e23bdc77c80b1069211cc37686ee88270fd499443f180ca0fc4062429783a601c48ed81510006029c9638e051dfa3ab47418ed50346082c0a1808101a609f471d80e31dfe0a5c8fe81b11e0239cc1cec47102a50a5e34880031c0a01840ce80d5052e01da093c0e3024d074e0e980711dfa019497e8ebf1d06054496391db1dfe07bc1ce8c051e0216c4969439d810a06c41ed42f38006380a0e9c0711dfa000c70280850d221a040e99303047e009c0b6819d02863b8a0e9c15123b618e431682f303a63afc2d881ef1809082e02280850d221a0463140a780b6017472440719cd601c497e806500061a3c0538e051dfa3b5475f820b180a16c406e839d00ee0114023804324c209cc70d8e1313810e760018e05052f0f54781420b880a39042fb415d83aa07fa053c071000605747028a7901b64bf4346868f05560aa419f80a7041609da11bc3a90925057611b841102b908ee0018e0e846f01c497e923500ca000c340862d0c6e1ccc7028efd1d7e3a0c78080db07ea12e40f78c05239e16c44af839d1df239843be877b0fd61ff43b986e70162032c712804300ee0ee477f848d08de2572105c0db00ca18d4316804300ee0bec1ea83cb0b02086a0dcc1970135029e03282fb238901c673580711dfa01f474181a1014e4acc7818ee31daa3a0c0698ead00ba09f405886e70ffa1cbc60280031c0a018406e83d5041601dc75f80130371082e13e80031c0a1a440e885b1046609041238e25082649a20dcc0dd00c21a3c1ea923d00ee005c02182790479029e7718ed51d06034c756827d00ba000c70281b908220374053823705b63a5c0e585e507e63be41c885fd0bba02ec2fd856904161c7c3fd8741052e0904121823a8bcb000c70280dd05b63a5c0e582370822034c0d0827d00ba01f47508e5a85b7018416d45dd81a606840018e050d02145428c92430a3611b472880e702521bdc3fd87130e82070c14b817102ea09049348e24872310442fb40a788221a043168637014e0f2c28a850f036a124a16dc04700ed08de0018e0500c2087403b80471d2d06e674181a10d1a0d040018e0500fa3c041fa84b9080a08dc1c88141037108de2028ed501a6017413e80b10dd21fac3918ebf05b617747208ebf0006381406e86810d1e31246e4822d046e2dba2eec27d00ba17f414985f10ad2494a16dcebf0006381406e86810d1e2ff4656822d164e08de139923d1e050726206858a814f) (ReplayFast.packedGroup 6 0xd0c2a7829f0f6a2e4c89785db0d3927563538b1322e60cfc1a1832d016e4c424e8c1f104321a9c19f8343053e0cb406181b30bf229945468c53040e176c83649bb8d4e18cc18282c503d2047474786e90202198c330865f0d121a1c324833f06860cb406181b7036629944f2831913a228fc51789d5137610bc15781f90d06295251fc3191d1a273c4da84f7053e266c8e38a370bf2081c2ed907c93a307a44e889b703f20a7c4ce8a3f148a081c29a85db0a9e15b439287b49d1b1a243c349e593c2277c3c389e494cb3a348b94787885e1e1a341c6870d06275e29a91e68dd3198c330865f0c9218cc748831706360c641828e8f023a0b144eb89bf13fe290451982af0d4e10bc3744a5b8e8a205a374c1f914b61a1c3418343050e0a7c5328a630baa14dc37486028f0f126495b84590f0e204a749c4eb0a613a4632f8c229d1f0c1495f4e8d8bba0532745c4e90d313a2627484629d0f198c2cc86a30cf13a1622084cc9d0703bc0b34e818baa1a7273fc633234139f6231863b0abd39e621d84629ce70c5c1884e6b86b60ec21c5c6a30d310e0e1c18019071539a637686c70c09399e02783550709398631e85649cbf1d0437d4e5d8d4a1a6272dc4e50876119272cc7ef259938562e08e149caf1e143db854d0c4a115a260c4ff098116de2df85b69cab07e41654e538b36157a728c3010599393e09a8669092d393633482ee9c970dec724c43908cd391e1bd846a8b731bb439d85b886af18ec2b0855f00aa0d5c1c24e4588721192721c2b305913906334813505dd38fe27884cc8b6f17542db4e3b8d5a0cfa71cc37b22fd38de27a84bc9c6b1d043fb866e9c671e1c22c4e2f8c9619bc716c7ed225e1a7a715c2930c0938a629f853d0059386626f8e189c1f13647074e27a5ae0cd2712c1210595388e14782569c430c041a14e1d8e221a2a70dcca10cdd3856040807f1c291f2e3f887ca9c3301f403d831f037e062a70bc403083e031270ac5370b71384e35686989c230abc18a4e0f886212fa706c08107ee1daa705c04f013537de6fb900482bf033401e815e9c1313ac0ce4e07806e0ef41cc820900d9381670290ad0782429a702c3bd077e42a2701c60b1c0310142fa4dff835a03d40b34dfd81f6059a1e9c0db00920f4a6fdc44109c6141c2654df983fe0ad4163480386a6121c4014df782ce47ec07e84ca800b49fc93780049beb06dc28b4df38106066a6f7c4ed0d3137161af835d0c8136de1ac8384998710041d84c6384da027261ec0b7064922e606b88b8980b0acc1624be185522a56355833e871f037c1c74a7980c606cc0624a71a3460cca304c6090551299e021809a92bf2004036460f8c2e183c34c48b9809a22e24aec04b0135256e15585cd04ed0f6e0db83da917309a404e480f836e4572406c347072d202e076813a8dd31b1c37448098366018c95248078386023c93f871487130d641c441ef806205d40f748058dea1b7a401c40d075d1f563ea81068dc7034c0be80390dc52006368927f011d1ffe06e91548dc7091c37147fd806201aa3fdc401075d0af615e86408fe704a48b386bc8c231004211460d8c22183434c47eb816e0ca23f4c26f0d311f9e94886ee8fcb0bd419647e386a60e123f0c02b070d1f7e0ec81fe8fab488c37847d38ed6480a3e6c45502111f1e094930b02c11f161a980a68f870b3c94947c18802029a3ddc5c50f551ee63ae868a8f67171437b4005811a001411947b181b20272371c08d0dc608ca3d5c68b0eba0cd21acc35906ae19023d4c6a30cfd1e9e37d87450a491e860d491f282bf01ec0af479980ba396a3cbc0cb24d9123e24784908f2b04648a7478fa23a4462093c1a3024d0f9e03383e68f1701ec6614781850249c23bfc003229901be02c806e80d70164035406d80b201b22a8c6450aa1154e3228552812301ec048423380fe08ca0b0c07d02c10e6602f8398811b01ec04643df81020f7a1cbc05f072d0e6e02f839a84230174108412d80b604b2094c05b025104ae02d812a87bb02041ee408f80f6023a22ec64708b9116e323845a88b3191c22c46718c8619c233ac6430ce9115e32384568efb449489145558c8a15522a6c6450a99153e322854e8ef71fcc3f247798fe61f0a3b9c7f30f1d1d363f9874c8edf1fcc3dc46f790061bda39cc8030e711db63f587948deb1fac37a476b8ff638da358c7fb0d611da63fd87788ebb1dac3b4475b8ed61d6a39fc76b0e7d1cae3b5872a8e231dac38847458f661ec23a1c7b30f411d063d9878a8e1f1ecc387473b8fbe1f3239ac7df0f891cce3ef87ba8d87203c361472f901e1f1a392c80f0f8110de3ae84368e471d743ea471f8eba1eaa38cc75d0f311c163e987a68e071f4c3cb46ff8fa61c6235ac7fd0d691bf63fe876c8d17202c34546fb90121a2a37bc8010d151bbe3ff868a8ddb201c34546eb900a1a2a315c7e90c551ba63f3862a8d871f8431544378f0210da007c6c3001d1af635e800e8d6b1ad400746b18d62003a0f7c0cf00b207ba373c05b24211b96276919e8d7f198433d46bb8d46462204ec08301390856032821487d302241f443ed81120fb210cc0650431085e03282168437019410d423d810e08f2266c6810999133e34084ce89a31a0426844cb8d02132a1d8c067076104ee031813a8137020c04d40998106))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5e26e86471f2d3ea631e82c49e273c4c7d4892e9fdf07b42aa41ef834207ba7d4c3010d4e3ea27f4c65f0cf13f96327849d1c353eae3f786709e273c4c48b86ad06023ea605d8fa7865a0cfa7d2c625059a040422d462b8c563e8e3a084569ef3172c34c4f139ef23c4c41a4f7991563de44494f97855e20927bcc64312460abc26f88249eeb1bdc3f786749ecb3ea47d181751ec922b6456868a9ecf136c48948298106021c2e788289e3f020c043829f1e393c56041808509da04840cd4eed8ca219c211bc665046d37de2748e449be302f405d8089010a37dc28b84ce92df190c6f849658a6e153a4b1c0bb01120cb403849598b86248a422c43108b12106044808509ca10ec2684093908202ec7898093065a2112479c12505a9211601080bb027621147818eed10b921161838f1510b921060498f13118a008405d813b064a210478a830510b9210649780bd01761afc34a86a50d4637dc28a85f712b223cc420884510aa213c27a85d521e923ce0ac88f292b3022404380851fde400480190051fca402429085b112dd23ce479895912ca258c2ea81bf20593c5609f8f149e3b173413a4ef78b8608b418985b50e761d5a775c6ed0e66153276fc27501660aaa414c1f904ed024e78988c5024a024c4148b9d8ca20abc16a8f190ce122d693c869c904b0c6476f4093904a024c05d832d116925e631e82ca916b3c5434a8b9c905f20bc2e285c1131520be4bc85bf12f92096455809309aa1a5c3218f13118a04940418087055e194445a882f062e0b543a5874d0ea61bdc3b1911f06660a1c1248275104922d605d832501063c5409f8eea90733bdc45a40938176008409d8df71e26024c41c8841065a3c5278dc6511e353c560418f151def3bdc7d581791ef1228e3a9874a907302ec010813b0126391478988c5010602144518325107220a40ac88b49073049441c81591e2b020c04288b4907319441578643107220bc21884d9062e0b543a587530bd61bdc88f85af109d228e462812511461ab429884f11156194415791ad1df3461c40948b59df23f92456c75b14ed228e05d80210276024c7228f13118a22b44148f1502b2228a456c0bb004204ec72281251159228e041808511463e9a456c651055e22d44568844916b0abc45a86511072129c78dc2d50cde3c660f087f89e2f17941a148b58ca20abc456c31b02b20c3c8c3875491473fa40be8f74812702ec19680928fcf1d043fb8672831305643f3830e8127024c0448071027e1a6419f85bd023a02ec010813b1bee3c5c09f81010c863c4c4628f19105222b4451831b09b6056421886fb0e1e1d0c0c484bb037e13c429888b49e33190c09282af0ca23bb441c882f09b20c5c8c386ea9e2f04fc7898f188127024c78b4f199dda210278bc13f1e2602f477688450d5217dc42a90c30baa213a049c021017604fc09d8f13118a0474049493789ea12ea049c51b1bee020c0428093126e2104801902b02ea3e5a6fbc089010a110426840938126056441c84a72179024e28d808900e202f405d808520063f9429080931bed1e2e018806d25e61e2a49bc937094e256278ac8ad094e22d2789c083010a3c3e08a81948d931b2422c477b8ef6204a786c0b305513c2e36386ec9c6738cc3754e5f9cbe115a783c6431c353c0e3308f018d4e19ea77ec7f90ce13be67d2817d1ee13bde0b981751ecd3bb60418eeb9dd63e2c0ba90189dd702147fc4ee783ba085a772c04f01393b8e2e185e30dee204476a4edf8b8608b437792910619078e0f181e50c813b7603f827b25913b6e08c82cc9db3035c12f809c9daf06bc0b34ed58ca61a72766c40f07693b2e20084249d931714748486190c21fb2763c537227d3b162aa8ec3a27a19c2760c31d06693afe1d0802c9d5b018c75645538a6e154a75ec05507113ae63218673063a328275bc31d051e451275ac7cb0b693ace3018eb18d8e1fd2757d2bd09751c6625787190db13ab603384949d4f12e41ee4ea58e461cda751c24702bd3a86370808e9d3f1d1437d47cd807e1f3274ec4e703353a6e07d91b882a7016c0a94e9980aa00b274bc5411d2b199c3204e6b817217da716c0b9042e005c03b4c53835a03d409d4bff880e39aa542c1af0649299671686728d0718cc34191a093cb126485e49bba25e1a6a374c3070d4e198c19f8343053a0a7c19680c3036645cc183814d07aa1092341c6e90202198c330865f0c9218cc1828e8f023a0b140f489bb13ca0c5c18d831913ea27244fb89af055e10bc0fc868313f92796193830513ca29944ec89c7063a26b40f889950432081c82f4a6583d20c14343831f06422e0c5fd8bff160e45cc0fc8a851802081c29a8e910f6a1c942b7856d0726176c5fa859f224d27964e886890a36279418f8bfb0d122e3c3c1912f09ee0c7c8d28b8293a3277c18f8bf8937718cc18282c5023a1ba408086610d1226ec190831b13a229946298787161d314e33086e9060a047431982c50d4e26ec190831b13a229940f481f9068604043438287053e3a3461d8c531d2314d42a74c538d121a1c3de87b70e821f645c78c3f0bb6180a5c7c42f09321162532c1e90d0e30ac58681f9186214d42a78a3f8f6a275689792b693a3192433186e9060a18cc16281e90d4e26ec18d832113aa07e451f865f13a128fe3438b8f0a6a) (ReplayFast.packedGroup 6 0x7e340816d005247ec06183ef035e01c200dc01d047e006c05f91bb246a018c030825d041e039c03383b7003e1a0406083ef07c60fcc7ae8065069e09f44a3840b0a3211b40d38071250e1f0c19650f5836243d292fc6a50d7d495e08a894ca007010c80152558ad6162c48f52538e72095a928c1ed0b923a42927c1d5043149363028eb10ce9492e31f82f09017202c0a7409f81b2027a108c1d1042127464e88317063627d2924c317063627da920c4d92481491e86d90e70b62423a922d245248e17146a852479aba49162df85c11aa5490e5ac85c71b2111f624e842f08f949062708a1ca47b13a4232523b8cd2199c1d952398bb6175468752378cce14ec2c0523381b60aaa917c36d155542b68568602a1eb03f487a515d80c203548ae4a6781aa299a916c1d703fd48a621d84cca44b06c474151af89b646ba910c543005926ee32589baa43f0d4c3fd51258ae6449281dc1dd04791c1e81d82210e0d486e1828678a43313ac90bc6a91ec148560d9832a8c4f176c34e88130e9a1de416986270ad9484e31786350c7648460ef8216a41b01f407381a72409480e26c843108ad47fe2e28600900f00e440351f98d8a19d274fce9f0a5514462588510a3eb13240b451db8346034c0a9518989e22182885c335220f1d8c87fc7f12599000e00181011e05423687290d90b624232822c1ab08ee04a27d8d14b1ea3396c1c24011816a004404e4707843e411237ac6f50e0d201e0be8806900b00e406588049e87019c03286650b0d251e27880c1017e019c0318061003e006c31b862d0d02097473691bb092e11dc3bf89469d5b093404849538a76157a49ac6c70eba180c3438332921b08b488f48ed8bb63b52001c3b9018202d400f801111da000c4868935070a13a4211493580ce0184498c9311e8a0f048624931877e0eec7a1490d800623b41dc806700c23ec47a390d123fe0ef4864400391da000c2788ead2312138c274890d126213fc49a4931800613c475688ed09aa46242748931060a243421784590e821fdc49589418c9e19ba498c305128224c4254895291db462400184f11ea21aa4298486f91da21ba87dd0fb0782442273dc3bd077e4402001c3b91e06462473d9107077a0efc00191ff0a5a43fa001ce7b220e000c8c4479983a21e62001d1f9077e0ef400183b9018202d434c91db23ea4402883c067220e442c88451079cf60f048c48f03220e14b48fc80030772019c88590fb0d32476e06080b523b61092885ce7b23123c0c883852d1ea2000c30649418946126c4a0510780060ee406080b500ce441c1e090f9221647fc8fa51f98d523d461dc80c1016a1092430c861259939ee8c48f031ea247e405a83b9018210949018e7b077202d4060842523b614ba901d20300ce01847accf5907763d4a901c52d1cf618328fcc0b5077203042128e7b0a5a01843068f5e9ec3173434c4e7b818202fc03380630c6e18b43408e7a9ebb01848fc839c9ea30ee403380611eba3d5c1dd8f511ec247fe00f801108c20e127b0c0611ec2102c1dc80c1016a47d28fec0b505551b4e3698350a3f303040328061003e39b4003c00707c5211626c8844a3eb183421251f38b1647c62e89130937719bc4dd87eca3d7047478151e78a6e17042a751e38a76158279fc63b0c5e124a79bcf3f1e6d1e5e2d485a70a7615922c4c07d0f2d16162c4862f0b0947860318061029946261dc9188900b05f440251dd8c961a6a8edc01f0022172c1c351d9869a0f728ebc4e50d31201604788050211475626e8526a39f172c2af51cd86e61bf43684fef8b923fba8e5c29f0685471603080630289468e26b927aa33f0dbc35a51918b9e1a628c5c42f08ad381e0318061060a053219bc293066d25461a38e0691db23b41498950a07740ec1119058a313030405a8422a30f434c2b590e4a2ff46948b7c33322db1d7440c4f3f843a3cfa8afc4e70d314556110821f208145462e781f91cc20b128a7c5cf0acd453629d8586a293005c10a513389ce0672894c34707760e5a892c40f0761448e05c85faa2330d541f750f5898e46e2854c1df042904b60d380e7025941ce1b18640a0e313248ba421185020842837c18f1d051f1e0d380e702e61f1a801c0d500ed3f260a8830e9e07018c03081469e0319a432047c18f820f5a4c2c43d070d260e1b6896b8a6e15324a6c2f7235522f61b68e568f0f13743c3487b8a76400a43cc2b702260b2a374c37706fe00b212dc5c9063a07b4145825a8beb3c4c18080bd017622f42fa8879065a17ec2ed90c28beb22ac2fa887b1e260c0405e80bb1e06253478086e9065a145c4b584f7217d24a67999061077a418a2fac207060221ec7808f131e3e02f42fa887b117a008c10a80930176009433080a7065a3f24839906f20e2174c239894e917b3c7c49448bb8bc615b243dcf131e3e21ec41485a090fb414c83285b120d921ee01182151e263c7c180887b117a21f4854898490f73c4c78f8301117621e405e887b0bea174c87348bb9e263c7c18080bd0112021c45d908f21b617d44c185b121cd22ee7898f1f060202f42fa8023042a42a445d90e6a15b1dbc3ed48bb8ba622ea854c20720d541f632f902d8d4e19e2815c36708cd402604180850329386e32184ab09be386a802d08f1f26091c84f4f139e262312801c5910abd)) (q (ReplayFast.packedGroup 6 0x4d2a23dc79108f5501631484baa69714dc2e0934aa80712842538b50a8030d9c23553ad863a4eb24b2c5c112c94ffe39c8760a6c3110c2a09360a7fb110c74b52bd89ba13d449b92bd234944f63b486da8d931b2433a49658cde44f44b253ed8f6e1e144b293ed08b14fee1b68cd6a7f30db466751178f7e1cac88b516f8baa45ba9fbc15b0e0a14129fac2f927e7165c8ab53f18b820a4c8568964a7df195421a84ff1d5e1a7a3b7c76f1d9119e6351866305f219e29f6c10125a94fae33086baa7d301440ae53e78bc62cb29f2c5370b6945868b0896aa7c7096439f87bea7c314e432d85d30adb081c2b6439f873e0d929efc02b08954aee22d92bb12d54f76080845ca7b70d641c35329a64e4ca29eccdc5014d4c063229300a7af1244249840d0a294f5608a82caa7a7110c8a1524d852649329e8c293163d4e5e2e385db272d4f3e147828d153d4f3618092bea79716749dc53c9851a180a9e3c4430c814f162ea9384a7871bcc3b853c185f246aa9dfc79b09754ef608f93bb83fa0b2a9dcc30722b14ede27b92a8a76b0a4c53953b38dd2157a9d8c5d525914ebe1bf8562a75b0a2c8bf53ab8d260d0a38ec6f70e394ea620483e8a74b14ec9d24e538b96394a9d3c53b0ac54e961d49308a747172c986539d8b96159a9a4d34927394e8669285c3167d4e7e00b802b07094e7668f84d71a393a5629d8e94a73734fc2e18b42926f10c449b53999a92170c5a24eb59d6a19c2921d2430b7e170c5ad5397851a4e12947cbe9094a2eba77bcef7191949f614583329def12ac6344d83978e12a45d44d65885e397a675cceb1dee4a3c9cb4d0589ba49f2675cd6519d634126b2cd651b06128c66f4ceb893a12a46754d059a0a126c6d253979ade127c673539588124e329c9c5390ba616d26f9c0851be54e460ce80d5028d4e3e05c82a8a3d3135c5da4109821247a40e1538d86aa0fa29bed37d0b8616fc5a6538ba71637242e18b6ea71716fc2e38b6ca7034e042e185bf17014e266af85c3169d4e1e276811708d54e1675992cca707161c2c1840f075d26ee27b84a113754e066f685c716fd4df69be8d5ca6ff137c512537d8b8e2d2a9bdc04b01314de626b8d3ea6ef174430c5375894212ac677537389ae34ea9b8c6670a8619029b7c4ff09ea36929b6cc7d09ae31ea9b5c4d7133d4da64fc84d713f54d9e1b38ec2a6cb44f433753638b9614ec2c6855ea6c319943205283a5064d7e291851d26bb0cd48b691a4a50719cc93387ed0a3e4a0a9adcd4509be28829accc7d09be27ca9abc4e5087601540288468a6ab0a2c8a253538b8234829a8c6c50ce11ebe3d78674a5a74b4c2464ec38b823b0c4b54fa38b921bda3dec36d13063e8c3de534f86da33529a6c5e30ca61a6a9a5c1ed227d4d2626c84dd1a714d1e351859f0cfd4d1634b86930a614d0e27b869aa68314d4326913ea2df45bc964533f8e8a4cea99ec4a7141d4cee27b8524a673199c17851d589ee475272fc6471cbd19e62c98678a66f19a409a8490a66b19941d4848ca667193433853318ba24b22839c36120e54cbe2c6930d0b0a48dc8e3532d893a129c6ce53278b824c9a2d9c5390bc616ca995c0df05494ca66a885c916954c9e2e18b46a64b15942b0859b07094c8e9918a1909be347a991c4dd09c2287a990c04d01354c7e0df87aaa63b0a1c139531b8b8231fa98cc21d06654c5e2e08d44a62b17046aa531381b2026a988c5c114414c3e2ca8584a61b14ec2c68560a6170ffc1f453098cca1602983c35b080e0fa2982c49d14794c0e24e8da0a60314dc2e092fba2c2153a97cc6650b154bce0ac8a10a5e3195427f927aa5c7296c29252df81860caa96ec4ab0946368295cc0c325714b6e06e8076a5b317147ba52d782a20662969c63b0b014b3e09a8494a593195c34e52c78cca1232962c5390c9a17ac7d552c1a31e383a95dc7410f7907961b183550abd075e0f281d70ac14ae611f802b07dd4ad695492b3a1fe204a958c4450059340e25384a91a054abe31d862f09194ab62ed9130a55706b407a816892a7163c4a952a98ca6176c34d52a79d92180c10e856ca53b4a746c8529f81be0aaa94ec5db1b1534462ea85e31a214a662ea85e31b194a3e25084ab19b54a2e2228640a50b13d44305283a25e4692940c5c1196549f6253845ca4e7202c0a6401d803a08fa938c5c11d8d10ae295842b0ce916ee29c85e30b7549be27b8499037e475695b8a5b23a948e61b691789a2b48e468a526d8baa44c2935c4a5093233ba934c1bf24cf389c339526580aa09e2931c6f71cb13a7e0df8e9ea4c3171434552558a6e457291ac4a5094e285a8fac4a5094e34328ddc64b12dd46be1498e68a2bb192c89f47cb8f9616da2dcc6450b7143ee24f8d6a9ebb0f242c585a09def1294253849919e5189e32982070c4d313e2f18c4e9d5b175471845b98b8214dc2dc4e7b9bda17146f24a658cae2992403c0cb100d39de18c8ef69ce3033c0e146e384f61b8a737c12525a511f6327847c9ccb020c8ae4e63863646ba01dc03b1d5938de73d90fa930717044c14c6381be4c42260c43509812e3e26b8e36952706c48fa49478d56472a2a9c5c10aa51f0e0d98a9287c713745c7434f81b2318a093c05b024d08d603e8681010239c48ba8e6f00fe399497e8e63046a39dc31a862d24a9) (q (ReplayFast.packedGroup 6 0xfb403853258a7e07cc2b04dbb857646e26cdd36f1b3636ea972d05f043e3d02309d28900e1075e2e5827725ea184c0eb92868c27172c13b808704f2155c309819325ca1a62986c53f03254bfe2218364800b001497f52f58b9609dc2b2853f047d4a2e33493c6a50f08fc13b47a789ee1e9a93ec1d52361498e1598e96a36f08b41295123a85a12742548c6a9e87141c7424f0fa0963e4c125908e8bcf136463b439d80ee051a115c39d0bce08aa784c1171cb53b061bc843d08d139de2e18c248c47188c34f4e678b86320a627c66525151c6e38d853d0ac12c0669484dd1a99064e2e58192801b0034008811503392a36201851694fb137463b477f81660a9238dc5610ace18f49de838486170594a1a400d8e3607f418584eb09da139c26a8691002200346758ef70efe2a34a309389022a495c18e8195251e05446a1861d18aa37646ee82af0a72178c73b477f8b964d8c2c6853b0cca3d0c1c283570c820094a39400d861613b40069389157e2d3c19c84d526aa321a19cc6471a51003638d877f09d613b427386950022172c00693630b1a45dca2d80b72372065416190de801b0c2c008913109d6139c26a833924ae13ac43084ed09ce135400681511e1d003633a87f90eba1fbc3a98b0124fa0c7453e84f500190ce633a87f70e8a190c9f394570a4a13d49cd833917f91c6e008871a951b4b343fc875d0c8638c44308a8d0a424e64627831724c51c6e27591ef0e35217e891945a8fcb425c7c5824d20911dfe273830b002247dc3bf92bf022a0adca1e477f86161dfc2738011058606548fb91b90bca3b023bfc01106160a9405b871b822a139c0ca8e9b05951c563f582a48da702e415245e7a3ca217c123835086171aac00885cb041e0c2c34c86ab0332067495092f486730c64931430b89ce1aac00893cd022a0c0415b8195067e0a660d791b8841f0c04a2141c5838a30442548c2e838b129ca384193802e00ac99240c181c604a200dc29f04f1004606086ab0022172c27681210d3218e49de82cb03f21ec2008c0c1003607e402686ab0106004404e80b70172035ca0587e50681006e060801b0326394200dc5cb261a1aac1979003010617f40b886990c6a006c179830b0aca399c0388339073a0a5c9438f09032e083c09f81a104ba039c8db851b038a1c5438d920f0d8205843bf86d3048202541398299101e3b9c2f346d3a3ca1b4a8dbc62d0c6e0fc467591b709253c26733807122ee3c22a40c5b1046551fe01580270d0246e478480c31cdb39b40384d838c7615925d4cd8309562ea29e9d3d31e0149f633a87f90eba0c7493e8ab6a7a751bc9e9547d863a49f284dcf47213608848335415836a051a25bc0b72829112e3a985eb096e0c3a079c44b01e60b1aa3dc217236151760c7814ea86710341d840c181820134a1987b09d8303d40a340c18182172c2b2863d27a92a365448ec128b92a2618b833494fb0c7496687f90eba49f453e8a8d15164af45445479862e29da780c2b31e013dd618c8a769603190ca2e831714ee0c447ba85ad160150cea19863d03f24f52a3ac4e728e950ce2e580c1286551de0978146a8eb11240b2947527521342a3ac4e7287213341f4816522c92ea65d18ba9094e2ebaa2dd45b0c3151ce31982b328ce42a41a98586a2ab199ca2986409df3195c77c91a482a7038c0d181529e770d4ca334f2b9e763cac8aa9038a8e312ac605400d862249f4006546f8cd24a2aa36c5610c7a14f429f82cb28d7043c01654699672129c59b40c18182518aa33c2b5056e00b2a32c6431ee9514e15c9452a8c7013c3d85461967a2ddc2528b5ca8bf06d40a6545d962e178c58c53e7a7ce2cba962c6432589513e22094389e77513c79d545b880a108aa29c2bb005931462018422818307e4027808318a2399c1aa938d0182514a6cdc4f71b355166278943898a3172c628827328b213b408b945b0d32184c2b0863b08c9516e03892ef032d51662e58c5104e6013c1c2853d0c2a1582a2bccb70bc632d2970c3170d3e4b841884c51803a013c0418c5128ab0de4a29c11728a321e416582b5005931460278385005608fa627cc4f18a1513e111821d1e65513618b9266a89713dc430416382c6065aa24cf4b213e0884835544789e24acaa22c1f904f146c633491b0a8870454166528fa51e2f3a77bcef718ea325c2528cb89def3bdc25484a718dd51062548c0ca87f0c141664f3ba0ae455479d4e5d89d63972078c0f101e61902a0cc64b283150f68dc8194a8771a540cb543989ce132a8bdc2af040e45ea8bfc29322fd50de57382071bb150d622484cca86707e42b252b3a5664772a18c6451d8611449315367a6ce11aaa17d42f09521274677542f99c6128c6b5542d98d2128c644542ba85612a424e8ce8a857358c2518cdca8530db48b054278cca160aa12cc53028d222e001888a87670d4c1d9542389b234faa10c6670b05507e218842f1931507606783f312a14fc62ea93f0a77f4efc377541b8caa11ec34d54198caa195c5ed5417a2da1a728dac65f0d4a46d2757c65509fe10d4757869aa82b02e428c5279a4f223b2a09c36d19b150462768464a6ab0c749aa540f8a7216d2a06c4a11acd187627a8657234a204493d879d0c3a44e2a05c6ab230a0d0aa04c6650c8248862a09220a80f4dc401647918ca2) (ReplayFast.packedGroup 6 0x3dee1d4914c941b0c7c18b89e284971384506424384963e247bd82431f0d553633382ee867b0a7c19e479985021e62aa5c37907021184a285549856e043c72a53938b7e4e4aaa3c37b08ce18ec72955458b9e15927bac2d508e24692186c22d055e0c641864e3f9eea054471f8e2eaa870c6460f543ba8760d0a842c31d1f45411e0878196a07f07dc09182ca849740fc842824b208d40fe1268247207d550634a819ca6171ec400c930aaa7f12842538c88aa7b529c10d512586a64492952c0df254954ee20484c907dd54e62bd857f0c8154de1e487faaa6b033c036548185065202a99c60b08511b3618b86cc87371c043bb839aaa6325348e3552f836e0cb2716c1b302750f7e1a483de87630f342bc8e2d07613a661ac8e98aa5b02e42fc5149a29201da752c28304663a942f6479980fe1e62a95c26928c544961e29124812b02540ce4f6f9966129c6474f659ede3d92a94c48b0c8120763348490800b01e414185b107ee2074002478b81921e2a74fc31f1d3d549e0058396a3f7412c835821f1e9513160d884c523f5549618f831713b5060e0c1825aaa470c7418f89b09d3b012403b4e4389c2348a4a5c2f71c8524e604180851d3924ce499849d094e252a499c933094224e2a90c42f093a11628c6c673231a447a745c6a91d15547e2748e46aa3b245c26b8912aa370c14a5d518f8d02138c34c44bfa31e12fa75bc5c71d6d3c7604180871e39236611688d8aa3302ec194551790521dfa74fc4df1d3d0c9605d8f13064954560ba81c2aa2700940098386aa231104269550f8baa4e12a86c6330589542e2e6838aaa1309dc00ec01d0bc1541e64684df13e94d969b2896aaa0b137c26e8a30aa07540c26d84d913bd540e4f184e118594da69b484df09b6329a9bcd3791a91540613b80d781ae026aa7fc5bf1e0d505ea0b8a88a9fb0c8426f86f6a9f7097c95154f98b8a3c1a78fcf1f1e250e961d284929d8b171476254f7a40e1e4a104c209293510de06c83ff0849003e21b800ea9eb14d477551618b824582713c6511c4d53ce8018146a84f509c97c83a90b5149de32b831b1169196e740927723cd15b632d856c83cb07941f44e8785f23a1a75ac5390ba63ad2a78c0ef152553be18b911f06664c76114931ca9db0c5c8a254eb83da479aa74c0f1005946de18c91b68fc3005c3f053c7856a0b1282ec5cf03f2478a81ec5cf0ac13cde9e3802c9e33194479b8f1925993cde103948a9e5f40f479b8f2ea07b40f4110821f208d40f681e822320b9539e02c80d104f6056a8d4c6692351475e34091d6a3bb13d48ee447b885e195495b84f7093211ea084c0e30346042206ac04301a953961258b4aa9c701343d854e1930612a49b251cd80a6118a7f1c2af06193dbe8e68fe31edd537e2768468a9bb10e423151cd82fa3dba7b5c17d02e63daa7fbc07f00fa3fda037c03706924734064806ea9b710041da46cd8d9a447aa6cc64709c21bda7bbc7fb003201da7b7cf7702e63dba7f1c1791fc53ac67588604a9af0b0c1a14035806a01b2170c21b042e0b840ef54d580620232a69c0e70251078e0f1823ca43f19b42d443998786487a1a6c34d07e60e62a68c03100d9533e05b94cd81861092a65c3ff2719532600a94c885bf0b9c16f833a9edb01fc03e8f6ca99300a41c354c78b9e157aa62ca0f09ea28328a3c1b5228d07760ee8214a987101c1ad80a6a98305749cac2b305ea01441634935879601da476c5db11da0a4c40a893510310b5e1b184d1099a4e542b1405d80b6017416b54bf8b9a09caa5ec135029905ae352816aa977198433e54b9a8ce00b408582c68d9310bc24e86c8a4fb0bdc159927d28f54ea608e84668d3719342f1869a86c718ec26684d106c64ea23bdc77b0d3d52de34084e7071552d618f8334a41f14140b0920f0f4952ce39a8814a963111424954af91da49dc76454ad85ea46aaa55c4db29530c6c37b54a785ea3012a52c29f0d560d02a3dc2f728f5522624e94890ce9528e25c8feaa94315ac86a46bd8692010435e549f806603940b980cf02c24a3c036549d87f244a2a4dc3f3069a0e5aa4cc3c31005525e07281a102c1257e1e0895e9ce314840d28e70a92b03d4549522989ca48a2a49d16d15113f261578fc8a923430c2b590b889e7056427940e981d2038c22c548f86f6394a758ceb10ce1523615686c2a9170abc16954898fde521e3c2918aa54f14d42e28811102620543db87790d8e4a9a9c2c28d0b8e4e12a42c64d0ce21fb489788eca9070dec73c54738b960dec43d53e583c608fa732c5c127c925ae2e0896a819b06dc732403b819a00ea992c6a51d253d0e2718f428617139c185512d8b9e4c9273cc4e51cf13c46331912c9deb1a047888ef522ea01c23d0c07d0f4103060d180c09f4719147d154718a4a296c34f546f8c8a1bdaa2bc3a90929515602983849c4f389c338543d9abe16fc6b0543589ea4692a16c0c30bed502e71b8f5ea7cf04e417853c7a8a651ba1d6c3ad0bde4c2207fc6310c6603fa06ac0d501394e6e29e83790abd179e2f38c7aa5eb159c2b0853d07094a3e90786d0975310c422d471b89e214c20ebc1b70651064e333858680232ea4947400d8022172c00681f904ee20a497a819303ae00742abc38128a9064e27685cb001a07e4008871b25ea155c0c99286a6df)))) (q (q (ReplayFast.packedGroup 6 0x470c10a96098cce4702b03c45529ed5816a5f8466a3830acc8e05603827a2532b00c43519153f462378fd0abff02241b0958cabfb0c6c98055f78d0257daafdd121275157de3208449889257da958c23708864ac2afcc4eb032d57de223802ca4c704f44a682148987130c264819686c30d8493155f5943228a450d92411fc957ce24e84a715a1150633381d50b021504ac655f186020ceaaf7c31f0f550e6e8ab8efd249d04ae1fd839b025557b657a8a7b051e2aa2af5c175106957a697b90e6aa9b470c09e954c9d6b193475a55e79b02377c6d984991b2936a66e884f71b5108ce0e8828104654a3e359928f2ba1579651384df1a95578e2c8923687630ec42bc802b042d57060d78dfca9cb3e4c847904b248e53928add5c122b5578625484a7167153a6030804529d1577e87394a120d5577669484e11451576e0238df8abb30c845864be1816e06cc5f091f6abaf06540ce84e7053157568d58326aba70e8c2c555d18066033c03555bf81be10a2393d1d90e4e526a912c5cf0b3656fc89686e8898b43d491284c508c9573e319863d0b0557366aa85c9169d572eab5858aab93194c27a869e8c570db43154a7194e245ea451ca77114645ea8b0c64522c144e63a9879d061e18a489c55bbab761fbaae3c4db19e957162538844a3c716448f146238f461d0c3ad88170c4556feadf855eab8717048dd55c1a8663cfaadfce2903f6159a9d9d12d276556f6ade8716a80b056426d9404ab7b48fca6947fd81921ff2002c1750342032c002529387ee4a4aaddc78510894c7e26f931e8c47188c9b855b9983e137c4ee55b7837e52d2adac1bf15113b568978ed4891f11042475507aa0e138426e89faab6730642538c1eab4b34942df8d26aacb2ae42e28abcaa6716b41195417837e505a940c3630ac932de9408cb6891f123c2654ef989e2049477c448f88823a146ff848eaa2b144c79f54e78c6618e431f93e481ef03dc716416782ce134207dc0fb02d9534627a8e2ea97f043408d802ca93f0684a8a48bb8ca622eaa4ec49b2b49525e0d0949ea52f00dc94b53438caa4d0a8dbc5c3236d51d603f94e6a777009ca3a51d987e6476297ec0df2a65464e35391929d271ab474951d78d56475a77ec2ff1df94ba609193baa513172cab251df81b64522115d20b04553db606494d09deb0a7ca5f4e6f88de5272359c173292d006e2e6801a881701ec7b64351835a477a14bc0d91c15097631a85950c5a16041e5858325d21a0494480710f8610641d4850f08160a5c1c686b31dea4bf41a885b107e239bc12e4f5d9eba16a230ec4d70c393f963238fe48c57191c31555b18b9a4a1a95dc5c12575483602d920ca8eb0054a3a5371862e0c3a0b1c4e702c524de26c893685730ae49b8532f8b964cba674cce909ee33d28d3c051234d54560659514a9a7069ca6954d5848e53522f0c1af0bc1492e318924aab5f172c2f783a7265d56063539580a43b0d4c90e442b823a3912198c331085555f6abe86bea8e313dca384def8b9a37baad6c4f71bd556ae32e83930a6a081c2b755a989ee49ea3a8c7511281569e0928496a303193c25384dd230141f62cb907cab4b137499f55a38ba24aca6f5c1bf1bd5568608d837d08cd567e32985db254e4aa2719c6471c6545b632a92e722da1a7aacecf110275566e1ba8462a77f136c0ac93be9d673acc33852d38cca0ea496953dd86ce4f72accc3a90cca10e4246559786ce21ea2ffc5ff0665464e32f9192ab2b176c29a856cab270c842e386ea83130abc0c45591863e1baaac7c36726c537ae8d2916d29690cf6355833c9bd337a46f585e31bd937a62ea85db1bd154ce202953289271994249558d85ee52e408c91aa917714e445d50ad851a42b2ac5c6450c8e338294dc07f2535484690882f0ab13172c2b055878d461afaac2d1c90551560e17c8c04ab030c0cabfc2c50c6619eaabec4391c8a118c029838706a604fc24953d385664f4aabdc327212d55e608a814eaaef0abc2f5557583d24b2aab9d27d294d55c68d593e9a7d230128eac49923a955bea3286751c5e1fe428f875d1511503e2f1940ea85312844a053fba7f6349a75fc1a30385393e2e09428903b207472781391d7d50168d688110ea61e74a02830e935b55bc4d78317135955be18e831913b12ca6190831f165155b6190831b16393cee0338f3a82cf059c0b681b1099548be9178ab8aad737141d75569823e043c910556780a60e22917d22f156155962cd8560814b12b43c9876d240e1c5c1cb80ad014a070aa7bc3f90a4211bc1cb94f70959558e1e48610aac30fd42908504a52f0f0473892972a693a9e1fa8ea683370144026819a84fb0164110827d24614e4e1169392a3971aa418091caa80f0acc9319406a3af17348eb4e639c5207e4aa24e1d86363874731555f81de05a2989c04b2625557615692d4aab707e4aa5c6972a96398673082caaab3519c7368640aaaf129c78350ad8b8e176c8569250a0ff0c6c783421fa0fe414410f8f629dfb198c33e472b8e563bf2aaac59d2a1a19f2aa9d467059555464bc8562a77718fc9dd53af8a7616449d75395a72a529a7c4c2b305ee04641644e4185660bdc72043ab826a3e1c109954f1f12110c1d58492aa9f0bdc6024f8985ee3e24028804702953e26016810b12993e1e15982f72361) (ReplayFast.packedGroup 6 0x3f7600194089fb3000cab4481d800620727e5c0032a953f1600195589f13000ca034f738006489a74cc0031d313cde00192a49e63000c8aa4e29800638a2781c00329713ace001946c9d27000c9e94e398006519a2abc0030aad389600194509c2f000ca2946e980061ba2106c0030419381e0018e16901f000c40743db80060f6a64bc00323091e560018794931f000c8a140c5800603124c5c003226d00b6001802c930f000c890497f8b8a335a495d52313e20c8458f491d89b2333248ac317063627c2485c5c119a924262708a06920f138426e8a0e9207193c2178f070cde1fbc3c295770a92462a480c2b32ad5238e8fa8cfe8f7f17242e08b3a84971364125473fa4a207b4145873f0f7d230601393de914f0c6418b8b1e914b0c644b7488b99ce504c686487f8006047ca35486f84265082433c42f1c6521661808e3a90a34344833856b21c1212e3568342907713c47494833885e55da05ac0b50595207e0908e250c7e537a3f3c1211c4a18fc23247518d563de2102c2af040a0b4a38cc7190595000e8f0830100051c6631f923c8d8b1d74a3e44b58d523de21f7c15128f102fe25883ee816b18fc234400f896a003a030c64d017d000e8f082f723c2000c03080b5060a242205ac00300c2229405a800310ce238c445828b063a19449a840b58006018405a88a50ca2238c2e686710fde1fe43db87530eba1b14a7788c08d8b000c0f481f91202479c48140bf8b7e174c75940b580c2000c48388e30006018445288671dda0a4c3fc875d25ce2302033c4a10ea1018603091eb12150196328896e80c7466c31f8e2480c3018408a8f0280c3229c03380631066019403080b5017e214441d84951e7e13c44c592b5109502fe328867111c60c7c36240b580ca1274030883323fa02fc19590a280c3019441988a711c6018c03080b509c2051c0808719093a1f9ca90471990de019c0319189092902d640f829310a1019641988a723c22454182891d11c621648f08003016a019c032806300c221fc1558207201e3f1482c8f31037e06f40a382c320b640dc2398719006924764c7891d11c5245641988e31c0e263c48a891d852621fa48ac8e31066381c4c78859063e261c8f080b500ca018443f82ab1e060b0c797859112fe1714a6c8761066521a68f694d29067381c4958833122a325c4344915914e20cc64b84e10ce61fbc3c289150b2a247248ac06700c23c0c9ee83d690d33cdc4254833914e20cc7b988e300ca106448a8869094e06fc71c4f739c0e24aa79bc06700ca16548f885849cfb19cc736c7f90eba56da71cc2072029341625387e71a092bfe2708afe99d31384a444ca58cbe19ea64bc4a7083224525b0c5c127d92bfe24e918a9493047472d498b80ce0194ad192f8929f0c6418d89c491ab1a541a145878c7a18cc31c863f2152161a0a5d1990c7a18cc31c863f023a0c048d58e5108ce119434a91c511aa02cc0498343215217d40a583d30b0e0f1c16d48d5823a39448cc863f08ca0c0446a894f131528f618c831b1361262e34a83430bca053a4becaf70642271a4a7d5a129720dd4afd48d5856a46623a3c59d06f619dc34986951cf9175e2eb86008aff13b4235457b8c5e18c471c456d8e6a15b222fc0f108be469a1d8cf1915fd0b8ea018b61093a2d5216cc04500ed0b2652484ff1479077e0ef82c901b601dc02282d908020ebc09a8148859315f446a874703be0b8c10982d90af615fc00283b1059123560ef800511aa0ebc05c893f9f1201da49ecceb21bd235672081de91a33e4c0be902087630114a7480b300ed077e10a83b1000a0b6446883af0afa477c46a900303ba09c42bf81df088245d4a7248d58e8e39b2468c0b922910b66002814305b218fc165473f8e7e46da42ad5e128c10b6698392db002e48ac038953905b20852427c74700e10016023800525b520be67484f5199d15068918ca50936325a1cdc39b21620a0c841439b84f609fc849400587aa0012174c07b01023dca03ac085227657dcaaf4005a38654c40ea804700c2042c08a807502ba00142e682e9017600b48e383a30a82182c79b42e9aa62011c03a815d028600144a382c1238e0ca4aa64005808e01d4a9881d5022a042c08e814307360404002812503d201848e386672c120ba405e882f0bee57a4427885512fa235449f898b09c257f242ac5d5131a24f446886430c96138418d86c924f6253c2789456909f213c2ea88549f8705649f742e9a44200b41d183e10b0101d60ea8215237a01d41e5887b0d2e1a4c9b195e3080a0ba21b9c6f90dfa0dca7dfc28b05262e027c2c6450c8e36227b4c07f00f602047c24f3794ce583278ec4e908d5185e890846884bb0d1c12e4391a5163cda002c1d524c6075410b83d5000a3f6212ec05f07f6496a002c25d03aa0f54023806125ee471c92b8005074652e404280831ed23f0caf58fbe800b578c2a0815d010a021c041808904823f847b48fc31fba3f2c0028fbe84bb09741f042e9884e0e44298425d87aa46f40ea804700c20f2c12e8f3f239e0574174927d249d0ba695893090c163c7212ed1bd07aa0f2c20a841903aa011c03091c326c605742e6960b25ee471c17482e31bea46ac95f811d2626583c305861704ba15042c086992bfe021431d84d309dd583e2e681d52c1b08fc13a560b83aa)) (q (ReplayFast.packedGroup 6 0x17416981a703a20a040bd84fd24ce10dc19981bd02ee3b7483f8fa31d7654ca27ec1510c8627c4634815909c231b44818f4318d505ee33a87f90eba38bc89883fd0fde33845088c7129b2499c19985ad049206f494d40e9812a03a408a83011ca2251caed814e81f70c647d140e981f62e843288171181205ec3d080e909fa3bdc6378a650cde512c27884f50fde31ac636875309ce3f2474244fd82e213f466f944b086e336c43084f10a4213d48d98cdd02a2139c74244fd82e210dc18ac4a7199d03a615786510d0e1a247dc831711ba236c77b8c6f14ca19bc78d944b09e213d427e87ef0fda31ac63687530f0a1d242738e8501d20b4c0a8831503a204a437c8e5706d6467a3d0cce1233231c4471843682f7302404a8327174205ec27586a9114e3d8434081899c7a01c20bdc4eb0d5204540cb815114ee1d6c40c871b2359025604a81891a1a34645d78c170c8a17140bd8a170636112c5248cfc8f3344bc94891a509e2123c53b454989ea468a291d35d236613c4247c1512451114e0b98a76831302540a581888897056426d88ac83132e840bd844b012a0c9c0c4848f0a46285463984531c4d148e08e85c51cb6148c43091bb0a3a571ca62452389d248f4235863f06ce194496a8ec4891f0c9c04a8a11230a114e08e85a91f3106265d0865102f6302422580950cde1fbc3fc87530eba29dc0a884531c5e13c49148189142a056467d41898c86171495691df1b960622229ca4919ed112e04a817b029624520bdc09501f704848e2409599b2332407d817b012a114c291864b2b16127422585490f32340c2478cf08f3317143cc875b12121a2a3ccc4a714ee05443cc84e123751e665058f43141d15260088ba5091f138c247444b812a342c22588111d023422291cc0b038a12742718c0d091f3d0c2838dfb091e37fc1ad849488a719d43f7844b1992335c2e2890928c9112e6708a1112fe53620c4c2af0c9644c433992670fde1fb43fc8a65034a1d4c3a4875d07fa3f8c16992e701a61e620bdc0fb09ce05ec08a8301033a400c0a7417b82f630240b8809501f612c4225864b03122e8c6728c69055e171471380651c624b344308523034a0ff43f787ed0ea644bc3a48a771eea496c16a418982f603ec24e84531a060624678445381f605ec24e8549012a112c19385c508a51e0687f875488a70e0c032811508a611447da4549802206245d2444b99c2238c24e818919d905ee60480fb012a05ec33a87ed225e1fbc3a984e7174229dc8d2815109e2133431f93cc82f730240b8809502f62eb463984378cea44c471782af24ce1fbc3fc83fd1e361d4c3ae8a771fc60ccc14180d30f4105ee33a926d255a1fbc3f687f90ea61d243ae864b18ce2e847f1833329160a4c1478780812b02540bd8c08812b025460b8d0d19ce10dc2d483832826433221bc317060231d204ac0fb09ce302418b8319086e112c41d8115060239440ce819728ba025442a8b36812b045404a82da8897448c0c48ef6886f10dc2258ce524da338a225ccd70d0e19d43f786891cae49b49a744379a1649b46844189822a37ec21b8e0881f7152407d8c17142e0c6c94540fb81f61524125891d2b16112c4e58b85174e284c6728cdd03122822509c64b1426340c3568301147a2162509c24b0b8a1bbc89792911d0229dc67c815914252e9e125958b19ee29dc3ad897f0d152e1648e854901f6112c00892270d5a0c0451ec343065a037ca6649cb982630542e291ba8897092cac58ba70ca2272c1578f070cea1fbc3a98a7719ee1714672844b19f5272e60994f9182903ee2a4891d01f62e1451e831b141248d450786ad13952e160e289db0d5a0c8458489cb860221641a1832d053a533207dc54901f605ee18d8a0681f715244e586510cde1fbc3c2891d1816276c6078845020205ec18082c701f616a47ff49cb970a0c6c4e54549923a0c04915444b9c5e19bc3f7878524061364225854923752e9eac58bad17562e9c96c522b822a510c0a781490bca0d44a1d522790b2004241dc83b10c133de9798cf6923b48ac48a928b122a2472125c24b244e2822945d58b19ce343468c8baf182e33f450b824b031317140c452638b8a46ba48ec91d259948ae9158420a4b7039c9075007851e0cca5d3cba309b22e9a48ec7ef2b1625fc37b891d19913ee6605831718d13e667dc817d02e63e6480390031bfe051a915c1152449282e5058a08a44f138426d8cdca44b13ac704819720060d440a34eeb8c8a3baa910c4df12dd47f602a8986a3db0bdc8f64e658f6a1cbc73251f5949233d28f8c4db1999252e08e894aa3db04748d551eb940e137c667446988d202d421f843d03ee47860f8802c922b549448a8bf4a3bf27c45fa94ab18d925fe4bf8cd0a38b13b4232846b087a0e1c027819ca34f07c44c3498589da04843f3857f247a01544c2519998260c5c63848a7914e2fd418e8b08a30b34346388e271755455631d863f2b95282e50b849d1415445e327896e88bf07b4928828b222d000e001845e8c2f000c30b4075800601d28a4c0032bed112600184488723000c1c85143800657fa89dc0032c0944de00192b0a243000c8d350a3800652fa849c0032449416e00193b28bc3000c2f050378006563280ac0032ab50eae00183aaa01f000caa94e638006398a7f0c0032441) (q (ReplayFast.packedGroup 6 0x28dc18f8c94962b32744f383211629327618c831b1379323e64e9521191d2c6e58d89ed0632270a58dc31b06422c6a8a6cc7f063e28825d3cba71561207e090881f29be07f48a653758bc644c29a8c9891c2a25ea21ac43509fe4efa9a7c14d01da38b299ec1fd275d4cb62c383a31c7147365c98a20978f4cb48e68bc6a65b129c2508bc2a61356942538d4a97cf2f9c2538bcca5b3490496c930589b63472979d2f313314be626b8a1ea5e7136c55a4e439c86288a96dca2509c2349296cc6892be93dd67ba8d26a5ab0f849d2444b8636112a520cc9f063e2902968d12d257f08547bd40ed829e03b40a652b586f64e72956c98725594ac608e82caa55b1194acd90a2a54b129c2508d6aa39b12745e94c6f8b9a31bc77a4ec5a12607e45958d9f82160b2a600cec5180135f68e68d20975f2ebc6cf8d7c947b4cb451e4bd58c9a2f52945c5c31aad2cae31e82b5056e2c5e3748e5291b7236c6a249e9981a2cac4fe49bf93d226fc18d8b1693d30c8418c89e893273d0c4cb831d13252f9659689bf063a27fa596c31f06422cb25e4cbe5094e2f22265c4411d0a132c6ff930709294a0eae081af24d33a0c163526786fa0dd471c525ba776263a91acbb709ba2ec2915c133046d047e16282cd023e38e243fc87f1c720b1a5c1c1b70366125257bcb83063a0c5c57b4b8397060c6457c5229939a137c5db522798ee13844f951f58d124a0a8efcab709be26628e6c4e11441324e5918bf9061a324a8e2c1191c71469e5d884e11399468e55884e113313dee3328f7aa33f161c0978fdc97ab193c3288bd4a313355c8c48bbaa333141c0de51899692320475d8c22a30b04bc607518198de09ca660ccc10b862cb28adc4e9085545360fa89868fcf13b40908ec10fce119421f898e99ab2cd42e18cd4a26b19b404a50ff8dde44bc8d285210f5541fe51384db1a813f2606c93209f87428c7224fb989b62ed2595c32116552e4e26d8d3a96072c0c18c8b929f3350b41964f7589c2289a7a1c321063e29b2780c3990b093b7618d83191325359e25184a91acd3b1618b831d16293aee116918c809b0134028819c9d4b14ec8a683532705396621c853b1e01395e4c384629b3f12746cf4e2fa87237fa5facbf51a8d386e69384dd1a95337e4c38cde9a1700a481b4d0387b614c267dc5cf288933de0fa81fd130e4ea267ac0b7055133c606f82a8942b57cc50a4cdfa14648f266ec41f082e29e266dc4a7093a34b2666c37b270d1f060a187c0997730ac2508c2e991b54fc64d849d191931ce9cc84a7274128be9828a2e98e3351c3428e1b144531be990827498db03b41654c6b8216263a609c1f5206d304629f90a2981f14f48ad4c0d863a0c7c4de4c0196560c646004bf589ba348a5d7c4a1094e35a2481ce5b120639e24edccb50942327a4d6c9ad13b62c1e18d8321160d2eb6015801903fd1026914840902cd2eae0a4814d008a4b6a268d3751a01059e21d84e502ce03bc2684ba789ba2ada5d2d03f234d2e8e320869108c92e1618f89e08457001c1154b37882a10740624ac5a90e2042560c367231528f6a068d7a942b2b042508ac494274fa41634a119d3a051a507cced093a33824edc31f1359242e4858cd093974734232497f8d2e1a5430c491d89ee460248ac1011299242614592e6920f136c7e1490386ea428a471c4e109b2292a46ec21303250446088861691b713746904855a89632723d0c4491f111cde7408cba8e630c8c062471f8566253417b879505891c6e18f94d88bd3110c7ee44fda3e2281a266c909199111d61b381e9103d0c5618d943509ea056489c881082f71c6c93d4177812a33620aac4f1037902560bb814b174205dc074809502aa0c546644155940e30240aa84e1199105563218e59295205ec0aa424b8d02138c709415586361d4c53b8159199902565d0865102ee03a404a85fd0cea1fbc3f687530e92281c60482af14ca0c6c8988f1b05a629dc7f181550496133423a890709be337a23ac1d107fa06ac328864320fe03ec2e082331d4a1cc429a923f2aee11d409444cd8ea60c6c7f18ce129b216b4684424b8cea1fbc3a9831b1fc629dc0ac8151055e1fb43a4865105a60804532913107fa3c6c0d584f10c86146c27e824b09c63a1426784cd0bd210b4318863b2aee44d429a85371a1d092e18d86510c86092c66e907f01f6240c2e082330a0a1c7c39b44fd8636338467b94d902f71a0427185bd1c2505de0748095122a05dc5d087a109fa30246338855221606fc0bd84f1280a47d20bdd10b037e05ec0a88159245233d242aca0f1077442c290886089fb245433a8e2f09fa1fbc3f687f90ea61e643ae8a77298a056463695b519e91e8627486a9231214c221bc4f10d5206f6274853082ef03a448a8177174206f477b910b086e06fc6674437a67a28220dec9151812281c664849d199605ec0a881591e8633320bdc78114ed05de0748915174219440de866f0fde1fb43fc87530f0a1d243ae8e2f22620ff427e82af14ee3f8c78d805d05a601f40d380e703a20a040bd87a124ce10dc19995b502e605dc8ed952119bd1e86328866f0fde190c4f8950718d241fc7d189032a661be696894d289fb24545fa89db24d230420decba10ca2245433a8e2f22621fbc3f687f907fa1d4c3a4875d18120abc53b8fe31e36) (ReplayFast.packedGroup 6 0x447433787ef0f0a32cc72a863d13a22b04aa24cb3aa0e447433787ef0f0a0404a9089d093b7019c2e781f90222194408d911d0cde1fbc5fd95070fda1e343fa87350f0a4e8c4ed8c8d19d254841b381010aca323e31e8e54991b31a4648948715352fee08e935917f621e488d4bfb8bb251a243cc9ad0bb3398c41481f910f2395476083811c71046e03381110ca2190c33887ef0fea1cd408d8c8d17f617646518c9b03f2173c54e91e3242d1766a8386510ce21fd439a87ef0f0a175ca3387852a0e26b42ebc82903f2175c72a863d056e17622ebc1010232042ca9085d697f7541c328885528d205fa42ac8291d89046e03381110ca22924a5f811b26d22cc40bfc9ad12dd019e08886510c8619c43f78bfb2a0e019c37b85c110aa32da033cc790ca22fec646950719be19c43f787851f5632cc647817f09ee019a7d5d507191a194433887ef0fda190c5b089d099bf19c43f687ef0c8627dc4fe8b6113e92fee33887ef0f6e190c08e8c7f23ce27c6aae89d493b727c44fb89f508fa27fa432d31b0ded1f064cb8a0327c227fa08dc59b0b960decaa39473256a523c08d939b0f82043492790df1c5241ac4ed820710c9275629b87b70bd625ac216902a8e6f0c345fd411182221cdc4c1c11509d6065c62988e129e60672470c11509d627540ce47378ca223842268737224619bc3f787b713051cde32888e10222106433887ed0fde1cdc63f91eb17ed260e63f898318cd32f678e8cdf03e21c624eac1470d9603521cec4eb022e391c0cb857f18a60e049c8839c8e6f19443218737093a31e239bcc79225e2d8439b8cbc91c3194433887ef0f6e31dc08b857f06ce25ac63f46cb905207e4aa48e550c7a176615a86e92a89175e2e788eb1c52424c82d8c95153616449f08c90822331f40888c8d0ca219bc3f689d518f113e6a908c7882231944088911d0bb23eaa088c4f90bae045c2768ec10ca219b40888f0726da21047c2898f0aad0446a34946111ce04422ecd38706ce1edc4b585d889f31f9c32881170afe0d9c9b285d909f232ca2eccccd18fd13e633685d7001a13e22ebd4cd18fd13e6328866f0fee1d143fa86c70d121a1c0b88c6711ca31e44708c850bae1b2c30086050a5613e42ec9200a99b194423ac96508ea3b0aa62c2ad256152fe0fc837b10f1485e9f08c9e95e71a04271921695d72bac2e28af2a973543c4d7497192e2386442952d18b224b42a46c317184d22ee10388ba86f30de471c54878a72081c2b7c3930add51ee2cd800c822313b4006859b256a424c1bd912d03f60442618d35318620c5c032546d8442425a594d1a303da26cc38d8b3e961b1734150834ba9ce09ca007c65126ca19cc3f786430a6e17ac1a587ed0b82003c227945d00c9003e33987ef0f923854328936512ca010429b85c1165201940078ba703da2c3298eca9903da2c82030d31d00c12cc62e185bf166151ae2df9590a8d3170c590546792de53fc2e18b30a8c316fc6424c01980225baa2ec317063a2c2aa2bcb2126eb0c645fb51eb855e113a638d4e118cd08be32891eb26ea31c2007c6730fda1d243f787530ca2190c1579479231a08bcabb805d01d6003a23ec42f0ca211f2a29c6730fde1e1432894ff231634d2a28c8290b9e158431e8eb2a88b170c57d4eb99d72519418b8b0ea8770c7c18e89b4a77b50849d7447d8a724b141c9856f05a211f2759d3bd1d654eee414954921253ee67dc89cc938f0c7c18b89c693570c7c18e89aa99372c944fb8c9b25f3170ca7e4b199cee2c6281fd2f9143921e643c8b592a8a18f481f495f8192257a607c53b181d228e18b88a29d6b0324a6a481f8b7e3ad22abc5571e2a207a9d2c59127494ad62cd92b49ef716447bd47e79e2a1f9a481c841120521be2a1886e8af716742bd4f8580524eea174c07d05d10b963218f8481ef0b9407b43ab8cca0eaa918c059246150e6330957c86631a24198427d81a209f2a16c4dd2aad257e01e895ea41f06a49075249834a558235ec0810d794056159947a96ab2d54a304e63905240525acc8291cc52d56a3495e109562d52517ca2f094e128451547bd86422d6204ac66d0a8e1ef404a49eb93d60c6caec49eb93be0c644da49c193820c8418c89ea97f30c6c4d549c196320c6c4e04b85a4922e14a0947bd8d12538431087bc96532be4591831917f12be618e8317161927264e4832115f127ee59489faa8432c9419089f696c314dc5b05413a4922fea2abcf150aad2d86217948d16c1300ea098b2f0632300aa09c31d062e2c62a06cb23064227d2a04c31d063e26ca500d409165e0c845005409863a0c7c4e05407a8062fdc18d89f2a80b30d418b8c94917b19bc3f786890d0e4d9445e93df062e31daa01c31f062e27729b9d37912d64dcc6a2440982ce0fa40618e8308114fb69a49464a7b740fc9ed5383a7063dd288dcf0700ca446a9f4ccdf1d114f7e1b68c18889f190c29b8ec3089e1b0a5e6cc95179a36445ad8ebb18694f766bf84df14693f76756942e9e773cec7ee5007a4da401a9e9c4d709be292a9dfd3bf09c213644e953bf978a136c4e753b390223a029d7cc8929b227da9c1cead25b54dfeb008c88a00f320c8038b4aa147289426d8d3e9dbb4dfc6a44cdf86fa0dd466f44639cf21354a8e846308d610f48514a6b9dba26541908a6a993b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c5798185229a01949888a0f1a7617ae0ac9478812b058c08a84eb032e314c704809511c253ca04ac0670ca219c43f7875302c60454275819702a251e408d87ed0cda0254610936512ca4f7c0f4817727aa1064156844f0bd5025603386510ce21fbc3a98163022a13ac0cb815128f2283c08d8833012a25ba507c5c11841025633887ed225e0254740948c812b106404a8c209067194433887ef0ea60454275819702a251e43368c3126ca4f7c0bb84190bd749b461a45af9cda19c2198c1f906610e7e3288643073d061632886710fda1fbc32185c100ca27445b08b8482c7046c033865102c6061499185eb135a16bc4b745eba646194433887f90eba1fb43c687f50e6a1fbc3c2875303f2173ca7785eb29fe306c60c8c2710aa4e8c604847d184517ae0fc89d1170a0cc6647918a830b058c08d865100ce19c43fc875d030a0cc42d783e580ca2e9c1f2866d001a166c19390f28b5f194433887ef0c86170c9d08b41161610bc1cfd18d0b5e55da198c18500ce1a1c3448eb9063a0c5c32886710fda44bc95b8b12830b04540b1811b0ca2019c33887f90eba1fbc3a9866d03f21b2c2e78e5529de18f42b28367001a06141988685174e493470d43318ca225bca2995a4830b19c43f787850d0e1a240c28331182a30fc8bc9404830b30bc8c58c3882c7046c033865102c64ca4007932302fd003e9948185022a194433887ef0c8614dc4b281e905960ab400785eb085e2be40328ba7064b1e4459f41638236019c328816326460c948a6806518424c5c5079310864b1704a03896e82c7046c32880670ce21fbc3a98643022a0e7c0b18c2128f246340a8819709aa019461885af106634ba0b1c1150ca219c43fc875d0fde1d4c3f685c126ca25944b793ed03d22e9c0b1893905960ab4227832507cb372c70d432586ce173419294ef27be302a1cfc067062e3084033811b0ca20c5c34486710fda1fbc3218c1916c2306a192c2b50c7a18cc31f85cd2b62025c71c832504e608341f2839e864b1a049f2411b80ce046c328811d09d211ac1b38ec3247a10fc21e891b0bb213a42358719131e157419290f29237047491e863f0c6e18c4274846b149226148e6891b153632f49ed4a9ba65230344b7498589d2047478a8985033a065c65e822f81aa509208dc0670ca2046c3f38879023a1764117896f0b864e644d98a0f161508be328867102361f9c43c811d0bb21fe43ae84d51c8e08bc80395e4816b3b0405a83811c492956420951c845f08bc9b191310ba20e649974879823a21e2507c1bf28991b966da84db14a9046e08d811d280e194433887ed225e11d49ad896f262e4adc69744758ca217049b2896500ca0d9c0f484d50169046e328806708ea0614033865108ea34bc32886710fde1d4c08d947902a21b9208dc4ed1e2a047432886710fda44bc23483671d864adc62641119e2a047433887ef0f6e29249c3919b00c60d9c1ba8055087e3b0c9b9802d02360442501cc0b094630aa4ffc66d1456128c50549fba7060192233c9db06f6391c23386971b05276e4ed84ab094634b24edcccb0942333a4eccd6d094633922b7c6510ce21fd439a8d231992346c4ec85390add276669182071561265e6b38a0e86630cc475847c18f8236742558cec8f83128c95b8cfe8e6f35142508d2e830b308475d8b4682234ca460040678ca2044403389db0e6e27ec33887ef030a2cc43e08997160e53624cbcc951646543c54d47c1940652e44cb45d789b227e20c2c1852246194433881f90b9e27cc2eb853b0aca0d9c63b84e119d2328c5c294fe8baf1fd439a8cdf13fd061632886710fea1cd43f787850f82175c59893bd13b21644913809f12de503424e9521030a3e824eccb3113b253643be8f4327c22cb22ebc1f90b9e478c4ec84e10bae27fe6519217153927de0fc882922a20b141bb837f1c711f064fb89f51406265c3e0849d0b2241744d782a7051a42ca4fdc4e9023a48f4760843f25d2239c4c78e2493b3325464893e115351cde3288c9b00ce276c20c91230cde1fbc3a9811113f64d8c9d1858d06ce07d40fc82151d4a18c464989d90e6e2c924ecc78524061d4c8c58aff09aa26bc4ec8e3f13f127ee32891230cde1fd439a87ef13fe27ec58f8b250b864ef258fc6510cde1fb43c687f50e6a32342708b1f1e0e24ac23e8be4963f170c660847d163d27ee32891230cde1fbc3c28af313f6337c6448c9f09c211649628101055a395266fc1f90fea1cd43f787850ca232342708aff191f54841b38101191e551264dc9db0b96019c5fdc11d247a18dc74549ff932e22ec4ff49db98fe194429b85c1227e07a433887ef13b604443218bfb05960ab42f58c9b19bd2fee32885c10ce21fbc4ed811117f6337ea0993ae97f719444ed8101022219c43f78785244e54845fd4c9b885e2fee2e0922716b327444b749fba83e4dfa4edc067023a13a4235865106ce3b0c63f411b83e2403a033c11b223a044432886430cde1fbc3fa87ed0fee1cd43c6806717f6541c4ed8c9b13f625bc2e18b31135e2c8c58f8ce908fa0d9c9b18cc093f750344fd949d1255276e088865102364474337806717f6541c3fa873513b62e145ac94ff19452d660fc93a3193e22ec54e4ac186ce2d624edc0670222194408d8bfb2a0e276c5608cb3a8c225ba560c1f92a0e) (ReplayFast.packedGroup 6 0xc5c033919d001e071400784a702220c5c344865100ce467461886710fde1edc8ce8ec323ce0d9c0f488c700ad04460078067233a04543368ef70d963dbc07485370b82019c8ce865111d63b0c89f8367045d03ae63b80e9894e31f2007c0670ca2044433987f90eba03a400789ad01d64c8c78385c3273256dc4d940eb8ce61fdc3a286510856135478385c3273226cc0df852a801f03a408886730ff21d74033919d001e51741f2811101d2019c8ce800f0ce61fb43a4846d0b864e649d0937d161629bc157917b01d64624ac78d0481d719cc3f787530b864e845859479289a0e7c78d84310f8d03a608886730ff21d743f7875301d203ac2e781f929de277473e8c1e81d703a408886730ff21d7432880eb040a4c8c7838365a62e56dc98842058ce61fe43ae811d08ea2884adb8d4481d7501c074c067022219cc3fc875d0fde1e143a9866d233a045407485cf03f205fc72a94ef0c7a55141b38c1924063072074c0e900ce467408886730fde19440b180eb26923c1c2e08d3b08620e7c50740eb8222019c8ce80e902c6045433987f90eba1fb43a487ef0ea611b4328893906ca351448c8ab9184250b41579479289a2994102839f066613ec78d80eb23b50d962e0936512ca50b41b393f9045f07a402b4163a6a6347c8fa806481d3019c088865101d20c5c61041118ca20444a34816326b226b47834163822251a40338651233a08bc0b18c76845f515c088c11103f208bc9ac865106ca3c1c54c94612746320478c8bf686cb501c117c06702221944336919d03f20454165863d0cde55143f7836702fe1e1463b920318f505fe0fc8115059618e436585cf09ce1a6400686ae82c750b463e4111822231fc328931d12c90446328816326b20444a03816398fe058c2e08067233a04543288f0726ca259426a836703d237cc02b8c7118ed058e033865101d231fa02bc11527aa015c31f86330c7a058c80740e98cde1fbc3db8687233a045433685370a9a479c1b381e927aa18fc319863d117a03a40b18057201e021c04180b312b609c202bc09700e6015a0b1c3a1091a0d9426183ea8223190c33788650fdd02562e0943080cf0254033811102c605fc11784670ade170c9d0849d168115be0338095022205fc117816308ce11f433689fb00ca1aa426a878c88fb0c7c18e943b093a26da233c11d1cb6547c23e84670b8633542518b4088fb0c7c18e9523094626da233c06509fa128c231ca1b09b634aa0bfc111012a194403386710fde1d4c0bf82e3121a0c9666d8cba82ff058c08880950ca204743f3887908ce276c0fa837b2a8e118c9be896e82c7044404a865100ce19c43f7932902c605fc117847d106635f419291a288fb1c6c4d3422f89d60454704822f032d05fe08e891b09d24d9a0b1d32902c628f417187911429058e32886710fde190c08e87370a6e27c489f4111812a194403386710fde04440bf856f093a058c38d85bf1a69058e04a856f0952127408886510ce21fd439a816308fa05fc08d85cf03f219b45228a0b133a16fc8f193e1148227ea2b7c067012a044432886710fea1cd40b1847d02fe046c2e781f92b4a27ec18f8c9d13fe266c8f193e1146511f608a95f91c121b2c62994f282ff046c0fc8855274615bc24e84a91995058e08d85cf03f219b4675885523c6360450a93e1175d046e08e85d882230254328806702c64914088811b02fe27ec18f847d134f127450d447d8ca219c43f6912f276232720bfc11d0e32246c0f48ec6823704440b180950ca2019c33887ed225e1fbc3a98115130a57e40a89479023612749d88c3e82374ec461a4111812a194408d84d5022205fc39b4111812a046c34481630ca2019c33887f90eba04540888ec306ce15fc50a8dcb1b01058e04a80670cda17340b18af3030a2fec23e88e18d0a4b6223ec6510ce21fbc23e849d14361c6c3e0c5c11a5d11f6328935316b106165798115083248920b1c651023613540b1935b02ff4c8c761811d2801058e04a811b19b61a1432880670ce21fe43ae87ef0ea6045408885371d8644fc1b381e90afe53bc65d411b812a194403386710fde046c39b85c10a6e44fc4b781e9063e28bc321811d298a275208dc0950ca2019c08a81110b823b0c4b78367062e15fcad941118ca219c43f6912f0f82044451e409580ce02540c2847d02c6046c27086510ce21fe43ae817f24da51f44d3417fa4da270a08dc18502c6046c9368bcc82c711f40bf809502c6046c35484d50d0a19b43c6d2d90d023de223ec185012a019c23e937d11c111f60bf8185012a058c08d80670832194433887ed0f1a1fd439a87ef0f0a20cc47085c319aa2d048bc847d06ce4d8c5a448e18ca250244b74833a74250ec4b7417f812a046c0bf8685030a194403386710fde35f4594896482ff061404a8651265205fa0c2c0950236019c0c288332706194433887ef0ea6173c3fc875d03f253bc3c287f111c2190c1988c3f28d62782470c6512b4a2d62419c067030a07e40b1811b10aa20cc9d186510ce21fbc3a985cf0ff21d740fc94ef0f0a15bc1988c1a830b058c0c28833012a046c9c1483389aa1aa47b083271dfd061604a81630236194403386710fde1fb40c2924512de0c7c41988e124da297a470c64316c2286a419c651248a25bc04a811b13a1061632886710fde)) (q (ReplayFast.packedGroup 6 0x184007866d012a469c336801100c20254007824908ea15b2124c00f002201842e5806510aa2bcc32581f90ce21fbc3c28bb1176a10f45d041898312019400791a7001e01840328189049211d4a228bb11fca2eca124c24902fe0e745d9864f06610e765e185ab222d09260fc93a317aa2ec433887ef0f0a0f945d941c588d225ba0c4c06113060042032c0610022003c032855702362924a228fb9237505fe2df8bbe80cb46741ce4061801e00440328061234e003c5dc81150022003c0328061172e13540cb81510a6e1a143258671227e1fbc3f681e90ea60b2c156844f26e22e22030ca491f72456c4c24011801e14ac00884d5246a48a42658a55022e0922008c00f0a72130c007852b0a72004433694650cea16f42df94450fde2efc5d881f90f0a0714165930d031218f458695b1176a55140bf8e0a802314e4295800f0cda15bc5e380110b5e11d42e781f910aa4b445f38bc900c2207a2d7caf7022a1b2a2b7c675001e15bc23445ab97320c7c4e7456f8fde1e1429c852b001e19b457b85cf03f215bc18b8b89031205fc5c6456f801e2e5a29cc5390a56003c08d856da88a46ea29cc52b001e14e42abc11b08e914e600781170bb22bda295c00f00ca48d491481171cb6132e8f48bb689872ec42538bb688eb26ac4e44469938e2e5a032c469001e01948dd4469801e2e5c18b8b8680cb17045dc400f80ca003c3288c830ce21fbc3a9846925b62924851446989aa045461283ef87de065a1b2d3dd09ba138452b42498aae3b0492d406586ca003c60184690ca219c43fc875d0fde1d4c0328b19223e0ccc1248b4a88d30d940078c030ca22cbc733896e88cf349426e8d48873f021c0418ede86cb003c32883650ce21fbc3fc87530eba0e7c2e781f929de309221ec4a903110e7e007839f06ca194433887ef0ea6289421e924508d2352457984671a7d11a632885ae887b0d94007839f087a289418f92db237510f608d8a2508d2248c21e44698ca219c43fc875d2b6e3522233c5eb18490cc624e8e350661116e3db87850a9a189422d443d89d20474234923d197a1c6421e81f7070d0e7e00783650ca219c43f781150ea60e7cafc815128f230921cfc39f233a11b400783650ca219c43f787ed0e921d4c1208d491a4a129c61282af28f2447ca458f1b0df208ca1f2c49d06610e7e32886710fda44bc0078d49256e34ca1b2c00f1905096e0df8e26845f021c0418276838b040408c810b158211720c4c845240604041b38e6081d313842eb40679bfa49a202bce310b5a3f8a007c067001e03a402b8185038a4df4328818912dd08162c892be8313019c0078057135a061627581151c12065c06a814706a24c2c6fd40e9801e019c8ad80570ca2061408880e90ce21fe43ae8189135a08149208ab128fa2cfa102c5cb0ca219c43fc875d0fda44bc35480650b864b2419985d10bc60a1c5a4858d0c31062632886710ff21d743f787390f6e4ca4a048065239a49048f38333167e093412d8ab081d3019c0078057030a06248ad922701d10626007806700ae26b40c2c6a909d6045420c85310a0e489202bc067001e194433680570ce21fbc3fc87530eba06142e781f902c653bc0c481c5040a01942df8c26840b194433887ef0ea6173c3fc875d03f253bc3f6912f063e4ec44f641898ca2015c33887ef0ea606142e787f90eba07e4a7787ed225e4e8c55392c8830b194433887ed225e019c0078185248a06240e280652762449a0e2d15b270506260c2800f00ae0454afc86510ce21fbc3a9815128f21fb489793b1184d061632880570ce21fe43ae87ed225e1fbc3ce8785001e2bcc0c281892482500c03285c1262234eca5a92c90b561064707890b02e612a4422418980ce003c0c28af30d5217348ad935313a2019426a869901d70c9c0c440958832003202bc05700ce003c328866d01d602540b19227196602540fc93a31532320499985390bc615b43fa416383f220a42e79549022a0614a2893d51c121b2c2d392250c7e18e404b87971e76141c963409581d6015c0e29227001e019c02b80eb263619440b18094838b4c6c03240958ce24c6c04a416389d61aa429885070bce0192088c4e30a0e132a075d407001e06143438eed012b32143fa86c70baa180202bc00f22b6019a007c067001e015c04a89ad01d631cc991806481d703ac255939900ca135421540eb823a10ac26a80652652392c66a40e9a8d2019204ac057001e019c328919d012a19c43f7875301d603a45a240eb8ca219c43f78753094e2cfc074c90d2b6502560078067233a03aa02bc00f00ce015c074809502224c8c03285c10b7e4c240b18d451a3e21542548cce82c712ac2538cc910aa4d4a088c6510ce21fe43ae811b085613541b28064812b03a402b8067001e19449ac80eb023a046c7248367012a32dc4b74095a2c20252074c057001e019c32880e9063e044450f84a713a103a6074865113a2044608e8e4906ce046c761914c812b12ac4b7946118fe239c6339093021a551a02bc067001e19448ce8115022219c43f787f90ea61d7402b80950b9e07e436594ef0389025632886710ff21d743f687490fde1edc0b1931700ca2e9c10280951a8908166bd8c2f23ce4c64a454163894e058a02bc111022a019c8ce800f062e015c36581c480af044418b8c1f0222) (q (ReplayFast.packedGroup 6 0x1a0430945af929e55b44f745a98aba1692033c06708410a8e4c7939b0d2e3b02033c5af05460c0404c91ef0b52108c62883ff029613bc03395108b5f1aac71045ab9caa07e431e903c8b53183c2104585944228944d98a290f2227322bbc35322d1155e2ab940a8997313c2f4802c816b3f2c05a40998132045418084cb295a0b3416385e5056e0cec71681488a9b529c19644cb88ea026222dc45b0706544c3f0812100c647f42324475860255e222dc4ed070502660a58098887b452c038920b23924c821f8c32123750ef66888d1483df1a9c65240db8a1e036a0c0c9310779036e41790dc81af0c0ca86902c8133035c180809901b60c043558f1681330fc418080d7087a060408c94a7058a0ad431e95890d560cbc4a38343067e0a8c10a95c1013247ec1c1922f2062402c7ce81ef1ea5060606b8181087b1aac18085ab067d0606160810b00a20fc418080d70d56251ca6b833f04720a8c0a6857717c210f486f8e030f5206047b99246887b0bac173860b0b0618d42c2886f0bcd0fc618080d70d560d0c30a80d685370c044a3406b81a2088414d8e7500d50d9616c82cc81af035c18082df81b6037416d4181a85e36c46c9849b1a2d035e06b818104770c042eb418185be060429c862a8303060406b83010b52169c2bb82df0a720fc41598e95085a2704a56810106ca11d411d8d932486132a11dc4591c661d042e393810fee25045b1418185be0cbc336818081af0c042d7823b294e153406b85a91279035e96582b50c6618e418080d722a10d2e9a7833e847708ec18085af05be07e42d4814f020210f4425828725b60e0c1a5942f08b6364a1a5c5f322260d2c68a443d8be616a41b28539222637a4325866f0fde1e1468a834b06ce117421e8d90847716bc0fc81f703e208ec2a68420847715a418082df0b52053c16080ed04760cbc33391430bb2559c2f5942f030117ae7af90352212443ca0e91008b5f0c04ac09159232607e42d14435863610d2265c9c128c90d2ea6d940a81af173c943804f01ae0d2c6db42df89960c0416f85af01b60c0433685e5109624f22d7c2df0602036c265921f05be0c0433685e5000a0b6c78b85a7016e57c4346860106590f86a67832c85bf0b7c1808c05269e0cec19f86930bd50b7e26583e105be07e418085af0baf33c442545af8602197216fc3e103f20c04265866d0aee0b7c2d7884a8aef4d3c2eb833a85bf0f840fa84cb0cda169c18080ed03fa053c1608ceb07e215dc0a685590cce16bc16f91f28ce71ab41f2462b8602437a1f0c4cb243e08ec180814d029e03b408082c100a219cc42588590a9a0b9c17583e1071233c42a683011096487c11d81f104d61764709858509aa138c31589971fba50ac4ec93fb08624aea315d40b0c5519ce18084cb243e1976336893c8c5734448984605880256fa06dcc05059a011403b80b701b60cb4af84601a95a0acc74a813d249517ae1668119058a0ad460292730bae02dc04d92868aef15dc2f3cdc522ca55aa2ecc2b3120237148b245d7829a2f8493945af8b5207e463145ab858e03dc0a2456d819e071a2abce371eb1154e88a90950b6244421dec3bd219114ae3928782899710842b684cb19e6285c68c8ce70caa13842df86471d022044a548c16899715b42658d29093634da265c30109960f842ab44cb90b20c04425856d14d236cc6ca852b085e126c2708655020211643c487830e6606e494884cb0aa6379a2b7c22d16b9154e180884b050e154c5c0856f294e07a48db8c648adf2e045f9830d18c9154e18091510b9e07e414e8e0b273e4a1a265c36d0996154c15695748adb0c0442586ad1e2255fc2f2854c8aaf175487044cb8a6e18aa0c0cc830302132a21ecd7f1ad62b2c6c58d8509ee567a0c0c1811abe052c8ca8557087a376c6d784991b21155e17e93b9232a0f542a6443dab0207a49dc859d06024fcc21e8dd5295e373a21ec301029656040f493b90b3a4fcc8ca843d1b0a12646d3443d887a1264a578daa887b52bc6c541818302357a113c65d2b51060618086a7232a4ee49f9912b2afe16740c085dd0a99060618086a70cf618cc1638101225655fc0f491950296089c0c0843d08e9089e18090bc83030d9492790670aae04040f48475030211642178dab295e369a0c0c3430f121ca43a081e91dd20a1c93a901d269e3e440348181044e2bac37d455797962b2c1038d8a8997320c26585571abd116e68b8ded1bca39ec1b6845b0fb218122abc14b06021a9c8ca82fd2b023c5c2a685398a7233bc67184991a011536180934f10b114e629c926b0936368229cd0fb1afd132e2658d5e8a570b3494192751ec9132e1809159232a0c048c995810be643842d1855d1a2a43242ee94db077b3d1c1de90d0898710bc7468e3288eb376c6d787871b2111a632386ed0e660db42a686251cbd10f652e94af14c50f961a19585067d0e7684390bb218216c42ba90c286634c1450c42499366136c5a141c5983a136c4ee418998f6136c4f94185933e13644cd417f93ea136c645416391c635c426d8a30812b136c50f40659342136c56b40619d2e3f8479840118d0a16cc9a683d928b1003e008800f1779004604a800f0022062403280610cda058c8d34095801e02540bf81850c9607120c2c01103120184336816382c6061204ac01100ca) (ReplayFast.packedGroup 6 0x30846be87991771059e96687ef15723e8c53741118232003c0b3830f056e04440f083392376469c78c8e42867325f478c89be83c3019c0f0937c8223192c33887f50e6a1fbc08c800f02ce0c3c15b8643057e044437b897d138222ec4df430f80ce26d49654111a6460444a8142bf9cee2c2a15bd1a314d6019c8dd894f03c32cac9654167823a3f2c2154119856e0ce41bc811902ce16bc17295cd2bba1bec3a08c290d1607840339419056a18f431982ad1ca20b2c08089f5157e25045e0917b24ee49ec169860f0ba20804ae94167abba16bcae683270cd6059c20c95dd0b5e0b94ae6868b0eb60ab41c1817f0e4242dc2c28a15057e3ed44d3830f02e640921bcc14b06720adc08c82ad0c7e0de452489c886f35734a0c85af023a48f41bc864517de316c65f886f0ef2148a1bcc68b24f6276c3ad84f11b36123c1874339a8320adc2d7811906f2577419c80671ca20b2c4da8b2b02024e043ed8de907c2174c2b793b30e5d0ce615b83792712577419c85af0d161d6c422458595aa2b34557849b13990de608c863d0c7e0de48be856485970c0403384190ce50ade165800f0f1a0adc32585848f1b0c0426a93230d5a212c6818858856f046415b82b50c7a003c03383010dd22cac2b283e58d260f92204d2e520910b2e0a5800e8233367c08c82cb25621e3496588792b9a57742d7866b2b9a0b9419395dd0b5e1a2c3ad816708320e0c0bf90b7027e5734a0c82e524f60e0c0bb817f1fae43ac2a08471081224f47278db090f30c9caee85af27460a9c4ec93811da61a2c3ad914511b11e36965800e8b0b4ca44b7858514d51c861c1817f2099059e0b38c868cd70b9419382a710f227b44ec9043228a07b4599411982324b2c485800f0e41059eaee95cd135a0b944cb4119a59619ac3c682cb02ce0c9c0078a45261a046439f41678d02059a4cbcabf132e0a2c4ff4a45854e17cc4ec8de921491e36965800f0f1929062cd939c8f1b1e3455f4a1f851642024ecc9d92bd9285e53685c31549079e71481e722911cfe71491488e432d3c6ad8d5f157e321c39f8c2884671c8411946b78d6e4aac2484a15938a07b45304a0f8e0e3cd410e8f3c94170c7c98f49ff85ca451464349d99f7e331c7df89d893db29ec5668af513da2aa2129c31d04a627ee9ff947c93eb042c08c802c84ab0a3412a461b9cca479a2dac4dd167d15be3e486f70c8e186c6c9856f0b690cfe9e681150602394415b8343067e22e4aeb49f1862e46ca4f6c6471d6d1946328946493b7193460389ef263e3152328c65112dd25f64be831917f127661468b3293ab081c62249d18b8a31fa4e7c317063e26524e6cad51aca2b32437cdd314c22fbc6e1814b02b221bc65f49c99452136c6a149c78b2241724dbcb5d16ce12645bb49b5a67a164499645858b0a0c8418d8b0a8c0307b43004567853e173403381f9083a166c67d8e0b0acd1e365e08c291452356c643878d1a8526ae10c924f278d21be0df91b28fb71f6c56a4867a60635fa397cdb11bba12646c945d3a702174c6d888671b25174e9c0886f169e174c3978d8e934f2c740f68c5a933b07d44ac47db930a219c56647799ba629840df8cbe830b061426d84e11585174e14685d30c061f643ed87c90ef24e4c9f08b9493372bec78c8b0a929f253c55e4997935a2714599931f16ed261650a8ae715aa1264566495b81be108a4acce29162d228e52c8a390932291a3c6c15911450f5e1eb83ff0f191b969e986e4929f171c537404f833a013c0cb464d8c9a281418d8c06928328e452383e314b1222e26d8e1c8edf1dbc375472f8b8e191c377872f10ce36b462093931b6105fe0bf888a88132fbc6f28c5b121a2de20b3c40920e6059a49ecbcf1b262d744868c368c9b0c7c18b89ee86630cc43268e4286633c1c9208330918f17244d9471b8226048c0168359118d11f6336871b08fa1274a10461f8c3e180243fc93d09c2136c5a946518c9a19445e4404f809e21fa49ec9b509b226e249cc28726ed24c62e48b4492374c546af490b801e35523d4c5c916411c6638c87a91665240668b85e31a2523ae32294f48f531c643d448e39c86176c7ba487990f22de246cc00f198a2e7c599830d180d21e66f38eb7197d219643c8864918f048c72b48bda8be49ca1bcc38106f121164228c28912737148b293d890ff067404e80b7237121e618c831d180d21be6ca88671b65219658e8317166521166438bc1169e24346af456f9b2615bc61b4833a5324a7240fc68122bd1e3606e84268d971b2c3c68de68f8f5174a2b447d88fa0c743d4c31f13891e4669085c9167d1e362e28d6084e75404139417f8f1a1e446c440e981d205fa3cbc95911251e461b68d548f1b0db4694478391b2227a39bc4650e531a5433d471ba876503238cc321063a281237cc5c524f11b2e2e28d548cbb261c9f4460f9bb213dc6d6460b89be34e2300c64525f517ae6a584a71a4d17a6499894512ea12644aa45d987420f5a122c24520a911d623a85c70b8a2d1a23acd530b922d321f0cb811bda31946ef8bf31f2e3652033c30100cd0b7e2e5856484e34f94138406785be11d40334099823e07c40fb887e80cf019c18094bd0131019e033830110960f8414f8f1300ce1ab4180833f19ba05321f0c30100ce1ab41f0833e80cf0c0417980668baf)))) (q (q (ReplayFast.packedGroup 6 0x228e8f387dd83d2553a3b9c2930baa1f749d8476f8c7e468238ecb6f05162b7a305c4f722d9161e51788a28aff172c2ee91bd0ac9097603f828304b90e8e1d18586887f495c23c404f89da396ca08857f087e013a23cc111001d0f8e7a484b91e490e562e2876e86e710bc30542758b9a0a7c13a8fc91de9049e217865309ba13dc24c93430e3a506c4088813102e1e143b9874507c611e4293803f024e0e541b94a2783da2a0a242c32700e111fe242847f03b109bea71826f0a5d15ce2b98ecc87f3488c903847707f2549c8224a1f91820762155c0b70555094e1458252942b19143238ac6941f39540fc863d2a89280e02c805f1e89072620881c891ff418c1fc906891070474a8f47838efe021c44188ff113e287c3c1898c93ff46ac02881f50cd23a4a4f6c1f9180907460e8828125351c862e792868cd318ec31a853d0cd1183e27a860e8cd319a470b8721005927762e7853f03e615923d7c4a10f5d1e36334878c8da747dc369851893b7172c2cd948f2a8e4e6c60849d780aa00b2489c5c70bb6244a49bc5c712273c2c9e4490389ee149452d92a88faf176c3eb48c58be637a485a48ab80ce4e54109957290df3f640f8914890cf198c351867a8d5b0acc356484b89ee195493d4845aae23e1a3d0c5c51d3d1e3615d93e687db41cc1f646598c8a171432c44698b8a11a238ecac52685196632c85db09ee1c722dac5b516891b1669b83931ab5182e32289d6812b40fc04a860a842704d411b91370426492a2a9c6810f41092e2878552842b13ac4258e3b04960854709826925420662356d1c305e10ae634082b88cd7030c2fd462ba95e2fd2300c63f072117be0ec802c8bd71aac19f411182221aac19f81e082230784088826b8d5a0cfa125c4eb0d5a1a0412587e904d6535c89941118296006c0f481110bd6192c89f85371a4a129c6a443a1a54a219a088c1e10bde006c0f486750fde1edc8f38601177a019c08a8301279a402404c8c250c7e18cc1d081108c03078408a8301067e1a540cb8c53029117be2a381e100360454180833f1bf21a5402643f198ba0c645bd42cb8b92180215bc159126d096e96591c51ca1019603284df26d50786007899703d2078434385470596191432592cd227e1fbc29b866a83c3151c4cb81e9059607841f8861e83c307842a389970bde49120f0c547132e07a416581e1056e26b412d861f24524d6496691f50ff21b145a2425b8a8e26b416585c912620c3c3d4825b13650fc64cb81e924aa3b7215bc14b132e151c1f882cb03d218ac991861f056e0c6418d89b28c57019c49884750f221654253862a87e3052c16581e1259a21bc3f741e19332477c53781e107e1183e27b8a3a8bdf0a7c2e681f11f9258321d3c5ef074e4c3a165c00f00ce265c321878d03e207dc165860f0cba240c4558913106a112c462460f932e07a416586430c964b3489f87ef0a6e289496d860e85970b2c922478d82960b2c23a8643259a1fbc3f8878d0d122c6c42289db064252a458549db88ea192c4d9828d1d611e364cb81e9059611d4789878d0c3d0b2e8e582ca939b0a1c43c47bd8f7a28d249cce911daa1ed2084c10905a91a762de86870fda1fe4897875d0d3a24e419949bf837e442a4d3d5bb0ce90ae621d82b912051ee632187b8932f553c00d800e9283047472445eb8b8a17aa49ecb3f09c226ca04ac4d701291d1e0fc94508af715ec3a340758c7e01d2485c59125a9236618b956e8a9b0a7c63745418d124d7a247c53b23090ad61dc854084db1954a3842158d2e09b40cc819d01de0a6200dc20f003504465328b9d09e2569a00dc1670036491496687ef0222190c0a583011ca24b2c15a8215053a4eac143848f278a19aa247d3230c86242a14ec48f250d085696582b50602059c00d9245294e044442c884b0a9a08547cc8287053a02ec46c490b944e52a461348d98036019ca53864b02ce19b4180885925964a3453c86330c7a38c40a68f5d07963ac4ae790d520d615ac6ac48798602212a00dc111041e006c9898e508c3f187c4b74111a94e0442437c7b710de2fd45a480fb184521be928899a908b2664ac98a6e8fb70374a2d479983c22ae2088cf130cda394408a81108efb280c24e94408ef31a04420843b1e611cbe05c8e6b22a91c8609c92108837106c24e95a48cd73b74512860fa9523092247c04b091d134696e84d08ba7399c590458b887244ea20dc41b0b7e34ca2c2c707141e3cb220dd5a5093a34d2154c41b055115be2df93c485f70bec42545238b224e9a10ed04920be087484b44b380ce003a24bc2f7001d123e11f827282cf059c2478067060227da247d54f001d059e0b3925728860c040074167aa9e059a1f0c6a9231d0de617b94bc86732804756877c82cf0464336811082333c4c0074111823204440b3430f8b922bea0f0c5c914dd059e007864b02ce019c96687ed0e9207844be82b7067238c41578665075221845ce82d30ba213c40928201092e18ec2c542b796160c844ee41e183c24b343f787b70c964ca44b782b7061e3ee48d392290d5a4662187c64b12de135496687ef0ea61edc53b886102a212cc2788e85248209249a58fef06ce53746ba42b7838a56e458584410a0e1ab48cc9251266a390a0f0d2cd0fda192c58a81e1265225ba0b3ca6b02ce052c8d141e1a39a) (ReplayFast.packedGroup 6 0xd8c8309065069205841dc83c920c60fcc14a8f7d1eda06ec367846d08de1da483483dd080606d4288429586c641840018247027a3ccc041829502e2404494b9069080606d40624247a0ca05841dc80031f8e41ac1e483d520ce418c7998473072e06ec123439786c6418401b8161077205c44af8f7d031e40447f588692a690d8e0b08129879e41aa005d20724460e5c0058128861706bc82f42a59efa0a56001895c849f22e48fd424792ba3df20b0d06702c2091c83082951e660f041278177023a05848338f8719d5093e185811d048e058414a906120ce3ccc1e08ceb0022000c754811500ce45447c3937b1dee2d547be8eb7054a335c82b93630516093c3288aae8617091c8309067052a3ccc1e0811500ce4544495416182c2111c0b080030d7e1a8c8a94161a0d219b48339011048e4184001852102c2184483142478006014c185906306c6419c224906908de091a224c363088f2a340da8baa86c711b483383631e660c2c83183bf023a000ca2a835520ca07cca4d8f7d0eea382c37f901102e239c4628906886c7014c0018076848f332c1df82468617014c08e87e285b33a740a642d788da11c41d7840d20d10a5600182d8849b04f4799424780ee3cca0f9c3bf037708247b640f7a92e3faa06fc3c520d50366073813d1f8d031e0ba84b10077557c7f54003818e037c06c80dd1efa3ccc018800320da00ec03687fd016e426a01dc00320da0374799803b016e419a05cc57320d502de1e083bf20c241ac89290628077037c82b80d91efa037479986d124fe1e2c01d8241048e40e411c905281633a0c7f54003a0ce000c83080df20ae09fc06e8f3300b203647be803100f6404406383c12a6a1b3c058906907fa06943b540b1818e037c06e80d91efa404400190611e6600c41e0953501621b4493f9057016e3fac0ba8eb5011a414c1208238816f1b4493f86cf01be415c13f80dd1e66016406c8f7d006201ec80880c7016e1dac82f81a31f8e03d404781711dad02de1fd83f720c641c483240b18da249fc82b803b2071000e06f905704fe0374799805901b23df4018807b2022031c75580b920c60fec83383bf2a6a1b3c36886d7240e1dac93f86c120be06940d081a320d23fac7e38003207202c412681bb1e560a52001c0dd029e03d4059800308da12242408397068a4482001c0f501ba02dc059880b01ee0bac74c835903b6076400184c7118102e61cc83c301720d4c8b480df20ae09fc06e8f3301b23df4018807b20223aac0f988031f8e0b5c1fb94cb20c90b5e0d1846d06a6031c059923123b63cac070847f13ad07ce06e8f332022419c23680df20ae09fc02c80d91efa01ec06380b720d214841fe81a50fa64fdc0b8817509621adc7f5419b8c8a1714377410f8d463fa204bc75d1b95004604b8a7d174e043c580801105164b343fc875d25ce2a92087c011012e29f45d3828b0d12066c0f49583246a0ccc3b08753021d066e008809714fa2e9c1458467154a46dc0dc876525cd043e04b8a7d0022119c4868aa4812f043c70d809700222e9c146856f08cd043e04b866d26921a0400884d50ea2236c0f987ef0f6e2e9ca758466812f2c0499186a7067d004604b85b5033648d426a93490d024c8c08786a72322236ca858e1b08ce37c432b85d5174e0c0c0338099276641f422387c917ea4a9c008419b89aa4d24340810f0d4e464446d950b0c56386a087cb0103364d2499184d50d0a37c42e094a7272a52b446d81e903e2043c9a0855317e9066e08885c111b5025e0cd809683e74b345804097812e003c5804097812e16d20cdd2572645025e9a48a9b174e386c40a88db0b9e025c91a819b12a6189c5fa419b812e48d45d38e1b26461a240cd8a9d0615066e40a88db03f613546f886e90841025e40a88db09aa4c8c6f882b30cc607ec0cd816503e6025c39f41fb93ba44b42ce939e83e707cc0fd873e8337198c16b81f303360d8c8a442d78cc6173c340886f250236dc2ce912d08920b5a437c017012f025c39048159c362054315c4d51be24c8cac1886f03d218aa552cc1f09ba3062437c6632b064f04159805110dd2a76278917f14fb29f463e4815a46a386c5d386570d0a2a9440a86c7153a119c2ea8603052631f2552ce1b1d02119a54ec68509ba38ac63b4a9b8b6a4c8c26a950b0c723a3a54cc65f0ced2a0e0fc903c94db01c411592f705e529a62ce80668c27184c34c456780ce4eec2b345498cae1522531d209294d0c1e18393f294c3033c3e94a5ba17e42e423790bc94af190c2cd92cd19aa32822bac575238505862378160948b13dc971934282c30eec73787750e0612ba05fc0bf02c128ee1a48ea7127344f404749018972483a2ebc1751f2505be00c85d702de1dbe03383268baf01dc05c91c90bad1cde08e876f0e6d228e352867a908b13fc6654795860a1afc34693c12b060acc42293fd0f291f7632f85a28f7f524c95b45c183f2059a1dec3bd0ba217047188d128b830ef42e885c11c6234322e0c3bd0be6174466586550a6a1f7445192b3137644fc27f87bf0b8233e45798d00914724e468b43bd8b4a0ef417b90e6877b332c32a89010ce21fbc3db83bd1a0e228c68743bd9996195448086710fde1edc1de85e3155a34249288b3b2896218468084ff15e633e249cc5e30b8224e251ac1e90035)) (q (ReplayFast.packedGroup 6 0x200c1a98fc705ae0302056d0690086419400483f320c60fdc836808f20ce002c7d680991e6600cca9a86d10dfa11541a48370813341a4021906500120fcc83183f720da0f2c02f84870171023e00583b920d615cc24381488013002482f404b80b20f0406791d300950026005814f00163eb4833800920c211548348003011e41b4066880f1efa021440280e51fd5023e0058fad0012418401f9069036e000c201801d20a60a0c04783db010a020c7f581951eca3df440d8588811f010c83290530b62002c7d680031d56415c83583d50bba40e40e686e31efa108c04c84248013023c83481b70006100c00e905320ce010c832808100163eb40678009077e02dc831906d07325264141846d02a63f1a004c0cf00163eb40199069036e000c201801d20a654d4368927f00123df40be808d1d6a090482b8c6320d5002636886f30d9e1cb40058fad006606dc0018403003a414c02190650106518c14b880f048205c483694810012041a052c593021d0266533921901a9022e82284770e021ddc40640438016022c7be80d9008602640529061078e02c2052c12902e202641ad8407014a3fac05690690352002c7d680e520ce1f34378820b017d04a60458f7d01b2010c001809a8133022c7be80d90086000c04d80ad20d2419c831800b1f5a02947f580e501163df40b8803b0132418206cc0ad20d20f6406c40a581163df41ec812920d202940b88a6701b33ccc06c80cf20210296094906907fe419c80883e90a42002c7d6834506aa0d6c830906308aa0eec23780a4825313240d8953b005246e2045d011011641a4056c05f036a02b2045c3d90252002c7d69067019606940be85210386022c38b906124b239bc983906282533ccc06480d881ef0f2483540d981b2419206fc00b1f5a06b407b901081b3002c7d68f330066000c1ff80d908460ee403686cf240e04a4001906720c239bc831956320d503661ff8f33271a146c833800b1f5a00cc83083c108aa01b436786d5240e1c0c73784ad20c611b41ad953720d5031e0058fad00660ffc200906520c60efc237820900d902c61aa8f5122e902660018e0b01120d5404c8ee48073002c7d680e302fa00e43ea80c0815b000c7b9408b86aa01241e88fb080bf002c0a4403b9cde4f0c3e6403588de419a005c03500763f1c005906120ce04f479983c100bd00d6001803502c225747be86d50dfe00ec7e3851b2022527c6ff8fea80bf00d4045403b824a00ec8318003029a011449a404b806e54d201dd067001641841dd8035000625747be803b20ca012c7e3813d1e66257c7b681f30d9e11bc3b4906923b240440da80c6809700ec83283f3006a002c8309067077611cc40687270eea12c48b394d3009500ee001803512ba3df41c6906702c2146c02f8fc708e600ec47f9011015a53c47f540adab7a527a02fd067001641841dd8035027a3ccc7b686cf240e39bc8349495015900ee01a9067001641841dd81610a3611cc406877522ce1c14a698feb01de2a4c83481ab0a0a12c40b6400b82c200ec271805f20c602c4005914b20c902c606c805f807611841a980df28a9002e01a80030076382c7be816109c6419c28d83f300be3ccc09e8fc72022032c00581750097012c7f5405f806a000c01d8e0b1efa419c0b081f308de14b4834403ba0ce00d40b0851b00be418c14b8f7d29964194123803b1e663db40f986d508de11cc37f90691f8e06d4808949f016100ee123805f20c6532c83283f3006a0a5c7be906702c2146c1e8813d1f8e404423980cb0016332c0ba8dfb092a143401d424780be03668319067077e023a045cf6d0549017e1e1840100a605840018eab243a12d4212404b8616557a020c175147500d601a906101163df4808818f1fd606840b084eb02e2146c0018eab00823ccc01b80cf03861c5c94a806d20d60ee4494860d1d9501060458f7d009605840018eab008210041e5809d24321092020d063006a41841a3906700be022c7be9011031e3fac0d0807d009605c40b080031d56027490c8247069e09a476c852f2072414c8348041039a39bc3b880d90d69091e28d800320ae034c0e1871724b239bc8348403048e109201ac08b1efa40440c78feb0342012c0b8816100060a5401a808fa37a3cca01ad0630a36033c0e187170dfe4a540479039006a0efc833408fa8c63aaca95826304de415c82988ff28e9022e0458feb20220934799808f20c2014c0b09067010a05c4001829520c60efc7b686d10daa49fc37f8e7120d2417c20185e107b6414c75a9056852b0f0c1cc840124be487400684248117022c0b084eb25ad002e0d18ebf08e6002c389424d811e418400183d1027a0b620ddd06d04fe415a047c08f01964042047d067052a3f1c047824d015b3fac0b0851b07823db436a86ff293e4042047c2951f8e05c40479063077600f40dd824c811f4044042803d02e2058428d8003011e1b6c37087690dfe070c05681a520d2417c20690710bc2203c832887d07bd0a5601e81711d4205c40b0851b0dfe3afc80841bb9eda03244004161822a000c4ae816103763ccc123c3d520d506ee7be807b03760ffc1b1906102c20ee400180591eda03243679295240e41ac1e4906720c639bc83484270c2a181c82b906d04fe0fec92e9129033e11b454641bba0ce41ac123813d1e66) (q (ReplayFast.packedGroup 6 0x94a06fc5c3237503662e991ba81ab51ec2cd8cd9099a295a066c30522e50326317921a8183330c28980c0818f42f485c83bf1e8103061af8564817f106403340b99e9a0efc87740b7a8da3d02058c59902d500d6354864b1c6219c43fc869d0b821d742c680350b86242455d40359696178c5a4400b801607d401a86e90bb2263a01cc65509ee00e2056c64522c61bec77581e90e823e92054c2070005028e9b193a3237a29b204cd5190f05023696687f90eba1a1c2ff8e30804f009c578408b980a07dc0f891ab0566198c433810b011a022c1dc93f30cf649f435688930d2604c41cf871f068a2a34700883321ae439481194f721c1023e8e182ec81170234433866313da19ec33e86930b460e7c3ca808a811b1a34895408b980a07c40fb91ab0216219c159866313da559c2f38f8903d2022c0c082db000a1cba045cce119ae31a49f88ce2810b1714a3780738ec2372a034c9ab0005017e53480d6808f14d4165403b80763dec005803505e627fc01d8003059e00d42368085010e01e404180891f263d2c84790db1ffe03241408135008e3f4c87381a701ce4a4a023c0bd00763dec2fd403b801611b41dc81d5007615a41d48205059e011c042808921b643547ff834d0eea459c0968fd305ce4302023c03b0a76002c0ea8205006a0bcc749403ba386002e01a800b25124e8c01d8047242647ea023c03b2a36059c00593a31ab64a2431a863b006a0b8402380bd131a17ec2f1821e808f002c9d19289008e29041bf8e2902725452023c00b082a017c01a803b00164a2429f93a304323cbc31e829f1e2608f420e8a4106fe106431781672a36011c0629515228e04dc0f3405f806a00ec00592890a7e4e8c10c8f2f14820dfc1bb88550efe38a44fa9476808f172c0238087010602ec19682771e3e1e0a023d28914820dfc714862f0c7604bc248403b82ce546c55f400b82ce546c55f890b0076546c005403b806a00ec2f98046807700ec01a82a7271e17e4a9e821e808f42d47b1822320a100eea8d8167006a44b48a7903d0b9e0dfc29d82170076011c3a38272808f097c7978abe8077173c8969286806b546c01a8167008e00ec043808300be173c13b405f8106021c7868243113d00ee01a803b00be0dfc1bb8143201d017e01a803b0286554201dc03500763ea42b1403baa3600d40b3805f1ef6356c0018047078e17cc01d405f806a01cc1e885630a4614fc3348218808f00d45209289078e0dfc31e8f3f008e31b47144047806a290494483c71e7e172c0b3951b010e020c13b889f02823c3a021c0bd0bf500d60218035008e267402183cb237a394c31d8f3f2352024a021c0051ef6546c02f804306ee00d44c74043800a3deca8d8043000a017e0fc8f870bea0c9c08c8782808700d40238e290abe1a4c34b83cb131e4bfc1eb8e3d0a0e14c201fc1f9054d0086180802080775284873403587a200d40238020804f176c2ea8aee804300a401080271e0500d61e580348073191c93d4035888a00147bd951b028604bc8d494b11e7e18cc8e78e5506020a9c00789d9118900ce5cd8cad27c232ba005c1671bd1002607281791201000e808804320ca00cc830800900163eb483380351fd6000c258835100bd000e0219065010200cc830800907ea0694001906700963ccc0058fad08aa148401c879300760ee401f84ac8077419c0058fad00864194004803320c200d47f583f50692017c01d92490f4a1ae41ee403b835a13c40218eab08da11bc629906308021fec1da835d1d2e38bc6dd403980864194019906100120fd41a4876907b900d6072817309721f3437a86b280070024001803908da00ec799803f006a3ddc8314035806a002201fc3cb007d00ee01c8009007603dc01fc03520c500ee0348033000600ec494906b080202345f8403b806601a401c846d001641840048003007e418c20087fb004a031401d8144807f002c7d6803f014601b4367804320ca0fd44a883f90ad23f1c04590571c0641b42ef906b011a335a01dc04320ca06b4a5180de807300e4005814e8073010c832803320c20d24004800b1f5a00e41dc83cb20c6581c833403980723f1c04590570066418400484f10086002c7d6803b01ca3fac04281ad07ce0d446ff9063289e332c1dd9066807700e47e3808b20ae179481c80a9014600cc8308009034a010c832800b1f5a000c01d90530506073482f906d0d7a202497e86ff010a020c28d8f6b038500ee01c8fc70116415c01990610012002c7d6808720be06cc1f39063011e00ec833408f80163eb40b8817d29f63df2045c00304f609fc82f905320da021c4044039806641840058fad001203040478f3300723df4801800b1f5a038c021906507ea0ee41e5808b20c5023e8b386d5247e1c5c051800b1f5a00cc830803f00120694001806900da574449483b920d6100404684290a36071c1978289071e415a046c6150c0e06ea019c00b006646f40a24033a37a3ccc0198feb010a06b483380cf0012000c06380c480673ccc067800b1f5a00cc02c808f0086419400483f5034a020425c928f0d661c2410586e102b61c4c0e0832f0512415c1c7932b049e09040468f7c811f002c7d6817102fa0a5c7be4009808641940058fad20d2419c00483f307ee418c836808f01323ccc01995350d9e488c05690610786) (ReplayFast.packedGroup 6 0x204c40b87530f0a1e743f8874509e650a409381a71a863554a418d28834f0ee42ed84df063619649db88110ea61e1440b8745024e1e7427984f70352069c63b81bf0a5106a60d181a78af6292469d41278636137c27b8499085e049c22c84530a4d068e9e58d208087195402181a319a6176ca0b806718cd068e02184df032b127c13640439446010c5034183893e1492021c49f008505f68b987dd114505ee18e85c90e72060ca3741798c8a1eca0bac1f104f1039e2e180e682e701643a3408b85f2022a021c65509ee010a0b7c64f0cde4cfc3fb416d954606fc4d2416b93fe14ec7494161863e26fa0afd257130504ee18e813a82b7150c46e415789b22ea208cc8290231054e0d78e9a829b295400841438d0210f209dc5c71c4504e60fe899c826f1a9492f8131a2e63c4429888bd07aa1ffc5d58015036a04ea096c68102de4dba094c3052afd048e7f1822904e9044e2508cca821f06fc3df410785f2219a07bd43717d103d60ac84bf1ce503b6a908d1e81b30ddc43d40d5a8fa0c74929876081a326ac05440c7a25a031614e85aa8183191c8a240b38b1e4172058c305288502ae182873680db0074212406b8baa2912024c1130246267495a404392061a143eb403d852653b201ac59d2a3500c62c78a98803b172c1f08419016200f40b3806b003a428c01880bf03f2010ca1780d928ca00d415f40438092163401e8167017e07d480a800e8063019c0fc8a00803b010c0358049007a059c058858d0832019c0fc89ad003a1a14198401d883200f4033800f00620e3400e92cf007a1064033816703f201240358043135a295c018864b00da3c1c1c985c31681010e02186a9003a14c426a8691007a059c03580490ab202c42cc841900ce07e4a8c800f135a3a4c06a82b50efa00d48dd40438d52007429884d500921854035803d02ce1574018838d00860d0400781f9135a295c17b818080db00f4024858d12de308c01a8c8080d7012402cc59928f5010632388b4807b01242cc858d1ab600c41c68419003a2afc6af8cd90d8a00dc9678bc0806f178c45d94b3259100c60188419009216345ff85990086172c20f94db0182330c2ac8019088651ec04d8a6d006e0b0c0a3848b057900de0a7814d058254a2018c0490c0e01242cc858d0062106471e8615006e00f48558cd9157e010477387070aba3812020d0b1210616c46af403d806e01242cc80310b1a356c55f8223044200f42f18d5e807b413c8e1907a806f010c0248615006e38f4018858d0b323d6c7aa8d5f157e16c479c8ee7007a161201bc0591e52034c79e4031809200740208e3d0c0e185401b803100b303440679016806f00dc1fa83fd220900de88183f7221900c60b380490b1a007401880b3238641e2018c6a900860edc0b38e3d018a010428d801d009215743038615006200dc2fe8059015601b481990af034601ac86990ed1fb60cbc16e800e818b01ec040807d1f3e40347e494e303221fa202cc27d00b20a14858406d834a06a40d58fe7204e3f0407a829880b301643b5827d0d9e381403640b38a3600740b380490aba010471e86070c2a00c4021858d0b320314773924f073651ec7e482f70165031601b805920ee404c82c907b0102069413f8e0d14c248c438981710ada3f24145815f1efd00c602c90f721f2429c81790fd01020fd40d2827f14c205c47e48f9b21d2431401892f704fa41d2020ce3d009218540218f3d02ce010c7aa8f2901a600f60218f29003a3d5c0d280490aba3d3c354851b0a62107c27593211e4200f440380411e463c9c95582c3029902ce7c690cf1406406c8699089213243141fa81a51d4502c6354801d037901262e580490032004c00b81fd13ea25e42b040498832172c354801d0a6213a41ab86910086012406680b300ce02c400740b38832336420c85cb0d52007429884e90086107c27592f50092157c033838506a645dc04d80b3018a0b0c193816d0145031619380c68167172c354801d0a6213a420c804900861a441ab80b185660bdc320814d05d64302051c8391451012620c80430d52007429884eb09d2172c97a841f013618bc29e853f0cee14ec661855b0aae012466c8067092d0126076814d005a4aac05888308087106400e85cb0d52010c0518561273a18d431e862f009206f46db40a38832028a058cfff0bae4082021c4190086028e20f82da80871ffc2bf804512f1007600e804307d606dc038858d0cd6172c354810f0c2a0072021c0a302ad0076051815700860fac0db8071003a52940834043803a172c354861920ba19aa00ec01d0be200742cc80bf0146172c35486d302ae19ac30c401d81624e2405f80a3003a1aa420c800d13921c64021858d1ab6194c0ab81b70cd614b4782817a8087028c25b80bf0da6010c2e586a90c321044407852d0c2502c600e94468147010c20f850b0a1a0312021c82907d603dc058841900ce004c0598077003a172c354877f0146010c209810f8c3214b430640a3810600940099363014624bc1c28e59001d03de05e80bb0a31007607b80bd0166174420c83eb0b961aa408786190a5a0074306410f8832019ca8b41078a5a1aa48c891f6813f019c194401d8b9618642cc8635109e01c4006857f036e08ac00e809e81ef1aa42e5852d082e381c0db8612803b00748c040e7845a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e08a84eb033a01e43d894e300320c1408f401f803e08d2086c31b062102e6054892c811f0ca4047406580ca052c05c406580ca02e41208121009d01962e4864b048226b44b7806513e64b343f6912f00ca172408689a1132a050e46c851d2359043696687f90eba2424adc40b981720444a5394ad03d20404086801100ca172432592cd237644fc3f783190c4a1e14192845924ae277a086c2410a8e043405c81418566529c17a94c1236102e605c831d26e9043605c831d063204445fb40c38b9246ea05cc64b002217244b7406582e207842e48065064207a405c91ba80cb05c419085c90482151c30f80c30022052c03240c383c20c842e4861f0173252c0084065864217240f0861f26822eb496684df002217243f787f90f6e1d742a7853300ca02ec9b480b9196902ee0bd92ea80cb00440328ae501734d5c3bc4009823a0022051ca29190e06fc6a64009800e10e472481430012125420081b48013001c72494c9233a396c21c91ed021a050c06181690146001c724843923da04346fb814301861f84a898009028202e41a983870176083430240b9a58e0c9c0bb85a5017243ca004ce491cb644640038439021a050c06180071c9253248ce8e5b02d247b4236832d1ff242f480c90bf21763ebc7c5852107ea0022061c0c3026606d624a85770921050e72d8e491bee001c8b58143036a28420a1c0071bee396c72494c9021a46748f681690a2a028e96f800f0145043608e919d052e392207fc007232250e205dc4390032272c2c5869724c9001e21c93a90856001c1ba84392b421a5c230822f1c49001e8f68007028602ec1ba837b0872568407f81d9005a04bc11b83a50a8a3f1207fd19d037a04bc08680ff098a12541e38146837b47b405d8375087256848f040bb887202ec4208093046e07040de85f5001d070621c915b27ad06f6330892e828747b40a58326800f47b421c868f0c5a18d431c86810d22258c5d194dd13960dd48a58071251a47248ce8fc30286257413982792a12077400341438d02452c038814303aa0cb4003c007078e2e0a0ddc2f3237e01da0dbcaa91352282c57341ad888a0aec3c682f32a7102a618180a882f3157475e40a98d4e19fc054859f00cd02a60bc81bd2b0207a40d686a7037652bc33f80670b3a07bc17e89ab0d7e06dc0548ad2836f06f4ac081e9035a1a9c0dd94af0cfe019c2ce81ef05fa26ac0db814b03821e1c0548ac6838302a457141bdab0207a40d686a7037652bc33f80670b3a0bf45dc41bb829606ec0db81bd02f2352a0dec7871a4d06ee0d686a703de1afc17e8bd9135602a455e41ad82f21a9c33d8633058e06b40dd811d1a3d06ee0dd86a70cfe019c2cf81ad0cf618cc0f781bd1b1a3a3c5198043186506f6353867b0c66465a0ddc1ad0d4e07bc35f814b1ad106b635381ef0d7e34c40f781b70f0e351c0bcc2fd10b254bc353867b0c5e07bc33f86bf05fa4d1429888d5069618541ea81ad0bba05e20dbc6a70cf618cc96141ad87a60d0a0d4c6071c01069e0d3815f82be127469281a9132e07a40af864f24e106a60af849d022634820afc1131a5e265c0f481131a661f0492a4113835a06dc2548ccb02be06a400e841b022617040dd847d237506ee1548878836f06b40af81a9003a106c0898a2b23760c842e08b50835b06b4756849d02be06dc2e087bc836f06a400e841b0226445a0d6c1a9003a057c089841b035a127451b85c116b60c8488b41ad803a34d20afc15f0353069c0d4866d074224cc6758985035a003c23c8a3d0b82059c0fe82e30042543c09c95e6835b495caa792cd145e07a43f783210f6e0b8c8f385c1147906a608981a90b82069c1d095c3147906a60d381130742037c17141a7823a052c4a6800e822f495c00741138226045c0d1d25704d6003a08bc117034619b447041a3834e045c08981a30c9e428c7618367023a3c720d1c1170346069c29b81e10d0a252c0f4915c834f045c23181170226127425181a709b634748f888831725069e50c84fd110647320d1ca4309b6366208bca490226045c6be801d2705045e342899725b607a492a41138226025452480108227004478481130022045c0088ccd270e4de432583671d86351208bc4d709423c246954113812a004426a84d1022e11ac0d184ab0225068e32583671d8600443f38d44832b211467e4183817a3f840e441798aca168a09fcaab19ae0a349e84127862e1eaa087c30527e501ae7ef90df027e3eea021c043021e01aa021c1830636137c27b8043024e06540d191a5102205e41838d4e83470c1c17e8bba832b13dc32a869f0636137c408881902f21d74ada8c7e80870c6c26f8043021e0652021c1710086464c0c1419598fe319c4e88645093e1e9a035c18309be05c40ca81a318ce127c0358c828347464c02141958306049c2bd81951a464f2c9378c80832b060c0d6857b0a8e4adc40c875d034656d463b41838352060c0ca81271ab606b40d38d28835b0c6c26f84f7093206b43d68524835b1e14a6c918b0b7a565a0cac1a909be065466c4183863606a426f84f70bfa355436586450cb205e411384351ab61eb45e08d43007234a415c818319b106a626f84f70f5d069e26f9483034e05642798eaf0f3e17543f894291abd069e27b87af1a85049e18d84df0772176c9db86591022) (ReplayFast.packedGroup 6 0x7a4748854f123e14cc3338641005a3ff47c7818f00e900b633380f106c200b2050c54700fa01ec03f939505ea529ca56922d1f023fb4837818f23a1007e3f787390002007c2e094a703d2224403d807f0b8e01cc12c831910c5007e00f897680e701ec03f8254803f0004040807f0f964b32000c0af0142007c039807d00fe000405c88851e22226470c870b252239cc44340b9803e00040398305014201f405c81bf1132497c09b889509aa138c9f788968173000400f807d13e2221a000c0a1063e007c039807b00fe035407a80ff037e21cc000870d037204ec55e801d0f3204a412c400180e6028418f801f000202e403e807b021a21b4270818d02020c140a78149064e4a8c6ff8f70821b01cc2748305026d03fe07a80a1063e01f403d80ff0316061c26d84e1020221c472d886c81ff1c3c3b394b5014103d6050831f00fa01ec03f828b01ea03fc12b868503161c3c3b392ea81eb03d40f4828b01aa0284039807f037e04340a986cd183d054e03980f5025307a4084410d91660426352812881ff06e43b292ea81eb0284145831f00f601fc4fd825081ab028418f807b00fe03d414780d5027503d607a81e92b0601ca07ac0a1063e01cc000807b00fe03d455e828b04a21cf43878f1112e103d603980a1063e01ec03f8e870cf2247c07a85c90a6a4f8c2a740f580f601fc43a828b04a203560dc87650665028603980010142214c35180b9105a208400f882305160c742f8912b123e209c538882a8143000405c882d1042007c411828b00f601fc2e380d4803f054c00f810d0212028468f895709b602e447a807300fa020403f8c1f1ce603d49f78755085a188431489490e9a4b8433091ed09e2124447988b2814302e422681c2803f01cc3528109021a01f4040807f03221f3c3a181550142066426d8e0f0982007c18f85b91231007e03986a50002007c05c88e901fe23ba0ccc10d1221028600e810d021201cc35281910f9e1d0c0aa87d10eb602e40508198832301cc352810d010201fc0c881550b760674018891e82ab01f4040896109b6383c25e815512750676040807f0b6e16ec9a8891f0cbe164c8c1419180e6020403f8191124216dc2dd93510be2247a0c8c7a30eb602e403e807f037a01cc040807f0b760642084c00102a6210c08480730d4a0434000883f003e01f40408e0f098220dc41e80ff89d203fa0a9c10d000201f40408153107e2e3c084c7a30eb604220a9c0b902a60c6c18f88be832302cc48f415389be043403980b900fa020403d815311e22e3c3d18711031a04049e088a1062a22fa0a9c0b9021a38640e0870a823f1914930410d817201f403f811f02a6043446788f9131239cc3ac870f1c322bcc4b6410d823e054c05c807d00fe06440ce810d117d067603e81c6833301f403f88d31ce623ea0c8c11f02a6020403f87570eb21cec3878e150b76247c03980b9016623dc4bd8e1915e625a20a9c0730002020403f884d10a604243ab873b1c2a16ec423891f0b32417208fc0a11241042600080b900fa01fc4158e731059028605080af81722392050c08100fe16dc3e8875b00fa0672039c0af132202e447e800110b60c7c46b80a10ea601cc44040af8002216c05c88fd015e25cc70c870b25220422057c0b911fa02bc4b3801d130201fc5798881113a07b42e48252815f1aa405787a30eb6042605088d6815f000442d84db00fa020470784bd02aa250a050c0b911fa01f403f8e72800324b405c811f00020be4000815300fa020403d8f8f03323ff2000c8c3015e054c0da8327090a01f4040807b00fe39cc3ad900121223e5477d88190322063c7db9029000243c434f90f50c92078a000c07d00fe39cc3ad88190eb21d0c04084f1000222cc5c792b71162513c457400189e201f403f8e730eb620643ac87430eae06e43aa874d02e2020432b800111322e3c95b8897289e2252000c2af062e0284000807b00fe04ec0e480110a3e113408441c98d1620942de838b131106d603e8081111222fc47a88a1063229dc3ac875b0e8620645c791a5256e23c4278944f11dd06660c793c082a7054c0da818f03324f04182832700fe421a0dac19900f601fc7c181cd064d066605791e482a702bc8f280af2616102a057c199015e01ec04082e925de3e52057c0af0332102c03d807f1c3e06d40e4832702a6198c1f641c983320722057c1b503b20ca4057819900fa01ec7b841d9836a4ae20e6c07b00fe0bfc7c041c980f601fc7c141b58d02139ca8581b4833306d42e694b7033208d43518def03862444351807d01022e3c27a8743102e07248d2912b1141072603e8081171e1e8c3ad81c780fe06720e1c07d010201fc47a8957183e347c9608e72838301f403f9291038223c473988c883831e6c03e8081171d06660cc86a3036906f64678e7311f106d603e808100fe239449389210b6e1f443ad819d9ce6230a0ccc18f032205ec3f4943e823f02e403e808100fe1a94275811f02f639740cc87e904ce06747f9818f287d067671e817b260e3974133807d00fe3e1499284c90a12141cace8fbd1fe201fc03e8ff508e6243a0ccc19908163da40ce8e3d1ed1066635284eb0a6201ec040819905d205ec72e826504c23e5487a8a850cc609c20ccc4eb033202bc0cec4c9264902be95c80ae82f708d4a3f823f0db9)) (q (ReplayFast.packedGroup 6 0x4c1c86d857d0b220ee429d854707960f0c8ab8f4b274e531c8e790cd29c63e4c0379449125e33d479b40458056164429d86670b0648dc98383c322ae4e9ca6391cf19e2538c81d9005248e2dfa016c2cf01c203e407e8fd30dce3ffa015c5910076164400cc1a721bd004e17b82b3058a004c02891aa802700b40ea8217003200ac01681d500a6001417980450566199c2b886412292261c079806700c200b40eb8667056600141799073003200ac2ba81d500a615c43208987229207a40228013047e015416389ed020233440358195211a345a035cccb0c9e057c4b28ce3134e33e202ac1e904022aac0ae80550b1a04fc97640618cce0acc016800505e6006401581d500a615c432089872292199c15982ef005600b400282f302f215e42b48575008a0064179835101423d0480c90871ff2430c85c90b70342033c12e405380ce021c0449519042e0e744824045805a004c01582b300ce01144f68c050b4a07c40fb80050ae20bcc1c895191c8101168d5802d00320acc0228e41180a01440ea91c303760432022caab00ce546446f888d0efe0a2c84b402d9f0e0acc0158013005a011499c866705da06cc04f402d805a46aa017cb39136256d4584402d8032332c009811d19d6004466c816f199d004e159866300260bb403380f105e1004e0098c05000a0bcc015857503e20acc163805113da198c00c8067005e1a4c34a91710d460e7c38d85a30ae20e448a4802d047e036c287882f211a14e2017c6630cf5004e33182b300ce004c1538679058a019c8fb82b3011d004e00c806700c200640178cd1155601ac0f6806700a6198c01582b3059e410400982f11f9a470c2ba85690af20ca40eb90a12132067c84e84770255004e017801900ce014c3f5874f002629e2035c01916690186433813e80a700bc33182b314260bb2009c0670046004c0419519111a1dfc0ff87e4805f00640338e87054e04fc0179519212d00be00c80671d0e04fc1538ed101ea019c74382a7003204fc15982c50056198c00c82b303fa07d42ac91491e22143c417909c80570acc17b82c505ee0acc163810b00a247b403080190056335c77e92571556019c778802f21be3d2c029824103e201ac84f829311be31d47f08391224501ae93a878b1f2501860158efd05ee0064033927d00a607e41de4053854e04fc84f402b803200ac93e8efd05ee47b486f8ceb003a0ef2015d1ed05ee0acc16386671dfa3bc401790df005607e4ab390cd06f2069c0bf402b85ee437c0178ef105660b1c085805123da3bf433381e900322aac159806700a6057402a85cb0a76044c2af93610055015663a8d17167a039c60b4053a8921c5417640258cce17dc2c0401985ee009400c80ff030101162d2801d0b4d0096aa7804505ee0094092801905660154b0182f3129a040408e83890cc6199c2d28060808b009417b82b303a6009417b812500320acc03382f300a601141ac8663058e553c08085a900c343547a583bf00d50116033804480a70acc3338359008900ae2ae802b131d011617b954f18261574015d5192181009603380250fd61d3c8f6838300da108a012c2f7004a199c33182b3058a16a417b90c0804b470417b82b300ce1fac039814505e604740298db6803301141af801905660094015835b025201c41c8802906ba0184a6d4129808a0d7c1ae80190052009401582b300ce0bdc0dd839100c21d3c1da404585ee0112086c4cb0a7607fa022c10d2476330c3fd80ff05e601143e18baa821b48ec66187fb01fe0bcc02280672a3206b415993390906043489082c4821b019caea40ff81ba01ca022c2b31c9a011417640f582d6560a078c1b3065103be15380ab03f2173ca2182cd03f60a72072c1f71db5038e96f8df481ab56ac2959238817345cc2ee8108815702ac08e8e7e815f13d427f8bd2802b005401040a1a7ca230411f408b8e3a32ba040cdbd236a36d203fd3cf276a2c9a03bc20700d30c14034405b8606464c034402f81ba00ba022c4832a7100be01790e300ee01148018fb321be3e4c81081a50a42201a017c077008a0b6c801805b288600ba02dc8d11f6500be0008077008a3ecc74e90cd05b6412c01780190026005c201807f21aa0ebc24394330b163f4c86f93a703be016c07184550f9a28c40018a090de2072c1b486b080ff01dc74e90cd005e00548018f93068e4084065807f1ffe06c40b48a930962436c1f9893907b901fe8018f9300ee3a7486680451f66408407290df08aa201203ed4ad239101ee5618f1105fa00446458c2d00f6358c9f580351aee35c432285c5007901ee6458d1f01162d4c145860a80f324bc08e837b19ee02d203ac321008d01ce16d893e803f170ca074001803e1fbc000401f80fa1d4c0e3801f00034b34000401f91ca00043f7801f00e6249c03a811105ea251c050407580ce1f243a9808100fe233403a88b705ea25dc53185bb211e165448f407380021fbc0398067272a1704a5394ad03ea249c03c89590b3603bc11c8ff680e700042e08753118601cc03a888480e701f403f831906260abc454401f91ca007c3f7800102221d4c03988b7119a01d603e807f1c2101ce00085c111221fbc39c85c700ea07a4039886a80eb006c000401f91ca1fbc3db801f0b8a02840bd807900fa020403d939505ea0acca5394ad03e2) (q (ReplayFast.packedGroup 6 0x56dcad68deb0ebe365c278912f26624b4a010c07b00b600840218033012a00dc17e958303d235043228ab5010a0e54655403780660254021864500b635042e28ab5235e008402180331a82025402d819b0e4a01ec0548b9b2b2a32aa019c043004201ec352912b00ba00cc6e38be3006e3722019c05d0062491403d86a5225602a402d8077031200ca02ec05b25e6017203bc031248a01ec352912b00b60a4c0198fb922de428a019c0a90c8a066c39291af006632aa02ec645157a1be456d404380f600042cf805d019a010a02ec303128d010e03d8043015613ba021c5cd020e03ac1c5402180f6000432f86bb00f600048da80952326016c50e8ab518f6350469c81bf012d00060108d43005e00c402d80ab060a0004021849b094a01dc02e8d9724be36d203bcacf24be2b5a02ec3050026017405295871a6201a41038bd080bb00bc1b6830502fa00446dc85c50159010e18280ab00ce004c018805b158635c463b86450086197c05288a31aee00449314001860a02ac0338013006200046b88c77145a010c322865f014a228c6bb87a11a3d010e5618bc500ee35ca000cab5143a00bc03f830500ce016c270808b011a000405986bf19320354655865f014a2ff44518caf0086329a000c65709c20db49ae94b50ec21d8c3db87850e9a48e422e84570206041431286290866154416a805d03d60002046c0131769022e270802f00fe0db4182806700b6023405986bf011502ce3518469195d0236270802f060a06fc234808d0d7e497c3518db8811b00bc1b6808b860a019c00990bd219230f474e934e80ff0c140558067002600c402d8a4b1952058c03f81bf1b6a02e492f934f217901fe0338ca900262f7432395ef296a1d843af8753225e4b2462180f91fc5017e03f808a806300c408d80311052173c010805f011a01cc6e6408d811a004c02f803100e202cc55e8dc700ee2f8a046c03113ee0c1402f8031004221546e6405f80be004c03380310042016c6a18ab5176a31ec0598293183a29c469e407b8042350a02fc0f50062008402d89c7011a017c01a8d791ab6191c93c405f811a017c03d408d8b7e34fa03dc03103f200845168d7900f6167406b8c7680bf00c44e389f701ea008402d86470dee1f64046859d15c2356c2ed86030526017a046c5cf03f2031a018c0211a8602340548d41006215ec07a805b01822c9c54f8c770c8e244c0878caa818301fc018857b01ea016c5a18a1d0b8e15ec01a80c100f72b0c03d8d63178a56b44768d1f236a35ca07ad2411a3900c604680211a8200c46a140cf864e3b4a018c06718f6023455a803111da34f2018c0310841023601080711a850086046864b004209249799241038a19c43fc875d121234740a581888043008402d91ba804302349c58089011a036c4cb81fd0f2e07d44ac8021011a03d406d408d819e03fc009808d0216171420c8d408217016c8dd808d259a1fbc3db899703d2479c851408d8b82016c07e85c101fe004c06780f11952023420c8dc081ff170402d81e117ba310c71887811fc603e407ed1cd237503e62d68dbe819f170407c81e117ba310c56c8db5019e0abc78c8067289636f46cb8007075235c42538a651e3613c4092849481f303e402d8d39137e287207cc05b23da00448dd80f118f503d62e0801d156a4b343fc875d143a03d459395b716d103d6a3e8c7a80bf0c04658405b941a03f418d8a8b17fa017c62582fd00b6464c4ea8b8c80bf03f418d805f188628345fe80f903c2529c07a8c4681fb283402f89f9149603f452981e1259a529c3f781e90f6e479c52740fd933e0bf402d919313a6081c526405f941a03f42e081f901fe0c6c4fc805f14a503fe5fe805f189503f607c89b906362c4207cc3190642278a07ad2cd0fde1edc0f491e71886170458840df8632037a078d4a703f203c2079c2f500260cf41918b3681e30bd44a3924481c3231c51040db9a7617245a140cf859e003a064c6450c8e2bb456680a180f2004a04fd3f5002500be0098067005e319a04bc3370eba047a017caab012e00bc18280a519ae0a4c197957b012e00bc18280a5065e4a7a04dc6450b924d5204bccd3002600bc555856900ee004c5d0408f83da039a017c02f00ce229c0098cd90b8205da044c0670026003a017c02f19b2004c89a402f80ce319c66c8aab0b82022466b801d001a4b343fc875d28fa00ba044caab259a025c3fc407380de01ca043c4db0ded01ce89681f90b56158429e89f480e301c42cc93b880e3041c03980710b3247dc19583052181020e30782c880e7166435185cb0c3217c400e8305268e217a038c6a300de0324541806f83f201ba000c1ab000101be2cc859b001a046c986806f00e20a84705872080e301bc2cc859b001a0a5c67d406f85be14f44ee882913ea283a00bd181047e005c04d817480db08cc108406b85f2004c2cb909e80631a9401840618b96158400e85e50fb5015600982f70009014e17a894680974bcca8790a2800300043f940458002012a016c001240900960008230800b30142c8853b00a6064c86a8045077215a40028f4b080a00949c690db069a1ddc36c802d01063db47c9402d8b22014c86a83b90ad201142028025271a436c1a6877522ce0dfc1bb853b02b63bc4374802d1e61009629d91cf0049014e2c880450056) (ReplayFast.packedGroup 6 0x5c4015851b0022006c0168abd1562129c024867528ca1fbc3fc87530eba56d4550879901e2048c53f4049805600b455e8ab1094e19d43fc875d2b6a00ac253851b0022519404481670b82008c0fa879712b2005450b402d8056006c2fe802d158e1704325894f244100b601584a70bfa146c008946500362ae42e0894e805700ac007802b0112005401881670b8207f40fa811912b22af40168a750b8e052c0089543237500b600a8959060219ca015c01b24ae0bdc016814b295a0404015887713462b1c45584e10d922b4a015c02d295a0404a53814b259a1fbc3c282f7011217040fa802b202a0124568801101d9012600e823a805b00b4018c01b157100b692b80890b82264c55b8883003a253c8d191ba804b0044024837b0c2d008e0fe8166803f13549568010803710fc0f091ed08f2006c2a39245259a1fbc3db801f0046153c0f48996804714dc612401f8046006c96687ed225e1fc42a38643248a007c3258025005a1bac18b8030805b4b343f787b712d60dac1b791e70c961fb4897844f08a2073c158802d00633a04642402da59a1fe43ae87ed225e46b454492e71c6249b41fe80d3034a09fc492802c804b4b343fc875d1aba320c18b8dcb1575007e00d80230062529ca568101003e07c417a93950566151c92292cd0fde1edc0f4854f0a661e143218d5d124652146ab866722920004ae294ab1a92085451240238036349c7568d248037008c044801b0832347a00dc01b004631dc92b8a19259a1fe43ae95b51831008e92b80892a9e007c0f881f7259a1fb4897802500b6058441a8023256e286a02dc02509ba007c00d954f03e207dc4738089259a1fbc3c2805a804b553c92b802480b72534011810109f1009696687ef0f6e07a48f38a25003e07c40fb80890832138404492cd0fde1e1448b894d00460404a908d2c8037006c355801f053e535ca564023a02a04d489b401f8046007c0358064803f2d2c018801e8047007c08892cd0fde1edc011802523cd008e02d8023003e044496687ef0f6e0b3c2a3866d294e4e5417a81e9298207fc9168ec90006076c036908f0b42052c03185d1284e422c11d82e280c74b343fa86c723fd016e011801f0222226ca56810105ea495c4e1814b16b6138445586c916c900960f494a68047019400f81110a8e0224a53939510b207fc19180231315007e21f801f0a360194585843f003e146c03289b3087e007c28d92cd0ff21d74ada80651641007e01287c700b6265c0f4801f00c64b343f787b70c8615541b38e79010e0002031c5472651007e2a380e1259a1fbc3db899703d2155400f899880b7018c03489af244e016a034c06313664b343fc875d28fa4b343f78995234603ea031d2cd0ff21d743f7806300d202ec8d1908480d324f404492cd0fde1f1c2a386430dee106423a406398ee1384590805b8f8e030a012c0651689007e1b380690a8e1f1c00f802508ea016c038910700c501c663b88e71d1246ec027843b03110096012805b00d71064044405b8f8e01945a28b21161620ec46c4025803e1f1c2a3830f0b921e5c3c887a92216004c20c8931037e013c4d9401f8f8e151c1b6802f003e17f40358071061e4c9c2a585c9259a2184718864b2216223c39587f907fa069402d875d06660a4401287230bda15a420c8931037e512c4d98b4124fa0bdca214071889a46ec20c801080d72c84325934b1905007e2a3847500d6007c03191f908a21ee2035c54708ea3214590828d0c963ac2034c2cf08f1018e00f833280bf110499a8ef9046d017616780d11ab5013e090938700c65044027845b24ce2e9202dc27f050a0892028d0cb218e12e47fd4043999a022201bc2b3272a529c17a815d267100ce31d8600804304bc24585ee803f0a2c1498b4c8003007c0548c7b006634ec00f830500020cbc0108327016201c407781f900be425a019c00124ae2ed401b80331a8100de2e28ab50ee634fa019cab5059e00cc2b4820700d2007a019cd3d0be2007e6a1801f0042003a018d2cd0fde1edc51a91e6803f007c6a180210221007e69d803700a2350c96687ef0f921d4c019803116de3724116830d00ce007c5f180431b8d01466a192cd0fe200cc32185fd27163ab45b683190dd6052ca118d7480870bd401540379a7600cc6a18037188e2a2ca878b10806f34ec0008c491196003459593cc806717046a140318bd60002010d257000301ec054807b015600c4000807b006e010c02880330c8a46d4010805b153e29cc56b85c91415016e02d8021006e010c03d800100a246d4018803318f6004404d8b5316d206fc8ea809716be4fac5b7403380662f72028c0210062016c028805d15b22dac65481631ae20a2c32380db228901760288037004201740358cab01d201d4593406b80ba01440218037004201ac57e8bdf277e01d2035c05d00a200dc010806b09c221fc22f8d7280d70174010809b1685017632280510042016c0c28adb14e63b8c56e4051815601ea021c02100f60004018810705f20a9c02f8ed127ea02ac33195832782014493e8a1f03fd00de010807b0062267c52589f913720a2c01b89d3020e0a9c52890ad00d6293201bc99f004226e4145803114961724322807b0002016c9d6845f228a13c452691b50106566400840218062008469d40338ad2464c2cb80811952)))) (q (q (ReplayFast.packedGroup 6 0x20a404c40798af601e2091c4dd098504862a090fe8073137401c40fd8c4612ea075c0eb01f9047e0f6804c81d72924075411980ce028a08bc089010a282c04141139a3e31dc505802482230594000410f90221a7a02ec2af0cae0c5c37b86ef24f653b4093874b2522140c28080d305a6074488f400f801e0172086c00f1aa9032600780c88143003c050410b801e26da03cc00f00f1041e00781b68147003c05140f7801e03da04cc00f013104160078d5a8207003c51340ff801e246a07ec00f139103ee007864c81f3003c38c40f5801e4e02079c00f0d9503c6007886481df003c2d740ed801e2762075c00f2bb903a600795cc81c3003ca1e40df801e4e2206dc00f125d035e007885681ab003c42e40d1801e25d2066c00f12a9031e00789448187003c25740c1801e35ba05dc00f1b6502e60078bda8167003c62040b1801e3692056c00f180d026e0078cb8812f003c6944095801e2f02046c00f169d022e0078d368113003c6434087801e3582042c00f1a99020e0078a288103003c52c407f801e271203dc00f173d01de0078bce80eb003c5734071801e2d72036c00f16ed01ae0078b3280d3003c6144065801e2c72031c00f1729017e0078c3680b7003c5824057801e281202ac00f13dd014e0078a96809b003c55f404b801e2d9a024c00f15a900b60078a7a8057003c5234029801e2b32012c00f1471008e0078d5e803f10ec000401b827a426a00cc1f5206e005e01481391759003e007814b002e170400d801700320464007801f004602240b381f51382009443d8693067d009600a86e88037005c00c801f0036008c325808902ce00ac0d386710fde1e1400894650b7a0afc9be93a110f60d9c012918b17ad00ae10281d51ef5008e75680190036004401192cd23761fbc3a982bf00ae5112011c01f0032006c00b8023183e00ac61a808902ce07d448e8205187d00ae00b801b183e4b343f7801f0032004400786430b9612cc35593a30b1a4d8cad7823906ce0794015881f13d652240fa820513c24be4587402ba59a1fb4897800109ea47742e893a50495008e00b801f00320c6401184b315f600969b1858d259a1fb43a4864b1c620abc2e882d3274a0804780402386324b343f6912f003e006400d801716ea02240b381f5256e08145b2401f8032006c008800f002e00ac0b381e9249e007c25985670b3608e401192cd0fde1fd43f687c90e6a44bc012899b005a170c32883190bc616cc34d88bb23ba26ec1ec84f1171625f4a278000805b00440168e7717221944103824525d900b678c8bbc804b2d24008928b0ca20c6461140238c96307c9cc80231baa037c5b84023914a0ec200fc0110c864b343f7801f0dee17040118c1f06322dcc7568b7480474b343fa87350046009475693971695009658180251e323182012c8bb1605008e1f8802318be36345818f9716f9008ea878b48803f17049be4019a4ae005c2e0801b00324b343f780110c86007c9be86f6803f27047568b1a8033003c00b808905ea166c01d8018801f006c00b800f0b7a00b40b381f5004602248dd814d003d003e00b85c10112003c34a84d50092166c02580252375012e96685d30c961a72024c01709aa17049be91bb005b005c012c5c10f8d003e08b801702ce07d401185c10112006c0168025135a02240b381f50b82003c8dd87971a1604e2012c14d004900b633686af26fa1a6434089ad012a46ea00dc017003a192c0d1801b009200b49be804d0492012c83f402d8092006c0d1801700560224a41800f0c96007402a802d26fa013619c896e8093192c01580170346006c024801d26fa25bc58d864b0056005c0d1801b009200749be896f139a15bc4e0404982ce07d40118089003a012432e88411ece20d2024c93d1eea543c96d402d927a238c9c28f748037170400bc04d0092005c0168a4900364ca407e404d8092005c016801b029627a2024c017005a006c58a8049002e00b40158053237600ac01680170092013400d84e114ba26f4a87806b14bd014e026801b16ae3614a87806b1b0d0136008801b162a46ea024d329002f005c00d8d50802f005c756801b1aa5010eaa783ab24f9005e035801b1a8a010c0168017001e265ca5291c92412153200bc017008601340d3805300910136942800108824b343f6912f235a13c499b4049a59a1fe43ae87f70e8a006c0248c3b2b6a31e2024c4df2675005e02185cd005a0124259800f053e107400b4049805a4c4400d802d1092010c96687ed225e279c02491bb01e64532024c01b2a0a1b940a191d713f9010e021802d1d5a006c9668a5f0fde137c321924529523162021d2cd0fda44bc325801b1d023742016c117005600b413580890036010c62c92570036374496687ed225e2fb415791a51e324a146d48de300be0002021c01b00863ab462b4043822e00ac135808900363ab46e79257259a1fb4897801b17d60abc78c9435256e3784000805f1b4d00c619f93cd041e1a3434a863f0c6601343ef402da4ae17ac007402b806200b42e0804314d60224015851b0086477c2e091bb0f2e276c4a7402d80622a1c01689990b82012418c8a6e8093059c2e080890056146c008804923761e5c5588139094e3e14a68800080931704015851b0022253c8dd402d803605c40168a6b06361704547402d950e) (q (ReplayFast.packedGroup 6 0x180c14382fa80170254004800b03f204340f486570cb6008a005c0950012005c007800d04d6002c03780eb010649dc034400f80160064008800d00de01a493b800e8033002400bc5fd0286008a007c20f0105002e32380968013021c03780250056002400582cd0202003c0148075130a048c024400f801a019c14d94a71e260b14595810d055a0024a0c800f002e096a007c06f020a003c03b80b900b6040c1b940178b2a0e8a005c087004a00ac00680670536002c7898017003207d40fe8f028033021c012802b00120044006829b00de0b9400c802d00ea0124425831900a5006604380250056003400591c700060b94086800928320a6c00c80710096016c036847b085e13dc16880210ef5006600591c7000604340048019020a03dc0079251147e02e200cc009001a019c2ca82e5053600440378031047203bc011908f045a307c42580b280170024008800d00ce0a6ca5681010016005c00c810b130a495c6358587021a530454a841d06421cc41d380388033002400694ad0202002c0088067053600dc68f806d00ea02c400c842f021a530454a801b08b100de0048011001a0a6c037803b00e2030400c82e510960c6402f401b8f120c8c3999251020a00dc1d38c97003500ee00694ad02020024037812301150066006806705360024a5681010032002e03780c701a217a409180cc8013003403380150012166c005803b1e3d00260068067053600c40218a9517060ea408282e5021a003414d806f0011010e006829b02820262015c00d017e021a012c3010019004e323842f0caa1b0a006c08900d200340758012801b495c0348089012a004c0088317001a0454afc815128f21d4c3b081450665004e006806f02b50036034802524ae00940098055001a0164172806f01d603ec37b881100860354978802b08320204ae482f7020a03941094043801a01641728055004a03ec03780eb086a015c06380430181015e21a81590df61d0438786ef0f36004c02c810d048210c448a82b71116055c0c68e3301960dbc04886df0eda030a012c00d00b2015403080fb05ca01bc086824100ae01dc225802480af10c404a80eb055e112c32b805701ae450429b805c80c3003402a805905ca01bc0308063013601ec0a9854880c701bc09a8085022a065c0a880fc80c30c9c90c841902590156006805905ca043403780470022015463b831702261bbc09a929124ae04541f7807680b3173403940558c8e0034023801100de01541b7836b02a61bdc02c876101120214ada80b480b3022437792910dee20443a58047228a1eac0698085009a02541448657055e522c8d2947905aa080c27d920c80ab008c00680470022054c8b04047824e1aa40948f608073011c082400d811201bc00680f901d600e4172804d011a1bdc3b0890900d100e604b800d009a01bc02a801d01d603e4323868b0eb602b403d80130b3601ec009809b00720bdc01d8c7880ab007407580f90c8e1bdc3b0805500ca01b4ada807e80ab03ac37b876112124bac02a81bf183d0036037813501e2018c04785cb003a0494006805900222cac7598139208e02f40a880610c8e4af44568c1e811f0b94037806301e2013404786f70d161d843ad80ad28fa0232056c0ad00d60c34011406380c6013432382e5018e01c402f8c7700ee172c02c82b31d66008c0f480e680c703c4031808f809a004400e808d011201a4086808f0045018e062925700c5031603786f70ec20534026890902b901be03780de817b0444823406f8b7a038407f806f225a07e40b980c480e7049403940b5a4ae020a049c4ff1a61018630e8d1e804314dc011400981d603bc37687330a6a153c08f808c800f02ac010810d000e019c322919d22b6045c01080ab01e600240744021823a001c6fb8421023a001c05580211282157403381250169008608e8e490702172c9cd811d1bee001c72286950256043c2ad8061017a19941d68021282a04ea010c007023a37dc2e5939b1c8a04ac0878691087247b4248848d0126008205ec11d1c8a1a540038df70b964e6c1c0812b021e156c0308147000e04746fb85cb27360e04722812b021e04bc05e895b0bf625fa05ec0bd0545043e9d19589198614fc2478c0f255e4594099813a81331aac7d3400780f2047421c8007046e47b404980990b2a0522003c0ab233a001c087814b01f1043e055919d01d604340828535000e03a4775843906ce4ea204cc11d021e02ac21c941101d639241b38e4b000e03d40a580f902aa02640a44155821a23ac08241499c8a1a44724837d23da10e41d4919f046d043e722812b0d2202ac21c8e4906fa392c6fb91ed078a168496384930cca48ac097813b2152060a07ec4d709ea0c5c07e91390c42043a09ac15509d604d427684d500d2057c0a48097009a0234323935482bf31dc04d86470a92057692b807a829313b426a814902b7025c043804d0c8e00f20a4c13509d613b40aa808502e60b942a4814882ab01a40a9c3170111053e0769144829b495c02d4149a4ae02520a2c08701120a4c02641438baa021a004c29b001104fe00f812b08c9030e1dc80c2805f0efc017413d878200ba09dc4b10a2900062678000826f134c000413589ce0002095c4e5000104a62718000824f1a04000403380662072027c7e7009d00ce31b8032824b) (ReplayFast.packedGroup 5 0xd7409b80510012437487190d9203e0f341fb804507c5002600480ae80333f54872847121c1005e00280a90ad2086c001800b292248540718016802b15a400a8005268e380200ac015000a15a410d8003001602a407194910792430200ac0050ad2002c00c9347002a006c00e83c921c5007629083c921bd006e1e49020803300142b4821b0006002caef91870b3e005400188510a42406c2b59022802f000c428918708e23f4200acd3117a6368c3138ad0801300241038092801f004c193400d85fa0012005c0050026003492f88a30cbe002c0038327001d002e002917307aa001492f86a502620014005934722e61674451925f2aca001409484d50156285434192f11565002e002801500264d1c006800b1146197c927925f000602dc1559272802b004c0068326802702a4002400f9e8242f4017813d21720ecc85b400d9e220012005c1090009002627f84f515a1001e00380dd05b60d92003c305000b0014005811b0016003c00e8085000a001c00484f701150026005800f003a003400280070142506403c869f1032205c3ae87450232002c007801d001a002407c80eb000a01e4003833501361e3c293400f802603d400480ed001d004e005800500120a9c07680a1019d003e006800901f203ac8a280888017002c006c0051e2a013a005c069001a002c0048005000e02240458083120e011c04280a30f7d0036006800901f603cc075800f021a1914002800725e202ec059803d0091003e002811d027d003600480888017002c0068009011203ac074810d0c8a4d5400480f9000a001c02480eb021a19149aa8009000a4bc400f811d247a041a006c0e9001203e4075810d0c8a0014003806b009601fc32a8a0b24f610dc036400b81d2002407c80eb021a1914005814f00d5002e04380eb0c8a002475b80888013052c002c00d00ce002c00485fd002a0bd400b8005020a176c007864701923bcc77780712a5a18241468ece801f002400a800d00ce0bd400b8005020a176c329800b002603bc007806f1169005600a8017809a0024007800b002603bc03782e5011a0a347344015802e0414006800b001217f40338f13136a0c0400a82c5131e0f9406c40178012176c0348009001e002c32980170c4e016c03b83190c8e24da00bc069001e002c037802d00520c640204013801a002c1808031041e045419f81fd2a82027445c807d0675003e075800d04d60042005c0230012025c006800b294e07e408681f103d24e5403385d50a6e186c8f387b5225e003c008806926020c24350801309e2022c06d8032801f00242ea800d0016529c0fc810d00de07a48f387b70fb2))) (q (ReplayFast.packedGroup 4 0x510c0089555002e08749198408802f2b9455e8aa3139e2ba40b687ba802b00149a38006800700140039347000a002400080031a62005400b8013015642f494f8499212e31dc1498d8c802f00140048001002a02a40058dd7196a0a4c94f909680070054004821b0006001c00293eb2976465494f85dd016d005600280091dc2001c000800b15022b9400a9195006a4fac5518ae9217a2af42e28121062e2a4200ac005001600240008ae51a6202ac4f28ac8801300149f98007800a001c052800b0841001e3b780071e82002485b813d217900263b780090a2642e2004c76f000e3d0401790bc800315a410d800300021dbc00a94db0012524200ac0010ede001c03385690436000c00490c3218200542d18027081200fc05b4015ab0e0012004c56903524302000c0050002465419380050ad2000400494bb0436000c1e49490801300149f58e00800300142b4801501524d1c00085f925be10442078a5a8003001405480150ad2086c001800b002e530c00080e3081a145c86190bd21761f140cf9019050a0fdc85b804521820f347a04001800a15a400a8017298602a40048c53242a3fe485d90bf097204dc00086310e51002600a80170ad2006400490bd1f9e11c485f4009800a086c0018285298602a400592df0656029c3e2819f035e) (q (ReplayFast.packedGroup 1 0x30140004003800e000c8e14007800a0004159866305da0bc40d9800d0651000e002809f0003003c00280070002002c77080090436000c00a80ab0026) (ReplayFast.packedGroup 0 0x283050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34985 : (runProg 6 (evenMask 217) (s34985,get4 s34985 0) p34985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7364 u31 31),(R u1 Z4 1)⟩,⟨Z917,(R Z4987 u117 117),Z917,Z917⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5515 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z5988,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4183 u84 84),(R Z7634 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5097 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,(R (R Z5603 u38 38) u102 102),Z2228,Z2228⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6312 u28 28) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,Z4490,(R (R Z7813 u52 52) u108 108),Z440⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5218 u117 117),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2415 63),(R Z5689 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,(R Z6592 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z666,Z4687,Z666,Z666⟩,⟨Z1758,Z5310,Z1758,Z1758⟩,⟨Z2660,Z5771,Z2660,Z2660⟩,⟨Z3706,(R Z6972 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4051 u84 84),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u65 Z28 65)⟩,⟨Z976,(R (R Z5006 u38 38) u102 102),Z976,Z976⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u57 Z2940 57),Z6060,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4319,(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨Z1224,(R Z5121 u84 84),Z1224,Z1224⟩,⟨Z2248,(R Z5621 u117 117),Z2248,Z2248⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6396 u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1520 62),(R (R Z5236 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,(R (R Z5711 u38 38) u102 102),Z2461,Z2461⟩,⟨Z3500,Z6724,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4914 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1793,(R (R Z5443 u38 38) u102 102),Z1793,Z1793⟩,⟨(R Z2714 u84 84),(R Z5798 u117 117),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3739,(R (R Z7032 u52 52) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨Z1076,Z5024,Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z5557 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6160,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4374 u93 93),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u71 Z329 71)⟩,⟨(R u90 Z1322 90),(R Z5148 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2321 u61 61),(R Z5643 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z6464,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z580 76),Z4582,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5259 u38 38) u102 102),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z5729 u38 38) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R (R Z6839 u28 28) u31 31),Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),(R Z4933 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,(R (R Z5462 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z5825,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3784,(R Z7195 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4123 u84 84),(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z5045,Z1106,Z1106⟩,⟨Z2180,(R (R Z5581 u93 93) u117 117),Z2180,Z2180⟩,⟨(R u121 Z3047 121),Z6240,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R (R Z4425 u38 38) u102 102),(R (R Z7765 u28 28) u108 108),Z387⟩,⟨Z1376,(R Z5170 u84 84),Z1376,Z1376⟩,⟨(R u62 Z2367 62),Z5666,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,(R (R Z6533 u28 28) u31 31),Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4635 u117 117),Z621,Z621⟩,⟨(R u65 Z1703 65),Z5278,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R (R Z5750 u38 38) u102 102),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3615,(R Z6881 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),(R Z4970 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1895 u38 38),(R Z5484 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 Z2833 63),(R Z5853 u117 117),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3833,(R Z7292 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R Z7369 u31 31),(R u1 Z15 1)⟩,⟨Z938,Z4992,Z938,Z938⟩,⟨(R u71 Z2018 71),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2911,Z6008,Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,(R Z7645 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R Z5105 u84 84) u93 93),Z1187,Z1187⟩,⟨Z2234,Z5608,Z2234,Z2234⟩,⟨(R u62 Z3193 62),(R Z6340 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4506,(R (R Z7828 u52 52) u108 108),(R Z462 u12 12)⟩,⟨Z1452,(R Z5223 u93 93),Z1452,Z1452⟩,⟨Z2431,(R Z5694 u117 117),Z2431,Z2431⟩,⟨Z3446,Z6628,Z3446,Z3446⟩⟩,⟨⟨Z675,(R Z4711 u117 117),Z675,Z675⟩,⟨Z1762,(R Z5421 u93 93),Z1762,Z1762⟩,⟨Z2664,Z5777,Z2664,Z2664⟩,⟨Z3712,(R Z6990 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R (R Z7455 u31 31) u80 80),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5010 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u104 Z2081 104),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2947 57),Z6080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4327 u38 38) u102 102),(R Z7708 u108 108),(R u7 Z312 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5125 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2256,Z5626,Z2256,Z2256⟩,⟨(R u126 Z3304 126),(R Z6409 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4544 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5240,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z5715 u38 38) u102 102),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3512,(R Z6786 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R Z4919 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1799,Z5447,Z1799,Z1799⟩,⟨(R Z2718 u84 84),Z5804,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3756,(R (R Z7072 u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R (R Z7522 u28 28) u31 31),(R u65 Z65 65)⟩,⟨Z1080,Z5029,Z1080,Z1080⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6184,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4391 u93 93),(R (R Z7744 u28 28) u108 108),(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5152 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2336,(R (R Z5653 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3337,Z6484,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4595,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R (R Z5263 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2566,Z2566⟩,⟨Z3572,(R Z6845 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R u104 Z1850 104),Z5468,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 Z2790 62),(R Z5832 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R Z7218 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7594 u28 28),Z141⟩,⟨Z1114,Z5054,Z1114,Z1114⟩,⟨(R Z2187 u122 122),Z5588,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3060 121),(R Z6256 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4431,(R Z7769 u31 31),(R u1 Z402 1)⟩,⟨Z1385,(R Z5178 u84 84),Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z5672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R (R Z6553 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z647,Z4651,Z647,Z647⟩,⟨Z1715,Z5285,Z1715,Z1715⟩,⟨Z2613,Z5756,Z2613,Z2613⟩,⟨Z3619,(R Z6915 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z864,(R Z4974 u93 93),Z864,Z864⟩,⟨(R (R Z1920 u102 102) u117 117),Z5492,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u63 Z2840 63),(R Z5864 u117 117),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3840,(R (R Z7303 u80 80) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7413 u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z943,Z4996,Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z5525 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2921 104),Z6028,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4211 u38 38) u102 102),(R Z7654 u31 31),(R Z270 u38 38)⟩,⟨Z1199,(R (R Z5110 u84 84) u93 93),Z1199,Z1199⟩,⟨(R Z2238 u108 108),Z5612,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3198 126),Z6356,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R (R Z4523 u38 38) u102 102),(R Z7840 u52 52),Z473⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5227 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2449,Z5699,Z2449,Z2449⟩,⟨Z3458,Z6652,Z3458,Z3458⟩⟩,⟨⟨Z687,Z4723,Z687,Z687⟩,⟨Z1771,(R (R Z5427 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2695,(R Z5783 u117 117),Z2695,Z2695⟩,⟨Z3722,(R (R Z6997 u28 28) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R (R Z7466 u52 52) u80 80),(R u1 Z36 1)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z5545 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6104,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4339,Z7717,(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5630,Z2295,Z2295⟩,⟨Z3317,Z6428,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z525 76),Z4554,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1620,Z5244,Z1620,Z1620⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z5720 u38 38) u102 102),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3521,Z6807,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,(R (R Z5454 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2735,(R Z5812 u117 117),Z2735,Z2735⟩,⟨Z3762,(R (R Z7133 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R Z7566 u52 52),(R u65 Z69 65)⟩,⟨Z1097,Z5033,Z1097,Z1097⟩,⟨Z2147,(R (R Z5568 u93 93) u117 117),Z2147,Z2147⟩,⟨(R u57 Z3022 57),(R Z6200 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4408 u93 93) u117 117),(R (R Z7750 u28 28) u108 108),(R u7 Z340 7)⟩,⟨Z1355,(R Z5158 u84 84),Z1355,Z1355⟩,⟨Z2346,(R (R Z5657 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3352,(R Z6496 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4610,Z599,Z599⟩,⟨(R u1 Z1678 1),Z5268,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u52 52),(R (R (R Z5739 u38 38) u102 102) u117 117),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3589,Z6860,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),Z4957,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1857 104),Z5473,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,Z5840,Z2825,Z2825⟩,⟨Z3809,(R Z7250 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4159 u84 84),(R (R Z7601 u31 31) u108 108),(R Z166 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5064 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z5592,Z2196,Z2196⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6272,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4439,(R Z7784 u31 31),(R u65 Z421 65)⟩,⟨Z1391,(R Z5184 u84 84),Z1391,Z1391⟩,⟨Z2401,Z5677,Z2401,Z2401⟩,⟨Z3412,(R (R Z6564 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z652,Z4663,Z652,Z652⟩,⟨(R Z1734 u38 38),Z5293,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2643,Z5762,Z2643,Z2643⟩,⟨Z3644,(R Z6923 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u90 Z895 90),Z4979,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1977,(R Z5504 u117 117),Z1977,Z1977⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5918 u31 31),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3860,Z7336,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z5002 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2073 104),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2926,(R Z6044 u80 80),Z2926,Z2926⟩⟩,⟨⟨Z294,Z4227,(R Z7690 u28 28),Z294⟩,⟨Z1206,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1206,Z1206⟩,⟨Z2243,Z5617,Z2243,Z2243⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6372,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4531 u38 38) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 Z1509 62),(R (R Z5231 u93 93) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2453 u127 127),Z5705,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,Z6672,Z3472,Z3472⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1788,Z5433,Z1788,Z1788⟩,⟨Z2703,(R Z5792 u117 117),Z2703,Z2703⟩,⟨Z3732,(R (R Z7007 u31 31) u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5019,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2112 121),(R Z5552 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),Z6124,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4355 u117 117),(R (R Z7734 u28 28) u31 31),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨Z535,Z4564,Z535,Z535⟩,⟨Z1637,Z5251,Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R (R Z5725 u38 38) u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z6822,Z3528,Z3528⟩⟩,⟨⟨(R Z754 u80 80),Z4929,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1818,(R (R Z5458 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2744 u61 61),Z5820,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3778,(R (R Z7143 u31 31) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,Z7581,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z5040,Z1101,Z1101⟩,⟨Z2159,(R Z5574 u93 93),Z2159,Z2159⟩,⟨(R u57 Z3032 57),Z6224,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4416 u93 93),(R Z7756 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1369,(R Z5166 u84 84),Z1369,Z1369⟩,⟨(R u62 Z2354 62),(R (R Z5661 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6512,Z3359,Z3359⟩⟩,⟨⟨Z609,Z4624,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5273 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R (R Z5744 u38 38) u102 102),Z2590,Z2590⟩,⟨Z3595,(R Z6867 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z4966 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨Z2829,Z5845,Z2829,Z2829⟩,⟨Z3827,(R (R Z7263 u31 31) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R Z4172 u84 84),Z7615,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5069 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,(R (R Z5599 u38 38) u102 102),Z2210,Z2210⟩,⟨(R Z3119 u122 122),(R Z6296 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),Z7800,(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),Z5209,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2408,(R Z5683 u117 117),Z2408,Z2408⟩,⟨Z3424,(R Z6576 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4680 u117 117),Z657,Z657⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨Z2649,Z5766,Z2649,Z2649⟩,⟨Z3661,(R (R Z6937 u31 31) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u90 Z908 90),Z4983,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),(R Z5511 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5972 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3864,(R (R Z7353 u28 28) u31 31),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R (R Z7366 u31 31) u108 108),(R u1 Z5 1)⟩,⟨Z919,Z4988,Z919,Z919⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5517 u93 93) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z5992 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5100 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,(R (R (R Z5604 u38 38) u102 102) u117 117),Z2230,Z2230⟩,⟨(R u62 Z3190 62),(R (R Z6316 u31 31) u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z447,(R Z4498 u117 117),Z7820,Z447⟩,⟨(R u90 Z1433 90),Z5219,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2417 63),Z5690,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3441,(R (R Z6596 u31 31) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z667,(R Z4696 u117 117),Z667,Z667⟩,⟨(R Z1759 u102 102),(R Z5418 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2661,Z5772,Z2661,Z2661⟩,⟨Z3707,(R Z6973 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4055,(R (R Z7452 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z982,(R (R Z5007 u38 38) u102 102),Z982,Z982⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z2941 57),(R Z6064 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4320,(R (R Z7701 u31 31) u108 108),(R u7 Z305 7)⟩,⟨Z1228,(R Z5122 u84 84),Z1228,Z1228⟩,⟨Z2250,Z5622,Z2250,Z2250⟩,⟨(R u126 Z3301 126),Z6400,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1585,Z5237,Z1585,Z1585⟩,⟨Z2467,(R (R Z5712 u38 38) u102 102),Z2467,Z2467⟩,⟨Z3501,Z6741,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4915 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,Z5444,Z1794,Z1794⟩,⟨(R Z2715 u84 84),Z5799,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3741,(R Z7058 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4095,(R Z7513 u31 31),(R u65 Z62 65)⟩,⟨Z1077,(R Z5025 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z5560 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6172,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R Z7740 u28 28) u31 31),(R u71 Z331 71)⟩,⟨(R u90 Z1328 90),(R Z5149 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2323,(R Z5647 u117 117),Z2323,Z2323⟩,⟨Z3327,Z6468,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z586 76),Z4583,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5260 u38 38) u102 102),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z5730 u38 38) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z6840 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z780 u12 12),Z4934,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1845 104),Z5464,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2781 62),Z5826,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,(R (R Z7200 u52 52) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4135 u84 84) u93 93),(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5047 u117 117),Z1108,Z1108⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5582 u93 93) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 Z3048 121),Z6244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4426 u38 38) u102 102),(R (R Z7766 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1378,(R Z5172 u84 84),Z1378,Z1378⟩,⟨(R u126 Z2377 126),(R Z5668 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R (R Z6536 u28 28) u31 31),Z3378,Z3378⟩⟩,⟨⟨Z629,(R Z4636 u117 117),Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z5281 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u122 122),Z5753,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3616,(R Z6883 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),(R Z4971 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5485,Z1897,Z1897⟩,⟨(R u63 Z2836 63),Z5854,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3835,(R (R Z7297 u28 28) u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R Z7375 u52 52),(R u1 Z16 1)⟩,⟨Z940,Z4993,Z940,Z940⟩,⟨(R u71 Z2019 71),(R Z5522 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2914 104),(R Z6016 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z247,Z4206,(R (R Z7648 u28 28) u108 108),Z247⟩,⟨Z1193,(R (R Z5107 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2235,Z5609,Z2235,Z2235⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6344 u52 52) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4514 u38 38) u102 102),(R Z7830 u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1464,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1464,Z1464⟩,⟨Z2432,Z5695,Z2432,Z2432⟩,⟨Z3451,Z6632,Z3451,Z3451⟩⟩,⟨⟨Z676,(R Z4712 u117 117),Z676,Z676⟩,⟨(R Z1764 u102 102),(R Z5422 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2665,(R Z5779 u117 117),Z2665,Z2665⟩,⟨Z3713,(R (R Z6992 u28 28) u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4067 u93 93),(R (R (R Z7457 u31 31) u80 80) u108 108),(R u65 Z33 65)⟩,⟨Z1027,Z5012,Z1027,Z1027⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5542 u93 93),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6092,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4328 u38 38) u102 102),Z7712,(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2259,Z5627,Z2259,Z2259⟩,⟨(R u126 Z3305 126),(R Z6412 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4546 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5241,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5717 u38 38) u102 102),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3515,(R Z6796 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),Z4922,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z5448,Z1805,Z1805⟩,⟨Z2722,(R Z5807 u117 117),Z2722,Z2722⟩,⟨Z3757,(R (R Z7073 u31 31) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R (R Z7529 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z1082,Z5030,Z1082,Z1082⟩,⟨Z2131,(R Z5564 u93 93),Z2131,Z2131⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6188,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4392 u93 93),(R Z7745 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5153 u84 84) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2342,(R (R Z5654 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3339,(R Z6488 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4596,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1668 1),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2579,(R (R Z5735 u38 38) u102 102),Z2579,Z2579⟩,⟨Z3574,(R (R Z6846 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),Z4954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1851 104),(R Z5469 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2809 126),(R Z5833 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3805,(R Z7236 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R Z7595 u28 28) u52 52),(R Z162 u12 12)⟩,⟨Z1115,(R (R Z5059 u84 84) u93 93),Z1115,Z1115⟩,⟨(R (R Z2188 u108 108) u122 122),Z5589,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z3069 u127 127),(R Z6260 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4432,(R (R Z7772 u31 31) u108 108),(R u1 Z405 1)⟩,⟨Z1386,(R (R Z5179 u84 84) u117 117),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z5673,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R (R Z6556 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z649 u93 93),Z4656,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1720,Z5286,Z1720,Z1720⟩,⟨Z2632,(R Z5757 u117 117),Z2632,Z2632⟩,⟨Z3620,Z6919,Z3620,Z3620⟩⟩,⟨⟨Z868,(R (R Z4975 u93 93) u117 117),Z868,Z868⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5495 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u63 Z2842 63),Z5866,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7416 u80 80),(R u65 Z20 65)⟩,⟨Z958,(R Z4998 u117 117),Z958,Z958⟩,⟨(R u104 Z2061 104),(R Z5526 u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2922,Z6032,Z2922,Z2922⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4212 u38 38) u102 102),Z7672,(R Z271 u38 38)⟩,⟨Z1200,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1200,Z1200⟩,⟨(R Z2239 u108 108),(R Z5613 u117 117),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3201 126),Z6360,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4524 u38 38) u102 102),(R (R Z7851 u52 52) u108 108),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),(R Z5228 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2450 u127 127),Z5700,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,(R Z6660 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z696,(R Z4904 u84 84),Z696,Z696⟩,⟨Z1773,(R Z5428 u93 93),Z1773,Z1773⟩,⟨Z2697,(R Z5784 u117 117),Z2697,Z2697⟩,⟨Z3725,(R (R Z6999 u28 28) u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4078 u38 38) u102 102),(R Z7471 u80 80),(R u1 Z37 1)⟩,⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z5546 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z6108,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4343,(R (R Z7728 u52 52) u108 108),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2299,Z5632,Z2299,Z2299⟩,⟨Z3318,(R Z6436 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z526 76),Z4556,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5245,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2507,(R (R (R Z5721 u38 38) u102 102) u117 117),Z2507,Z2507⟩,⟨Z3522,(R Z6808 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4926 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,(R (R Z5455 u38 38) u102 102),Z1815,Z1815⟩,⟨(R Z2740 u61 61),Z5814,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3763,(R (R Z7135 u28 28) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4111,(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z1098,Z5034,Z1098,Z1098⟩,⟨Z2149,(R Z5569 u93 93),Z2149,Z2149⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6204,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4411 u93 93),(R Z7751 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5159 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2347,(R (R Z5658 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3353,(R Z6497 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z603,Z4614,Z603,Z603⟩,⟨(R u65 Z1689 65),Z5269,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R (R Z5740 u38 38) u102 102),Z2585,Z2585⟩,⟨Z3591,(R Z6861 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z828 1),Z4958,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1860,Z5474,Z1860,Z1860⟩,⟨Z2826,Z5841,Z2826,Z2826⟩,⟨Z3823,(R (R Z7255 u28 28) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4163 u84 84),(R Z7604 u31 31),(R u76 Z182 76)⟩,⟨(R Z1124 u94 94),(R Z5065 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z5595,Z2198,Z2198⟩,⟨(R (R Z3094 u28 28) u64 64),Z6284,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4440,(R (R (R Z7792 u31 31) u52 52) u108 108),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5187 u84 84) u117 117),Z1393,Z1393⟩,⟨Z2402,Z5678,Z2402,Z2402⟩,⟨Z3413,(R Z6565 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z653,Z4667,Z653,Z653⟩,⟨(R Z1735 u38 38),(R Z5294 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z5763,Z2645,Z2645⟩,⟨Z3645,Z6926,Z3645,Z3645⟩⟩,⟨⟨Z897,(R (R Z4980 u38 38) u102 102),Z897,Z897⟩,⟨(R u7 Z1990 7),Z5506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z5956,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R (R Z7446 u28 28) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5003 u38 38) u102 102),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z2074 104),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z2935 57),Z6048,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4244,(R (R Z7693 u28 28) u108 108),(R Z295 u102 102)⟩,⟨Z1207,(R Z5117 u84 84),Z1207,Z1207⟩,⟨Z2244,Z5618,Z2244,Z2244⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6376,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4532 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1510 62),(R Z5232 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,(R (R Z5708 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3473,(R Z6704 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R Z703 u94 94),(R Z4911 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1790,Z5435,Z1790,Z1790⟩,⟨Z2704,Z5794,Z2704,Z2704⟩,⟨Z3733,Z7009,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,Z7494,(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5021,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5553 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6136 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4356 u117 117),(R (R Z7735 u28 28) u31 31),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),(R Z5639 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3322,Z6452,Z3322,Z3322⟩⟩,⟨⟨Z545,(R Z4575 u117 117),Z545,Z545⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5254 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z5726 u38 38) u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z6829 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z761,Z4930,Z761,Z761⟩,⟨Z1820,(R (R Z5459 u38 38) u102 102),Z1820,Z1820⟩,⟨(R Z2745 u61 61),Z5821,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3780,(R (R Z7168 u52 52) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R Z7584 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z2161,(R Z5575 u93 93),Z2161,Z2161⟩,⟨(R u57 Z3033 57),(R Z6228 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4421,(R (R Z7757 u28 28) u52 52),(R u71 Z366 71)⟩,⟨Z1372,(R Z5167 u84 84),Z1372,Z1372⟩,⟨(R u62 Z2358 62),Z5663,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z6524,Z3372,Z3372⟩⟩,⟨⟨Z615,Z4630,Z615,Z615⟩,⟨(R u65 Z1698 65),Z5274,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R (R Z5745 u38 38) u102 102),Z2596,Z2596⟩,⟨Z3596,Z6868,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4967 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5479,Z1885,Z1885⟩,⟨(R u63 Z2830 63),(R Z5847 u117 117),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3828,Z7275,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4176 u84 84) u117 117),Z7617,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R (R Z5600 u38 38) u102 102),Z2212,Z2212⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6300 u80 80),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4459,(R Z7801 u52 52),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),(R (R Z5211 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2409 63),Z5684,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R Z6577 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z658,Z4683,Z658,Z658⟩,⟨Z1752,(R Z5303 u117 117),Z1752,Z1752⟩,⟨Z2655,Z5768,Z2655,Z2655⟩,⟨Z3663,(R Z6957 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z909,Z4984,Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z5512 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5976,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3866,(R Z7354 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R Z7367 u31 31),(R u1 Z6 1)⟩,⟨Z922,Z4989,Z922,Z922⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5518 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z5996 u31 31),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R Z7641 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R (R Z5605 u38 38) u102 102),Z2232,Z2232⟩,⟨(R u62 Z3191 62),(R Z6324 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z458,(R Z4500 u117 117),Z7822,Z458⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5220,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2423,Z5691,Z2423,Z2423⟩,⟨Z3443,(R Z6597 u31 31),Z3443,Z3443⟩⟩,⟨⟨Z669,Z4700,Z669,Z669⟩,⟨(R Z1760 u102 102),(R Z5419 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2662,(R Z5775 u117 117),Z2662,Z2662⟩,⟨Z3708,Z6976,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R (R Z7453 u31 31) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5008 u38 38) u102 102) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u57 Z2945 57),(R Z6068 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,(R Z7704 u31 31),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5123 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6404,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R (R Z4541 u38 38) u102 102),Z493,Z493⟩,⟨(R (R Z1600 u87 87) u93 93),Z5238,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z5713 u38 38) u102 102) u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3503,(R Z6769 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R Z4916 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,Z5445,Z1796,Z1796⟩,⟨(R Z2716 u84 84),Z5800,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3752,(R Z7059 u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,Z7515,(R u65 Z63 65)⟩,⟨Z1078,Z5026,Z1078,Z1078⟩,⟨(R u121 Z2125 121),(R Z5561 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6176 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7741 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5150 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2325,(R Z5648 u117 117),Z2325,Z2325⟩,⟨Z3333,Z6472,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4584,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,(R (R Z5261 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R (R Z5732 u38 38) u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3548,(R Z6841 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z782,Z4935,Z782,Z782⟩,⟨Z1847,Z5465,Z1847,Z1847⟩,⟨(R u62 Z2783 62),(R Z5828 u117 117),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3789,Z7216,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4140 u84 84),(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z5048,Z1109,Z1109⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5584 u93 93),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u121 Z3058 121),Z6248,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4427 u38 38) u102 102),(R Z7767 u28 28),(R u1 Z392 1)⟩,⟨Z1379,(R Z5173 u84 84),Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z5669,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z6544 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z632,Z4640,Z632,Z632⟩,⟨Z1706,Z5282,Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z5754,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3617,(R Z6891 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z856 65),(R Z4972 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5489,Z1908,Z1908⟩,⟨Z2837,(R Z5858 u117 117),Z2837,Z2837⟩,⟨Z3837,(R (R Z7298 u31 31) u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,Z7377,(R u1 Z17 1)⟩,⟨Z941,Z4994,Z941,Z941⟩,⟨(R u71 Z2021 71),(R Z5523 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2916 104),Z6020,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z268,Z4208,(R Z7649 u28 28),Z268⟩,⟨Z1195,(R (R Z5108 u84 84) u93 93),Z1195,Z1195⟩,⟨(R Z2236 u108 108),Z5610,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3195 126),(R Z6348 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4518 u38 38) u102 102),Z7831,(R u76 Z470 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5225 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2434,Z5696,Z2434,Z2434⟩,⟨Z3455,Z6644,Z3455,Z3455⟩⟩,⟨⟨Z677,(R Z4716 u117 117),Z677,Z677⟩,⟨Z1765,(R Z5423 u93 93),Z1765,Z1765⟩,⟨Z2693,Z5780,Z2693,Z2693⟩,⟨Z3716,(R Z6994 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4071,(R (R Z7460 u31 31) u80 80),(R u65 Z34 65)⟩,⟨Z1032,Z5013,Z1032,Z1032⟩,⟨Z2083,(R Z5543 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2954 121),(R Z6096 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4332,(R Z7714 u108 108),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5134 u84 84) u117 117),Z1235,Z1235⟩,⟨(R Z2264 u12 12),(R Z5628 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3306 126),(R Z6416 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,(R (R Z4547 u38 38) u102 102),Z519,Z519⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5242,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u104 Z2482 104),(R (R Z5718 u38 38) u102 102),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3517,Z6799,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R Z4923 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,Z5451,Z1808,Z1808⟩,⟨Z2723,Z5809,Z2723,Z2723⟩,⟨Z3759,(R Z7097 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),(R Z7531 u31 31),(R u65 Z67 65)⟩,⟨Z1088,Z5031,Z1088,Z1088⟩,⟨Z2136,(R Z5566 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6192,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4399 u93 93),(R (R Z7746 u28 28) u52 52),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5155 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2344,(R (R Z5655 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3341,Z6492,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z4604,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R (R Z5265 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),(R (R Z5736 u38 38) u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3575,(R (R Z6854 u31 31) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4955 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,Z5470,Z1854,Z1854⟩,⟨(R u126 Z2813 126),Z5835,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,(R Z7238 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4151 u84 84),(R Z7596 u28 28),(R Z163 u12 12)⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨Z2189,Z5590,Z2189,Z2189⟩,⟨Z3071,Z6264,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4434,(R Z7779 u31 31),(R u65 Z415 65)⟩,⟨Z1389,(R Z5181 u84 84),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z5674,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R Z6560 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z650 u93 93),(R Z4659 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,(R Z5288 u117 117),Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z5758,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,Z6920,Z3633,Z3633⟩⟩,⟨⟨Z877,(R Z4976 u93 93),Z877,Z877⟩,⟨(R (R Z1922 u102 102) u117 117),Z5496,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2848,(R Z5869 u117 117),Z2848,Z2848⟩,⟨Z3858,(R Z7333 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R (R Z7419 u80 80) u108 108),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4999,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z2062 104),(R Z5529 u93 93),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2923 104),Z6036,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z287,Z4219,(R Z7685 u52 52),Z287⟩,⟨Z1203,(R (R Z5112 u84 84) u93 93),Z1203,Z1203⟩,⟨(R Z2240 u108 108),Z5614,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3202 126),(R Z6364 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4526 u38 38) u102 102),(R Z7852 u52 52),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5229 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2451 u127 127),(R Z5702 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z6664,Z3470,Z3470⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4907 u84 84) u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1779,(R Z5429 u93 93),Z1779,Z1779⟩,⟨Z2698,Z5786,Z2698,Z2698⟩,⟨Z3727,(R Z7003 u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4080 u38 38) u102 102),(R (R (R Z7484 u52 52) u80 80) u108 108),(R u1 Z38 1)⟩,⟨Z1047,(R Z5017 u117 117),Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R Z5548 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z6112 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R Z7732 u52 52),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2302,Z5633,Z2302,Z2302⟩,⟨Z3319,Z6440,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z529 76),Z4558,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5247 u38 38) u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z5722 u38 38) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),Z4927,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,(R (R Z5456 u38 38) u102 102),Z1816,Z1816⟩,⟨(R Z2741 u61 61),Z5817,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3775,(R Z7137 u31 31),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R Z7576 u52 52),(R u65 Z71 65)⟩,⟨Z1099,Z5036,Z1099,Z1099⟩,⟨Z2151,(R Z5570 u93 93),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6208,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4412 u93 93),(R (R Z7752 u28 28) u52 52),(R u71 Z361 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5163 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2348,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2348,Z2348⟩,⟨Z3355,(R Z6500 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z605,Z4616,Z605,Z605⟩,⟨(R u65 Z1692 65),Z5270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),(R (R Z5741 u38 38) u102 102),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3593,Z6863,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1863 104),Z5476,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2827 63),(R Z5843 u117 117),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3825,(R Z7256 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4167 u84 84),Z7605,(R u76 Z185 76)⟩,⟨(R Z1126 u94 94),(R Z5066 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2202,Z5596,Z2202,Z2202⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6288 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4443,(R Z7795 u31 31),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),(R Z5190 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2404 63),Z5680,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3415,(R Z6568 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z654,Z4668,Z654,Z654⟩,⟨Z1740,Z5295,Z1740,Z1740⟩,⟨Z2646,(R Z5764 u117 117),Z2646,Z2646⟩,⟨Z3647,(R Z6928 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u90 Z899 90),Z4981,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),(R Z5509 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2874 u87 87) u117 117),Z5964,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3862,(R Z7339 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u117 117),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5004 u38 38) u102 102),Z971,Z971⟩,⟨(R u104 Z2075 104),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z2936 57),Z6052,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4247,(R Z7694 u28 28),(R Z296 u102 102)⟩,⟨Z1222,(R Z5118 u84 84),Z1222,Z1222⟩,⟨Z2245,Z5619,Z2245,Z2245⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6380,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4534 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1515 62),(R Z5233 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2455,(R (R Z5709 u38 38) u102 102),Z2455,Z2455⟩,⟨Z3488,Z6708,Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4912 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1791,(R Z5439 u117 117),Z1791,Z1791⟩,⟨Z2706,Z5796,Z2706,Z2706⟩,⟨Z3735,(R Z7014 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4087,(R Z7499 u52 52),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5022,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6144,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4360,(R (R (R Z7737 u28 28) u31 31) u108 108),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2319 u61 61),Z5640,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3323,(R Z6456 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z574 76),(R Z4576 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1654 u94 94),Z5256,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),(R (R Z5727 u38 38) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z6832,Z3533,Z3533⟩⟩,⟨⟨Z772,Z4931,Z772,Z772⟩,⟨Z1822,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1822,Z1822⟩,⟨Z2772,Z5823,Z2772,Z2772⟩,⟨Z3782,Z7176,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R Z7586 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5043 u117 117),Z1103,Z1103⟩,⟨Z2162,(R (R Z5577 u93 93) u117 117),Z2162,Z2162⟩,⟨(R u57 Z3034 57),Z6232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4423,(R (R Z7763 u28 28) u108 108),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1373,(R (R Z5168 u84 84) u117 117),Z1373,Z1373⟩,⟨(R u62 Z2360 62),Z5664,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,(R Z6528 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R (R (R Z5747 u38 38) u102 102) u117 117),Z2602,Z2602⟩,⟨Z3613,(R Z6878 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),Z5482,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2831,(R Z5848 u117 117),Z2831,Z2831⟩,⟨Z3829,(R Z7281 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4180 u84 84),Z7631,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R (R Z5601 u38 38) u102 102),Z2213,Z2213⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6304 u80 80),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4463,Z7802,(R u65 Z431 65)⟩,⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R u63 Z2411 63),Z5685,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,(R Z6580 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z663,Z4684,Z663,Z663⟩,⟨Z1753,Z5304,Z1753,Z1753⟩,⟨Z2658,Z5769,Z2658,Z2658⟩,⟨Z3665,(R Z6961 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u90 Z910 90),Z4985,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1997 7),(R Z5513 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z5980,Z2878,Z2878⟩,⟨Z3868,(R Z7356 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R (R Z7368 u31 31) u52 52),(R u1 Z7 1)⟩,⟨Z926,(R (R Z4991 u38 38) u102 102),Z926,Z926⟩,⟨(R u71 Z2016 71),(R Z5519 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u104 Z2910 104),Z6004,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4199 u93 93),(R (R Z7643 u28 28) u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1182,Z1182⟩,⟨Z2233,(R (R Z5606 u38 38) u102 102),Z2233,Z2233⟩,⟨(R u62 Z3192 62),(R Z6328 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4502,(R Z7827 u108 108),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),(R Z5222 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2428,Z5693,Z2428,Z2428⟩,⟨Z3445,(R Z6600 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z673,Z4702,Z673,Z673⟩,⟨(R Z1761 u102 102),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2663,Z5776,Z2663,Z2663⟩,⟨Z3710,(R Z6980 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4063,(R (R Z7454 u31 31) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5009 u38 38) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u57 Z2946 57),Z6076,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4326 u38 38) u102 102),Z7705,(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5124 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2254,Z5625,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6408,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4543 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5239,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2477 u64 64),(R (R Z5714 u38 38) u102 102),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3505,Z6772,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4918 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,Z5446,Z1797,Z1797⟩,⟨(R Z2717 u84 84),(R Z5803 u117 117),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3754,(R Z7064 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R Z7520 u52 52),(R u65 Z64 65)⟩,⟨Z1079,Z5027,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6180,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,(R Z4384 u93 93),(R Z7742 u28 28),Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5151 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2334,Z5650,Z2334,Z2334⟩,⟨Z3335,(R Z6480 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4590,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u1 Z1663 1),(R (R Z5262 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z5733 u38 38) u102 102),Z2560,Z2560⟩,⟨Z3550,(R (R Z6844 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z783 u12 12),(R Z4952 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,Z5466,Z1848,Z1848⟩,⟨(R u62 Z2787 62),Z5829,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3801,(R Z7217 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4142 u84 84),(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5051 u117 117),Z1112,Z1112⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5587 u38 38) u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3059 121),Z6252,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4428 u38 38) u102 102),(R (R Z7768 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1384,(R Z5176 u84 84),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z5670,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z6548 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),Z4643,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R Z2612 u122 122),Z5755,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3618,(R Z6892 u31 31),Z3618,Z3618⟩⟩,⟨⟨Z859,(R Z4973 u93 93),Z859,Z859⟩,⟨(R Z1919 u102 102),Z5491,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2839 63),Z5860,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3839,(R Z7300 u80 80),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7412 u80 80),(R u1 Z18 1)⟩,⟨Z942,Z4995,Z942,Z942⟩,⟨(R u71 Z2022 71),(R Z5524 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u104 Z2920 104),(R Z6024 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4209 u38 38) u102 102),(R (R Z7650 u28 28) u52 52),(R Z269 u38 38)⟩,⟨Z1197,(R (R Z5109 u84 84) u93 93),Z1197,Z1197⟩,⟨(R Z2237 u108 108),Z5611,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3197 126),Z6352,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4519 u38 38) u102 102),(R (R Z7838 u52 52) u108 108),(R u90 Z472 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5226 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2448 u127 127),(R Z5698 u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,(R Z6648 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z683,Z4722,Z683,Z683⟩,⟨Z1770,(R Z5425 u93 93),Z1770,Z1770⟩,⟨Z2694,Z5781,Z2694,Z2694⟩,⟨Z3719,(R Z6995 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4072,(R Z7461 u80 80),Z35⟩,⟨Z1041,Z5014,Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R Z5544 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6100,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4335,Z7715,(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5136 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u12 12),Z5629,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3315 u127 127),Z6424,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4548 u38 38) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1606,(R Z5243 u117 117),Z1606,Z1606⟩,⟨(R u104 Z2488 104),(R (R Z5719 u38 38) u102 102),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3519,(R Z6804 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,Z5452,Z1813,Z1813⟩,⟨Z2726,(R Z5811 u117 117),Z2726,Z2726⟩,⟨Z3760,(R (R Z7128 u28 28) u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u117 117),Z7551,(R u65 Z68 65)⟩,⟨Z1092,(R Z5032 u117 117),Z1092,Z1092⟩,⟨Z2141,(R Z5567 u93 93),Z2141,Z2141⟩,⟨(R u57 Z3021 57),(R Z6196 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4407 u93 93) u117 117),(R Z7748 u28 28),(R u7 Z339 7)⟩,⟨Z1341,(R Z5157 u84 84),Z1341,Z1341⟩,⟨Z2345,(R (R Z5656 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3351,(R Z6493 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4608 u117 117),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u1 Z1677 1),(R (R Z5266 u38 38) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u52 52),(R (R Z5738 u38 38) u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3579,Z6856,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z819 1),Z4956,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z1856 104),Z5471,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 Z2816 126),(R Z5839 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,(R (R Z7248 u28 28) u31 31),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z164,(R Z4154 u84 84),(R Z7598 u31 31),Z164⟩,⟨Z1121,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1121,Z1121⟩,⟨Z2194,Z5591,Z2194,Z2194⟩,⟨(R (R Z3092 u52 52) u64 64),Z6268,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4435,(R (R Z7780 u31 31) u52 52),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5183 u84 84) u117 117),Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R Z5676 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,(R (R Z6561 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),(R Z4660 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1732,Z5289,Z1732,Z1732⟩,⟨(R Z2637 u52 52),Z5759,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,(R Z6922 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z885 u26 26),(R Z4977 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1923 u117 117),Z5497,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2857,Z5886,Z2857,Z2857⟩,⟨Z3859,(R Z7334 u31 31),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7437 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5000,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z2064 104),(R Z5530 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2924 104),Z6040,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z290,Z4223,(R (R Z7688 u28 28) u31 31),Z290⟩,⟨Z1205,(R (R Z5113 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2241,Z5615,Z2241,Z2241⟩,⟨(R u126 Z3207 126),(R Z6368 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4528 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1504 62),(R Z5230 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2452 u127 127),(R Z5703 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,(R Z6668 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4908 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1787,(R (R Z5432 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2700,Z5790,Z2700,Z2700⟩,⟨Z3729,(R (R Z7005 u31 31) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7490,(R u1 Z39 1)⟩,⟨Z1049,Z5018,Z1049,Z1049⟩,⟨Z2105,(R Z5549 u93 93),Z2105,Z2105⟩,⟨(R u121 Z2959 121),Z6120,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4347,(R (R Z7733 u28 28) u31 31),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2308,(R Z5634 u117 117),Z2308,Z2308⟩,⟨Z3320,(R Z6444 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z532,Z4560,Z532,Z532⟩,⟨(R (R Z1632 u28 28) u64 64),Z5248,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z5723 u38 38) u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z6816 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),Z4928,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,(R (R Z5457 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2743 u61 61),(R Z5819 u117 117),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3776,(R Z7139 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,Z4113,(R Z7578 u28 28),Z87⟩,⟨Z1100,(R Z5038 u117 117),Z1100,Z1100⟩,⟨Z2157,(R (R Z5573 u93 93) u117 117),Z2157,Z2157⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6212,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4415 u93 93),(R Z7753 u28 28),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z5165 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),(R (R Z5660 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6508,Z3357,Z3357⟩⟩,⟨⟨Z606,Z4623,Z606,Z606⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2589,Z2589⟩,⟨Z3594,Z6866,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z4961,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u108 108),(R Z5477 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2828,Z5844,Z2828,Z2828⟩,⟨Z3826,(R Z7257 u31 31),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4168 u84 84),Z7612,(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),(R Z5068 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R (R Z5598 u38 38) u102 102),Z2207,Z2207⟩,⟨(R (R Z3118 u108 108) u122 122),Z6292,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,Z7797,(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5208 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2407 63),Z5681,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,(R Z6572 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z656,(R Z4679 u117 117),Z656,Z656⟩,⟨Z1741,Z5296,Z1741,Z1741⟩,⟨Z2647,Z5765,Z2647,Z2647⟩,⟨Z3651,(R (R Z6936 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u90 Z907 90),Z4982,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1993 7),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z5968,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3863,(R Z7341 u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4050 u84 84),(R (R Z7450 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5005 u38 38) u102 102),Z973,Z973⟩,⟨(R u104 Z2076 104),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2939 57),Z6056,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4248,(R (R Z7695 u28 28) u52 52),(R Z297 u102 102)⟩,⟨Z1223,(R Z5119 u84 84),Z1223,Z1223⟩,⟨Z2247,Z5620,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6392,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4535 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),Z5235,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2458,(R (R Z5710 u38 38) u102 102),Z2458,Z2458⟩,⟨Z3498,(R Z6712 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4913 u84 84),Z705,Z705⟩,⟨Z1792,Z5441,Z1792,Z1792⟩,⟨Z2709,Z5797,Z2709,Z2709⟩,⟨Z3737,Z7016,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,(R Z7510 u52 52),(R u1 Z44 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5023,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5556 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6148,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),(R (R Z7738 u28 28) u31 31),(R u71 Z327 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2320 u61 61),Z5641,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,(R Z6460 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z575 76),Z4580,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5258 u38 38) u102 102),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2542 121),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z6837 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z774,Z4932,Z774,Z774⟩,⟨Z1827,(R (R Z5461 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u62 Z2774 62),(R Z5824 u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3783,(R Z7186 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4121 u84 84),(R (R Z7588 u28 28) u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5044,Z1105,Z1105⟩,⟨Z2171,(R Z5578 u93 93),Z2171,Z2171⟩,⟨(R u121 Z3046 121),(R Z6236 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4424,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1375,(R Z5169 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2364 62),Z5665,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6532,Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4633 u117 117),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5277,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3614,(R (R Z6879 u52 52) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),(R Z4969 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u38 38),Z5483,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2832,Z5850,Z2832,Z2832⟩,⟨Z3830,(R (R Z7288 u52 52) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R Z7632 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5096 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,(R (R Z5602 u38 38) u102 102),Z2226,Z2226⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6308 u80 80),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z436,Z4464,(R Z7812 u108 108),Z436⟩,⟨(R u76 Z1430 76),Z5215,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2413 63),Z5687,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,(R (R Z6588 u31 31) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z664,Z4686,Z664,Z664⟩,⟨Z1754,(R Z5308 u117 117),Z1754,Z1754⟩,⟨Z2659,(R Z5770 u117 117),Z2659,Z2659⟩,⟨Z3668,Z6964,Z3668,Z3668⟩⟩,⟨⟨(R Z913 u84 84),Z4986,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5514 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2882,Z5984,Z2882,Z2882⟩,⟨Z3873,(R (R Z7360 u28 28) u52 52),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34985 ok34985)
