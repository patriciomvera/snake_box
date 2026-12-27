import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s12005 : Store4 := (node (node (node (node (node (lf 286725) (lf 35738356244535) (lf 16577781943) (lf 1103469879971020826)) (node (lf 1252030385236402194) (lf 114912724082885) (lf 3514795) (lf 1252030385236402194)) (node (lf 1008911880453079196) (lf 9076770979996205891734) (lf 112161729380396) (lf 1008911880453079196)) (node (lf 3288719399) (lf 15503777959) (lf 8634058116775067467840) (lf 3288719399))) (node (node (lf 2483200005) (lf 12953567392) (lf 3482023) (lf 1103489671985922086)) (node (lf 118757323341960) (lf 14027448519) (lf 3359091) (lf 118757323341960)) (node (lf 92370051022980) (lf 122610245066907) (lf 112163071557696) (lf 92370051022980)) (node (lf 132503030849709) (lf 1080994218401956012) (lf 126458199326806) (lf 132503030849709))) (node (node (lf 9887797121270329483268) (lf 117111747289283) (lf 3195173) (lf 134705745264708)) (node (lf 15944730714125) (lf 132506252353741) (lf 3416479) (lf 15944730714125)) (node (lf 128104447402149) (lf 14967070935) (lf 119860995244116) (lf 128104447402149)) (node (lf 837769598262853778) (lf 24696987696) (lf 1103458883646619656) (lf 837769598262853778))) (node (node (lf 1543675923) (lf 50033081294923) (lf 3178833) (lf 127558247997534)) (node (lf 14966595743) (lf 14698569875) (lf 119857237147676) (lf 14966595743)) (node (lf 1053944579064422562) (lf 123709957996704) (lf 112162668904506) (lf 1053944579064422562)) (node (lf 32439015923739) (lf 2007267) (lf 1103466580496564236) (lf 32439015923739)))) (node (node (node (lf 1335429) (lf 12953575607) (lf 1007707) (lf 1103472079396962336)) (node (lf 14429642899) (lf 130305886822541) (lf 3457381) (lf 14429642899)) (node (lf 11208532131) (lf 6510288983) (lf 1490998) (lf 11208532131)) (node (lf 11879702695) (lf 1630370142498865194) (lf 123158993305676) (lf 11879702695))) (node (node (lf 10000343173) (lf 4765294659) (lf 3326217) (lf 1103490771766001706)) (node (lf 50031738724379) (lf 14966972619) (lf 3539315) (lf 50031738724379)) (node (lf 10847144907794660253730) (lf 120410617757850) (lf 123158187999296) (lf 10847144907794660253730)) (node (lf 132503030833321) (lf 16175128783) (lf 126458467762266) (lf 132503030833321))) (node (node (lf 112161729912964) (lf 112163408068740) (lf 3309863) (lf 134705745281094)) (node (lf 86322065875085) (lf 1728595) (lf 3539325) (lf 86322065875085)) (node (lf 128104984289445) (lf 14967038111) (lf 131956025983066) (lf 128104984289445)) (node (lf 34638307581975) (lf 16174948529) (lf 1103472077786349576) (lf 34638307581975))) (node (node (lf 10403094675) (lf 120410416455883) (lf 3391829) (lf 1044942877098541098)) (node (lf 14966579351) (lf 1531270608053633044) (lf 105564391079976) (lf 14966579351)) (node (lf 33538124898341) (lf 15772475619) (lf 123157785346106) (lf 33538124898341)) (node (lf 105015911211163) (lf 2023603) (lf 1103496267310956556) (lf 105015911211163)))) (node (node (node (lf 1597603) (lf 12819325111) (lf 1999084) (lf 1103503965234642976)) (node (lf 10805764245) (lf 1062963875027648652) (lf 3391851) (lf 10805764245)) (node (lf 15235113123) (lf 15101272279) (lf 119858981978166) (lf 15235113123)) (node (lf 12819226795) (lf 15772246187) (lf 117661971955796) (lf 12819226795))) (node (node (lf 13221601413) (lf 14161584323) (lf 3178773) (lf 1103489673596534846)) (node (lf 120409073885339) (lf 1827023) (lf 3424633) (lf 120409073885339)) (node (lf 127005875298467) (lf 123710025195735) (lf 1671244) (lf 127005875298467)) (node (lf 1466419) (lf 1925351) (lf 128657893703776) (lf 1466419))) (node (node (lf 1695903) (lf 1468220762757849154) (lf 3350935) (lf 1103500669920936016)) (node (lf 87971467526284) (lf 6107586627) (lf 94568469331996) (lf 87971467526284)) (node (lf 10994736874783114616866) (lf 53332689952801) (lf 112162400469046) (lf 10994736874783114616866)) (node (lf 532535) (lf 1007735) (lf 1103486371437723656) (lf 532535))) (node (node (lf 7748434236364146507923) (lf 1053955576194228418) (lf 3391835) (lf 1044949475913236548)) (node (lf 10625756950164884652048) (lf 1098995421161226388) (lf 105564659515436) (lf 10625756950164884652048)) (node (lf 97318390292621) (lf 23891558468) (lf 112163071557696) (lf 97318390292621)) (node (lf 102816283967642) (lf 2023543) (lf 1103490770289606676) (lf 102816283967642)))) (node (node (node (lf 1409359877) (lf 7084410014100092207262) (lf 16510599358) (lf 1103490771363348516)) (node (lf 14563942549) (lf 6376005711) (lf 3408241) (lf 14563942549)) (node (lf 10773096719422698307588) (lf 50033349713947) (lf 131953610063926) (lf 10773096719422698307588)) (node (lf 1450033) (lf 15906726061) (lf 128657088397396) (lf 1450033))) (node (node (lf 1188972292932182020) (lf 1613893) (lf 3326231) (lf 1103490773510832196)) (node (lf 981886983818403986) (lf 12396716465226540220432) (lf 3187075) (lf 981886983818403986)) (node (lf 2751782949) (lf 123710025162959) (lf 1835104) (lf 2751782949)) (node (lf 12282388643) (lf 1892559) (lf 131957099724906) (lf 12282388643))) (node (node (lf 2214731785) (lf 127008023044291) (lf 3211591) (lf 999917872787210328)) (node (lf 6375596055) (lf 14295916739) (lf 100066027552796) (lf 6375596055)) (node (lf 129205167055019) (lf 1585320401054597152) (lf 123157516910646) (lf 129205167055019)) (node (lf 33539064487963) (lf 1007715) (lf 1103496267042521096) (lf 33539064487963))) (node (node (lf 14295408787) (lf 44535388921925) (lf 3342687) (lf 14295408787)) (node (lf 12953329821) (lf 122610110881943) (lf 119858310889516) (lf 12953329821)) (node (lf 1062946280693907596) (lf 1612353544697692198) (lf 123158187999296) (lf 1062946280693907596)) (node (lf 4362575917) (lf 7986798647) (lf 1103490770423824406) (lf 4362575917))))) (node (node (node (node (lf 548899) (lf 106115691405495) (lf 16577650871) (lf 1103472078994309146)) (node (lf 1252047977422446610) (lf 112713566560397) (lf 3375461) (lf 1252047977422446610)) (node (lf 2617548835) (lf 9076798001593970114710) (lf 119858310889516) (lf 2617548835)) (node (lf 3154468903) (lf 16108036326) (lf 116561923440716) (lf 3154468903))) (node (node (lf 4630683653) (lf 106115624206496) (lf 3178761) (lf 1103496269055787046)) (node (lf 118757994446984) (lf 14966989007) (lf 3391859) (lf 118757994446984)) (node (lf 94569275629700) (lf 122060489244874) (lf 116561118134336) (lf 94569275629700)) (node (lf 106114751783081) (lf 16175161575) (lf 128657222615126) (lf 106114751783081))) (node (node (lf 112711552835717) (lf 117111747289221) (lf 3227941) (lf 1103492972668338246)) (node (lf 18143888187405) (lf 131955422773452) (lf 3441021) (lf 18143888187405)) (node (lf 97318121824393) (lf 14967070927) (lf 128657088397396) (lf 97318121824393)) (node (lf 1499191) (lf 202317723467824) (lf 1103464381204840456) (lf 1499191))) (node (node (lf 1812111379) (lf 58829979623499) (lf 3244369) (lf 1044942875756363798)) (node (lf 10671579287) (lf 48933972254741) (lf 126454307012636) (lf 10671579287)) (node (lf 1417261) (lf 123709555343520) (lf 116560715481146) (lf 1417261)) (node (lf 94905178124558541550665770) (lf 2007251) (lf 1103469879031496716) (lf 94905178124558541550665770)))) (node (node (node (lf 1597573) (lf 12953575599) (lf 1007675) (lf 1103489671583268896)) (node (lf 12282224791) (lf 1062963875027697860) (lf 3506533) (lf 12282224791)) (node (lf 11476967587) (lf 6510288981) (lf 112162400469046) (lf 11476967587)) (node (lf 12819243183) (lf 13355992207350703931434) (lf 126457528238156) (lf 12819243183))) (node (node (lf 11074084997) (lf 5033746499) (lf 3244301) (lf 1103496269324222506)) (node (lf 102815008792731) (lf 1695947) (lf 3252619) (lf 102815008792731)) (node (lf 10847144912193109426215) (lf 1826911) (lf 126456722931776) (lf 10847144912193109426215)) (node (lf 132504104607917) (lf 16175128751) (lf 128657491050586) (lf 132504104607917))) (node (node (lf 253969) (lf 116561454579844) (lf 3244331) (lf 127556637384774)) (node (lf 87971467575444) (lf 5839167571) (lf 3383707) (lf 87971467575444)) (node (lf 792726454291169416) (lf 8265145767599913156766) (lf 128657893703776) (lf 792726454291169416)) (node (lf 1107989974220161190) (lf 132507057660081) (lf 1103473177297993736) (lf 1107989974220161190))) (node (node (lf 14161191059) (lf 129207314784459) (lf 3424597) (lf 1044942878440718398)) (node (lf 14966841503) (lf 1098997070630109380) (lf 1376296) (lf 14966841503)) (node (lf 24741897609229) (lf 15504007331) (lf 126456320278586) (lf 24741897609229)) (node (lf 104466155454634) (lf 1728691) (lf 134705744805900) (lf 104466155454634)))) (node (node (node (lf 106663500726404) (lf 12819325103) (lf 2023615) (lf 127554087247904)) (node (lf 10805764233) (lf 1695823) (lf 3441003) (lf 10805764233)) (node (lf 1351717) (lf 15101272277) (lf 123157516910646) (lf 1351717)) (node (lf 1433771) (lf 1062978719843958954) (lf 119860995244116) (lf 1433771))) (node (node (lf 13221798021) (lf 15235326147) (lf 3162391) (lf 1103490773108179006)) (node (lf 120409073901723) (lf 1712209) (lf 3449251) (lf 120409073901723)) (node (lf 1035923583082487970) (lf 123710025195727) (lf 1736788) (lf 1035923583082487970)) (node (lf 3959873587) (lf 15772475567) (lf 131956428636256) (lf 3959873587))) (node (node (lf 1695919) (lf 1468229558850871362) (lf 3547567) (lf 134705745363024)) (node (lf 1302559) (lf 6107586579) (lf 102265050841116) (lf 1302559)) (node (lf 102816082665643) (lf 53332287299617) (lf 116560447045686) (lf 102816082665643)) (node (lf 450601) (lf 974947) (lf 1103489669972656136) (lf 450601))) (node (node (lf 1220629) (lf 1053962173398221003) (lf 3473755) (lf 1044957172494745668)) (node (lf 123705863954589) (lf 1098997070629994644) (lf 1409068) (lf 123705863954589)) (node (lf 97318390243469) (lf 23891558436) (lf 116561118134336) (lf 97318390243469)) (node (lf 4362575931) (lf 974951) (lf 1103496267847827476) (lf 4362575931)))) (node (node (node (lf 2483101701) (lf 4362575921) (lf 3162371) (lf 1103492970386636836)) (node (lf 14563942537) (lf 5302214727) (lf 3441009) (lf 14563942537)) (node (lf 95119098552483) (lf 12765696389844703002698) (lf 105565599039546) (lf 95119098552483)) (node (lf 62126769446959) (lf 16175177933) (lf 131955623329876) (lf 62126769446959))) (node (node (lf 145138219294724) (lf 5704884293) (lf 3522845) (lf 1103496271069052996)) (node (lf 981886983952621714) (lf 12396716473473078771728) (lf 3219847) (lf 981886983952621714)) (node (lf 3288670245) (lf 15101321431) (lf 1884262) (lf 3288670245)) (node (lf 12282388627) (lf 1080992568866095278) (lf 8634058127770183745620) (lf 12282388627))) (node (node (lf 5435957257) (lf 126457663250626) (lf 3293511) (lf 134705745428568)) (node (lf 10805829787) (lf 14295916691) (lf 105563585773596) (lf 10805829787)) (node (lf 129205167022243) (lf 123710025113761) (lf 126456051843126) (lf 129205167022243)) (node (lf 33539064422427) (lf 811091) (lf 1103500665089097736) (lf 33539064422427))) (node (node (lf 14295474325) (lf 44535388872717) (lf 3408225) (lf 14295474325)) (node (lf 15100813469) (lf 122609976533143) (lf 123156845821996) (lf 15100813469)) (node (lf 1062944631225090188) (lf 15638257863) (lf 126456722931776) (lf 1062944631225090188)) (node (lf 4362575901) (lf 2023655) (lf 1103496267982045206) (lf 4362575901))))) (node (node (node (node (lf 1161964990027153412) (lf 12953575611) (lf 25233899608) (lf 1103490770692259866)) (node (lf 10671546515) (lf 130306155323589) (lf 3391845) (lf 10671546515)) (node (lf 2885984291) (lf 1777753) (lf 126455380754476) (lf 2885984291)) (node (lf 4228243499) (lf 16108036264) (lf 117661435084876) (lf 4228243499))) (node (node (lf 4630814725) (lf 12953452704) (lf 3227913) (lf 972868787232243750)) (node (lf 118757994430600) (lf 1712335) (lf 3424627) (lf 118757994430600)) (node (lf 1368103) (lf 122060489244826) (lf 117660629778496) (lf 1368103)) (node (lf 132504104607919) (lf 1974507) (lf 131955757547606) (lf 132504104607919))) (node (node (lf 112711552966797) (lf 116561924366530) (lf 3162407) (lf 1103496271203270726)) (node (lf 10478020867438799962132) (lf 131956429430990) (lf 3473789) (lf 10478020867438799962132)) (node (lf 128104447402121) (lf 14967070879) (lf 131955623329876) (lf 128104447402121)) (node (lf 4228309031) (lf 16175177905) (lf 1103466580228128776) (lf 4228309031))) (node (node (lf 1812127763) (lf 12175328513094859710530) (lf 3342673) (lf 1044953870872805398)) (node (lf 12819095707) (lf 1531272257522516036) (lf 128653330300956) (lf 12819095707)) (node (lf 26941055131685) (lf 843875) (lf 117660227125306) (lf 26941055131685)) (node (lf 94905178124558541550665754) (lf 2007219) (lf 1103472078054785036) (lf 94905178124558541550665754)))) (node (node (node (lf 1335443) (lf 12953575583) (lf 25502367804) (lf 1103496268653133856)) (node (lf 14429905047) (lf 1062963875027697804) (lf 3457383) (lf 14429905047)) (node (lf 11476983971) (lf 123709622509781) (lf 116560447045686) (lf 11476983971)) (node (lf 1450159) (lf 15906726059) (lf 128656551526476) (lf 1450159))) (node (node (lf 13221568645) (lf 13356277955) (lf 3162383) (lf 134705745051690)) (node (lf 120407194837147) (lf 14966972615) (lf 3375481) (lf 120407194837147)) (node (lf 127005338443943) (lf 53332690034775) (lf 128655746220096) (lf 127005338443943)) (node (lf 132504104607913) (lf 1974479) (lf 131956025983066) (lf 132504104607913))) (node (node (lf 647215) (lf 954875284410613892) (lf 3359035) (lf 1103503968053215306)) (node (lf 87971467575436) (lf 6107603027) (lf 92369446043676) (lf 87971467575436)) (node (lf 1400875) (lf 1843297) (lf 131956428636256) (lf 1400875)) (node (lf 1107989974220161174) (lf 132506789224625) (lf 1103475376321282056) (lf 1107989974220161174))) (node (node (lf 10403111059) (lf 129207314768067) (lf 3490133) (lf 1044953873557159998)) (node (lf 1318945) (lf 1098997070630109332) (lf 123156577386536) (lf 1318945)) (node (lf 33538393350181) (lf 15772442819) (lf 128655343566906) (lf 33538393350181)) (node (lf 104466155454618) (lf 1108019663920054450) (lf 1103469879568367636) (lf 104466155454618)))) (node (node (node (lf 1089541) (lf 12819325087) (lf 16577716415) (lf 1103478676735262756)) (node (lf 14563942551) (lf 5436465227) (lf 3457387) (lf 14563942551)) (node (lf 3020202019) (lf 123159866687700) (lf 126456051843126) (lf 3020202019)) (node (lf 1433767) (lf 16175177963) (lf 123159530176596) (lf 1433767))) (node (node (lf 1122313) (lf 13624729795) (lf 3227927) (lf 972881981371777086)) (node (lf 120409073868947) (lf 62128917192781) (lf 3473785) (lf 120409073868947)) (node (lf 1035927981531652258) (lf 15101321435) (lf 1753174) (lf 1035927981531652258)) (node (lf 3959840803) (lf 1925327) (lf 128658296356966) (lf 3959840803))) (node (node (lf 13825851550) (lf 1468229559387742274) (lf 3178821) (lf 127557308473424)) (node (lf 2214846487) (lf 14430150867) (lf 105563585773596) (lf 2214846487)) (node (lf 102815948431523) (lf 1585320401457315920) (lf 117659958689846) (lf 102815948431523)) (node (lf 532521) (lf 974931) (lf 1103490769484300296) (lf 532521))) (node (node (lf 1243008891726479364) (lf 1053962173398212802) (lf 3490139) (lf 1243008891726479364)) (node (lf 12953329823) (lf 52232775720983) (lf 112161729380396) (lf 12953329823)) (node (lf 130304007577741) (lf 195719646969892) (lf 117660629778496) (lf 130304007577741)) (node (lf 4094124077) (lf 974935) (lf 1103469879702585366) (lf 4094124077)))) (node (node (node (lf 4630585349) (lf 106115624206496) (lf 3195139) (lf 1103496268921569316)) (node (lf 87970997764232) (lf 6375989319) (lf 3457393) (lf 87970997764232)) (node (lf 95119098552453) (lf 12765696389844703002650) (lf 1523770) (lf 95119098552453)) (node (lf 62126769446957) (lf 16175177901) (lf 119861129461846) (lf 62126769446957))) (node (node (lf 11342520453) (lf 5704818693) (lf 3244321) (lf 1103500669115629636)) (node (lf 1286173) (lf 123709085573325) (lf 3375485) (lf 1286173)) (node (lf 2751766537) (lf 15101321423) (lf 1917034) (lf 2751766537)) (node (lf 12550824099) (lf 1974385) (lf 8634085152666482901082) (lf 12550824099))) (node (node (lf 5436088337) (lf 126458200178887) (lf 3195211) (lf 127557845344344)) (node (lf 10805829783) (lf 14698602707) (lf 112160655638556) (lf 10805829783)) (node (lf 837765199746654370) (lf 123709958062288) (lf 128655075131446) (lf 837765199746654370)) (node (lf 34638576115739) (lf 13651140118577370775602) (lf 1103503963624030216) (lf 34638576115739))) (node (node (lf 14295408773) (lf 1495239061920104516) (lf 3440993) (lf 14295408773)) (node (lf 123708011454621) (lf 9076798002144061571270) (lf 102266124582956) (lf 123708011454621)) (node (lf 1062946280693858444) (lf 15638257831) (lf 128655746220096) (lf 1062946280693858444)) (node (lf 4094009373) (lf 2023639) (lf 972859991139221526) (lf 4094009373))))) (node (node (node (node (lf 1204357) (lf 106115691372703) (lf 1007723) (lf 134705744920602)) (node (lf 12282159251) (lf 114912724033677) (lf 3424613) (lf 12282159251)) (node (lf 2886000675) (lf 5973401685) (lf 105565330604086) (lf 2886000675)) (node (lf 4228243495) (lf 1630370142498865226) (lf 119860458373196) (lf 4228243495))) (node (node (lf 9463472261) (lf 1597507) (lf 3260681) (lf 1103489672254357546)) (node (lf 1269787) (lf 13893198023) (lf 3506547) (lf 1269787)) (node (lf 10846928735012546469922) (lf 122060489179290) (lf 119859653066816) (lf 10846928735012546469922)) (node (lf 106114751766697) (lf 1974503) (lf 123159932829786) (lf 106114751766697))) (node (node (lf 112160656171140) (lf 954875284410613892) (lf 3211559) (lf 972886379418288198)) (node (lf 88521223397525) (lf 131956429430988) (lf 3506557) (lf 88521223397525)) (node (lf 97318121808009) (lf 14967038159) (lf 128657491050586) (lf 97318121808009)) (node (lf 4228309015) (lf 16175145137) (lf 1103469878763061256) (lf 4228309015))) (node (node (lf 10134659219) (lf 113813212455107) (lf 3375445) (lf 1044942876024799258)) (node (lf 14966579355) (lf 1531272257522515988) (lf 100066832859176) (lf 14966579355)) (node (lf 33538393350187) (lf 876643) (lf 119859250413626) (lf 33538393350187)) (node (lf 94905178115550791936065562) (lf 2023635) (lf 1103489670241091596) (lf 94905178115550791936065562)))) (node (node (node (lf 1597587) (lf 105015911309471) (lf 2007277) (lf 1103500666699710496)) (node (lf 963870386419851410) (lf 1062962225558880396) (lf 3359083) (lf 963870386419851410)) (node (lf 12013887651) (lf 14564384981) (lf 117659958689846) (lf 12013887651)) (node (lf 11745452199) (lf 130307900137643) (lf 131955086458956) (lf 11745452199))) (node (node (lf 10000375941) (lf 13624713411) (lf 3211535) (lf 134705745100848)) (node (lf 102814874558611) (lf 1695943) (lf 3408249) (lf 102814874558611)) (node (lf 127005875314855) (lf 12913153249393488019486) (lf 131954281152576) (lf 127005875314855)) (node (lf 1080969475564880040) (lf 1974447) (lf 126458870415456) (lf 1080969475564880040))) (node (node (lf 1216014783430770704) (lf 116561924366468) (lf 3522875) (lf 134705745313866)) (node (lf 86321998758028) (lf 6107619411) (lf 94568469331996) (lf 86321998758028)) (node (lf 58827831877675) (lf 53332690018385) (lf 105565330604086) (lf 58827831877675)) (node (lf 1107986125593821334) (lf 1085497268139327664) (lf 1103478674856214536) (lf 1107986125593821334))) (node (node (lf 14161240211) (lf 981897982156300482) (lf 3359067) (lf 1044946177378304068)) (node (lf 53330676293661) (lf 9002984002601856041108) (lf 100067101294636) (lf 53330676293661)) (node (lf 97318390292645) (lf 15772442787) (lf 131953878499386) (lf 97318390292645)) (node (lf 104466155389082) (lf 2007253) (lf 1103472078591655956) (lf 104466155389082)))) (node (node (node (lf 872488965) (lf 12819292319) (lf 1827007) (lf 1103489671851704356)) (node (lf 14563860617) (lf 5436465223) (lf 3285391) (lf 14563860617)) (node (lf 3020234789) (lf 52232909840411) (lf 128655075131446) (lf 3020234789)) (node (lf 1564847) (lf 15906726093) (lf 126458065109076) (lf 1564847))) (node (node (lf 145136608681988) (lf 14161633475) (lf 3277079) (lf 134705745215550)) (node (lf 837756402579759250) (lf 12396644407632502292496) (lf 3506553) (lf 837756402579759250)) (node (lf 1384489) (lf 123710025195679) (lf 1785946) (lf 1384489)) (node (lf 12550856883) (lf 1925295) (lf 131956831289446) (lf 12550856883))) (node (node (lf 1140957193) (lf 1468229559387799623) (lf 3162439) (lf 1103503968992739416)) (node (lf 2080595991) (lf 14698586323) (lf 1277980) (lf 2080595991)) (node (lf 129205167038635) (lf 1585320401457315872) (lf 119858981978166) (lf 129205167038635)) (node (lf 34638710399003) (lf 974899) (lf 1103492968507588616) (lf 34638710399003))) (node (node (lf 10537312403) (lf 1679437) (lf 3318163) (lf 10537312403)) (node (lf 15100813471) (lf 52232641372183) (lf 116559775957036) (lf 15100813471)) (node (lf 1062946280693907620) (lf 1892455) (lf 119859653066816) (lf 1062946280693907620)) (node (lf 4094124061) (lf 974903) (lf 1103472078725873686) (lf 4094124061)))) (node (node (node (lf 1409392645) (lf 12953567408) (lf 3416479) (lf 134705745002532)) (node (lf 118757994446996) (lf 14027448523) (lf 3482023) (lf 118757994446996)) (node (lf 94569275629730) (lf 12765696388194831515674) (lf 1572928) (lf 94569275629730)) (node (lf 97318524526761) (lf 15906480301) (lf 123159664394326) (lf 97318524526761))) (node (node (lf 11275411588) (lf 11953868503918561476612) (lf 3178789) (lf 1103503967650562116)) (node (lf 18143888236565) (lf 132506252353743) (lf 3391869) (lf 18143888236565)) (node (lf 97318121824421) (lf 15101321375) (lf 1966192) (lf 97318121824421)) (node (lf 12550824083) (lf 24696987728) (lf 134704670924888) (lf 12550824083))) (node (node (lf 1204243) (lf 1663051) (lf 3490125) (lf 134705745477726)) (node (lf 12819112095) (lf 14698569923) (lf 117658213859356) (lf 12819112095)) (node (lf 1053937981860438178) (lf 123709958062240) (lf 105565599039546) (lf 1053937981860438178)) (node (lf 34638576050203) (lf 2023669) (lf 134705744773128) (lf 34638576050203))) (node (node (lf 954848892909928580) (lf 1495237412451287052) (lf 3490145) (lf 954848892909928580)) (node (lf 15101075617) (lf 9076798002144061571222) (lf 105564659515436) (lf 15101075617)) (node (lf 3288719403) (lf 128108608413863) (lf 131954281152576) (lf 3288719403)) (node (lf 1564735) (lf 2023607) (lf 127553416159254) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p12005 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16c01c4111861e0442062c1f70189062e0c586d88e1b0c4436242d381ce0b4a385c27304e20b5c11782f08e130ac40c980548e0f0fa40f544cd81fe0d7a223c0fd06c11106058823287770fa43434375836e072a09cc00d000e0482093c2ab03260e441dd4103820604e4093436b87fa0b741a082fc861b0d0436542e584760dd2169c06f061908ce16b8324822f0fb4119836b0025043608682d281af133408b84ce80cb1104223400580ca035c0024183859a0b92083c183020d044620181108e0b0e74208432181620c82256c48f09590a461cf80450521093613b824c8de30d941b8425385960b92114c22904a51b96090817a864306dc0f6430d864202ea066c0cd01a201a405d4091861a1b9402080910de103ce07983608e0712a424a838688e712542394701895e12141b846ff86ce0dc237ec08d08061b4a37dc3ff04121062369c2dd06461b24181448781be1b4a127c367049e0e1a168c2d1090d1be61cf804502f11bde10f819907811bd622983728de70d9426146f185aa0cec377c3fd05fd1bb607f82208dd708ec1b846e98476129e25386e788da0b921c4c36707111b9618686bc87170d9c0a7826307150f8616b832887270e641c983e108211b8e254848906e1127624e84a88dc30d9c1b946b38d660e22362c0ff008110ae257840480830cec1af4017802e00dc21580408d0703e411042e785ce116a156c6c505c9063e20284af090a107c1ec83728313063c0868132827f0624084813f0265044604682d505d60bfc18082ad0d05043e087811107d91b7e1f6811103e11b761a7832e8db703940f480b68db3037c02a46d781c2015212ec2af04b91b5616e86b486eb0d9c1ba4039852e00e412b46d383220152029c0530266002401f406d81c601b404746c9854e1b22024c17500911b4610181b703d51b3e02280d0895703fc2554029805200fa366c36506e51b2e16e8324872b0e5420846c9846a096a255c36306be08942558220849f0dc42298492848b0914005824e8d8f12a421083c2848f00c4141822f048d1b1623684c485db0b5c17643db88d212141b883db05c91b0e02280b1019d1b06046840306050bbe16a82ee8d7f12a424a838a8d7b0b5417646bb880602340e646b982ae07c235bc3e5082109ae13583228d6b02c419242e788d60b9a0d6c1ad04491ace23c84bc86b30c2c17382e500e608e4068829101da0acc1ac46b185ae0c8a357c1a100a91a961d783ad00a91a2e1d7805481e703cc02a44cb80f60bb2264c1ab0445069e0d3821e88e311c423d86a506ad0c7e166831e894709cc13a822f052100e62518038898f03842604253803a094c251803689770b7419144b981c601b405b428f873e0a3a1b7c2dd06620c8a063c06901b6031c05b436d86de0db203ac33b06b9018e031807489670ff419d8418804f009c01f44ab831603ac26044a181d61282252c39b082101d601080748943065c345443180220922217c4330861013e027842e893f09dc15c444b88de0c6a221c287009108b6116824a846708cc11883ec82a3008408281510232110c22542d188be131211fc2d1047d0e2e203838a8713101c1c44387880e0e1a18dc4090635121e15a827c83c7102c0f1431f88120c7a18ec4090639079e20581e683cb102c0f2448189661292229c4b3090d110e2558442809f12e4027444f88a6113a21dc453087511fe240847e88eb120423a446d890211b222fc48108bd125624f8494891b127c2464489893e1222247c4cb094111e6265848e88a3114423c446588a21192220c4bb08811036264840c898b131c20644a9898a10321eec4a907b9129e25383dc894312841ee46a180ca1a82176c3ef05d90bce1f782f285df0fbc17742eb87de0baa178c3ef05e108660cb82188d5b065c02a436d86da004a355c3970821051e01581468d530a8402a44c185460152251c4570845117625d845c88c30d3415d4041802e0102217c461057110b60ee81d70985013e216804e883b130425183dc800b0014027842f083910ae212842a8d4f03fc1b146a581da0882238c4c108e112c625984b088d31304234468f81fa088a33dc0f901a110962558424889b132c22644c387ba103433d84a089230f74248848288ef1a3c1b9445b89861032224c44908ee116a083c10702511a8e14f8054886b12ac21a4433897210ca350c0d70101111625c844488af12e422b442f897610ba248c4cb094110fe21f810500420462091c4c10921047e08f800902451a7e03680ba893b0f04210c421093900b6016803e8d3b0fbc208469b811a073a34cc3f30809031605480c48d2f101420f84ae897b12f420644bf86ae11ec20fc41f097e103234ac3ef05aa0c3c03d82ec894b12941ee446b896611aa237c4cb08dd115623784cb0959106e0f681ef037a057a0d2c1a500a90b4e0c7815e847f0b34169823f000a115425c841a8d2710141aa847d896212cc23e4691800e003c1234687840a07b224bc2350d0d10de24b84368d1f103424384b309851a361548274879f0f3c0c6868b856201521adc35b05460b120a3c147007d1a261fd83828d0f0a9c137468585421a0e116825a8d030f8c208467f863619f6206846f0cf7132c25e4679895e121626084848cef0e7c208467585b20b6c0094201881606cc10081f303c504d6086818f0269) (ReplayFast.packedGroup 6 0xb8603d809e850b0a141b14203821a0c4c0b3416b86ce0e1a0b3c10d040612740db86570e8212740db83e50362059c25283eb080e0d9c20e82e1047605ac27c84ef059a0fdc253416b83f205ac234441d8a4e141c29082cd07ee1ba21f5c10d07d610720b3c49d036e12b439081670a3112b63a0849d036e06c41f5810d083a149c1668367080e141c1fb84ac893b127405586a4893b127438f8518893b147c24e81d10e3e145a24ec4f302cf101c0b3447587ea1a5a238c31108ab03ec020441d866a1ad220ac73d097902ae10a80ab03d90b9611d858685070cf402a420381fa106a0b6c21305c9057e15e8054821b05b42a5815f02da13ec0868407036e0fa428881930a5611540558347040505b620e815f07d20a0c0b684548507057c0db827f021a057c0db84690e6a1052086c15f07d602c408686b506520d0c03d828288ab064c368852a85070bc406782830e1504be046812e82bf1ce40af871f0a21090612082f082bf1ce40af444180ba013a0afc15f08821a5439a44418d02057e0af841d8d2a04320afc71f02be09fc20ac50f0812105424e8506882b074428f415f8e721c7c0868469016207b41f782d7088210540af416988061a6a086c41d07fa1b540868169032614ac055834709f616f42a5820382ce1a2c2a64169821a13ec086841d0daa16f4294854b06ce05a428841ef86ce1aca0b4c729029a07e4359410d883a1b541fe816903de11c410181930a560434053832b061613e4277873707ee1152101c3fd09e2074410184ee88e30814108827e83df05a420e847508e207bc36a83fd0e5e080c18581f9083e12bc34c81d10a2e14541d381670a3111c623a8169083a1b541fe852b06560d1c0c980ab014e0c2c27a84710e6d13d639785470d16059c2a441ef87fa080c29686d5061607bc28383f709e911d6108870f040a147a0b3c167083e12f4381849908f20f040b2838882d3107436a83fd0a4a064c29580a701560cac1a384f70b761504297854302ce131430886e30e0611d41318025022a08fc18e416782ce126424281230dc205a41c4452f8d161512292c52507fa080c28645258422143220ec7390e3e14443a0841d0e3e1c8428785250e5e0c2c24e452581621cac185852f01621cac203872101621cac287849c883b10743a0871f03de0c2c278852d0a1e13d633c84050d2e05a42578123071110763a0830b083912b62568404883b02c4395852d0a1e1494203836705961a5c20284cf095e13d420e81b10e650d2e1d6834a8e831c7c286473381621cca33cc4050cf21b8236fc23b0b1d146e182846d0305112e225848282db02c40c9416b880e098c0b5416786ce0f040b3816d0a360e220afc6df02bd1cce3a081f103da06443994741868609a4193447388e60e1a1f0c0b107c11cfe0fc84f2899f08ec26746d181561b4224ec1f90d2d06760ce849c8cfb19f439b473d88de0c720d6c0f903591cee1fe852a8e7308143414737859a0c722dec409080e16f236ac3410da9139e27384e983a213a2273c4e703aa141a2ddc409080e16ea0dec1bd03d51a0629c859f861614ca2cac59506161a022cac595060e167a15ac2b50a611cd6184853489eb13d40fc85208e5f102420385468a1f0fdc1fa850e8b0307b40dfc1bd037e004a1ddc3bb0a55106e102822083df102420385808327081420d819303dd1b46158834a8a57081420c4203836e14aa086c2030da2100c086472b836e08440f64729836e08440f5472388121cba38fc1b704220ffc2954127824e1ca2373c3090b4514ae08681ea8a2b1454295415f83e207b40c8815e89ab19e420244ab862612aa097c12f0e4510061ce869c822f100408b44cf8dfe09d6373848a84e71c7c26781f909a9054e395827302a60aac13a8011075e057c3838733842a01520a9c39b02a509ce39582ab04e51cc607d83608e5f0b34156472d84760f6a38ec12f0e391cae39382ab0d151ca610287068e4f02cc10a832507ce1062392c25f0c211c8e0db8401039d1c4616e8403011a0bfa1bac2c106c10b960c981ea821b04341ba427f89de0744278416b8476131422d871108be114c13f816b05c91c860e884ee8dc70d9c20386e28e3f07f40fd84f08e3b10041ba450b85660d72274c1d309d10b8629081d10a1502d617080b506491c6e10883ff08311c5e18385a28d5b08ec1294271846a0a9c138415382a61c1c10a83ad0d591c1e38384188e07101c1b384768c23101c1b38702853f0a7c1ae452383ee135a23ec35708fa1012289c51d03e6147a063c0c706bd143629181d10a191446289852888d3149c0e8851086b312bc25b846908fe0d620a9c61102a61c5a38cc46d09151c5e155819302c2004413a45b3861616ca28ac1d10a29144e0e88512824f081409343bf85660efa37ac3650dc51b9610781cc82a70aac0a94681861216420a9c68102a6015410a841907d207b225fc0ef097d115622a84048d0307a437246118c221a04192444f889e079a35fc4070d7d146e37a849289a7134c28d871583ee1352389c19302c1049e20c83fb024d195e296852f83a2145a28cc52f03a21462308c2690e261b921a7c657069e0d4c30847138322039402a4711880e0d9c35f44d383f607cc26946578c1e0d4432b470f83a21422372c41107be106236ec40f0dc90a6614c86dc8073)) (q (ReplayFast.packedGroup 6 0x13aa003c1a907be0f9400880670356139c0e681c300ee01a40278139001e001c1ce805b00b2015c00e85f50c021824350801b027a10dc213803a803b0fbc0c580df0132040415f835d0bd2092c154828b008d0046027803507ca0f8c008808500e2036c04e4011835206ac01681ab0352017c09c804f0142068435780890096003c00383bd0022187414983df07de0f8c1258617003a10a423282b9057609e41a6861b062a0aa4153830280230f8c0d581a900be04e402780a103421abc044804b05260f7c1f7839d077a006c04083c7002200dc1578429060611942308314810302840d086af01120f1c329404b82c6012c02d805900ae17cc30685e9012a05c42fd862b09ce070c04084330c3a04f421f408987be0fbc1f186a909820afc18a8089060502860278035035206ac05040b987de0afc2ca40a1805a0282043c3530509013e0d48007007e0062021c3df07ca035a01ec651069e0a12016c08709cd00661e385de80230f941f183cf01d2039c0384005873a0fbc0d48245005a010c1258011001e08bc09083eb00fe127413b83bd000a1abc14985df0ca6016c15c8463084a057401b80190bdd00161ce828d02e20fac113800f04ee0f940d481ab077a030c01e80b9000a0f7c20c821709cd001606984a1031a03a405d80050ca618b431b805b052e061402740058c8a190c2fc85f10c0a18cc314861900b60a5400c8185020a001205dc5d90baa17342e885c7052e0614220404387de09141f281a1073a0024019804302f60a34155839100aa02ec38940dd831204fc0bd400b8022002c36e40d7839e139a062c3c90ca502ee05d8152818707c407281ea816f03dc1af40a581de0312026c26308e60c6a01ec00f05be0ca405b83228073135437f402383fa107a000c3090001007e1b08386802b18741e6861480030c1403980a500e60004182809f07de007c00a400180020b8c016860b0c820b8c1828073081e009c011838501a212941b1802d079a185c2f380c302fa035a011c02b0242042c08f840f004e051c0bc402181fa0d7a001c49106e10006000830500e60fbc001868101fe068c04f401f83461a02001c30500e60fbc05280ff0d0100061f78001007a000c11c8245093a092c13b8227045e0084324864f053605dc22c845d04ca007c0a1862f0a3e086c37140218002051400fc3e5003d000e00083e5000619040a2801f8a6a147c0b4870e80070fbc17185328003000c0398137092a00040108023060a028405283ef0076108c2228535030e0bec340835d01f60a8412882c3003e19041c1837f06ee188409581070c62121c313401f856612743428281006604b41b7814b08d206640cf840904e61b1c29f4003826e12540008021004601341f7803b084610a4001845708ca1904324824502ee09dc3278247050217ac3298057052e0ada001c49507060ddc0118073060a02940108001026e108c22b80030c7200e412b863b053a0d6c31f400380e60c1405084950002008405283ef048a09dc214846508460e0c02680dd026e0c141ef83e3000614d417e868106b6191400f805b056e091c14a8642809b0fbc2cf4003888a115c1c18377007205dc12b8255009a0a74001812902820df4311414187de0914140835b0c99008e03983050045008618280730042174c011c2e3002a0282010c3ef048a177c24a830500e6028405286810a6a00841438074804303741c1837b003f0fbc12283df081e0f8c17e835b06620ce413383b300a900561f7850d011a14d2000c13707de00540008019003e008c01085df0ba617042e48383045a091c0a0814906ee17542eb85cb0b9e0a6c0c08257089204a224ac4a5092a12cc29a4495860a129435280f701d60d7a128c49507be0f8c1288054894b0fbc34044a3855e0bf224ec3ef045912561ef83e301c2037417f4477831a1bea225c205043d10c6108871c88070f6c21543c3801210c21a4c20906671bec110c221043e0636158818c83730ff41a484188177039c05d41178372045a103c2070d490c0616a8403011a0c02151c3f5065a1a4a0e2c2cd06ce08ec1b882630895061e04680a0825707140c3812a8183082c20c40bf817e180406185e0817f030405f85e28347068c1048220834708941b1835f01d20a8c199800700aa068c01f433386be03a4020808e82bb006c01b410f821e0572124c00f000e0e5c12440b781ce02da192c33506490a7e199829f06450e260cc83c2831f063c1e983d108ed081e07a82070439044e1b38489092a044c1b94381868212ea128c4c705420bf2115c0db0d45018606c82f500c105de14d822b04a10536076841a82270e24089814d02ed06561c08194803b007401b420d84161064110821f031b063436b420b841a082c02a43ab862613321d1c33506c10d5e077835680d701ac067416187460eac0b04455802602bc2c044438a3e075427541ed8ae60c1c2ba40bb81d607b2041c0e501750186030808284df08dc13740ad815a0c920ddc553061615620dcc1b9037510760188442837706ec0094195832a04ca1f5c04505190e1e360831485c315cc1858578850b13b40ea852884cf0a3425182670d19059e0b38305021a0b841f7841100f603ec14282f285c30c1408684550a660c1c29a42038e2e16620b3c203021a059c38f869500f603ec170806d0195) (ReplayFast.packedGroup 6 0x8ec2b580b3008e1bc42b2848b07fa146c17e408f871e14cc1c18245011d019e0fa81f309fd001e03383b100520e4c04e85870ac2160c280858b059a07d41b283f309861a5c00e81b103660c1418385890aa2001c2c2409d87260ec41228029013a0e0c299823b0cd201f433380b303be105c33540b3847615ac1f98063008e15a419d856481430cec027409583e61bd2044c0290de9019e03383b10052025404485610b0614042c583f303ea1a5c00e83070b1212cc2c2409d8ace164c2d4850305ca07d437a4089876209141c1853304760e34044409587320ec41c18029012a161c2b085830b160b341f983650822181c2168636812b0ec41c18245005202542b385930b520b94335866703ae1bd204ac3b1070609141cc83b1005202542b1859707e61044303864f0c6e0c640ee81d70de502561cc808f84760226320841080cf0644033840f0732043c1fe83fb00e101f6339866f062e199a038c5330a7600ac023853480cf0914208841707620e0c32786070cbe190418b82e50b2500a605c806700e2022401483050b2a0b741a0836b064608d415383b104b500a60338071011200a41a083150b7e0e540388067062a0ec403e4029874a019c038808900520ec41c1807d0cc20c541fe80350da61bf416380950caa184c1a8851080fb0e0c32e406781120cd41d8809d0e36019c05a83a50706028433084b3011e09742ff864b05ee14d2038c0290a3e022405c82d700e20bc411c82ed060a02cc29d836900f902ce1ec87010d3101f604e808905ae0fbc1fd83ed036e1c3a038c08905ae02e40388329011202e404e80b300e21ac41a183b700a901c6044807d013a09b403881bf02b602840f540b9880e14f2051c335009d0286050809d04221c3a050c0290a3d022620485368053027420384090052028419a833d011216aa050c4090a6e00a404e83430142022601d841b07d21b5c0ac8088814300a41a0832b013a101c1e885b10dce053423e4029813a0814376809d0e3608140148707026a1cec1dd806d04ba101c20480a1014616ac1c6869c81470274102871b0e7600a412e83bb00da1c1c09a80a101661ac435281268143165418a86590c6a189432385fd05ee07242aa407987fa0d04040807907621b4a04fc2090d050276205851c80d702b4013401382aa01140098231046e0a3a009c455002607a4035409b83f6105204cc4090cfd005e0228016812f0e6435b86b881270d0c119408d83ea07dc268408b86c603841ae404f809e1062044c20503d5021e195850b04f901061fe833b0832010406f8026800f001c35d408582360474009400780ea001c020408185ba0d0418683fd09720bfa03fc6d300f30be425c86ca80ef0b741a0830d07fa1ac425c83030da60ec4138407180f201f4009405d8d560172034c0e30d3d019e1a28726808f0d94183804680c708ec185840280bf066c1e0405d8cee043202dc3ad0356082c10f4047808e094a02cc0a70651015e18984ca80a70e24112404f86ba0d7c003c2a5000d012e1ba80f70d49011e38c837080870cfc352403f85860d7201ec221083100ee10282210a5500de1a08710806b0d0416e826a80671b7c2cd402f878a1042016c20b03721a92015c531047614ca014c3fb0831009e10c8418803f0cdc056401d86161a5a00dc08b036e1b9200cc2d50d7a0c04175807d00f2096408b4017873e05f200ac209096500461ce839f0585003e18386ac801b004c33a824080170e5c1cf810c80130e7c1f54007832e1b62002c14f03dd00061e380050bbe06a40d584e7001e002c0d481ab000e0024049800d0bda00043074009800e06a400783df07ca0e7404f81cf039a004406f86af004e00fc029817b0012005a003c1a90386003c005800707be0f941ce809b012e17d40e781cd0022009c30485ed02f6034436d8601017e1a842178062801f06a4014400b835206ac27480ed002a007404e81ab0352001400e80150b860f242ec84e70016001c1ef83e5073a073400780190036037200cc1310329003e1ef83e5002a06ac0d484e7039a06ac0d484e70792003c07680188037035402e83ef0036032405e85c50d4210d421e80f109420d442ee401d835206ac27381a90016003c00a83c901da0f7c1f281cd007e00240ca8019803203ac00e401987de0f8c00f40178752058410786ae802300ac0084015801e001404b8018801f03b40d4800f002e0054006802f079a196a00bc0ed06c6005c016802f87de06ec0468594805b03b41b181a90356139c01e808b003b0ac43574017801e06a407680158052027a007c0ed001e028a008c109024100060008284801f06ac0d4800509ce022c357808d01da176c00680b9010e1762005c00b035606a4273808b0d4900361b1835f057e03a4357400b835206ac0214005800a06a40074005800a00341e385ea800b00540d4800d000a05bc00581630022005c13d83c70c81005e02d80168023016c1f78033002100561e380c4800b005400685e500ae058c00b827b0c2e0acc1e38004803700bc03f40158332005430f4011849a005a006c173078e187a003c007034200340d483df07ca004403381ab09ce073c0998377038601a40278139077a006c0ca800f07de17dc301861d0c321a8414b82290872185c232849f0d21006e0d4804f02720f3430f800f827a))) (q (q (ReplayFast.packedGroup 6 0x1bec02380290d2e01941fb82dd006a0c8c392855c808f14cc02383f70a11011e29c84050a4601341cf8046806f00cc00180150a3a018401b834100c60d04032c0290d2e0fd429a406383e6019c0fb85730af215d41cf84db05960fd4022835908090186170805383a201ba01bc033000600dc28e4047808a12bc1ac83db059208e4191829104d20b1201bc047060a165416e83fd010200dc03540478a2601941f883d707ea10640ff8029097a11340f280a7061a14d2019c003002a0cd40198041057a0efc060849909360f9c1f883fd024612c41358323080a097c0b58202808303fc1d140338a66000c0198305060e028c1ff83fd03da07442aa4033800614742898029066a12f4254818f0d2e113421083d507e20f5c173841903fe0f040f281e302fe04ec053816502a21c9419340158a6600540208003000e0c142ca836b055e16541fe820c800f001c29840158082000c19a801500661c342d28063008e16da00ac0030082014c18283350df60054010c02908b61a5c229802080a70cd4030402187a60fdc3758550802b000c020851d03ee0cd400a8305060e1b1401084de802b0cd437d80070aa213741fb80fd088e101415984b50842014a003c23b002a001a020c0410a650186051803f07ce0a7a020c04100c214740f980030052116c22981d100de1a5c1e9802b06e101be1828595006e06ea030c57105c2005c2bc40418a3a000c01480410b1e15fc0f9845b08d6003c2d283fd0622028a020c0030a3a144c01480610ae208ec37186f5008215f2030c02908b6114c03083ff0a62028c375830507a61a5a030c02903a212a4210845b08d60cd42a8823b001e025437185550ab61574030807880c70fec1dc80c080b70cd407f8374802f08ec031801587a60f5413a8370800f1cb42154003802e000c003805b00de00542ca406f860a0b04353406580521a5a02dc00700b61474026806480b7001c02d8016800b00a41d38505000a16d2034c3a70b5d005e03480070a261a0403240018cee000400b86f902160e9438940698006001c289806505820c1404586a480cb00a420f84af0d3201461d3853a809b07d427940078a66001c026853f005212a4210805100bf082437b4051805214241fb801d0d2e14e418283070d8a14d2026c0070a3a14dc0fb81f500060b3427984d7073e011433b83df009a14e43408359080a0fdc01e82090a11013607e80cd00a20cfc0604007800e14ca01cc39f008a05ea003c51f0a7e14740f98003000e00e41cf8029033a13ca01cc1f3005212a4210819d0782066429e811309e5001e29b8007076214ea003c51d000e144c01484a909121bc411e86cd06ca107c25783ff0d320c1401c81ed01420b8201cc2cd00520fcc26181b50362075418283f3005212a424683ff03860de409281cb082e00e402785b2807312a4210805f033a040c0328118800f001c01c81d100830ec42bd40398762156a003c2cd00520d9400381b307f2144c26140078052153c0f983f3003a1a5c2ac8305060e01042aa40038a62001c034806f074e000c2c982e50b52011c2ce8015875a00b2001c3a50006165c1f9859906ce098c1d6816b09260054167802d0b21005601480390099000e166823b011e08ec01485b506ca0fcc023800300c6168c0d985b1002a1572037c069000e01bc2c982e50aee07cc1d286e30b5501be034800700de14cc1d3823b013207cc11d808f00521bd42da406f874a001a034c0070ac6159c1d2806f0ad900e6240832b03661bec2a940078a6214cc00380390b5a01bc2dc4039800e091401c807d047601a42d586e30dfe07cc0fb848b090a15dc270846d09320d2400785570b3a0fdc03185a706760182034c0070476023c29e406187f60ee420c8197077e03ca01cc38300fa08ec04e80610b5216ac1f9804700c6022401c40618476027416680610b6a071426786e306160cac18281f70b5e00842714061859a08ec37880870cce01840348662813b00a40598095013a15da059c5b50af607cc371409d8052025404cc57d011f098c127407d8ada159c037c2630476093a003c3b10a6214cc003851d07060914034823b0cc6029c047807d07ce0b4c03780830831023e11d8641014e00a404785a9059a018437583d300c616bc04c82ad060a0c1c36285a0813307d420883990a09023e11d80a70de2122425a8061008e1a6418580898b3a0c1436285a680c3122c236848308de0b3418f8183063a0ba413082f501b2018421c8451065e0a641a682c70ce101f6014807d0b5215ec16681f3055a19f4182830706561bbc2d0407d80521bc404a8483091615dc237846d008e0b3418e81830aea0c1419586ee800f0ec42988533000e0e0c03e83e30592091411d808f0cce02640148089055a0c1c18585a10e1a16ba04cc02901321bd42bd40998052025415685a9060e0c2c05485a10b5e11c4271408f870607d420883990a0a08ec044c0870ccd01f612285630ace08ec059807d076a09ba043c02906ca1bc437a8483005207641f9848e800f14c41d88007092e09140148383010e159c2c985a905ca199c37a81db072219a2043c533011e0e0c1228029059a021c2b785b700660fcc1b286670cd207840014087859a023c1c1825f048a00a411d86670cd202740ed82d1011216bc26287230132117c1828086813b) (ReplayFast.packedGroup 6 0x14dc19a83aa800f002c0018007001e147400083ef00161c1404680910a1e13cc284800d09ae004c05481b30052002429e4013859e14d2006c3a5001500261b3814f0019001e02186fa800b1bec1d68345034a081a001c51f0006002c0148005005a0ffc10881b70e36006c35d85390656001c0108009097e135a002c00b00020c4c352833f016d000e28f8001001600641f78029003a000c279851d0026135c00f80230d3a12bc1ca839b00ee008400240138d2a009a001c0010122000c009401f805214e420f84af09521224206843b00a214dc34c86f1014a009c182823900e60bba00ec0010802002a009c3130026135c00e851c8033100400f400d889e0f72005c53f00020034014800b00320fdc34b8305095600841fe82d5041a0d1c2514019801a002c01484a90842017c284400b801a002c29184d7002a14741028333034e1424008c1d309d50036006802d07fe006c10881b707fe106438481ea801b147c0008011005a0064000800b002200ac010800c8057004c28e84d701220076014802d0a6e14d41ff80a9059e026c195804e80330fbc00c811080270b5c1768325066a031a008c51f060a002c00084d7061e0072006c00b09a60192005c00d0016106c07c800a801b002c000800d00f60fbc208801307ce0b5c16d80f90022032a009c2f1051219ea006c00b00020fbc208800d074201ec1f7841101f2034400983e705e200c402484130445004e07c80cb00260b5c16d8010802703e406883ef08220bc41e1824900620db402483ed044608240e0400d800201ec006401181060b4c20c400d801600041f7841101f203440ba82248017147c0058001001a1a54010800b00021a5439f8064801b01ec07d831301a20d8c20e82f2801714fc000802b002201ec34a802f0016011436180cf015e00cc18284cb05e60b64121800d002606f401c8179042602140d740338d9e03b429c85350a6e0fd4196847c805f0004015801100f61a54017802100021a5400885390a6a0ad41518536805f02c41f08093012e1c2a008c3ef01f61044189835f06c60cf4008402d8e1e147a015c0010d2a144c0078027805214d423a80218e6a14e200fc0670abe07e427e400f8002000e02b807b062603ec1af82d3019500060008003001e005e10286a501ea1324111801701ce0e940c940178a560f7c017400f8002000c007801f002e165200fc0010006005c00783150002000c102844b083600f423b83e90d121a1c336806d0cca071c284401787fa00ea00ac1fd09e5003e0008003040a1bb2001c5330a3e003c34080010006003c00b8015075e0eb402e83e50156015200ac0090029005e29c80170a610056014845b083e12c423d81d10d320054195806906ae0e9c2714015874e1c6c2ad400784221c6c190834a800714cc28f800f0006000400386810052116c2588014800f001c004400f8a3e000c19d80010e361c3a004c1fb09ad001e28f80090d0200240038003000200a4007869707e614ec38784310885003e000800b0daa003c0b380450a7214dc1668359002b1a643878443025e14ea007c73f02ae1ca4387400780121a0400340098002000c259821504260cec007815f01e60aac1da800902cd003e0018311067601d4152803e8007000c2ca8015001e007c2ba400f802a003a00fc4df003b07ec03240158a6a000c00a80010b2a0b2c00583f500ca101428f873f006614e200ac595000d000e0018535001f0fd4183851f0052135c0fd869680070004001800f07ca02ac0b6815f05061cc2007c6770d56059a001c535060e001a000c53300060054000802b000600540078001003e016c28e85390a6a148c00e4001803e00541d6802d0006003c00a801f0002016c28e8595009a00a422d84b10d320084034401f80060054013801f00570d041d3802a803f000c00a800f003e144c01a40278006003c00a8513003e00d416e83fd06820e0405683a70d92009a01ac539004314d400ec02907ea007200fc3350095003e29980150006007c01a8041006e008400f80150a3a1654007802908b612c41d3806a801f00a40fb84dd09be13941a482cb001e0fd41b384d908ce06cc2474041803e0054001833500820afc10580c107ce0ebc1e48325064608ac10e4021803e00540018021006b0ff41a083ad018100860018015003e00d428e8595008e013404f8020808f000c00a801f006a165418a8245073a011c2084035866a111c030841107960afc105868e803f005428e8003003e00d403183a700a5001634c800480a700a422d84b100d60b84029806b8d32162c00b85ae80c707cc38a4035803e000c19a8015074e01c4015c3fd00fe020200fc51d000600dc00f806300560b741fe806a8057019c2ca802b0069018e0018015006e007c1ce841107c60f7c031806b86820e040568271004f1b040134063848a165418a8047805618f200fc037002a1474001833500c21c1400f804707fe106410b86a4803f0b7400f406187c6007e00f86a4808f019c13f802908b612f4235844d008e15c40078574808f011c0a782010aa2003c2aa40478b1a003c2d14037874a005201ac029055a0b2c29a4015802a14fa019c04506b1005600a851d000600cc01b803506560d042ca80650a6614e41a4850f080a12bc25b83db08fe08e41aa82b30a460a4402640358d02)) (q (ReplayFast.packedGroup 2 0x5428e84bd089a14240d984f30a6e0b5c007853d06ce053c35f81e704be0162007c02907ee01e40108696801b002c001850909ae06b4008400980120d2400140098a3a002c014801d009a14241fb81b3097a12a423c8489074e14ec1b286f30de20dcc01284f3022a0e9411f838b0a79001e00180070002) (ReplayFast.packedGroup 1 0x18001002e002a000c0030016002400080050a6d00060048007000200a400680bd003a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12005 : (runProg 5 (evenMask 217) (s12005,get4 s12005 0) p12005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h64 h72 h76 h90 h94 h100 h110 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u50 := (R (R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100) u114 114)
  have u60 := (R (R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12005 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1554,(R u121 Z3059 121),Z6234⟩,⟨(R (R Z514 u3 3) u12 12),Z1951,Z3763,(R (R Z514 u3 3) u12 12)⟩,⟨(R Z808 u72 72),Z2239,(R (R Z5247 u36 36) u100 100),(R Z808 u72 72)⟩,⟨(R u7 Z1135 7),(R u119 Z2658 119),Z5628,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3335,Z6418⟩,⟨(R (R u76 Z596 76) u92 92),(R u71 Z2010 71),Z3833,(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z914 u90 90) u114 114),Z2334,(R (R Z5341 u26 26) u90 90),(R (R Z914 u90 90) u114 114)⟩,⟨Z1212,(R Z2821 u114 114),(R (R Z5675 u36 36) u100 100),Z1212⟩⟩,⟨⟨(R Z270 u5 5),Z1743,Z3489,(R Z6622 u52 52)⟩,⟨Z657,Z2070,Z3875,Z657⟩,⟨Z1000,(R u127 Z2439 127),(R (R Z5374 u26 26) u90 90),Z1000⟩,⟨(R Z1282 u90 90),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z5954,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z389 1),Z1873,Z3689,(R Z6703 u52 52)⟩,⟨(R u71 Z740 71),(R u121 Z2128 121),(R (R Z4994 u36 36) u100 100),(R u71 Z740 71)⟩,⟨(R Z1075 u69 69),(R (R Z2504 u110 110) u128 128),(R (R Z5521 u36 36) u100 100),(R Z1075 u69 69)⟩,⟨Z1464,(R u121 Z2951 121),Z6038,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u127 Z1586 127),(R u62 (R u57 Z3130 57) 62),Z6294⟩,⟨(R u76 Z523 76),Z1969,Z3780,(R u76 Z523 76)⟩,⟨(R u65 Z840 65),(R u60 Z2248 60),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100),(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),(R (R Z2741 u54 54) u55 55),(R (R Z5656 u36 36) u100 100),(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u1 Z1663 1),Z3359,Z6466⟩,⟨Z609,(R u71 Z2018 71),Z3841,Z609⟩,⟨(R Z940 u3 3),(R (R Z2346 u110 110) u125 125),(R (R Z5345 u26 26) u90 90),(R Z940 u3 3)⟩,⟨Z1221,(R u119 Z2857 119),(R (R Z5682 u36 36) u100 100),Z1221⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z1761 u100 100) u114 114),Z3505,(R Z6646 u52 52)⟩,⟨Z683,Z2083,Z3879,Z683⟩,⟨Z1009,(R u127 Z2446 127),(R (R Z5394 u26 26) u90 90),Z1009⟩,⟨Z1358,(R u119 Z2914 119),Z5974,Z1358⟩⟩,⟨⟨(R u65 Z418 65),Z1899,Z3708,(R Z7665 u52 52)⟩,⟨(R u71 Z749 71),(R (R Z2161 u46 46) u58 58),(R (R Z5075 u26 26) u90 90),(R u71 Z749 71)⟩,⟨Z1081,(R u121 Z2544 121),(R (R Z5525 u36 36) u100 100),Z1081⟩,⟨Z1487,(R u121 Z2957 121),Z6082,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 Z1592 127),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6338⟩,⟨(R u76 Z573 76),(R Z1976 u110 110),Z3803,(R u76 Z573 76)⟩,⟨(R u65 Z856 65),(R u76 Z2275 76),(R (R Z5319 u26 26) u90 90),(R u65 Z856 65)⟩,⟨(R u71 Z1169 71),(R u119 Z2761 119),(R (R Z5663 u36 36) u100 100),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1694 65),Z3412,Z6570⟩,⟨Z635,(R u119 (R u71 Z2023 71) 119),Z3860,Z635⟩,⟨Z958,Z2428,(R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100),Z958⟩,⟨Z1235,(R u127 (R u119 Z2862 119) 127),(R (R Z5689 u36 36) u100 100),Z1235⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1787 u3 3) u36 36),Z3613,Z6674⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2100 57),(R (R Z4925 u36 36) u100 100),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1046 u5 5),Z2463,(R (R Z5443 u36 36) u100 100),(R Z1046 u5 5)⟩,⟨(R u60 (R u28 Z1401 28) 60),(R u57 Z2938 57),Z5994,(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z436,(R Z1920 u69 69),Z3735,(R Z7810 u52 52)⟩,⟨(R Z780 u12 12),(R Z2187 u110 110),(R (R Z5195 u26 26) u90 90),(R Z780 u12 12)⟩,⟨Z1105,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R Z5587 u36 36) u100 100),Z1105⟩,⟨(R (R Z1498 u94 94) u125 125),Z3018,Z6142,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1600,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6374⟩,⟨(R u76 Z585 76),(R u7 Z1986 7),Z3827,(R u76 Z585 76)⟩,⟨(R Z885 u26 26),Z2313,(R (R Z5324 u26 26) u90 90),(R Z885 u26 26)⟩,⟨Z1182,(R u126 Z2807 126),(R (R Z5668 u36 36) u100 100),Z1182⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1712,Z3430,Z6602⟩,⟨(R Z650 u69 69),(R Z2053 u36 36),Z3866,(R Z650 u69 69)⟩,⟨(R u28 Z972 28),Z2432,(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100),(R u28 Z972 28)⟩,⟨(R u121 Z1276 121),(R u127 (R u119 Z2868 119) 127),(R (R Z5702 u36 36) u100 100),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z339 7),Z1805,Z3644,Z6691⟩,⟨(R u7 Z723 7),(R u121 Z2117 121),(R (R Z4954 u36 36) u100 100),(R u7 Z723 7)⟩,⟨Z1064,(R (R Z2480 u46 46) u64 64),(R (R Z5447 u36 36) u100 100),Z1064⟩,⟨Z1453,(R u57 Z2942 57),Z6010,Z1453⟩⟩,⟨⟨(R u76 Z470 76),Z1925,Z3757,(R u76 Z470 76)⟩,⟨(R u76 Z796 76),Z2222,(R (R Z5200 u26 26) u90 90),(R u76 Z796 76)⟩,⟨(R Z1126 u94 94),(R (R Z2635 u52 52) u55 55),(R (R Z5591 u36 36) u100 100),(R Z1126 u94 94)⟩,⟨(R u62 Z1515 62),(R u57 Z3033 57),Z6206,(R u62 Z1515 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1580,(R u121 Z3060 121),Z6238⟩,⟨(R (R Z515 u3 3) u12 12),Z1957,Z3775,(R (R Z515 u3 3) u12 12)⟩,⟨(R u1 Z814 1),Z2241,(R (R Z5250 u36 36) u100 100),(R u1 Z814 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z5653 u36 36) u100 100),(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1656 u94 94) u128 128),Z3351,Z6430⟩,⟨(R (R u76 Z597 76) u92 92),(R u71 Z2012 71),Z3835,(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z5342 u26 26) u90 90),(R (R Z916 u90 90) u114 114)⟩,⟨Z1213,(R u119 Z2852 119),(R (R Z5676 u36 36) u100 100),Z1213⟩⟩,⟨⟨Z292,Z1756,Z3491,Z6630⟩,⟨Z663,(R (R Z2079 u72 72) u100 100),Z3876,Z663⟩,⟨Z1002,(R u127 Z2441 127),(R (R Z5378 u26 26) u90 90),Z1002⟩,⟨Z1341,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5962,Z1341⟩⟩,⟨⟨(R u1 Z392 1),Z1879,Z3691,(R Z7270 u52 52)⟩,⟨(R u71 Z742 71),Z2151,(R (R Z4997 u36 36) u100 100),(R u71 Z742 71)⟩,⟨Z1076,(R (R Z2506 u110 110) u128 128),(R (R Z5522 u36 36) u100 100),Z1076⟩,⟨Z1469,(R u121 Z2952 121),Z6042,Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u127 Z1588 127),(R u62 (R u57 Z3131 57) 62),Z6318⟩,⟨(R u76 Z525 76),(R Z1971 u110 110),Z3782,(R u76 Z525 76)⟩,⟨(R u65 Z843 65),(R u60 Z2254 60),(R (R Z5316 u26 26) u90 90),(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R Z2744 u54 54),(R (R Z5658 u36 36) u100 100),(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z64 65),(R u1 Z1672 1),Z3375,Z6474⟩,⟨Z628,(R u119 (R u71 Z2019 71) 119),Z3854,Z628⟩,⟨(R Z942 u3 3),Z2401,(R (R Z5347 u26 26) u90 90),(R Z942 u3 3)⟩,⟨Z1223,(R u119 Z2858 119),(R (R Z5683 u36 36) u100 100),Z1223⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1762 u100 100) u114 114),Z3521,(R Z6647 u52 52)⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 Z2086 57),Z3881,(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1017 u92 92),Z2449,(R (R Z5399 u26 26) u90 90),(R Z1017 u92 92)⟩,⟨(R Z1389 u92 92),Z2920,Z5978,(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z422 65),Z1905,Z3710,(R Z7774 u52 52)⟩,⟨(R u71 Z751 71),(R Z2183 u110 110),(R (R (R (R Z5076 u26 26) u36 36) u90 90) u100 100),(R u71 Z751 71)⟩,⟨Z1082,(R u121 Z2548 121),(R (R Z5527 u36 36) u100 100),Z1082⟩,⟨(R (R Z1495 u94 94) u125 125),(R u121 Z2963 121),(R Z6094 u52 52),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u127 Z1594 127),(R u127 (R u119 Z3255 119) 127),(R Z6343 u52 52)⟩,⟨(R u76 Z577 76),Z1977,Z3805,(R u76 Z577 76)⟩,⟨Z864,(R u76 Z2281 76),(R (R Z5320 u26 26) u90 90),Z864⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z2770 u125 125),(R (R Z5664 u36 36) u100 100),(R u119 (R u71 Z1171 71) 119)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1695 65),Z3422,Z6574⟩,⟨Z641,Z2030,Z3861,Z641⟩,⟨(R Z966 u67 67),Z2429,(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100),(R Z966 u67 67)⟩,⟨(R u57 Z1248 57),(R u119 Z2864 119),(R (R Z5690 u36 36) u100 100),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1788 u3 3) u36 36),Z3620,(R Z6682 u52 52)⟩,⟨Z705,(R u57 Z2102 57),(R (R Z4938 u26 26) u90 90),Z705⟩,⟨Z1051,Z2472,(R (R Z5444 u36 36) u100 100),Z1051⟩,⟨(R u60 (R u28 Z1403 28) 60),(R u57 Z2939 57),Z5998,(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨Z440,(R Z1921 u69 69),Z3738,(R Z7815 u52 52)⟩,⟨Z788,(R Z2188 u110 110),(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100),Z788⟩,⟨Z1114,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R Z5588 u36 36) u100 100),Z1114⟩,⟨(R u62 Z1504 62),(R u60 (R u57 Z3020 57) 60),Z6150,(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u28 Z1617 28),Z3317,Z6378⟩,⟨(R u76 Z590 76),(R u7 Z1990 7),Z3828,(R u76 Z590 76)⟩,⟨Z891,(R Z2316 u46 46),(R (R Z5327 u26 26) u90 90),Z891⟩,⟨Z1191,(R u126 Z2812 126),(R (R Z5669 u36 36) u100 100),Z1191⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R u50 Z1729 50),Z3458,Z6610⟩,⟨(R Z651 u69 69),(R Z2055 u36 36),Z3868,(R Z651 u69 69)⟩,⟨(R u28 Z981 28),(R u127 Z2433 127),(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100),(R u28 Z981 28)⟩,⟨(R u121 Z1277 121),(R u119 Z2874 119),Z5764,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1814 u67 67) u100 100),Z3649,(R Z6694 u52 52)⟩,⟨(R u71 Z733 71),(R u121 Z2119 121),(R (R Z4979 u36 36) u100 100),(R u71 Z733 71)⟩,⟨Z1067,Z2489,(R (R Z5449 u36 36) u100 100),Z1067⟩,⟨Z1455,(R u57 Z2945 57),Z6014,Z1455⟩⟩,⟨⟨(R u76 Z479 76),Z1937,Z3759,(R u76 Z479 76)⟩,⟨(R u76 Z797 76),Z2233,(R (R Z5201 u26 26) u90 90),(R u76 Z797 76)⟩,⟨(R Z1127 u94 94),(R u119 Z2645 119),(R (R Z5593 u36 36) u100 100),(R Z1127 u94 94)⟩,⟨(R u62 Z1516 62),(R u127 (R u121 Z3055 121) 127),Z6214,(R u62 Z1516 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u127 Z1583 127),(R (R u60 (R (R Z3092 u52 52) u58 58) 60) u64 64),Z6266⟩,⟨(R u76 Z520 76),Z1962,Z3776,(R u76 Z520 76)⟩,⟨(R u1 Z817 1),Z2242,(R (R Z5253 u36 36) u100 100),(R u1 Z817 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z5654 u36 36) u100 100),(R u7 Z1143 7)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3353,Z6435⟩,⟨(R (R u76 Z598 76) u92 92),(R u119 (R u71 Z2013 71) 119),Z3837,(R (R u76 Z598 76) u92 92)⟩,⟨Z917,(R (R Z2344 u110 110) u125 125),(R (R Z5343 u26 26) u90 90),Z917⟩,⟨Z1217,(R u127 (R u119 Z2853 119) 127),(R (R Z5677 u36 36) u100 100),Z1217⟩⟩,⟨⟨Z293,(R (R Z1759 u100 100) u114 114),Z3498,Z6634⟩,⟨(R Z675 u46 46),(R (R Z2081 u72 72) u100 100),Z3877,(R Z675 u46 46)⟩,⟨Z1006,(R u127 Z2443 127),(R (R Z5379 u26 26) u90 90),Z1006⟩,⟨(R u28 Z1346 28),(R u119 Z2908 119),Z5966,(R u28 Z1346 28)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1894 u5 5),Z3696,(R Z7288 u52 52)⟩,⟨(R u71 Z745 71),(R (R Z2157 u46 46) u58 58),(R (R Z4998 u36 36) u100 100),(R u71 Z745 71)⟩,⟨Z1077,(R u57 (R u50 Z2509 50) 57),(R (R Z5523 u36 36) u100 100),Z1077⟩,⟨Z1470,(R u121 Z2953 121),Z6046,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z1589 127),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z6330⟩,⟨(R u76 Z529 76),(R Z1974 u110 110),Z3789,(R u76 Z529 76)⟩,⟨(R u65 Z849 65),Z2269,(R (R Z5317 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R u119 Z2749 119),(R (R Z5659 u36 36) u100 100),(R u119 (R u71 Z1165 71) 119)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1689 65),Z3382,(R Z6486 u52 52)⟩,⟨Z629,(R u71 Z2021 71),Z3858,Z629⟩,⟨Z950,Z2402,(R (R Z5348 u26 26) u90 90),Z950⟩,⟨Z1226,(R u127 (R u119 Z2859 119) 127),(R (R Z5684 u36 36) u100 100),Z1226⟩⟩,⟨⟨(R u7 Z316 7),(R Z1763 u114 114),Z3589,Z6662⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2089 57),(R (R Z4905 u26 26) u90 90),(R (R Z702 u94 94) u110 110)⟩,⟨Z1023,Z2454,(R (R Z5400 u26 26) u90 90),Z1023⟩,⟨(R Z1390 u92 92),Z2923,Z5982,(R Z1390 u92 92)⟩⟩,⟨⟨(R u65 Z424 65),Z1914,Z3713,(R Z7792 u52 52)⟩,⟨Z758,(R Z2185 u110 110),(R (R Z5081 u26 26) u90 90),Z758⟩,⟨Z1087,(R u121 Z2550 121),(R (R Z5528 u36 36) u100 100),Z1087⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R u121 Z2964 121) u125 125),Z6110,(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z1595 127),(R u127 Z3256 127),Z6358⟩,⟨(R u76 Z579 76),(R u7 Z1981 7),Z3806,(R u76 Z579 76)⟩,⟨(R u50 Z871 50),(R (R Z2289 u100 100) u124 124),(R (R Z5322 u26 26) u90 90),(R u50 Z871 50)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u126 Z2800 126),(R (R Z5665 u36 36) u100 100),(R u119 (R u71 Z1174 71) 119)⟩⟩,⟨⟨Z141,(R u65 Z1698 65),Z3425,Z6587⟩,⟨Z644,Z2044,Z3862,Z644⟩,⟨(R Z969 u67 67),(R u127 Z2430 127),(R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100),(R Z969 u67 67)⟩,⟨(R u57 Z1253 57),(R u127 (R u119 Z2865 119) 127),(R (R Z5698 u36 36) u100 100),(R u57 Z1253 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R Z1789 u3 3) u36 36),Z3632,(R Z6683 u52 52)⟩,⟨(R u7 Z710 7),(R u121 Z2112 121),(R (R Z4939 u26 26) u90 90),(R u7 Z710 7)⟩,⟨Z1054,(R (R Z2475 u46 46) u64 64),(R (R Z5445 u36 36) u100 100),Z1054⟩,⟨(R u60 (R u28 Z1412 28) 60),(R u57 Z2940 57),Z6002,(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z1923 u69 69),Z3739,(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z790 76),Z2196,(R (R Z5197 u26 26) u90 90),(R u76 Z790 76)⟩,⟨Z1118,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R Z5589 u36 36) u100 100),Z1118⟩,⟨(R u62 Z1509 62),(R u60 (R u57 Z3021 57) 60),Z6174,(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1653 u92 92) u94 94),Z3319,Z6382⟩,⟨(R (R u76 Z593 76) u92 92),(R u7 Z1995 7),Z3829,(R (R u76 Z593 76) u92 92)⟩,⟨Z902,(R Z2318 u46 46),(R (R (R (R Z5328 u26 26) u36 36) u90 90) u100 100),Z902⟩,⟨Z1197,(R u126 Z2813 126),(R (R Z5672 u36 36) u100 100),Z1197⟩⟩,⟨⟨(R u76 Z181 76),(R u50 Z1732 50),Z3471,Z6614⟩,⟨Z652,Z2058,Z3873,Z652⟩,⟨(R u28 Z984 28),(R u127 Z2435 127),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),(R u28 Z984 28)⟩,⟨(R u121 Z1279 121),Z2878,Z5819,(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1816 u67 67) u100 100),Z3663,(R Z6695 u52 52)⟩,⟨(R u71 Z736 71),(R u121 Z2121 121),(R (R Z4991 u36 36) u100 100),(R u71 Z736 71)⟩,⟨(R Z1070 u69 69),(R (R Z2501 u110 110) u128 128),(R (R Z5450 u36 36) u100 100),(R Z1070 u69 69)⟩,⟨Z1459,(R (R u57 Z2948 57) u58 58),Z6018,Z1459⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z1945 u46 46) u54 54),Z3760,(R u76 Z481 76)⟩,⟨Z800,Z2236,(R (R Z5223 u36 36) u100 100),Z800⟩,⟨(R Z1128 u94 94),(R u119 Z2646 119),(R (R Z5594 u36 36) u100 100),(R Z1128 u94 94)⟩,⟨(R u62 Z1520 62),(R u127 (R u121 Z3056 121) 127),Z6219,(R u62 Z1520 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1585,(R u62 (R u57 Z3129 57) 62),(R Z6286 u52 52)⟩,⟨(R u76 Z522 76),Z1963,Z3778,(R u76 Z522 76)⟩,⟨(R u1 Z823 1),(R u60 Z2245 60),(R (R Z5314 u26 26) u90 90),(R u1 Z823 1)⟩,⟨(R u7 Z1146 7),(R (R Z2740 u54 54) u55 55),(R (R Z5655 u36 36) u100 100),(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z62 65),Z1659,Z3355,Z6462⟩,⟨Z599,(R u71 Z2016 71),Z3840,Z599⟩,⟨(R Z938 u3 3),(R (R Z2345 u110 110) u125 125),(R (R Z5344 u26 26) u90 90),(R Z938 u3 3)⟩,⟨Z1219,(R u127 (R u119 Z2856 119) 127),(R (R Z5680 u36 36) u100 100),Z1219⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z1760 u100 100),Z3500,Z6639⟩,⟨Z679,(R (R Z2082 u72 72) u100 100),Z3878,Z679⟩,⟨Z1008,(R u127 Z2444 127),(R (R Z5393 u26 26) u90 90),Z1008⟩,⟨(R u28 Z1347 28),(R u119 Z2911 119),Z5970,(R u28 Z1347 28)⟩⟩,⟨⟨(R u65 Z415 65),Z1898,Z3707,(R Z7375 u52 52)⟩,⟨(R u71 Z746 71),(R (R Z2159 u46 46) u58 58),(R (R Z5073 u26 26) u90 90),(R u71 Z746 71)⟩,⟨Z1078,(R u57 (R u50 Z2512 50) 57),(R (R Z5524 u36 36) u100 100),Z1078⟩,⟨Z1472,(R u121 Z2956 121),Z6070,Z1472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1591,(R u126 Z3204 126),Z6334⟩,⟨(R Z545 u67 67),(R Z1975 u110 110),Z3801,(R Z545 u67 67)⟩,⟨(R u65 Z854 65),(R u76 Z2272 76),(R (R Z5318 u26 26) u90 90),(R u65 Z854 65)⟩,⟨(R u71 Z1167 71),Z2755,(R (R Z5660 u36 36) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1692 65),Z3384,(R Z6526 u52 52)⟩,⟨Z631,(R u119 (R u71 Z2022 71) 119),Z3859,Z631⟩,⟨Z952,(R Z2426 u63 63),(R (R Z5349 u26 26) u90 90),Z952⟩,⟨(R Z1233 u72 72),(R u127 (R u119 Z2860 119) 127),(R (R Z5688 u36 36) u100 100),(R Z1233 u72 72)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1764 u100 100) u114 114),Z3596,(R Z6666 u52 52)⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2095 57),(R (R Z4921 u26 26) u90 90),(R (R Z703 u94 94) u110 110)⟩,⟨Z1032,Z2459,(R (R Z5431 u36 36) u100 100),Z1032⟩,⟨(R Z1391 u92 92),(R Z2930 u128 128),Z5986,(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z431 65),(R Z1919 u69 69),Z3733,(R Z7806 u52 52)⟩,⟨Z774,Z2186,(R (R Z5193 u26 26) u90 90),Z774⟩,⟨Z1103,(R u121 Z2551 121),(R (R Z5529 u36 36) u100 100),Z1103⟩,⟨(R (R Z1497 u94 94) u125 125),(R u126 (R u121 Z2997 121) 126),Z6114,(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z1598 127),(R u127 (R u119 Z3257 119) 127),Z6370⟩,⟨(R u76 Z581 76),(R u7 Z1984 7),Z3823,(R u76 Z581 76)⟩,⟨(R u50 Z877 50),Z2310,(R (R Z5323 u26 26) u90 90),(R u50 Z877 50)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u126 Z2806 126),(R (R Z5667 u36 36) u100 100),(R u119 (R u71 Z1175 71) 119)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u65 Z1703 65),Z3427,(R Z6594 u52 52)⟩,⟨(R Z646 u69 69),(R Z2052 u36 36),Z3863,(R Z646 u69 69)⟩,⟨Z970,Z2431,(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100),Z970⟩,⟨(R u121 Z1274 121),(R u127 (R u119 Z2866 119) 127),(R (R Z5699 u36 36) u100 100),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1790 u3 3) u36 36),Z3642,Z6690⟩,⟨(R u7 Z716 7),(R u121 Z2115 121),(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100),(R u7 Z716 7)⟩,⟨Z1058,(R (R Z2477 u46 46) u64 64),(R (R Z5446 u36 36) u100 100),Z1058⟩,⟨Z1450,(R u57 Z2941 57),Z6006,Z1450⟩⟩,⟨⟨(R u76 Z467 76),Z1924,Z3756,(R u76 Z467 76)⟩,⟨(R u76 Z791 76),Z2207,(R (R Z5198 u26 26) u90 90),(R u76 Z791 76)⟩,⟨(R Z1124 u94 94),Z2613,(R (R Z5590 u36 36) u100 100),(R Z1124 u94 94)⟩,⟨(R u62 Z1510 62),(R u60 (R u57 Z3022 57) 60),Z6178,(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3331,(R Z6394 u52 52)⟩,⟨(R (R u76 Z595 76) u92 92),(R u71 Z2007 71),Z3830,(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z2320 u46 46),(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100),(R (R Z912 u90 90) u114 114)⟩,⟨Z1209,(R u126 Z2818 126),(R (R Z5673 u36 36) u100 100),Z1209⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z1734 u36 36),Z3488,Z6618⟩,⟨Z653,Z2064,Z3874,Z653⟩,⟨Z997,(R u127 Z2437 127),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),Z997⟩,⟨(R u121 Z1280 121),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z5939,(R u121 Z1280 121)⟩⟩,⟨⟨Z387,Z1871,Z3677,(R Z6702 u52 52)⟩,⟨(R u71 Z739 71),(R u121 Z2126 121),(R (R Z4993 u36 36) u100 100),(R u71 Z739 71)⟩,⟨(R Z1072 u69 69),(R (R Z2503 u110 110) u128 128),(R (R Z5509 u36 36) u100 100),(R Z1072 u69 69)⟩,⟨Z1461,(R u121 Z2949 121),(R Z6022 u52 52),Z1461⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z1949 u46 46) u54 54),Z3762,(R Z491 u90 90)⟩,⟨(R u76 Z803 76),Z2238,(R (R Z5235 u36 36) u100 100),(R u76 Z803 76)⟩,⟨(R u7 Z1132 7),Z2649,(R (R Z5595 u36 36) u100 100),(R u7 Z1132 7)⟩,⟨Z1553,(R u127 (R u121 Z3057 121) 127),(R Z6227 u52 52),Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12005 ok12005)
