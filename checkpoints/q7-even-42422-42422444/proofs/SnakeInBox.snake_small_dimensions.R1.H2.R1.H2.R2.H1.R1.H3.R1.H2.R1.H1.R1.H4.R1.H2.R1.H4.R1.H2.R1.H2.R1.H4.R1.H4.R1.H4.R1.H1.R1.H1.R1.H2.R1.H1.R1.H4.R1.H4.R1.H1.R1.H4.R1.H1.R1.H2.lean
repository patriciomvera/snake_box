import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s28540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517800) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1080963977670688812) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 1130534358689366042) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8191120065332397817882) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 136352327852152) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 1080981570527821910) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 6051162634893771505672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 13490495621) (lf 9150566955237920948296) (lf 13490495621) (lf 13490495621)) (node (lf 15772442787) (lf 792708305905909768) (lf 15772442787) (lf 15772442787)) (lf 3522861)) (node (node (lf 85837127663781805736280084) (lf 8412724189696705167388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129757137682572) (lf 137997837049864) (lf 129757137682572) (lf 129757137682572)) (node (lf 129207851638955) (lf 7969687075554907602964) (lf 129207851638955) (lf 129207851638955)) (lf 3285391))) (node (node (node (lf 1138823) (lf 1008900880973791243) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 8265096202707324796972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777753) (lf 137999715713060) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 1044919782925189146) (lf 2040055) (lf 2040055))) (node (node (lf 10537279629) (lf 963886877818667092) (lf 10537279629) (lf 10537279629)) (node (lf 1515703) (lf 1117024661198012528) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 7969660047360073564168) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 8560262121186212380714) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 864785696924467228) (lf 14295408773) (lf 14295408773)) (node (lf 4899528773) (lf 8265123246295321624660) (lf 4899528773) (lf 4899528773)) (node (lf 1044961022799544484) (lf 972852292208869384) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227975)) (node (node (lf 1335331) (lf 116560447045672) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 1071957876316946452) (lf 16175177957) (lf 16175177957)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 117659959091286) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 8634103141776224976940) (lf 16040468655) (lf 16040468655)) (node (lf 15101272279) (lf 1130511270018580522) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186392) (lf 127555697704992) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1302663) (lf 1026938372113596502) (lf 1302663) (lf 1302663)) (node (lf 499741) (lf 1008923977160851542) (lf 499741) (lf 499741)) (node (lf 1008928926708973726) (lf 6272586614173472079880) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293463) (lf 1044942878038360132) (lf 3293463) (lf 3293463))) (node (node (lf 14563860617) (lf 1053942378832674844) (lf 14563860617) (lf 14563860617)) (node (lf 128107668906181) (lf 8412697199984778100822) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454227497) (lf 828747003226963980) (lf 62129454227497) (lf 62129454227497)) (lf 3391829)) (node (node (lf 10773096719422698307588) (lf 1080973869248479272) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839151171) (lf 1130494775867523092) (lf 5839151171) (lf 5839151171)) (node (lf 16175194287) (lf 792716002487304214) (lf 16175194287) (lf 16175194287)) (lf 12886007819))) (node (node (node (lf 73735) (lf 116561118584916) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 963880283634581576) (lf 132504104607889) (lf 132504104607889)) (node (lf 51133398212635) (lf 138004280049768) (lf 51133398212635) (lf 51133398212635)) (node (lf 1941725) (lf 828759099465662500) (lf 1941725) (lf 1941725))) (node (node (lf 401425) (lf 1026943869403299936) (lf 401425) (lf 401425)) (node (lf 14161633475) (lf 1080992566315188330) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942040) (lf 1044909887320227848) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 1044953867785797702) (lf 3195173) (lf 3195173))) (node (node (lf 10404368996933625331722) (lf 8043735265026314502172) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15772278987) (lf 9150593986731289870426) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 7453250294686092181516) (lf 136904835899593) (lf 136904835899593)) (lf 3318163)) (node (node (lf 161630826807302) (lf 1026943867054456872) (lf 161630826807302) (lf 161630826807302)) (node (lf 102762974726248130400632900) (lf 1130525562327777302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 8781623039076013375510) (lf 141303419314353) (lf 141303419314353)) (lf 1116978478555529244)))) (node (node (node (node (lf 155655) (lf 131950724382760) (lf 155655) (lf 155655)) (node (lf 129204361732267) (lf 963875884916981804) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151174) (lf 138000520839200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 7969786158045244817434) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 963880280480464968) (lf 614411) (lf 614411)) (node (lf 12349489300) (lf 1053962171786805338) (lf 12349489300) (lf 12349489300)) (node (lf 6241869853) (lf 7231754255613330292744) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 1071957877524906022) (lf 3326211) (lf 3326211))) (node (node (lf 1243039678052057092) (lf 1117024657037197323) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 15369674949) (lf 8634103157169387765832) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304280644) (lf 101164197134344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035)) (node (node (lf 86321998758028) (lf 8634103132980131954716) (lf 86321998758028) (lf 86321998758028)) (node (lf 647243) (lf 1130484879457419272) (lf 647243) (lf 647243)) (node (lf 9224435015574619766954) (lf 972858889278324756) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457393))) (node (node (node (lf 1204363) (lf 1053936877918584843) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 1130534359360454692) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023607) (lf 101166075904032) (lf 2023607) (lf 2023607))) (node (node (lf 11610988677) (lf 1026937269984591883) (lf 11610988677) (lf 11610988677)) (node (lf 16711622839) (lf 1008916280579457096) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 675614713043927048) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 999900284157935664) (lf 3211535) (lf 3211535))) (node (node (lf 1252047976952643590) (lf 8264916049926136627228) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5973286983) (lf 9150566961834990714964) (lf 5973286983) (lf 5973286983)) (node (lf 16577847529) (lf 8191264170624869285896) (lf 16577847529) (lf 16577847529)) (lf 3490121)) (node (node (lf 11208532131) (lf 125356540198952) (lf 11208532131) (lf 11208532131)) (node (lf 6510157841) (lf 1130534357481406472) (lf 6510157841) (lf 6510157841)) (node (lf 15906676909) (lf 999880487445512212) (lf 15906676909) (lf 15906676909)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 123157517262944) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 1130525563669954602) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058409375531192) (lf 122052099489824) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695903) (lf 1008926172358901850) (lf 1695903) (lf 1695903)) (node (lf 140750441873584) (lf 1117010368217940054) (lf 140750441873584) (lf 140750441873584)) (node (lf 1843297) (lf 7969687068957837836296) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 130854232637510) (lf 3375389) (lf 3375389))) (node (node (lf 14564139157) (lf 963875883843239964) (lf 14564139157) (lf 14564139157)) (node (lf 127557845983428) (lf 8412724221582542372950) (lf 127557845983428) (lf 127557845983428)) (node (lf 66528037642313) (lf 8191048000041778364428) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 125905692565667) (lf 1008922871206674472) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916739) (lf 1130522263658627092) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 101165136658454) (lf 1974385) (lf 1974385)) (lf 85770966990876))) (node (node (node (lf 1122439) (lf 119859653468250) (lf 1122439) (lf 1122439)) (node (lf 8855301943827497320592) (lf 1053952276182155336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287955625001034) (lf 138003608223814) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 909407) (lf 999900283352629284) (lf 909407) (lf 909407))) (node (node (lf 96766755176584) (lf 1117015861950873696) (lf 96766755176584) (lf 96766755176584)) (node (lf 55531042054213) (lf 8043735289215570313288) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 8191093033839028895752) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 1071984262045827142) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 8855392004271011168284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 972878683977744396) (lf 61030211084363) (lf 61030211084363)) (lf 3490145)) (node (node (lf 26940786663461) (lf 1080989262411497512) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400518164) (lf 1130493676758532122) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837104) (lf 101165404782618) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 94567328481320)))) (node (node (node (node (lf 548883) (lf 100067101990956) (lf 548883) (lf 548883)) (node (lf 1053937981860438154) (lf 1053947877464555564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122610110881943) (lf 138003205521440) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 972878684917268506) (lf 1728691) (lf 1728691))) (node (node (lf 1663115) (lf 1008916277022687304) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1053965470321688672) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 5534689829625983565832) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8560262118987189125158) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 954848888546983964) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 9150639012831959007304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304034852) (lf 1044936277747367944) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3547567)) (node (node (lf 120956816359564) (lf 9150666010240467468316) (lf 120956816359564) (lf 120956816359564)) (node (lf 5302214727) (lf 137997836353544) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 747678906701889556) (lf 7315742765) (lf 7315742765)) (lf 3375481))) (node (node (node (lf 1597587) (lf 1116987273641295883) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 1130511269750145062) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 96761721258016) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 1117009264881107028) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 1117002671636545608) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756520526) (lf 6493929528659879837704) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326223) (lf 999895880608301104) (lf 3326223) (lf 3326223))) (node (node (lf 12282224791) (lf 9150359765465805717532) (lf 12282224791) (lf 12282224791)) (node (lf 57729259986953) (lf 9150593983432754987092) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787955366) (lf 8781623031379431981064) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3293515)) (node (node (lf 11476983971) (lf 116561118134312) (lf 11476983971) (lf 11476983971)) (node (lf 1513271052682723344) (lf 1130493675819008012) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 62129856929871) (lf 792716001010778134) (lf 62129856929871) (lf 62129856929871)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 131953610063883) (lf 13221568645) (lf 13221568645)) (node (lf 62125695639569) (lf 117660630564950) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885013) (lf 138000521019440) (lf 16711885013) (lf 16711885013)) (node (lf 892989) (lf 1044953867785797664) (lf 892989) (lf 892989))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 1080983770222166106) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 747672307484590088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 1071975470918910040) (lf 3490077) (lf 3490077))) (node (node (lf 118759605059732) (lf 1053947876390813724) (lf 118759605059732) (lf 118759605059732)) (node (lf 1663051) (lf 8634103164865969160278) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 972854491231813644) (lf 16175145189) (lf 16175145189)) (lf 3277145)) (node (node (lf 125905692565637) (lf 1008923970718318632) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 137998775877654) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 972859988790263830) (lf 7584194665) (lf 7584194665)) (lf 105563585478667))) (node (node (node (lf 9740061023700435124228) (lf 125357211287563) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 417827) (lf 981901279213862996) (lf 417827) (lf 417827)) (node (lf 12765570287405265141786) (lf 1130531063375659082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 972867685371658276) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 1053967666459263076) (lf 1812127763) (lf 1812127763)) (node (lf 13490495683) (lf 9150539933640156676168) (lf 13490495683) (lf 13490495683)) (node (lf 1876195) (lf 7969741112153366380552) (lf 1876195) (lf 1876195)) (node (lf 3424553) (lf 8560289168072744091736) (lf 3424553) (lf 3424553))) (node (node (lf 981871590588432522) (lf 8412679153700431380508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713357) (lf 9150612004428334268512) (lf 13624713357) (lf 13624713357)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459)) (lf 3424613)) (node (node (lf 57727649128487) (lf 105565331488812) (lf 57727649128487) (lf 57727649128487)) (node (lf 990910679573217476) (lf 1130500273828397082) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958515) (lf 7969732114849716273178) (lf 958515) (lf 958515)) (lf 12886040616)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 8855337969871575646252) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958549) (lf 882790194058133530) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 1117002668079775816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 1080989267109216356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 828743704423596040) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1044936280029069354) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 1026906483658653724) (lf 14295408773) (lf 14295408773)) (node (lf 12027664485213765386246) (lf 8412679184486756958292) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307766132901) (lf 8191237149027105013768) (lf 130307766132901) (lf 130307766132901)) (lf 3260741)) (node (node (lf 53328528777233) (lf 1026915279751708712) (lf 53328528777233) (lf 53328528777233)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 828759098391920660) (lf 16175177963) (lf 16175177963)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 12886392971) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441764553) (lf 1130531060959739942) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775325369) (lf 1071953475719790624) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 1008923973335646294) (lf 1695889) (lf 1695889)) (node (lf 417819) (lf 1026937276158738516) (lf 417819) (lf 417819)) (node (lf 123710025162959) (lf 7969669054559328321544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 8560262124484747264048) (lf 3162391) (lf 3162391))) (node (node (lf 10134659209) (lf 963870386285101084) (lf 10134659209) (lf 10134659209)) (node (lf 7047159881) (lf 8855491114249139077204) (lf 7047159881) (lf 7047159881)) (node (lf 135255903977638) (lf 666609715362562060) (lf 135255903977638) (lf 135255903977638)) (lf 3260753)) (node (node (lf 15235113123) (lf 125357211287592) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 137998105100300) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 738672806958759958) (lf 16175194347) (lf 16175194347)) (lf 85770966892555))) (node (node (node (lf 11074183301) (lf 109964048269323) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862660448272) (lf 128655746842730) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16711885001) (lf 1130534360165761072) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 828753601907441700) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 1080983766665396314) (lf 3288473609) (lf 3288473609)) (node (lf 5033746499) (lf 1117015865776078944) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 74771488571400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 1044942872669372484) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 8043681221830785957916) (lf 1269787) (lf 1269787)) (node (lf 12175328513094792527882) (lf 9150666042126304673878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175145161) (lf 828753600296828940) (lf 16175145161) (lf 16175145161)) (lf 3473755)) (node (node (lf 1324080283297005574) (lf 1008926169741606952) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 7969903249436533407766) (lf 141303419363561) (lf 141303419363561)) (lf 981870490002604060))) (node (node (node (lf 9740205152083120300038) (lf 131954281341040) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466515) (lf 1117009268035223636) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675210) (lf 5460866824533992112136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1157561459784024256) (lf 792724798580326438) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14161191059) (lf 1117018059967332363) (lf 14161191059) (lf 14161191059)) (node (lf 15369543875) (lf 8634040106774604464200) (lf 15369543875) (lf 15369543875)) (node (lf 1925347) (lf 7453250292487068925960) (lf 1925347) (lf 1925347)) (lf 3375405)) (node (node (lf 15944730714125) (lf 8412697168098940895260) (lf 15944730714125) (lf 15944730714125)) (node (lf 15906414733) (lf 8855491123045232099428) (lf 15906414733) (lf 15906414733)) (node (lf 13355938164705535279146) (lf 8781650055176219508748) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359083)) (node (node (lf 57727649128457) (lf 981884785868357676) (lf 57727649128457) (lf 57727649128457)) (node (lf 990910679573102740) (lf 137999044624410) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811059) (lf 6494019610548032061466) (lf 811059) (lf 811059)) (lf 119856096297000))))) (node (node (node (node (node (lf 155653) (lf 128649974317067) (lf 155653) (lf 155653)) (node (lf 7181017131) (lf 1116992774689718316) (lf 7181017131) (lf 7181017131)) (node (lf 47834326425623) (lf 137999715434528) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 8560054946807259938842) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 136352327729163) (lf 106507) (lf 106507)) (node (lf 12013838485) (lf 1117010367546851414) (lf 12013838485) (lf 12013838485)) (node (lf 1810525) (lf 6124949611188743929864) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 972878685722574886) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 1117021358502264843) (lf 1220629) (lf 1220629)) (node (lf 125908377215173) (lf 8412724213885960978504) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 85837127663780156267462668) (lf 8634085118581622439964) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1062970471896088716) (lf 137999045009434) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224444023324234498250) (lf 8781343814799604269076) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3309935))) (node (node (node (lf 1204359) (lf 1026915279751708679) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 8412670155297269645356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53332287348821) (lf 1130514568150859812) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 8191327230915257237530) (lf 16712130775) (lf 16712130775))) (node (node (lf 11611021453) (lf 1008922873824018516) (lf 11611021453) (lf 11611021453)) (node (lf 16711622839) (lf 954873085050912840) (lf 16711622839) (lf 16711622839)) (node (lf 1810589) (lf 8191020976244990836744) (lf 1810589) (lf 1810589)) (node (lf 3260685) (lf 8781623050071129653290) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 48933166964805) (lf 8412697198885266473044) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062975421309026468) (lf 999873890375745544) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 2617548835) (lf 117659958689832) (lf 2617548835) (lf 2617548835)) (node (lf 6510207049) (lf 1130522262853320712) (lf 6510207049) (lf 6510207049)) (node (lf 1974509) (lf 882786895523250196) (lf 1974509) (lf 1974509)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 117659959124054) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 8855464070661142249516) (lf 11745452199) (lf 11745452199)) (node (lf 14564384969) (lf 138000118366250) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315186360) (lf 130854232637472) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433735) (lf 1080981565829988363) (lf 1433735) (lf 1433735)) (node (lf 4094009373) (lf 1026938375670366294) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708908190) (lf 7231817306008113594376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 118759604551750) (lf 3326231) (lf 3326231))) (node (node (lf 14564139159) (lf 1080963976596946972) (lf 14564139159) (lf 14564139159)) (node (lf 119310502109321) (lf 8634058128869695373398) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 693631313126834188) (lf 66527500738633) (lf 66527500738633)) (lf 3424597)) (node (node (lf 88255274378863047984037892) (lf 1117002666804314152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839151123) (lf 1130496974890811412) (lf 5839151123) (lf 5839151123)) (node (lf 16040943823) (lf 8191147084731138834454) (lf 16040943823) (lf 16040943823)) (lf 117656804573195))) (node (node (node (lf 188423) (lf 117660629778443) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 981894682144096328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 1130534361507938372) (lf 52232909905995) (lf 52232909905995)) (node (lf 140754267504860) (lf 792723699068698660) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 9731940489) (lf 1026943867054456843) (lf 9731940489) (lf 9731940489)) (node (lf 15235375299) (lf 1117021363334217834) (lf 15235375299) (lf 15235375299)) (node (lf 140752589668572) (lf 828752500516749320) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 1071975465952673862) (lf 3227941) (lf 3227941))) (node (node (lf 87421711769747) (lf 8265096193911231774748) (lf 87421711769747) (lf 87421711769747)) (node (lf 14698504387) (lf 8634103167064992415834) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803273) (lf 7969759128750899150860) (lf 136905372803273) (lf 136905372803273)) (lf 3342687)) (node (node (lf 12282290339) (lf 1080987063388209192) (lf 12282290339) (lf 12282290339)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 8781650060673777647638) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1116978477548142603)))) (node (node (node (node (lf 155659) (lf 136348502523944) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 981890283426496556) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151126) (lf 16845832224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 8191147086930162090010) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 981894679258415176) (lf 1155211) (lf 1155211)) (node (lf 101167016476820) (lf 1080983769551077466) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510321749) (lf 630578719320277000) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 882796791127900198) (lf 3350935) (lf 3350935))) (node (node (lf 1220755) (lf 1117024658312331376) (lf 1220755) (lf 1220755)) (node (lf 14295801989) (lf 8855464086054305038408) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304280612) (lf 909828288926007304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391803)) (node (node (lf 120956816408724) (lf 8855464061865049227292) (lf 120956816408724) (lf 120956816408724)) (node (lf 647239) (lf 675614718748180488) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 738671707447132180) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1335435) (lf 1053936880133685292) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8265105209906579554348) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1130496976098770982) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 101166210138144) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611119757) (lf 1053958870366240852) (lf 11611119757) (lf 11611119757)) (node (lf 1581241) (lf 1026930679088971848) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 6051207670890045292552) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 1044936280431722544) (lf 3244303) (lf 3244303))) (node (node (lf 152837887811590) (lf 8412490002516081475612) (lf 152837887811590) (lf 152837887811590)) (node (lf 7047028807) (lf 8412724220483030745172) (lf 7047028807) (lf 7047028807)) (node (lf 16040927399) (lf 8560199052099731406856) (lf 16040927399) (lf 16040927399)) (lf 3162443)) (node (node (lf 11476967587) (lf 131953610063912) (lf 11476967587) (lf 11476967587)) (node (lf 7583899665) (lf 1130485979237498892) (lf 7583899665) (lf 7583899665)) (node (lf 1941677) (lf 1044916484390305812) (lf 1941677) (lf 1941677)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 125356540198923) (lf 9463472261) (lf 9463472261)) (node (lf 26941055115281) (lf 9150666019036560490540) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101272277) (lf 1130531061228175402) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 127550328717344) (lf 2056427) (lf 2056427))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 17181450424) (lf 1008926176184107098) (lf 17181450424) (lf 17181450424)) (node (lf 53332690051161) (lf 8191047997842755108872) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391773) (lf 999910180299456586) (lf 3391773) (lf 3391773))) (node (node (lf 14564139145) (lf 981890282352754716) (lf 14564139145) (lf 14564139145)) (node (lf 118760746287240) (lf 8634085150467459645526) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642281) (lf 8781343810401557757964) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 15369281699) (lf 1026937269984591912) (lf 15369281699) (lf 15369281699)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 1044936278686892054) (lf 7584211053) (lf 7584211053)) (lf 85771235426332))) (node (node (node (lf 1237127) (lf 123158188318816) (lf 1237127) (lf 1237127)) (node (lf 1080969475564880016) (lf 1080973873946427464) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287955625000986) (lf 138004682096710) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 1044936279626416164) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 1204243) (lf 1204243)) (node (lf 55531042021381) (lf 8265096218100487585864) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 8191327257303536304202) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8634058124478159274122) (lf 9150666044325327929434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084331) (lf 999900281742016524) (lf 61030211084331) (lf 61030211084331)) (lf 3514795)) (node (node (lf 22542605918217) (lf 1117018059967332392) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530437) (lf 1130494776270176282) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731804336) (lf 84667093221402) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 12214919208)))) (node (node (node (node (lf 548899) (lf 105564659351563) (lf 548899) (lf 548899)) (node (lf 1053936882281627786) (lf 1080969475228827692) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 122609976631447) (lf 138003608223776) (lf 122609976631447) (lf 122609976631447)) (node (lf 1126035161941164210) (lf 999900282681540634) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1155085) (lf 1053952273028038728) (lf 1155085) (lf 1155085)) (node (lf 828762948696850582) (lf 1080987068085960800) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853205) (lf 666607513789169672) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 828759099868315690) (lf 3211529) (lf 3211529))) (node (node (lf 1286293) (lf 963856087935942684) (lf 1286293) (lf 1286293)) (node (lf 47834058006599) (lf 9150666034429723279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425509) (lf 882780298453483528) (lf 128108474425509) (lf 128108474425509)) (lf 3178821)) (node (node (lf 10671579287) (lf 105564659351592) (lf 10671579287) (lf 10671579287)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 6494019607249497178132) (lf 7584194661) (lf 7584194661)) (lf 3408249))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 137999849930790) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 972874282441244704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 1117009263874179083) (lf 1187975) (lf 1187975)) (node (lf 499755) (lf 963886881375436884) (lf 499755) (lf 499755)) (node (lf 123710025195735) (lf 828744803935240200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 1044931877553094704) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 105565331357724) (lf 14429905047) (lf 14429905047)) (node (lf 7047028805) (lf 8634103163766457532500) (lf 7047028805) (lf 7047028805)) (node (lf 130857454813350) (lf 8560289124092278980616) (lf 130857454813350) (lf 130857454813350)) (lf 3178833)) (node (node (lf 12013854883) (lf 117660629778472) (lf 12013854883) (lf 12013854883)) (node (lf 1513271053890732048) (lf 1130494775330652172) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7584211023) (lf 82468069965846) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 131953610285168) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227708629008) (lf 119859653820506) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136904298930377) (lf 1130514568956166192) (lf 136904298930377) (lf 136904298930377)) (node (lf 761917) (lf 1071975465952673824) (lf 761917) (lf 761917))) (node (node (lf 2214731789) (lf 1026940571136852058) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 1117012567241195610) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 792708304429383688) (lf 6510338081) (lf 6510338081)) (node (lf 3522845) (lf 1071978769453793374) (lf 3522845) (lf 3522845))) (node (node (lf 972878684649324680) (lf 1080969474155085852) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 58829979639883) (lf 8855464093750886432854) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 1071933684510359564) (lf 16712016101) (lf 16712016101)) (lf 3359067)) (node (node (lf 15369281669) (lf 1026938369496236072) (lf 15369281669) (lf 15369281669)) (node (lf 14698569923) (lf 1130493676490096662) (lf 14698569923) (lf 14698569923)) (node (lf 7584194609) (lf 999881586957139990) (lf 7584194609) (lf 7584194609)) (lf 900805696709787676))) (node (node (node (lf 9740205138888510980100) (lf 125357211607140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 417811) (lf 1008922876978135124) (lf 417811) (lf 417811)) (node (lf 122610245066907) (lf 1130534361910591562) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952545) (lf 1044925280483328036) (lf 17248952545) (lf 17248952545))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853827) (lf 8043744296414825070664) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 8191102041038283653128) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 8781650096957661364312) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 8634040082585348653084) (lf 1286173) (lf 1286173)) (node (lf 14832722061) (lf 8855491120846208843872) (lf 14832722061) (lf 14832722061)) (node (lf 58830516477995) (lf 8191327223218675843084) (lf 58830516477995) (lf 58830516477995)) (lf 3457381)) (node (node (lf 57727112241161) (lf 900819992575541292) (lf 57727112241161) (lf 57727112241161)) (node (lf 990910679573217428) (lf 101165405478938) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974947) (lf 6272640667264605274138) (lf 974947) (lf 974947)) (lf 109960223064104)))) (node (node (node (node (lf 1204357) (lf 963864884028997643) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 9150485875051465343020) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270019068054) (lf 1130496975964553252) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 991351) (lf 909811792090808346) (lf 991351) (lf 991351))) (node (node (lf 9887580933094851559428) (lf 963886874261880839) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1107986675685179542) (lf 1117018064128245860) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843421) (lf 7231790284410349322248) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 972870983906541610) (lf 3326217) (lf 3326217))) (node (node (lf 1745045) (lf 1080949679992406044) (lf 1745045) (lf 1745045)) (node (lf 12027664488512367419398) (lf 8634040113371674230868) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 128108474179749) (lf 8560172030501967134728) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 158331889221648) (lf 1080958476085461032) (lf 158331889221648) (lf 158331889221648)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 8560081965106489327636) (lf 15906726117) (lf 15906726117)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 109963377696840) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564384981) (lf 1130534359494672422) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185305) (lf 12348604448) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302667) (lf 1008923970718318603) (lf 1302667) (lf 1302667)) (node (lf 352283) (lf 1053958873923010644) (lf 352283) (lf 352283)) (node (lf 123710025162911) (lf 8191029983444245594120) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 8781623053369664536624) (lf 3211543) (lf 3211543))) (node (node (lf 12416376981) (lf 981884784794615836) (lf 12416376981) (lf 12416376981)) (node (lf 5973286921) (lf 9150639019429028773972) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 7969660049559096819724) (lf 1908841) (lf 1908841)) (lf 3293521)) (node (node (lf 8338730055520019054755) (lf 131954281152552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 828753600967917590) (lf 132507192090831) (lf 132507192090831)) (lf 9060024331))) (node (node (node (lf 13221666949) (lf 109964048818248) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607919) (lf 131954281726064) (lf 132504104607919) (lf 132504104607919)) (node (lf 9150593986187843240136) (lf 138002266783818) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056413) (lf 747687702794911780) (lf 2056413) (lf 2056413))) (node (node (lf 139273) (lf 1117012562409111563) (lf 139273) (lf 139273)) (node (lf 13624713411) (lf 1053967670016032868) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 909801896485847048) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 972888576092618822) (lf 3277089) (lf 3277089))) (node (node (lf 1946378259) (lf 8265042150715703230492) (lf 1946378259) (lf 1946378259)) (node (lf 12175328519692063694858) (lf 8412724223781565628506) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712016073) (lf 747674508655378444) (lf 16712016073) (lf 16712016073)) (lf 3490139)) (node (node (lf 1324080283297005574) (lf 1026940568519524392) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 51132995625029) (lf 137998776188950) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074417) (lf 8560199059796312801302) (lf 132507192074417) (lf 132507192074417)) (lf 1008892087498440732))) (node (node (node (lf 9731907717) (lf 131954281152523) (lf 9731907717) (lf 9731907717)) (node (lf 12282388643) (lf 981902378725490774) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675162) (lf 5534653800828964536328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 7969786164642314584102) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 10403111059) (lf 10403111059)) (node (lf 125908377182403) (lf 9150548940839411433544) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 8191120055436793167880) (lf 1859779) (lf 1859779)) (lf 3391789)) (node (node (lf 18143888187405) (lf 8634058096983858167836) (lf 18143888187405) (lf 18143888187405)) (node (lf 129757137682628) (lf 9150639028225121796196) (lf 129757137682628) (lf 129757137682628)) (node (lf 13355929156955920744490) (lf 675621312663830548) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3391851)) (node (node (lf 10920940892388331929636) (lf 1008906383632629804) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 828755800259641370) (lf 679987) (lf 679987)) (lf 123154362794024))))) (node (node (node (node (node (lf 286725) (lf 128652189450280) (lf 286725) (lf 286725)) (node (lf 7181000739) (lf 900825490133680172) (lf 7181000739) (lf 7181000739)) (node (lf 52232641372183) (lf 137999849668640) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 828759098794573850) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 136352327884920) (lf 221195) (lf 221195)) (node (lf 12416491669) (lf 1008926175513018458) (lf 12416491669) (lf 12416491669)) (node (lf 6510321755) (lf 6493884492663606050824) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 999900283486847014) (lf 3293443) (lf 3293443))) (node (node (lf 1243008891726479364) (lf 1117021359777448042) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 117111478853765) (lf 8634085142770878251080) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971973) (lf 8191147077034557440008) (lf 59930430971973) (lf 59930430971973)) (lf 3244337)) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 129757137633420) (lf 138000118751274) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224444023324234498218) (lf 101165002129428) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3342703))) (node (node (node (lf 1335431) (lf 1026915279751708683) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 8634031084182186917932) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106603593) (lf 1130525563267301412) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 8560262112390119358490) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 1008922874092453972) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953526455) (lf 963880284305670216) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 8559955857719852957704) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 101166881488944) (lf 3326221) (lf 3326221))) (node (node (lf 152833659912198) (lf 7895981168451274506268) (lf 152833659912198) (lf 152833659912198)) (node (lf 57729259987013) (lf 8634058127770183745620) (lf 57729259987013) (lf 57729259987013)) (node (lf 1062977070777794724) (lf 1044909887320539144) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293511)) (node (node (lf 2886000675) (lf 119858981978152) (lf 2886000675) (lf 2886000675)) (node (lf 7583948873) (lf 1130525561388253192) (lf 7583948873) (lf 7583948873)) (node (lf 16175177901) (lf 909808493555925012) (lf 16175177901) (lf 16175177901)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 119858982379610) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 1130514568553513002) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315055288) (lf 107756837699616) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695879) (lf 1117010363385823243) (lf 1695879) (lf 1695879)) (node (lf 141300197695665) (lf 1053959973434638422) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 693629114103578632) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 122058139484230) (lf 3195163) (lf 3195163))) (node (node (lf 12416360585) (lf 1116992773615976476) (lf 12416360585) (lf 12416360585)) (node (lf 128106595131529) (lf 8855419057754612645974) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738601) (lf 7453178237092054122508) (lf 66527500738601) (lf 66527500738601)) (lf 3473749)) (node (node (lf 10773348921001831055364) (lf 963886874261880872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430150867) (lf 1130500273425743892) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 8560081966206000955414) (lf 16040943791) (lf 16040943791)) (lf 123154362793995))) (node (node (node (lf 319495) (lf 117660630212694) (lf 319495) (lf 319495)) (node (lf 1080969475564880044) (lf 1008916279908368456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909840411) (lf 138002265882694) (lf 52232909840411) (lf 52232909840411)) (node (lf 974959) (lf 7969786163542802956324) (lf 974959) (lf 974959))) (node (node (lf 11879456909) (lf 1080987064931844192) (lf 11879456909) (lf 11879456909)) (node (lf 1017928978064244931) (lf 1117024661869101168) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140752589668568) (lf 738665110377365512) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 1044957166320730182) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 15772246211) (lf 8855464095949909688410) (lf 15772246211) (lf 15772246211)) (node (lf 1117024664621449416) (lf 8191147079233580695564) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408225)) (node (node (lf 12282355879) (lf 1117015860944044072) (lf 12282355879) (lf 12282355879)) (node (lf 102762974708232082422267924) (lf 1130534358420930582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014896) (lf 8781695096670051434518) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1116978478823964700)))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 1008911881190768684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110882003) (lf 16844898336) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 101165405093914) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 1008916276754251848) (lf 1269899) (lf 1269899)) (node (lf 11946721428) (lf 1117012566570106970) (lf 11946721428) (lf 11946721428)) (node (lf 6510321693) (lf 8190984947447971807240) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 972868784883286054) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 100066027438108) (lf 14295408787) (lf 14295408787)) (node (lf 15369543813) (lf 9150611991234194735176) (lf 15369543813) (lf 15369543813)) (node (lf 107598678058756990325784612) (lf 972878683709308936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522875)) (node (node (lf 120956816408716) (lf 9150611967044938924060) (lf 120956816408716) (lf 120956816408716)) (node (lf 778319) (lf 1130485978969063432) (lf 778319) (lf 778319)) (node (lf 7584194667) (lf 6272640663966070390804) (lf 7584194667) (lf 7584194667)) (lf 3359091))) (node (node (node (lf 1597579) (lf 1080958476085461003) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 8412679162496524402732) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 91264163037216) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1080980467862077524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711688377) (lf 1053952276853243976) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 6124994647185017716744) (lf 6510338127) (lf 6510338127)) (node (lf 3260687) (lf 882802288686039088) (lf 3260687) (lf 3260687))) (node (node (lf 1252047976952643590) (lf 8633850931400998748188) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4899528713) (lf 8634085149367948017748) (lf 4899528713) (lf 4899528713)) (node (lf 16577798311) (lf 8191327221019652587528) (lf 16577798311) (lf 16577798311)) (lf 3195211)) (node (node (lf 12013838499) (lf 136351656640552) (lf 12013838499) (lf 12013838499)) (node (lf 7584096273) (lf 1130488178260787212) (lf 7584096273) (lf 7584096273)) (node (lf 1957999) (lf 7969687076654419230742) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 125356540518500) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 109964049170504) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762026697) (lf 1130534359763107882) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056411) (lf 972888576092618784) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 17181450416) (lf 1026940574693621850) (lf 17181450416) (lf 17181450416)) (node (lf 6510338141) (lf 8559982879317617229832) (lf 6510338141) (lf 6510338141)) (node (lf 3440925) (lf 999917876880851032) (lf 3440925) (lf 3440925))) (node (node (lf 101165137297544) (lf 1008911880117026844) (lf 101165137297544) (lf 101165137297544)) (node (lf 127556839309448) (lf 8855446079352376918102) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129453998121) (lf 101164465258508) (lf 62129453998121) (lf 62129453998121)) (lf 3178841)) (node (node (lf 11611185285) (lf 1080980466318344232) (lf 11611185285) (lf 11611185285)) (node (lf 14698602707) (lf 1130534358286712852) (lf 14698602707) (lf 14698602707)) (node (lf 7584211049) (lf 882787995034877974) (lf 7584211049) (lf 7584211049)) (lf 100066028216348))) (node (node (node (lf 1368199) (lf 123158187999243) (lf 1368199) (lf 1368199)) (node (lf 1080969475564863632) (lf 1117002670965456968) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765570287955624935450) (lf 1130522267282505802) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 882795691616272420) (lf 17249018097) (lf 17249018097))) (node (node (lf 1543675923) (lf 1117015862219309152) (lf 1543675923) (lf 1543675923)) (node (lf 11953868501719538221060) (lf 8412670170690432434248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778806339) (lf 747672309632122888) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 8560262138778398425162) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615114) (lf 8043744272225569259548) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14832722117) (lf 8634103170363527299168) (lf 14832722117) (lf 14832722117)) (node (lf 59930564976683) (lf 882782497476739084) (lf 59930564976683) (lf 59930564976683)) (lf 3375461)) (node (node (lf 57727112241189) (lf 1080992560946429992) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510599237829) (lf 765696606900404250) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011597586608) (lf 972862187813208090) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 12214951976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814492534374444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 1116998272247857196) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568621101266) (lf 138004279394336) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 991349) (lf 1044936278955327514) (lf 991349) (lf 991349))) (node (node (lf 24740957921293) (lf 1053952273296474184) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277862) (lf 1117015865104990304) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810651) (lf 6051198663690790535176) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 101166478835754) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 981870486713860124) (lf 14295474325) (lf 14295474325)) (node (lf 98530627489893313900199942) (lf 8043744303011894837332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469)) (lf 3195205)) (node (node (lf 14966579355) (lf 981879282806915112) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 7969759133148945661972) (lf 7584194605) (lf 7584194605)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 12886392967) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 8634058105779951190060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769417) (lf 1130514568285077542) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988130267224) (lf 999895880608120864) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 499739) (lf 981901279884951636) (lf 499739) (lf 499739)) (node (lf 123710025195727) (lf 7231799291609604079624) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 1071953475719970864) (lf 3227925) (lf 3227925))) (node (node (lf 118209782145171) (lf 900819991501799452) (lf 118209782145171) (lf 118209782145171)) (node (lf 4899512329) (lf 8855464092651374805076) (lf 4899512329) (lf 4899512329)) (node (lf 135255501324454) (lf 8781650052977196253192) (lf 135255501324454) (lf 135255501324454)) (lf 3211601)) (node (node (lf 15235080355) (lf 119859653066792) (lf 15235080355) (lf 15235080355)) (node (lf 12396716473472877395984) (lf 1130496974353940492) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7449960527) (lf 972859988789952534) (lf 7449960527) (lf 7449960527)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 136351656640523) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914660876304) (lf 123158188703840) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272265) (lf 1130522265537675312) (lf 15101272265) (lf 15101272265)) (node (lf 1711431637323710524) (lf 1071984262045827104) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 139277) (lf 1080983766396960858) (lf 139277) (lf 139277)) (node (lf 5033730115) (lf 1026943873228505184) (lf 5033730115) (lf 5033730115)) (node (lf 6510288929) (lf 101164196823048) (lf 6510288929) (lf 6510288929)) (node (lf 3178785) (lf 972885277557702724) (lf 3178785) (lf 3178785))) (node (node (lf 118759605059720) (lf 1116998271174115356) (lf 118759605059720) (lf 118759605059720)) (node (lf 58829979607107) (lf 9150611998930776129622) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638241481) (lf 738667309400621068) (lf 15638241481) (lf 15638241481)) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 1080981565829988392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1130494776001740822) (lf 14698569875) (lf 14698569875)) (node (lf 7584161841) (lf 1044917583901933590) (lf 7584161841) (lf 7584161841)) (lf 954848891969896476))) (node (node (node (lf 79791760605864921497911300) (lf 128655746220043) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499315) (lf 1026937275487649876) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 1130531064717836382) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248952513) (lf 828755801064947750) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403094675) (lf 1080989262411497483) (lf 10403094675) (lf 10403094675)) (node (lf 125907571876035) (lf 8265105225299742343240) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 828755799051681800) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 8781695132953935151192) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8855401011470265925660) (lf 18143888236565) (lf 18143888236565)) (node (lf 15906463885) (lf 9150639026026098540640) (lf 15906463885) (lf 15906463885)) (node (lf 13355938164705535475786) (lf 8560262104693537964044) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506533)) (node (node (lf 26940786647049) (lf 954863188104085548) (lf 26940786647049) (lf 26940786647049)) (node (lf 972894631594852500) (lf 138001058578458) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 116557292929064)))) (node (node (node (node (lf 1335429) (lf 981879282806915083) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 7896161321232462676012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621101206) (lf 1130500274499485732) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8121147479) (lf 972862187813519386) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 963886877550231636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986125593821334) (lf 1080992565644099690) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 666607516339306504) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1044928579018211370) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 1116978477548240924) (lf 10537312389) (lf 10537312389)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1062977070778040516) (lf 8781532959386884407304) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162439)) (node (node (lf 1297089471455658000) (lf 12886392872) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14966972619) (lf 74774642999304) (lf 14966972619) (lf 14966972619)) (node (lf 1941739) (lf 101165002440724) (lf 1941739) (lf 1941739)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 109963377729608) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 8855446056262632734764) (lf 11879702699) (lf 11879702699)) (node (lf 123709622509769) (lf 1130500274902138922) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185273) (lf 118759604551712) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433739) (lf 1008923973604081750) (lf 1433739) (lf 1433739)) (node (lf 1414163271698956314) (lf 1080980471687282772) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1008928926708973774) (lf 8559964864919107715080) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227927) (lf 107764488126532) (lf 3227927) (lf 3227927))) (node (node (lf 14563860629) (lf 1008906382558887964) (lf 14563860629) (lf 14563860629)) (node (lf 7047028745) (lf 9150666041026793046100) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642341) (lf 6125012663782550487052) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 1351717) (lf 136352327729192) (lf 1351717) (lf 1351717)) (node (lf 5704933443) (lf 1130534357749841932) (lf 5704933443) (lf 5704933443)) (node (lf 132507192090799) (lf 747680006213517334) (lf 132507192090799) (lf 132507192090799)) (lf 12214951943))) (node (node (node (lf 13221798021) (lf 116561118134279) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 136352328237176) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 118759604789336) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 7969741127546529169444) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 14161584323) (lf 1080989267780304996) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942040) (lf 972852292208558088) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326241) (lf 1071967769371164742) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 8633977032190565351452) (lf 50029725442067) (lf 50029725442067)) (node (lf 13893198019) (lf 8634085152666482901082) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803301) (lf 6494019602851450667020) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 1324080283297005574) (lf 1080983764853276712) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 51133264076869) (lf 1130514567211335702) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363505) (lf 8191327228716233981974) (lf 141303419363505) (lf 141303419363505)) (lf 1053928084040663068))) (node (node (node (lf 13490069641) (lf 131954281373808) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 1008923976489762902) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 5682227753418909384712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1080992562489983082) (lf 14161207443) (lf 14161207443)) (node (lf 14295834821) (lf 8265123239698251857992) (lf 14295834821) (lf 14295834821)) (node (lf 1859747) (lf 828759097586614280) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 33537319477269) (lf 8855419025868775440412) (lf 33537319477269) (lf 33537319477269)) (node (lf 120959836651660) (lf 9150666049822886068324) (lf 120959836651660) (lf 120959836651660)) (node (lf 130307900137643) (lf 7969669061156398088212) (lf 130307900137643) (lf 130307900137643)) (lf 3441003)) (node (node (lf 10920940888539839889416) (lf 1026920782142144556) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 13651122103079349665842) (lf 7453250302382673575962) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125353386082344))))) (node (node (node (node (node (lf 548869) (lf 131950455947304) (lf 548869) (lf 548869)) (node (lf 10994736873683535806474) (lf 954868685662224428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 65427317907479) (lf 138000118136864) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056419) (lf 792718201510559770) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 12349489316) (lf 1026940574022533210) (lf 12349489316) (lf 12349489316)) (node (lf 6241869909) (lf 828739306377019400) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 1117024658043895920) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907571875973) (lf 9150593976835685220424) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 81368558338068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241))) (node (node (node (lf 1597575) (lf 1026915282369413164) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 8855392013067104190508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882133) (lf 1130531060825522212) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 8781650062872800903194) (lf 2023639) (lf 2023639))) (node (node (lf 10537246853) (lf 1026937269984591879) (lf 10537246853) (lf 10537246853)) (node (lf 136902151184567) (lf 981894682815184968) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 5682272789415183171592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 972878686393663536) (lf 3162383) (lf 3162383))) (node (node (lf 1252047976952643590) (lf 8043555121041219354652) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 40136939708425) (lf 8855419056655101018196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638225063) (lf 7969903241739952013320) (lf 15638225063) (lf 15638225063)) (lf 3342663)) (node (node (lf 6644097059) (lf 123157516910632) (lf 6644097059) (lf 6644097059)) (node (lf 7584096329) (lf 1130531058946473992) (lf 7584096329) (lf 7584096329)) (node (lf 1941733) (lf 972858889278636052) (lf 1941733) (lf 1941733)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 123157517230176) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 8855491092258906521644) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 1130522265135022122) (lf 123709622493385) (lf 123709622493385)) (node (lf 1121531562716496056) (lf 118753161953312) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1433759) (lf 1008926169741606919) (lf 1433759) (lf 1433759)) (node (lf 12953518256) (lf 1080981571198910550) (lf 12953518256) (lf 12953518256)) (node (lf 1004422578034032798) (lf 7453178234893030866952) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 127555697705030) (lf 3244315) (lf 3244315))) (node (node (lf 14563844233) (lf 954868684588482588) (lf 14563844233) (lf 14563844233)) (node (lf 128107668906121) (lf 9150566962934502342742) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139051561) (lf 7969687071156861091852) (lf 57731139051561) (lf 57731139051561)) (lf 3490133)) (node (node (lf 11611185315) (lf 981901273039798312) (lf 11611185315) (lf 11611185315)) (node (lf 14698586323) (lf 1130514567077117972) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913600174) (lf 8781442895090918227990) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 131950455947275))) (node (node (node (lf 581639) (lf 119859653066763) (lf 581639) (lf 581639)) (node (lf 1080961229026328720) (lf 1026930678417883208) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 50033349713947) (lf 138003205521478) (lf 50033349713947) (lf 50033349713947)) (node (lf 974943) (lf 101166076182564) (lf 974943) (lf 974943))) (node (node (lf 11879456905) (lf 1080987063388209163) (lf 11879456905) (lf 11879456905)) (node (lf 1613893) (lf 7896161336625625464904) (lf 1613893) (lf 1613893)) (node (lf 140752589652184) (lf 7969732104954111623176) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211559) (lf 1071978764487606342) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820755) (lf 8634031075386093895708) (lf 120407194820755) (lf 120407194820755)) (node (lf 15772377291) (lf 9150612001129799385178) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 909828289194442764) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 819750800901554310) (lf 1053967664244621352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726246480931749908) (lf 137999044313114) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 765696601867157530) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 94567060045864)))) (node (node (node (node (lf 286739) (lf 100067101212683) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 1026926279700283436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653084887) (lf 138002265882656) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 909828290133966874) (lf 1859763) (lf 1859763))) (node (node (lf 1400971) (lf 1008916274136809483) (lf 1400971) (lf 1400971)) (node (lf 12349374612) (lf 1026943872557416544) (lf 12349374612) (lf 12349374612)) (node (lf 6241820701) (lf 8559919828922833928200) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1044926379994955814) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 105563585576988) (lf 10537312403) (lf 10537312403)) (node (lf 125908377182341) (lf 8855491107652069310536) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 9150638988642703196188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 909391) (lf 1130488177992351752) (lf 909391) (lf 909391)) (node (lf 7315742821) (lf 828753600833699860) (lf 7315742821) (lf 7315742821)) (lf 3252619))) (node (node (node (lf 1335443) (lf 1080958477897957420) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 8855401020266358947884) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 138001058676774) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 101166881308704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1216014781417340934) (lf 1080980466318344203) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 2039993) (lf 1080973874617516104) (lf 2039993) (lf 2039993)) (node (lf 6376087639) (lf 6272568599774962565128) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 972874282441424944) (lf 3293455) (lf 3293455))) (node (node (lf 12282159251) (lf 8855211860285916020764) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964745) (lf 8855446078252865290324) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255904026850) (lf 8560262102494514708488) (lf 135255904026850) (lf 135255904026850)) (lf 3244363)) (node (node (lf 15235063971) (lf 109964048269352) (lf 15235063971) (lf 15235063971)) (node (lf 1513262256589701136) (lf 137998104789004) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7584211051) (lf 8781343815899115896854) (lf 7584211051) (lf 7584211051)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 128655075401834) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672337) (lf 116561118937172) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564368585) (lf 138001058758704) (lf 14564368585) (lf 14564368585)) (node (lf 893021) (lf 999917870841004064) (lf 893021) (lf 893021))) (node (node (lf 1187857) (lf 1026940568519524359) (lf 1187857) (lf 1187857)) (node (lf 140750441873584) (lf 1053962172457893978) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510338137) (lf 738665108095631368) (lf 6510338137) (lf 6510338137)) (node (lf 3473693) (lf 1044953873154637912) (lf 3473693) (lf 3473693))) (node (node (lf 118757323341960) (lf 1026926278626541596) (lf 118757323341960) (lf 118757323341960)) (node (lf 127557845983368) (lf 9150593984532266614870) (lf 127557845983368) (lf 127557845983368)) (node (lf 66527500509225) (lf 76970511826956) (lf 66527500509225) (lf 66527500509225)) (lf 3227993)) (node (node (lf 15369347237) (lf 1117009263874179112) (lf 15369347237) (lf 15369347237)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 7584210993) (lf 8781532967083465801750) (lf 7584210993) (lf 7584210993)) (lf 100066028249116))) (node (node (node (lf 1122313) (lf 125357211287559) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 963886880704348244) (lf 1466419) (lf 1466419)) (node (lf 12765561280206010400794) (lf 1130525565817438282) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 909817289648947236) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 1812111379) (lf 1812111379)) (node (lf 11953940559313576148996) (lf 8634031099575349706824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778806307) (lf 7453232278088559411208) (lf 6778806307) (lf 6778806307)) (node (lf 3326247) (lf 8781623067663315697738) (lf 3326247) (lf 3326247))) (node (node (lf 981870491076804746) (lf 8265105201110486532124) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15906463941) (lf 8855464099248444571744) (lf 15906463941) (lf 15906463941)) (node (lf 61030076801099) (lf 999876089399001100) (lf 61030076801099) (lf 61030076801099)) (lf 3391845)) (node (node (lf 26940786663433) (lf 1117024657037197352) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 1130496975293464602) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 1071941381091754010) (lf 958563) (lf 958563)) (lf 12885229579)))) (node (node (node (node (lf 1106053) (lf 900814492802809900) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 8633977040986658373676) (lf 1417261) (lf 1417261)) (node (lf 999917878962176150) (lf 138004682096672) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 958565) (lf 1071957876719599642) (lf 958565) (lf 958565))) (node (node (lf 24740957888517) (lf 1080973871060746312) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107986675685277846) (lf 1053967669344944228) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832853149) (lf 6124985639985762959368) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 999900283755282474) (lf 3260681) (lf 3260681))) (node (node (lf 1220741) (lf 1008892084880736284) (lf 1220741) (lf 1220741)) (node (lf 12027628456416746422278) (lf 8265105231896812109908) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132933) (lf 7969876220142187741192) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 14966579351) (lf 1008900880973791272) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 1130496974085505032) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 8560054943508725055508) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 872488965) (lf 12886392843) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 8855419034664868462636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691900407449987498056) (lf 1130525563401519142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956299961) (lf 1044931877552914464) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 417835) (lf 1008922877649223764) (lf 417835) (lf 417835)) (node (lf 123710025195679) (lf 675614715594063880) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 8191327243009885143088) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 954863187030343708) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255904026790) (lf 828743704692031500) (lf 135255904026790) (lf 135255904026790)) (lf 3244369)) (node (node (lf 12013887651) (lf 123158187999272) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 1648379043718709326) (lf 1044917583901622294) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 136351656796280) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660481040) (lf 125357211959396) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16711950553) (lf 1130525564072607792) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 6272640672762163413028) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 1080983764853276683) (lf 2214731785) (lf 2214731785)) (node (lf 6644342851) (lf 1053965470992777312) (lf 6644342851) (lf 6644342851)) (node (lf 12986944728738600517664) (lf 882780298318970888) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 999906875724578884) (lf 3211553) (lf 3211553))) (node (node (lf 118759605043336) (lf 7822320292945868685340) (lf 118759605043336) (lf 118759605043336)) (node (lf 12175256455500754599946) (lf 9150639020528540401750) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712081641) (lf 6272640659568023879692) (lf 16712081641) (lf 16712081641)) (lf 3440987)) (node (node (lf 1368103) (lf 1117010363385823272) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 1130496975025029142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992432) (lf 1071939182068809750) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963856091224653852))) (node (node (node (lf 9740205152082650513412) (lf 128655746490474) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466531) (lf 1080980471016194132) (lf 1466531) (lf 1466531)) (node (lf 120410684874907) (lf 1130534363252768862) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 828759099599880230) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 12013707411) (lf 12013707411)) (node (lf 14295802051) (lf 8412679177889687191624) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 765686708141637640) (lf 15369789603) (lf 15369789603)) (lf 3326251)) (node (node (lf 18143888236557) (lf 8265123215508996046876) (lf 18143888236557) (lf 18143888236557)) (node (lf 14832672909) (lf 9150666047623862812768) (lf 14832672909) (lf 14832672909)) (node (lf 13355938164705535475754) (lf 8781623033578455236620) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539301)) (node (node (lf 57727112224777) (lf 963870387358842924) (lf 57727112224777) (lf 57727112224777)) (node (lf 990909030104334484) (lf 1130511268944838682) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 747682205236772890) (lf 811091) (lf 811091)) (lf 117656804573224)))) (node (node (node (node (lf 1597573) (lf 1008900883591462956) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 138001058660388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974935) (lf 999883785980395546) (lf 974935) (lf 974935))) (node (node (lf 9731940485) (lf 963886874261880843) (lf 9731940485) (lf 9731940485)) (node (lf 12953526455) (lf 1117021362663129194) (lf 12953526455) (lf 12953526455)) (node (lf 1810645) (lf 7453151213295266594824) (lf 1810645) (lf 1810645)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149))) (node (node (lf 14295474325) (lf 819749700650762268) (lf 14295474325) (lf 14295474325)) (node (lf 1646665) (lf 9150548947436481200212) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040484) (lf 909801896486158344) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211591)) (node (node (lf 158336117121040) (lf 109963377180712) (lf 158336117121040) (lf 158336117121040)) (node (lf 16040714443) (lf 137997836664840) (lf 16040714443) (lf 16040714443)) (node (lf 15906726061) (lf 972878684514615316) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 116560447496276) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930391) (lf 101166479220778) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 122058139484192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695883) (lf 1026938369496236043) (lf 1695883) (lf 1695883)) (node (lf 499757) (lf 1117009268706312276) (lf 499757) (lf 499757)) (node (lf 8265145767599913156766) (lf 693629111553441800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277079) (lf 972885284000301124) (lf 3277079) (lf 3277079))) (node (node (lf 12416376969) (lf 1026920781068402716) (lf 12416376969) (lf 12416376969)) (node (lf 99135754527523827993837576) (lf 8265123247394833252438) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454227529) (lf 6272586616372495335436) (lf 62129454227529) (lf 62129454227529)) (lf 3375445)) (node (node (lf 55528357437477) (lf 1026930672914726952) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107619411) (lf 137998641659924) (lf 6107619411) (lf 6107619411)) (node (lf 16175194319) (lf 8560054944608236683286) (lf 16175194319) (lf 16175194319)) (lf 12214919179))) (node (node (node (lf 1105927) (lf 116561118134283) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 954873084379824200) (lf 132503030833297) (lf 132503030833297)) (node (lf 52233044189259) (lf 138003608961118) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105565) (lf 6494019616045590200356) (lf 2105565) (lf 2105565))) (node (node (lf 270353) (lf 1026943867054456839) (lf 270353) (lf 270353)) (node (lf 15235326147) (lf 1117018064799334500) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 999873890375434248) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 999917870841004102) (lf 3178789) (lf 3178789))) (node (node (lf 6107144219) (lf 7896161312436369653788) (lf 6107144219) (lf 6107144219)) (node (lf 14698537163) (lf 8855446081551400173658) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388489) (lf 828755799320117260) (lf 132506789388489) (lf 132506789388489)) (lf 3277151)) (node (node (lf 161630893957126) (lf 1117012562409111592) (lf 161630893957126) (lf 161630893957126)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 8560262110191096102934) (lf 132507057856689) (lf 132507057856689)) (lf 1080949679992307723))) (node (node (node (lf 900799099506311300) (lf 136352327729159) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416606373) (lf 1026938374999277654) (lf 12416606373) (lf 12416606373)) (node (lf 9224362949183415074970) (lf 630578716770140168) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 101166210400294) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 1080992560946429963) (lf 12013756563) (lf 12013756563)) (node (lf 15369576645) (lf 8634058121173113978952) (lf 15369576645) (lf 15369576645)) (node (lf 15772442819) (lf 7231916385199915925512) (lf 15772442819) (lf 15772442819)) (lf 3457325)) (node (node (lf 51129505521685) (lf 9150566931048665137180) (lf 51129505521685) (lf 51129505521685)) (node (lf 129755929673868) (lf 9150666053121420951658) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411765419) (lf 828747003763834900) (lf 131407411765419) (lf 131407411765419)) (lf 3457387)) (node (node (lf 10920940892388331913224) (lf 1053942379906416684) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 52232775720983) (lf 1130531060154433562) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 7969759136447480545306) (lf 2056439) (lf 2056439)) (lf 125351036780555))))))
set_option maxRecDepth 524288 in
private def p28540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c0ca80c9018e192c82d905d183630947fd825d0b8e19a4614505d832a40f46248c4b20be176c82e505fa07a0324063864b0b8e41763348c4c9807301c81e8c02a0b7065406480c700c2192c7d987810d7e1b6c82b8c13182a19a48278c16a0af02ec030864d024a066c07590569f4f02bc7d3819e9fcf3f9c1b5501d9f2206545f09059018e02bc353879d0e0609642e4901c9757021c0418bd720a22eaa82cc39717b5415e0b9816ea0ab066c6014fb3834a3fc2363cfc30d8d3eb600a80af1f5a19fa60ec64b183a30f40478fb2a0a71e3c37481e0a07b06ac81e47178f1e1c5a393c70f0e4d4146045864b04560842827c5db0b8d1a1e34380aea09b1aa405744c1815e13041d7504b815e0ed4260c4c10d4d412612085e2a08f035c602504581de03b45f58f9117a9410e15d8c3ca083023c80f503f81ca098a81ec64b011e08a4109503b8d2a1a8281cc0f1024940de24283bf094e11aa81ac06d201940ce80581fb20631bcc3cc500b8c2a402a0b6c08d0cb6193411f8263016a03940b68f8501ea0642817c23f04c540b611e8214a03f192c80f502b9ffa2fd41508f910c1617fc14b470b8f4a1c2a814c06101ae066c0928fc30db1409e32d864d0cae139c25e502597d2408e072822f04c52fd67fe82a117e93f8604580e5045e3f82345c68b0e7940860de828ca03f06c412182148d0b1d84342501d9f22192c06481950b8e2f843348be4a03708fc0f350198c62405e32a87930f4a1e8a379c78b0de540561968f8b815e3e2c03950138036012c0c8816ea023195c0a282caa01f04ec1654ffd9ffa0aac32b82ca8d1f1a3c3a3500d847e1e223b3c76709ad402e30d8630a0130aac14350078f661d563d287548f2b1e5c3ca50058d5e02ba3a0c7a50e81400e0898288a0030aac1654fff8c9628427fec64b14b13fee046864b0426084401780c71f093e460c98f909ff3023432680f5030a05ba7fbcbef0ae22fea7fac397186519f6071867c9f1302d405d8f889fe70a145c44ff18dd607827f7c1a503c13fb63c786e89fd707a40f78b929fc71b6434ac78f0d293f0603281ef1fc504b603180af1f8204b27f4c64d07f610142638c368e131ec43844fe785b60e127f2c0dd01b22e427f1c03900e11a7e3cf869e9e4717f432a8f230f193f8602a80ac9fbf021c03281a51f26081c373c6e70deb1e7c37a46878d4e1e7434e467d8116012c0564013806e1a1c03a81db0d22004c33e871d062d3efe1ca839918c91b96393868b815e1a2c35846878dca1bb433e86870d221c947df4fdd8d5602ba340c0af0d4e1aac33e86810d221c847dfcfbf00e93f6e05783170d563f663c787209faf08b41084fd580ca019c6194fd3873a131a7e8c1a104293f3e16c831c9f9b0b64202831c9f9700bc10a4f91811a3e427e4c0710006049212bc257015d3f1e7e080ae9f8b1a0c0574fc38f1e1af27e0c6bd0f1e1aaa341c6830d59095e35782570e0f1a1c3834fbf800e0c5a7dec085010e2fba7ddc79d0d713ee60578f8b9f161a427dbc6eb0d071a0c35f81249f6b1e743724fb3835608527d8c79d0e393ebe1c58067015e1a9c355867d0d021ccc39083af094e0c527d6c79f0d513eae0cd8fa9815e3e9e7c586d49f4b19347d1c08d02d93e8605a82629f3f049403886b90f3a1a427cec1050dae1ace3cf86b29e8302447a04f9b8f4a1dea7ccc6ed015e1a1c3574f918c9a3e427cbc6a10d021ad40824f95811a3e427c9c1a503b13e4607d81709f1f094c0578f8d8e063e2e3ce86a69f13014c0564f87872e31aa3c4c1a903cd1a3634687889f0b19347c1c08d02e13e0617e81b5893e0fc20d9c1b3036a184a320c55b0c811a3e347879a9eff04cc14c418182be06027bec27505113dee3128f79854619127bbc6250ce20a9c3224f758266106a7b9c1ad00693dc60d5805503a93dbe15782889edb158c2f14f6b878a10ec7b4c4a1022a0fca7b3c2ab02360a22319c6150c653d9624a86629ec7188c22286711ec30ab432247438f2e1d0a3a9c7b10ea53d7e3a987b10f213d762b186409eb7102439f87498f621d2212dc26104b603327acc49f0b4e0c241bd4f57889219bc3204f558b3a12541b3837a8ecf1e543cb87669ea7186421283b907c13d4619c832b1a413d3e33786730ac93d36372879d0e053d2e05a80b909850ce619c83291a493d263918f478f021afa7a2c5930c2e14447a1c6550ee21e5c3d341ad835a06bc3094f41873a0daa79fc62309793cf607c83d69e77126c1c04f398c42191a79bc49b07093cd62d586629e6701a4073807e9e6301a41a2807e9e5f0ebc796c71d09831e74399441d8216071c01a4417883a180c20b44bd8982032425e4f2b879e0f4430882871e53074c0e580349e4f128c3314f258caa1d4c791c7b10f413c8612282109e3f06c41064f1d8c2a18c42858f1b8f261dbe3d2876e9e33088c78bc6550dfe1e2c3d44f158b563c4e24d86629e2318443018193052d3c3e242846a9e1b1e443d7c7b10f5d3c2e33782a91e13115c3224f07820205aa782c60d0c0614d4297824703cd3c0e7818b2f084e2d32781c42b08622c72780c6150a9e10d431a49538582254a77fc3c9079600d277ec485094e3bee1df84689df33be4215842d15513be6552843515813bde77b8a61086a29f277bc42b085a2992317c6150c5d) (q (ReplayFast.packedGroup 6 0x85462442598192031c32581df017601843268c1504b22f9c06b8c03181a085401981a106d61abc0448bfa981b3ef45f781a50d5d300e1cb8bf884b33054030808504b2300c06d86af072e3032601c0c70176192c0d081a51805096630385ff04b214ec29a425981ae021460a80c90c96031c0e085c70b9201845f18f4d186202bc7c682589e9b031c32580bb072e314460c81a1034a08546214c158192192c06381c10b8e16b40f781f3182a035c1c68c3183be07047a680850b5a032432580c70b8e3054030868b18613d365f886eb17fd305660a8c089863032432580c70382171c2e48be318a2134c19683b497c7181c2ff86eb0a69070606d825303be031c05d80610c962f8c61d8c0118ee3e1c04280af0d4e1e7436f8c31189a085410881a10356085c61481eb00760702618c1df057630025f1c0db04a6077c3348c3717fa2f8c60ec2bb18912f8e0ef8bfd010a032406380bb00c219343258215006606840d5836b184a31bc0f583950d5f3e640ed425384a6065c5ea86af03de2f640f98be30dd62f0630385ff0a711bae06480c70c96413a357c06104a6065c0ef8bcf17aa2f4406b80850192031c05d864d0c963f2437687610d5e02bc15d8bd7042a00cc1b5838917b9094e12986eb1781306e15d8c068dd71bac0ef8be698330324063864b0b8e17240ed8f4d04b1300e10a8c068dd7018481c86bf0f021bac7cf81ef03d6302415d8c029783094c60246998c9a294a2d8c06103d600ec038425384a6411c06b80c70176195c3258c2703d607cc2d88211178203c4814817302ee1a6416682bb176a3f8460d4bc183be192c06380bb04223ef405a806117e22ffc5f78267034a176c600838f0d4702bc82986aa8b63094c82381230c1617fc14e81df0192031c303864b0b622fc434c825d0b8e14e22d8c0d7184e07ac06480c700c2193432b864b010a03c481c90290d7e1e0434c86ad059a097405785c70576057c7e88a890b622a2a129c1df01ae031c5f580f10d4640a45d9817302ea2f047c482530e0b0aec6154253842e0184828822d185a30640fa803b04a601c434a87048d47077c5f5808501ae031c05d864b02ee066c36d82bb0f0230ac3518211042e00dc04c4bb787f6132425e469981ae077c06480b5018e02ec32d864d0cb2192c6189047176e2fc4815869917d240f461381f304d62ffc2ed8c011fce3fda34cc0d700c207ac0d1869903bb1d8437681dc976f411c61880d700c240e435c86bf0f3a1e0434886eb204a2edc60e803703d601c2823c0d7208b07bc613502580c240e435f87810d721e7434e8c310576035c05a80c700c2098c10b8ff1010a031c05d864b0342001410a8bb502ee02627e8cc4d207a30a2618c0c700c230c481c86b90d7e1e743c086910dd63f440f781eb183a41448118fef183530760638fef18393f4606b80611f6f01c400281dc9863035c61381df018e07bc0f5902517e12f4e196803d00e5077e06480c701761934325819503be2f4c7db8c37180a30c46158ffb042a085c017803302de0dac0b98c3501123f44823819b20521b6c822878117821a8c7fc809917653ede5e981951f22410482c88bb071a3eda45dc65b0bfe195c3048087180e310c202841f09c6134c45d4fb7a08201847db8c0701ae02bc5e99041180e035c82b4fb781b62f4c0308fb700063f127dbc0db17a602ec030864d1f6e05bc0758fc4a0ab1ab40574fb780de41547db905502e641645e98061015e1a9c355905f0f3a1e3c82e86d50d7a086c0959063181141560b9905900c2415406d80af20bf2f4c03086a70d561e743c786d50d7a049409580ed20be418e255819ca0bf2ebc7fc8bbea0ab05cc030865b0cae024c068819120ba085c10e80af0d4e1e7436a816d20aa0a14165505d81a201843438098a0b341045e9819500c2304c62480d7010e416405790578d4e1aac3ce878f0daa1af482b5059832a0e2c634501d8ae231ba618c1df1fea2f4c8238061010e02bc355878f0e4230c461a8fcd18653f4601b803917663fe45e04c3183be3fd45e980c901760184326864b06d630cc16882db080a0c541938c308f13031c06087889f670c9c18b4bd39f2206545f0905903be2f548208bd717a2035c0308087015e1a9c3ce87330192031c325866917ca14ac2e38be30b922f6c1988bab89a60ed20efc1951f22031c03081df17a22f8406b90591f662eac05786ab0f1e1ba47e481eb17a640f47f78bd69f93031c05d864b1f2607647e88bd69f673e440ef8bd101ae182c2ff81d7053a018432b82cd17b207bc41b901c83bf01bc0ef8fb31f6f035c7f28c089f67077c0638061184e07bc0f58c09183a3ecc3c086bf0db6415a7cfc0c70176192c7c981d91fa2301a613c0610d321d8437681d9001e00147cf41df832a031c05d80610c96309c7db81df0d321d843768f9303b23f44624469980c21a643608fc89f6f309c063806101ae03445d78ff920a22efc60380ed1f6e3e4a0efcc2700c241743c086eb03bd0e6e1cd8f86a0bb417c82e85ff03ae032406386070c9619a460b90618b8e176c29a505f984e3e4430585ff03ae0a7432689a4982b30542ed8c16a0bb1b6c35f80bb00c21934092812b01d6129c0b7905b82e60672613c0c7016a417c13581eb03e6036c0ca905b20ba309461386690bb630a282fc1eb03e6) (ReplayFast.packedGroup 6 0xb64381415d810a018405786a90f3e1cb4353879d0d3a0e7406580bf02ba192c340832d1f7e31941ad83570ae2001c5dc4681810a018405786a90f3e1cb4353879d0d220e740ae868118ca30841ab46818576021403080af0d561e3c3908c73207a1a0482f81eb18453cbe8418f2f20c23e32002c061015e1a9c3ce869100ea001435750839e5e05740308f8d070e032c05f80850c960e7c63280af0d4e1aa43ce879f0d3a1cb41ab800705762ee6621905104222ee410b809c9843018400382bb00ea310c0f5903d184142061c5904e9e5f0cb41c58f2ea0f7018483d5063810a018483180aea0ff41441c05063873e0e2c7c3c6ab0f1e1c847c39062a0fb031430585ff20fa04dc0a18294a0fb032c05f80850c9600bc07580f3042a058415d8ff49f0f021416c82bb1f0d41ee0398007062941de1238f2d8716192c2e385c91e5941ce326864b20e302441b54f2d86363cb41da415d81b6057282bc06d047e0332829c335075d407e048864d0c960dac16d80270cb208fc06680e51e6d319e633833b075d057615d815c9faf021482b4fbf874231aa7d7c5cf07613cbe042806118c702bc355878f0e421a9c3ce8691209d094e12382528ef71dec3d28c298f6619aa381c0610c9a0cb418a8bb7075d05767d7808502ba1c0c5d9905907163efa5d9c38b18851c0e32681c1073a131c1fd80910c960dac16d82d1006601845d9901f20b2085411e80af0d4e1aac3ce878f0d221c846318c290e0630ca614c06106392ece32681c1073a130c26480910c960dac16d82d1188631045d983271e5d2ef639983ae82bb2ef41c7808500c202bc355878f0e4205748208c289f6f0ed45db831497670704030864d1fad05765de8c7302ba2ecc0428c3300c202bc381c08f0d4e1e7438186910c9631440f78fb7042e084c0d585b118413ede2e782549767021403080af0d561e3c37486a70f3a1a445d98c3518a607bc7db4bb3810a2eca7ebc4c707f641c25d9c061176302bc355878f0e42417a0aec08f010a0184057864b047a40f48288211042a085c0d0815d0d4e1e7434e808520ce2ee20aec08500c202bc354879f0cfe1a9c3ce869d176200ec7eb8c3517660b640ae4fd780c2414a5d8c6a90f3e19fc353879d0d3a02140308c2317620b6401b815d82ba0262639c08500c202bc355878f0e4230a6622905f18852ef67d7907318e60e24626808f203e30ec0428061015e1a9c355879d0f1e1a443908fd118b207bc63582d9065a023c0e080610c9a192c18a807507f600dc01d84c7177a30a40658fd69fa31a9c3ce8691189a023c80f8c3b0b623f42839c0850382193432583a10986132483b9041048e171c62190790b9214ac8398c4b0e3a0cc43ce8733076941de83b907987160e246325077a0de021403080af0d561e3c39086e920e641d6030864b1866310c628808f048a08540f781a103b541ce32681c10742131c1fd80611f0e0b64838c32d062941be1d090618c0e17fc325824120c1415e078812c9f5f3ebc82b906d81b602148368c7718d20e6403080af0d4e1e7434886ab0f1e1c8463b8c690732413e030904f062d41b61968c68a0a308f4828506ba08230720aec15d0029415e7d780850cd2415a834c2db01ca0e1282bc0db0736018405786a70f3a1ccc635839b065a415a631c061187631ac62c8c6303de00f41938074a0cf00dc04e50658716036c32585c70b920ec47969062a0bf0e2403082d920bd418e030905f865a0c5a82ec79d0e660ec282bc4a9075d3ebe7d780850c960aec624808f203e091482c8215186e31bc0d081ab184a07ac03080db07121aba7d7c465010a192c15d8faf1886023c80f8245042a06840d5905720b3023c3258245042a00cc326839f06d5415e0308c351846036c1c6905383d61aba7d7c2bb072e1194042864d0c963ebc7c3c0610c963114047901f048a036c7c34faf81220e7c1b582d1010a036c1968fae9f0f08541968c350356308c05781eb00761aac34a80748383036c0e041df98ee10145f241c183be3e1c0e08bf8a09f001c0395047a0820aec5f1501d8cd2407281cc66918d107067c381c120534104812c2bb18853efe1c78c6a9f3f0e346344f8d98d219a46354f878716077c0e090411f7a01840578f9f1f0d2f8e5f18c4c9f0f0e2c7c381df019202ec326864b1f7e0dac7c682db17ed3e7e0ef81c120823ef41c580611f0e02bc355878f0d7a0aec7cf8c4c9feb301c0ba8bc29fcf0cb40394fc980c2049a7cfcf9f17c53efe0e0904103be3ece8158ff718013e7e0ef81c120822fbc030819720722f5a7c6c6ab0f1e1c8416880611f652f4e5e98bf69f0f0e2c064864b018e171c2e481c103be41047de8061065a3d3634583b08d631ac40574c399f7a30c6269904a985b1a5439b4c158cd2315a129c2530b8d1a060308680981b0be42914be38cd23122382c40502591bae7df8c6b072231ca12cc6a7015d094e29585ec8383077c06480c70176018432582530382171c2e4825917d6301461b8ff5010a035c3758c2d04ae085c10887048dd7096460280d703be2fac042806104a630dc7fa80af0d4e1e7439980c90c96031c0e085c70b921bac61c84d3067a0ed212cc0c70c96070412980bb00c2096460980d7182a2f8c62b8c19034206946064c1584b2070412981ef03e6315c3758c74981b))) (q (q (ReplayFast.packedGroup 6 0x1d45e041dd873a30e203ac005038201841cf905920e600c416d8f8517ee2fc45fc8beb1f7a00f419380d903de01d4348879d0d4e0e2c057412983ba319409481df03ba0014815904118d615c462141dd8252004c0ef904113463cbc326808d038205c407a86eb00c207746228bc708bf021c01c901483bb018404480af0d4e1e7436a8691000a40ac326808d038205c407a8fa502e607742b8819b182d097e12f8be483bf2f04094c0130252094c00981df175a3e444d18c51186641145ed439b88c6117c79141df8252004c129812903be3e4400989a30c1617fc14e839b048a1c946298c35208a2f724d1c0d701b23022392c2d907220224326808d038205c40758f9100c202bc35386a90d561e743cf878f0d2219fc35e86e90e4a268c5ea8fe9024d268e326808d038205c407a80eb00c2069400a8039178a07bc7c947258c9a02340e0817101ea30f45e18fc118550e6e326808d038205c40118f910bfe182406680cf0736131c5d984c2873717fc304841f0736314c61a8bdd18de07bc20289a287370e445d841df8252004c0028bfb04a6004c0028bf1000a2fac0f781df048a2fbc0d283910112036403086ae83bf0b64196906482530704030864d017e0e1c06d81291f2205c407581df18ca2f6c12dc0891f89077e05f864d038204a40b880f51829077606d8061178600e47f34129800a036c1c38bfb17622fe2009c25b0382196c32686590c96004c0949041047e3084797809106d641a482b4129802600140e0864d0c960774094809106d62fe401881708253077412d8013000a40ac0e080610c9a2eb40468f9102e23084075823d03be131c1fd8be3073615c461a8bdd034a1c94094439b873631125f1c061189a30ec0d28c630e4b1afc3c08ff083bf08f481c81de8737193404681c102e203ac7c880052056018404483950ae22f5c09286bf0f021ab405780d7180d077e326808d038205c40758f9100c2313463b8c63010e0e6c35f87810d5a3e1c05741dd84b6004c00281c100c2193432581df098e0fec0ee809106d600cc01882d11f0a30045f58399063a1c943b086ed205a00140308fef17dd0776009864d0382077c26383fb0986096c2ff860903ba3e445d9c44108350776375800500c22fac5fd8f2f05b240f418e8be90e4a068c0f581dc83bf096c00980050382193432581df01220dac0188f851765077e12d8013000a40ac0e086eb1872308411e8be3010e4074326808d038205c40758f9117ca077c0968f8781ae305a610c65b0c9a3082797c0051f65004e00980db070e032c05f81c100c219343258bad1f2205c401780eb042a310c5ed80871f89318e030812517c92eb60028bf8802702fc12d81c10c9a004c0b880f5175a0e7460ac32d01b60e1c06580bf00c22ec460a8bc7010e00e47c54bad84b6004c32680bf038205c401780cb0c96085419680db070e01845f1808718c5097e2b88bd6802700148158c010026410412f4013800a300419680db070e40ac5f5801304bf3fdc1ce825e80270014030903d20a22fa45d681eb002530e60028bb39802097e3348bfc84b72ecc62c8c3920c2192c12085c7000a0704036905704b62fe412f816c9873192c12085c701b60e2c19690611e5e30e262cc65b0cb23e3261cc005208201b42e480db0382018482b825b04be05b45fe8c3917cd2ece62c8005070e02fc06d8241038201843268bb317f2021c7c88171015e2f6c633c0eb0d05316600283a1073e0e1c05f80db048207043268c67182a2fec637808718b1319e1c380db176130860468fa502e2008c07a8c21019931667c8817117ba03ac3824c2181ca064260ecfb10d212ece00281c10c9a192c5fc8bb31885305600281c10c9a192c5fd8c4517673f2c0b84bb180c202245d8400581b600120aed05920f10016002838f07160e246358c6520b20aec5d9400582ba4104002902482bb2f040029029057600140428061015e1aac3c786e902ba41d2002c005182a41040428061015e1a9c3ce873302ba410c60e832d03820aec3268c4d0b9e0ed433484c90986312260ac00517811cb660a8c58800b057460e800504a7195c32c864b04a5001615d872d065a021403080af000a41647c34005810a30ac0f780048e5b057461e90590e59307660e904120c6021403080af0d561e3c39082bb189a19a4624905f073a311260ed06317812ee6303853882bb07040ae8bb9070e19341c583891f3e130c80f8c64919b134c4664bb982ba40a45dc808500c2308460e80af02ba0704326906d0986407c15d8c66983b05748208c1d1e5f0cb40e080610c9a131c26183fb099241da610c08500c23cbc6104fbf8576134c6034f8d811602441c04f2f82ba08fc5dc864b0b8e1724820832d010a01846188c1a98e718242ff841f0cae196c271864d180e2f5c2698405167d2ee60ae9041204a05740428061015e2ee415d904118920e74633c6ab0f1e1c84820905f18892ee65dc808500c2308605782bb0cd23f425dcc15d2082418c812472d810a01847c380ae8e07134c0cf46818e3e0d6e3cf872c82bb05741c3838b071e4184635415d9e5e057432681c1098e0fec0428061015e1aac3c7872106b61a9c3ce8733098613247eb8bdb0822319a1adc061065a0c6a0aecf2f010a01841ce80af0d4e1aac3ce878f0e661c840ae8c33186a) (ReplayFast.packedGroup 6 0xb2c13182391ff2012c0a8836b80fe094e1a1837a8423057430581450519003e0948f910c1617fc14e815d01ce090400780871ffa195c0278f33063e094c165826b2046172462d82110d32077c1a98f4c84a7090432d86590556408c1c041df80c601945ea400f9f2231146158c0717ae0224032838901be02bc355878f0d7a1ba40928065001e07820aecffd011a00143258b95174205745d48571172e08f410a802f1f0a0654230415d81120194002864b0482077c1c480af0d561e3c37481e10342069410a8b96825305745fd812920823ecc5fc82d907223ef42958bff06562f9c03380df1fb50576094904102ba1baa0e0c1a903a90576094815d04a6410432b82cd0576195c32c85e90c9a192c61e8c4d170a173c57081c115a1094e094815d0cae0b34820825307421a1a0aec15d02524104375415d82520dac09490411f7a057422f84650576410462683951886039c326806705b202bc35386ab0f3a1e3c36a87330e4215bc2e48fb7208201b418f832100fe0144620456fa082301c073823f04d640447fa819a88cb41042b7445f825208fc325815d0742171c2ed85c920823ef4326846508be3194638806707160cac05786a70d561e743c787330e420ed45db831a88cb04a411f864b02ba0e842e385db0b920aec148c3892082301c6258c4301be0cac03382d9062e417438e421181be03545d741dd800a077c5cf8ba70712019c16c832b1fb5057609490410dd604a48238129047e41047de856f01ce0844233815d04d617242ed829103ba037c60541dd815e1a9c3ce873318be0aec6038c4303ba312a148c23f01ce09ac2e4904104220dac05786a70f3a1ccc1488c7518d20cac1d84291a082119434c8291204a0aec639415da082119c108836b02b9119e1c88f9e86d7410406f8c1a8423019c812415d8cae0b2c0ae90411f7a02bc10885c90bb6181c32c851f015e1a9c3ce87330cae196c27190410c9a41ac232836b1f7e27621b5c465057619346038c4b09a62eac2a38b5a84231a9c3ce87330cae0b2c0ae80e7047e4104036865904ce08e4025807f063e0aec6038c4909a60eba0aec06d054a4032094c15d17f604a45f88be704222f045f5838901ba019404480af0d561e3c390836b01ba01943258257042e119c5f78665811e3c82233c20317e90dae1d0864d0c9617242e380c7098e0dac5fc4211825205745f58bf117ce03745fd808900ca2ff460180af0d4e1e7436a8bfd17ce037438141d980d2013c03f415d9782119c122864b011e08540d58211042e04a404281d9186a314c6118c0f00ca07a406e815d1f1d076632b81290cb2192c233808f048a08540d581a1004a00740ec80b50192171c332872d000a2e547f28feb00ca3062332c025003a001432b86590e5a2e620ecc6590c96023c1228211042a06ac11d81a1004a085c042800502ba07641d080cd01c61adc5cc41d98cae0b34042865b0c9a199435b84e31faa07646028667186d076604286a90d561e3c3748657059a182c2ff86c5053a1a642328c2503d20762362c0850d521aac3c786e903b607a409f8c1e8d6f00145ca8fe51fd601947c746658cb6193432b8c0918ae1194271866488cf1bac32586b70192031c2e380b501821b141cd82bb032e119a362c65702520b3432c856f0d8a012c396c5ed0e4b156403f46b78d6e1bae15d8c448d8b196c0c682bb0c9a2ed46038c4902ee11944a546b78252196c3268657059a1a1c1d084c3098e1104273468785761a1a354c389015e038406f8c088d0f195c32d84e30c9a301c624866788ca19962698aca8adf001415d8b9688cf02d406080050cb6193432b8b97180e2f5c025838901be3f5c1fd84bd00fe118e22a84e6825317fc09480c920c22ee2230c669174904a609490510737196432d838085731a1c04e412982522f020e0c2b9056a119c23086650ade15a479141298c1617fc094829d03822fec5f78bcf17ea15cc2b68b830c9a17fc304906f17f2107c5fe840514f60ade33382b3056e0e6a0e0c1290576182c2ff829d188a2f5c32685ff0c1241bc621841f189210142328a7a82532f04120806b000a07045c78be701ce037c0948c590199070615d81c088bf037c60741df800a037c5c841c183823ef40ef436b87f63f3a0efcc07188a31341ca8c2b00ca077c06f80ae83bf31341ca8c2b00ca00145cb86ab0f1e1c8462182d9062e0ca40a08c46838309040028b9701ce2fbc622806b0cb6193432b8c0701be04a483780cd09c6312423288cc82533f541d08387017209047de80af0d4e1e74399812903820aec5f38bfd09a60ecc2e4826a83bb0cac5d541c18cae001416582bb027e2e3a094c6ad0f021d7c354879f0d8a0e1c6228bef18863124603846509a612c41fd83fd20fa311a03ac10500271e0435b4005802604a403a904103be192c3268091000a07040ee8c6b17f205c4018836b073a40e20eec64b0c9a02440e0806108c607740b889a3006203d41b58387073a1cb422f86eb015e021c5eb88bb18911bae353879d0e660cb47d7445f80c2313422f8bcc83bb00140e080610c9a2fc45e78fbd180203641cc80af0d561e3c39081dd20e60b4416d8bf7064e0c541fd8405098e2ff2231c00500c23e445f88fbd180203641cc80af0d4e1e7434881dd20e60b6c5e941df873e094a03ac0130252)) (q (ReplayFast.packedGroup 6 0x1c2435546c79f3a06720b0c1270d8e05823b4c2d3062d1d8e2c986ac8ec31674331475f9e86143a3adc51b06210a6e16f82dd0c250a4e149860505350ae604182b88d5f019435744198c4e106220ec11708391d4606d90528e9f0e345d5474b87263f323a3c53b1ea11c9603487248e7b020c833433986760ce2038c06100e101de030807680e70184039407980c201e2286c6170a19143e30b850e813b020c04e4207810e081a0b0c08502c10c660338318862f019c18b4099810602621acc08906b10c560338314863b019c18e431b80ce0c6a0f0c06503c1076e03281da824f018c093412b80c604aa1abc08906ad026e041809a87cb18641f243e98c320fa21f3c61907cd0f8e30c83e28c63185431846358c2a18d21f0c61907c1144630b85108a13185c284450b8c2e142a378c7970de11cb63cb87708d5b1e9435646fb8f4a1bea365c7a50d951cae3c7874e8dc71e3c37146b58f1e1ad212cc79d04b119ee3ce867a8e231e74395470d8e221c32380c7110e011b4e38886d28e531dac3b447218ed61d6a38ec76b0e951c6e3b587468e2b1dac39446d18ed61b42387c78b0efd1c0e3c587728bfb1ec42fe46ff8f621de2376c70f0f091bae38787628dd31c3c39e46e18e1e1c6a36dc7610f051b163c087508d7f1e0436d467f8f3e19fa35ec79f0e291ae63cf86e08cab1eb432a46b78f561952356c7a30ca91aae3d086548d531ea432a46898f4e19522fec78d0bf9005634480148cff19fc00a467b8cf60052092c06302491a9e3368f5c83cf01b40f345858c96161210ac08f04290836047820c841f023c1074699811e3c7a109c08f042511ee326847a8b13192c2c4447d8c9a11f223fc64d08fd11e63268478826f01ac09b40ad811602b22c3c64b0b0d160e325858280ff01a403f4687811a3c1a0b5c08d02d505a6046816882df02340b744818c9a1202342c351001d1a0e0278f328ccf00145d44573800a2e922b7c005174515b60028ba089c300145cf4467800a2e52232c005172511860028b8c873700145c44387800a2e1a1b5c005174d0b2636c819a856f169c331429189fe00d212fc78b0dfd094e06c8fc083bf19dc78941dd8cee3c520b8c5ab06f5057626184c5079a11fa094c65f059103ae09c8288801f003c22f812902ba01a40078f910cb6196407580b500fe0e6c7fc825302a103ae094815d00d2003c7c8808d0cb6193432c8fa502e203d40c8815101c60daa057c0150d0a1bb2007c657001e0b340948f91000a196c2ff8609015e2e846298c0f17ba051406e814b18da03ac0ca8c6f09c2106412f40eb98da3e445ee8bc701da018c6078fa502e6066c36c878f0d7a049c1fd83ff204e31ba057c00f03ba410432b82cd025202bc0a2814b03be018c148819508ce03ac5df8c11182603b41ff838681d717fc7c886090832195c32d84e1056e03740318089011a1934075816f02e63eaa15bcc5518ae097e1ff84d1158103ae03180eb04be0492148c129001e077c031808d0c9a05c4075838905220adc1c3c25f024d0ade60883fb07fe409c609429182523e940b981df00c6022414880dd1f550a46031800f178a05b412fc6bf0f021ab414841df8112003c0948f9103be097c1c88bda83bf019c5ed40af81123e440028b991fca2e345c8806303be2e2407680af032a2e941c98fc4815f00147c88b8d00c602243268fa502e6066c36c86db0f1e1e0435e86ad024e02bc1fd83870726131c5d241df800a2e5c5cc8b810c9a19647fc80f5170e08dc7c2821b1ffe282c0ca856d0ae60adc5d241dd82523e440ef800f000a07745d08c53181e2f740a280dd178e05b40a586b918da1e7436a835389aa067a0eec1291f22182c2ff829d0cae003c16686991ffa077c044835303ba052c12f8465016a033c23080ae88cb04a40078f910c1617fc14e8657059a1a647fe835303ba05140a5815d00d201fc18f8f9103be022412f82910d4e1e743998461032a1a0c0768bc517922f2c26783af01ba2efa230cf9103be02343268c6702e10a4604486a884bf3e445e88bd901ba02bc353879d0daa067c0cd8bdf09a205cc5f081951f49077634c8ffd06a602247c881df000a2e545cc8fe5171a02bc4ce86ab1fd61e3c35e8ff302db03b4092400f801e08fc820806d02523e4430585ff0cae196412f82cb052e05b47fe900d203608e40ee801d005e039403f8f8504d60c7c0ca85c918b63ff434c808906a60a440318c0b08ca317a148cf9117a22f845ed80df1756019c345425f8252003c03682a1203600bc7c281950bfe3e443048ffd03ba007405a814b08320514064808d0c9a05bc32d865709c6097c6078bdd18da31bc26883ff14f9097e0b990411f220a4412f80630ade0e2404480df1f550a46044865b032217fc7c88609083201b403f831f047e192c29584670b8e11842e48063052202ac3338c1301be3d32333c0630c96171c2e480890cae196c271846518220ffc2678203145507760079041000a2e845cb81dd0ae22ea22b7cc070ae2305a232c0df186111865e880df0c9a195c32d84e70bfe182420d84bd17a22f7c5f08bdb09a2019c1fe8f2c83bb022429581dc88bf00145cd421189aa0eba007c00f17810576026808d0cb61934809400f8cb6196483f824102523e4430585ff053a057407380690cb6195c32c800f0422) (ReplayFast.packedGroup 6 0x204415f82ab186e10c42468615011602347c7884d0d5a2f243c981030c6618d46cf861d0a86210c221883c986f10c424687ed1b0a0244047878b109e080c74c854b0a9e214c41e85a109e230da6c2c2bf0c2a14ec7c78d7f8d5a1e4c31a4d379b0a35fc0bb8d369f83168c7c64fbd8116023c2d48fc09f6f111c1f847218116023c12e87209f3b198411b4dfd81160234250811f031d37be313841a9b271b6c8024bb197621a226aec08b011e35740bc8d929b2b02fc05d8091011a3e74262847c9ac718546b14d8389d6142a6b1d017182b152c3184bc98916185421886b70d121c6c5e44bed87760f8a417c3e3077621122b4c091011a124c1e3847e890320e42408029017604dc4178569088a215a417c67110ad15a605d8029026e12042b44709811e023415e8bed0e111c862d282368ad3305442b44818ad23d846ca87cf0582120c33088391f6e20bc39080bb005204dc048808d02be1202390c6150122023c4088f8f0caa1c3415e82030f3e213a2c3c70f0aed15a66ca85691f7a20e22b4cd950cc2023c7b087cf0582120c30a80bf017a024404687a10b0e358c24a8845109e360c2b48dfd0ad61adc390866908d915a62b485710d6e1954390870d057a17ec334846a9b0702346f78d830276385a6f7c08d0116352c0bd8dee9ac702ec01481371ec236543e78091011a057c7e58fb7090321147e68d63079a10442404fcd81222e342498f8a9f8f08dc05e8fc69f97365405e8661011e022c11b8fc7816209aa7e0c1cf04713efe3d085869f7b1984045808f04ba08da797c15f040637ea417c2ab1e5d20ae41789010b2a20aa417c58d0b2220ba7dbc65f201d3ece2a2853d10113e967d285930b1e24027d2c8f10b1a23da6cacf610f9e3e9409e81431f6636527d2cfa51b2b02ec01481371f3a21126b1c08b011e0aec6b181791b293e9641c8fa51f5719dc2734fa5817600a409b8fa517ca3d843e78f8b02be022c0468fab1b013ece0af808b011a37a46a0817b1afd3ebe34182ce9f5737b40bd8d469f1f024404785910b2e3e3c4274fa59f4a04ec16588389f4b3e94424867710713e9601480bb020604dc7ce8f6102361f3c41f8845091a057c1dd843107c61cfc3a98f9f895211aa7cec091011a3e4e1e6847e9f2300dc039903b0e793e3e3c5884c9f1720fc21888489f0f022c046849d03193d86045808d1ebb044c0c44f518d1e0f8a798c6230c893cbe13782889c231a343544bcf979e1a2260dcc1b07c11a9e30a86a69aa305e46a84d9f9b3e38440bc8d689e5b17cc2fb84089e4706dc0dc86129e43021c8024f1f80ca068c33d4f13872a0b6418e4f0781120e4c12c4c77822e0a3a63ac23d045231ce0d5820c98e314f42888c6f9e3618c2636c06b082d143e275850e98d7175c346879897372e6c18a4c69a00e11aa633c7290d6d31962ce858498c703fc7c1467f8cfe1a4a62dc05d0069315e27d8c558c52184a629c0b9016e171a628c5a70a451ede0c980fb026d1d667e3812a84db1c843db87590e1e16bc2ba85f30cd5099613680b704c9313625180ab0321312e3d7866a98930ee421183e2988f19c43314c4389320fc2620c6250aba30f6336864298770f3423d4c3981ea05a2610c671184130de17f851c986b0c842044c33878e3e02615c3c707e1309633687a4984716643314c21855a0b2a3bec72d0ef9307e3368662981719b46054c1d8c1e148a60dc71b0d6d30663378662982f0abc3224c158c463d82609c4a91823121426b4c0f89260f1c1f94baf8b1e2eba605c64b0cc530263a0876f0a1217dc1f04471895e11c2603c2e71ea915e62c68578980b0f1c1fb4c03839e0a32600c55f0a392ffe055838497fb0aac1474be9892a186c279836708f22fa42c14bf9826618ac20f4bf78c560a5a5fac4ab0856135a5f8c30307f12fae33984e697d316b4252866a97cf1aa4387857a97cb0f141f9428b84ea0a2a5f1c3090a452f863158133052d15e62d7857897bb19cc3314bdb89e6160a5ecc67705952f5e24a836708f12f5627b803497a712a42364bd18f3618ca5e7c74307c52f3630d8632979719d43314bc98f2a0f8c2fa8632978f13dc27a8034978b10c41f082e707092f0e1e384789757121c5d54bbf823e0a325dcc6d30ca91a9e80b862e889b11343534baf8112021c5d74bb78f2a1df25d9d0370eae2ec63ca8632975f13ac2bd4bad8cee198a5d5c3bb08dd2ea624a847e8daf066c36b8098974f41c416d8f36974b13e42c14ba3893a06425d0c03d064e2e7e18b8b9b983a01ca5ccc19301f605a25cbc5ab07052e5627c85c689cb115426fc4e50cbe137a5c9c0ff02d12e460738b8f80a23cc25c6c3cd092212cc23c4b8983aa09dc144478b8b361e2a5c3c04f068e01fa057c0af03b50a462808290970b11742634b838116063a5c0c49b06f50b16162866293470eec23448cd84ea0a1a45dc2670f6319d416547ad871a09623d5c5e10cc51ea612082690bbb168c2ee86628f4f16742c4477f8efe01ca3d2c5a30cc51e8e24f86628f43171c3cfc4f90b1110e621c83c51f011e7616983148b7716ec066479781e604da3c7c19d01361b5e34f86d68f1b0a6c188478b89e616223c2c6b50d411e0e2cc85888f031a8404d477f8d261a7c04d4779893e0fca3b9c3110b4e3cea3b8c4d503391dae13f86128e13)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c18f8fd508b622b41fd848b07c205841dd88d484970cb419583a3018a0304034824b1a66344480a83fb09860586195832d00d20ca46978149194a32f46998ce108ba03b40b08127199a1aec23a835b203a34aa125c321065a0ca41d183a9074e0c7c7ea80c5018201ac034805f19d2197c2ec85e10496096c2628d2d1a1e346465d845b07d6052423c8ca301da3f14034808306e2323212dc3a907460ca41968ce90bb2178418f83a70642197c125825b19860f341fd845d00d2107c23a86ed1a621a04693441f80d6189c20f468185b23c4c340835699870c84196832907463f540348d171a0e330c68c425b863e0e9c1d483a306520cb41908ce90cbe17642f0824b1faa0314060806904b6131466486ed1a0e330e21d8cc29993030406284c507f601ac0348cb91fae3322376c43b004e005c2a8831084b734b468c847b18760fac22d424b818a030c060806d00d2017c0138025098634b46878cf31a3234d4682825b1996021435886ed0b6e159c8388d290496085467d425b80d2031406084c300d632ec02f802302d605240c88ca306e203b412d8d2899d30c84196832907463f5406280c100d233a468b8d071a32330c26183c7092605241fb4cc380d20c84035832d196a0ca468b831f08b605241fd8cd7193603b409386bb06b63fbc22e8161198611d468a901d85b20d5a7f7c0c50182130a674c32d07520c7c7f78ce92039404606080231e4e05aa674cfd508b60fec01380170622146c2d1857300d601a48088d0f19d232ec0a48ca3008a03b409386bb0d3e198c06080690046128c24a837702d6323465f809aa023168c2b980c50182404280ec5a3065215cc06280c1202640467b284c29fdf168c19485731fde404c2b980c50182130c802c4930cc51efe02f87bf0eb115ce06280c100d2193426185729fdf168c7f74cbfa00a31fc0bc8cbea00b05ec0ba8c7c9feb0cb40348d0f1a1710ec80a478581361e140834c8780d2020c0448c8706e2342a7ead0051842407431f8ff510d611447ea4fef87da198a7eac31f018602cc0368069004e005c7f78d091cfe3b94188855d202209ac7ea4fef863e030c059806d00d2009c00b832d064233ac68383110aba404428d826b1fdd409e7728d08a04b19fc039501f80d232941958c9c99bf131466f4cbd80d601a465e832b196d33860348ce10656336247ec5a30b3a23f280ecff51a66401406280c1088a13127fad005055e3fd422c883a8d7b00f403982ef0d7a1a4a21fc597087d406e12e82cea02f01a4035814ca02b031406084c49937326c19683351b45326e0348c9d0642326a772c32d066a3af228bc027002e145c18842a78c4a0a9c4214d3380d234cc772833d1a4534ce196832b1a65404e0348d2d065a3b7a808c5610aba1fcc1d38806a01f0ee41f0500d855a19c4803c6210c8940160358069055e05525d0c2d3174139e6036806919da396c0fa8e789fff01b40348329067633b27fcc1e903d6340a7fbc06b078a106a7fac06d00d60a4a7f9c0ed02593fc624b86629fdf338c0f48cfc9fd707bc0f58e609fd316a40e78c1d983a0a1a7f3c06d1fcb13c429a4fdf80d234240f58e669fab01a468481ef1d493f4634b8723065a41ea7e7c57f0b0214ba7e6c60d0c2206ea7e5c4970321364e169832306291cc638b872e88e711cc7c141b38366079a37bc3590b6e1b6c39846f581e2049a171c2e30c2517ae05980b105b6016c01a45e78bce19742f546af830a30e20b0c0f102ea0582127c0e300fd092e0448571034a092c35781db1fbe1bbc12786ed0b6d092e12582070dee1bd4376904d04a216da125c24d0496364c2db4fc18d521c3c2ba4f8f8f261dbc2844f8b8c56184a7b0c4eb0a113cc624e84e28ef70a847be426d8b1a12a413685f70bea1dec2ba426d895216341368c669c130d9c1c1470989e21c226ffc62b0829367e13c81110519319e24284a908d131662d580ab046d0c1e17a830700692e362258c0e8f3f0244047879e8fdb02543908b8d0c42214c42b854b0fd92e3629d80950e420aac4218b8d121620242a28fbd11ed2e3604a8b8d0a7a152c7de8800971b0aac29d8843012a2034427c5411f7a23ea422c621108719c4321483f8ce2114432247738122022c01680190ee60df2408c5a706211ef624d86770ec11c262aa851c89af147c3078286887f06fc28843558c42190a139c02b03cd09c63088288843b319c26b4095812a308442b4097887e3cc204ac2ab18b20244046861510220afc10e8f611f1e1f3c4248d9f107e123c04a884509222e3423e847f10861294301860d0c3a109c35586ad0f5e1e4c335862f0b5a14ec2974095907e123c7c782bf0c2a057c1dd86ab0ea62eac235839302be20fc2478f8f0f7a0afc0458081011e023424d8c37109e080c1aa8d3f0e12025404b827304e23eb26f8c49b1f81367e33b8569093221140af808f011a37ec1018761109d361633b9000986f0244045859d0701213630781d5050d20be38d83e0843b204410e882e907b128c1c0482f89920afc30a808b011a3e3c3e78dfd1f1620fc24586b70e3606340c48497020620ba10ec811057e18541558481091a21347c7883f0d5615a43a9884502be40dc42183c5107a0f14045808f011a10ec6a38dff043608747048df11f021a0c0aa483d884210d47c0883c909b) (ReplayFast.packedGroup 6 0xca42528c6d00d601a466e8cb909a6101445c439b8f861d62192c4a518da01ac0348cd91a42135465b83ff11710ade19282b707361d6c376476b849207bc73c475b8cee19cc3ad832d09b20cec757475b865a10340f7875b01b2309a3adc06b067637421cdc2b7064a0e6c034867f0ed610341428ce503461bb433b867309b2336468080df03d21d6c1d288788ed719fc03483290716126c1428ce709ce01b40348cf1034619dc33984d919ba340c06f81e90eb7017c0ed87c11f311bb624d84e68cff01a468483291a19100e2d28662856f100c1cd8069056e052468744d9818602cc13542b787360c94201867f063e01a426c84db06420524225845f056e341a342c0c500d2009c839856d8d0a15b233fc4030dda0e6a300c48717d9100e002832507360c7c20184d909b6052422582b71dc90fae0138017063e0c4428180d700da0cb419e8ec71cfe05841f545b1804e005c4084403865a052476242b7804e005c15b8310864b100c2d886011faa1f141cd831f00d601a402f8027002e0cb4192867f02920fbc659845b06220fec2a888e507560e2c3ac467f8b620cb4034867f0d730c84683467f873605242014325865a3f54034867f029234441928d068cff23a418f806902920fbc68886b908b5100e33f84028e2b18bc6258790880716c43008fd511d201a445184330e2a100c1908d16880718047ea88e9114610cc034871500d632e42d882e70e8e18d43c9874107ca0edc20188b9083618ac4234715865a16c63008fd511d20e6c03485b10cfe228c21987151a420cd476a471580d2052481346ed80d2052468446b98a86152447086ed11c916c6300839b0cfe3f544748069114610cc35c85b108191ae618f806d00d205246848e7f067a3b1c0b08fdf0ff519fe08d839a8b63348476183c1850a1ae41e0440d80da3ffc74643c1867639c21dec33b067a3b821cdc601073601a464e833d1b56367419d8da70c7e0ef447487c5066a036c64d806d1b22017c2d8840d061222e41e088e08b6301a464e833d1b56326c0368d91063e058435c8d8a877b0e6c0348c9d067a36ac19d8da701b6326c0368d91063e009c00b844b02c20c441de8d8a8783187431787930f221dbc3a48f2d081214341e083c30076068c33f85b087370cb41cd46b983d61fea1dec50307790e6e300806907361ae43e283fb00d6324402f838b1926037c3ac46b980d601a4220814e8a2f0ca4650439b80d2328c035839b063e053c35c84d909b6112c64d901f0a2e198a35cc069202a328a300c4c90255002e3918fd91e8e3f7400581268bb313ac2c7850a8ae713c428f45378e2a1e6a299c56509e2148a28ac0c30166177c2b285a904cd107e29b86010a65103e24f8be4877b00ec35c4161804e005c3ad412b863e01b40348027002e0ea40b0812b1a1239fc19d833d1dca3b0c76383bd1b3a0fbc18885030a360fae7ef8e67007616c40d185d8877b04ac0b080691a120cec7728335067a01ac6e483a9074e0c7c2b98fd501da22b40348d091d8e3b0c0368e7f004e005c2d882531cce3a9428d8311081e15941f687aa82570584035812b0ed6374a095c12b02c2145406280c1077a13146d443bd82560c7c7ea83a902c20ef420f845b07b20cd40608023007203b43b58e491dae0fac1f687851ade1efc0b981751c3e0dc423c816a8f7f00e408382c98d6a0b223c2c17b0f091dae09590148e7b1cf46f581791a9d1cf60bd81751a85107e19d80c50182107a28ac12b018a03041de833b0292107e2629012881f162c2d188fd120e23cc2758f8f0c6904ae1fd83bd066a05841d183a9063e01b40358027002e009420f840d02560c4464d8dcd1d1603b47e486bb1e8e1a7c34b85b104a639b4756851503a9103603580690876053a095c57302560fec19a833d067601b40358ed51dae326c6e68ed91d16103c20680ed1f923d1c34b85b11cda144c3b54515842e08bc39e8d6c82570fec19e833b0ae601b4035812b1a663a3c6ea8ee11b56103c20680ed1f923d1c34b85b11ce614543b5412b87f601b4035812b1b7a38b46c8803901da3f2435d86b300d601b46de80ed0182008c082817302ea05a46fb412b8a36140c035812b1af636e401c86b9834607ac2d885d98d261ae40e2412b87f6017c09582170bb216c46c580ed1f921aec34f873d1aaa0dc43ac80891cdd04ae06180b302561a442d88d8b04a6398c13182a50f7d22b63488fbb02491bb62a886271fcd1a0630d866a8bc30d9c2c1441f877a0cd419e833b02c20ea418f83fb004e005c0a48ee11daa178420f83108bc301ac6e8806d1d1a146c73885b10bb31a44095cfbb0255107e3138ff6877b058403483bd09aa33621dec16100d2348c1de83a3075203140608d210292327420f83fb0989107e034806b1fe632da1dec069018a030404480851a3e331418ec4750985092e2d58bfe82c30e8c1d483a71faa0ca419583210496241c31a87930e820584456848b1ea60f841de87c700be1b9418e425b8e4e0c720b0c32d065201a40b08ff51a190586125849f02c23f541948321065a0c7c20f843b0292096c06280c100d234641fb83c7097d107e18f80691a2e096e184856482c33f541d3824b120e0cac19486350f261d0419680691a6634440b0806906560cb41948d0b1a5d0586034832b06520cb469783210746)) (q (ReplayFast.packedGroup 6 0x338226cc25300e201a402f8c7f0716037c1d284d9076717241d945db80d2020c19582b7191d087e1928371063e0cf4129807100da01a410f808318fe320c642832b074a323c3e2844b02c232040f487ba843f0c941b8825300e2071403485db19a631fc1c58ce101c2042601f806901da0c7c02f831305721acc10f8109199d176e192837104a607140768071018201a402f80230d7632141c580df074a1a3c2ed8405033a32340b98cbf0d8f11d40b546bb838a00fc0698639874a18e2347c0dd0259145633a82cc86271aec189904c864b01c412980690a2a0c9425887c301ba0714076805f074a067c2ed82ab0f81176e36c86d51f860964189c313024d1456129833d096201c40e2831f00d21f0c3df863f0a2a176c3638533042e08bc347803f02f6034c36b45db80e201a412981c509620cf43df85db0dd60e6431f87c30d0a03b418f80df074a0eac39e849b0f891cf602f8fc48dd70c8468e46c7818602cc13345df863e0eaa270c5b107b3136c33143a382f605d46a3433f8f2a402a19ec1c502060cfa19dc6030c220a72129c32d00e108c67698ecb0ae23a5a0b6c06b02a504962028126821305841ec810881330cd419e8ed880e305b40e280711c76094c7188099024a08c403484e1067a392c15b83770745049603484e1018602cc00b80ad09460cf472582b70bbe099a04cc0391a9e034419d81250d42026410b80c301661f1a092c06b1b6603b409243a3866a391219dc0c1004605cc0b4873c84a7071403580711b6603b40368e2d02da22b412940718ed60cec0b681c501ae00e418f806d00d60cd419e83a5033a1b6434a86b500e20e8c37582531b7a3a2c3638e8e8dd701ac7568eb31b821b1e0b080ed07b2041a19dc4b1074a05b419e833b0dd61dac0e280d700720c7c3dc80ed0d8d0e9626483a48f7301a4270806b1ba2375431f84a307551bae3b581c5020601ac034814f0f7205b406b805f0d821324375838d1f52067243cc63f07551f1e15582628ed707140b9816d066a0cf43e3876a902312541c047c7804603040b4476b82ea035c03484e100da017c39e8df71c1a3864710837706e20de470d82b701120e247038fb904a51bae210844b0882115c3ea87d70fc20ee430e84090e3a2f42360c3a50fb512c60e28103202d101e0bd8f970f490e8e3b58e7903d6398a0b6c069038a05b42038d2119b20e8c264806900d632dc07681271f861b6436186eb09c203040598023002e037c0ce817302f605d46458cc5015a05ac24d85ab08ba198c26d8d23071a12c21d1c06900d632dc0e2816d19b203b40938fc30db2037c1d2819d02e605ec1d18c8a874b134c09543a381be01a40358cb701da049c36087071e8e017c1d18cf70f8e0e9c1d287c520a90e8e06f806900d632dc07681271f861b640608023010e04b41d1819d02d205d466247c78166005c056821700da01a467687c70456339468081e901ba09523d2c17b0f491f1e0598017045a02b23d2c0d301351e3e315829c880f01a403584210206053a0b6c1c5020605b419fc06b00d2053a0b6c33f080e126c0b64407838a01a419f878f19b2037c0358cb708ae108426480ed09b6348c203838d0f4a067436c81259f8604923d2c33f0cee01a42648b9d038a030c059817f02fa1e941358d008f4b037c3d285d3176222023d2c05f0f8e0eca0b6c1c500d2336427080b3002e198c0b6817302f6322c2d580ac82db071403480df00d632dc19f84c900be067436c8fc302d91e3e03484e10f0b19cc24d87a48c7305ec3c74537807e034c3c245178c1a0fda19fc0691a1201ac65b88111a420c7c0138017067e18fc31c84510f7e3f9c188433f80d207140358cb71022348466c853709a6101c1fd8103063e116c474833f05ce127c1fb83c70a2d0cfe19f854f0ff514de03483fb018a03042628d22867f18bc29b833e90230ffc214842d1faa23a23e1c06919ae0c8466c47bf80d21efc68983331a491efe19587ab8642346a347c32119110c961908cfe838b1a3c0e28069064a1ae4684475b80da189c29a46e380d601a41908cb4864b0714192814919351a8e25183f68d1f0cd419681c5064a3af40a48da287d713c428e41c587d60c940a481c48d1701b403480df19a10eae28a82b7858a1eac26c41c5856e07141cb8069065a0cac65286e30d1e01a43ad851b192a017c1d583b301be324a1d9c68b07650eae1d586a28eb7020c0448c7906e2327a351c06900da325c0d1805f0d451b8e0e2832d07d60cac0348ca5064a18fc15b8397063e1b8c3df806900be324c06f83b30e663c1c12c8c9f01060dc463c46e3838a01a419682b70d1f134c64941c587d60c9415b868f038a134c6c341c580d2327419e8dab0c7e0e3406d806d1b220c7c02f875b1fba1ac437186e9038a0ecc3dfc5c90ac90716281851b1b1600ec0f581a303891d6e04180891a720dc46d2468f87d60524192467f8d1e18d228bc4af11910fae192806907d60fbc64c832d1b390fae15b83eb00d20cb466a80df00d201ac6598405190e0e5c034806b1966017c3ac43eb80d234241f58e3a881b103468483371d79103619783231a0d0f0630e8632864b0adc252867f0a2e137c3ad8325081a0cec72384d307811d6e25284df0eb5145e28b832d0676369a28bc0690a2e327233fc67f065a0cec761475b865a) (ReplayFast.packedGroup 6 0x165c356482f85d21dd67b0882f0ee932762478c9c97ff2ffc3174c9f83ce14e264ec487091625da64dc1bf1e3932662188a8e992f16445074c9589361372649c4ab0cd53246245893c97ab149428f830d17a9323e82485ec91471c7438d861f077212ac45142998c520a6260dc61918352fe61e68bf8991b156436b4c8b8ab2178a644c5ad0bd10b8e17082e2990f154463f841f0bce0e9481a4c85884e10c45a44c839e2e089a640cf1b0c6931fe27885510a3d31ee5b8842316a931e6313852e843b12ac10e4c6d87760ee45a04c4b884e25ba624c427169530de275858f186b3d0c2854c2789d6163c7e04bff8f261d5477e4bfb8c4214e25f7c0b920e12fb6313853897d312ac5a04be78a7a14fc5884bdb886a10b45a54893802a224a37bc61d0ded2f4e11e821497a300bc0188215019641c23dac0c701921ed2483c593120d2f062188bc10c692f161e780349783128c3c98741178910563138414973b0e7c12287b497173c945d547b5842a00cc838433f867e1ed2586c3d100692b9e17f870881f7064c07d816a93d7109c5d849bf873e171a483c53d1afd23f62a984f111c90fae2a983ea91e7079c20f48e58c4214ba470c1751c2d235671784d31d51232625484ab162922e6215843515cd22b61dd8c66910f0eec633861b110d228e61a83e087370f44309433987360ce244ec0e11e99221e7af8630910310c41f443ed87da055243cc2ff0a4520fe02e8384903f10bc2118af88ff70c041c247db861a1f1e0e885228f8b157c17f834c84b7097412d47c38d5a1f063c9900a8f7f0a9414947bb8b2619523dcc58d16f91e9630d8f1c8f2f2edc2bc4795802a221a3a7c6170e9d1dce2148b1a8ed706c412182148eb310bc218842315f51d3e2c784eb17cd1d2e30d8bb08e8f2dfc2c98b7a8def10ac5d84395872a1bda39ec59d17d101161cb80448e2b036c7e8418185820602136c5af04d91c1624d87728dd712547044471877e11c2371c48517a51b7e33985ec8daf168c2f646c181be1d3a35dc0670e951a7624c8fb684a70e2412941db832a076a34cc1950d8d1a3e01f87a48497128c125468b8cea406a31fc49b186d143e2c7850e85630ac441f4639891631222efc08501122fec0438bef208241645e045db8c9a05bc018864b1f460324838800e8ba7166c5ed433d832a0cf204bc66f012d093e089877a8097012c12745b184861a62270c3a1048a033226cc4d9104a166c41444d98b52167c47744b18352079a239c7870bad1186279859b0a3d0fb63cb815687b306940f043bd8582251a1d9c2c112910e8e1d18d511bd90eae24c83f286db14fc1b643a9865a02621d2c62909e214ba1cdc39b0e8d0ce61cd83391a5d0e6e19683bc86ef0db4586854b137d0db62a6854913d50cf60808472864b06ac0ea431d832a30e215cc0d5071e0ae20c0c48903010c4e27e8034856f186c38a425b8cea17a2129c2d506ad087e08084771f05012602483330a0e0bba0edc39d0639071633681c3855e190a0d1c59d09fe0d942c1417f8ce6100a0b0c057015901c604280f11f590116042806707fa1b946c94027804e228c215889c804f10c421388b8802b01c400a8027065a01ac03483291971009e0358069002a01c4013832d1951009e038832d038a00540358069008a31ec0bd802702061b0402fc4a303210116034801500d62e2c013842108c212c403881c5063e087c1bb838b065632f41d2863f075623a4658805f0fb601140be817f0c6a23943c985d30d59017e034801500d60c7c2588071004e32f431f821f06ee11841d58cb1074a0e2c055881f008a239412687fa808b1f1406f805f0765009e0e280710962005410f8253197a18fc18f849b099201ac0348461004e005c2258ca9062205842818cab008a177c658404580d201ac0368cad034607a40ed806900d601b465681e90346011406f80b3002e1a7436a86df0f4a070c63d821720b602b20edcfb503b5087e19686e28257127c1fb4109890e0eec1f040af8cd63c343194015867a07140768071063e01b40348253064a087c00780150106024c01f80d5015e0424330865f09360fb424a81612022128c65f86c10136334466d8ccf0d3a0b6478f4109838a01c419e84b104a6087c1928015015e0354041838b001e0c7c03488790d76042466940af80be0c4c670401580e2071419e8253064a087c1c5800f00da01a400a868b19de320c04480ed025a0c7c1bb806900da031406083fb080a33cc1b684c4802b071403884b1067a094c192821f001e0c7c076806900be0054225849b0b6204ac66d8ce101120b640b082b7199e334c02281a303d202ba095c31f064a0cf400a844b038a01c4129821f0b62126c220838b001e01a4095840509b202241ec8d288257037c02f839a802b01c40e2833d04a60c9410f838b00be04ac1fd843b002a037c1d287c50eb1005618f838b01da01a402f8cdb19c2022416c8161199e01140d1825b002904ae03881c504a6087c1c580ed00d2138466d80890bb604ac1d487048bb7094c0388069018a030445c840519bd138603881c5074a1f1426cc0ed00be037c1c58fc4862700fc04180ed01a60c4c3d2436d8896138210fc325004e03148398253096201c41b6836f06e2087c16285db0c721362189c69f062518e60e2803f04a612c406a82b70c72))) (q (q (ReplayFast.packedGroup 6 0x11fa745c27d1d152fde0998dff0c222fda1f3c3bb07cd2bc631485348f2b1e545784ccd89ee072428f4b17999a2c5c5b04d238c56348a3d4c1d30f513c3613a8c569db316f46bf85e89daf080c1114e1b9c36109c2198aa485f70bec1e483f69dab16e42c2439b8c4e0e6a5a4c091169108fe251823f1d7b044c0c84e8f816202f41314e79821e05940c74e678c0614d270bc3cd1f1535fe11e82410b09351e0638fa09a5f06ac1094c8784063c6263fc67520012d2616d803495d70aac682489381da049a11fc23f0cea16842518663111b182c6944815a0e6003a3cacaeb086a0f422dfc5bf1d1634ba11fc23f19591ace08286b30e691d6e05a8b4882870a540a1829c8b8318546bf45bf84ea3e2a298c36306f50f4652f8a65086229b211fc5a118fe154411f8673039e3af211fc30906e214c410b84f10aa2168463f805705ce022c17c81cb1cf21e2c1e88759047e03040628fe70f2a224c00a8889098a180c2c882bf111a0ee45d38d47183508fe11f804b0116015c298821706e20be425183d10eb215bc27885a118fe072c05085511e5239bc087875b0c0614d42df902f0bcd16fe25185c10b7e399a3adcc551c2d0f4627885510b4231fc3ad86271e5239bc1e8800f0c251ea67948e6f1d1d14c61b885310b42028440a84a3001e1ea464348158a6220542d08c7f011615440e582f91e52043c02b80a10bce17b42e085bf0cbe399a11fc309047d3b16314827d0c2514c62d081cf18fd08fe27885510b4231fc22d86271d8a08bc07282630b8208fc2984ec588b6189c27885510b4231fc0e5824f0bce17040f385349d7b17b4647903e9d1f043c1444e8d807201ca73cc5a1042639e42e941e983d2338c7f58e589d1718ac1cd4e798b1216f41064e738a3e183c27a84f7051a39c608780349cdf09dc13c80348e9718543a5427d84f609f267ec19702a907a60f48cfc84fb09f401a4e6d802a1fca057c61b015d2c5e2558b469193232458b4e67806a03340b1818a9cc7059423f41e983ea07a46754e49823e0a3a722cd111d5607bc7434bdd893a2f7271dc4a5067d38b63158f7e9c4302ac41e4d0582260a3a590c61105292bc66828a7895532aa45588abf085e2b62554caf1086610c45544b17962e12bc5904cfd9cee3fac67e4c19893a306207bc0f701f2184a0f8c1f11cee07cc67e4b9789462e5a70fc65f03152e9e24b847883e307c40fc8cea867f0cfc34043dd8c36185c63783dd0f850d7679d8ba706ba3d024cdc5451335386e551842d156538266198e089c330eec24386409c2f044c0c5807f0f6e053a706c7b70315382624e82fd1f020f24703865d06f63d0426f4e07893a139a40ac015102937b610083510af515d627585749383150c2a2853d138137ae2ac843d0691374e31485309b9b15144dd4dc18b5e31ac31a4d1b88aa2faa3bac14909cd190668d86aa88a71884229453f85d214fc3ba44538cde114c3204c698c3e12bc1df8c690cd52d2605c84c696072c0c7b58b48960710b466e8b029b7b10ac58c46f78c2a1bda6dcc6270c260c4e27d83129b67168c17e837a9b57333c01a4da985ee0fda6d3c03303a9369629e8da3867e338264dc4eb0b1e326a640cc810a152876215843114392ece2158bb29b3b15044ef4c9b8a8a326a6c5c5a30709361e7a886349b0706fc6c18634946b163c51a4a258b2e163c5124d839e36360a6bdc11d1adf029c02f4c25894630926b6c059038135562fa8f0e9aa30b9c1c14a41948216342c8858f14852d1625484ab1689353e27585769a8f122c2428ae88b0f1aa4275858699bb0bf466e4d43873a12fa1cfc39f05c641c269cc03307ad20be217882e986f185c61b4d35848e06ca699c0b9098934c6089828c976718745d94d2f879e3ca2696c24d136134ae1e782e4936b09344da4d298556400a693c24d0bad348e1e786129a4316bc66c4d1f86a20b9c1bd4d1d85463df268dc75308d5346608e81d30519345e154864698531ab46144c018b423002672c1ab19c91486278852093d718744f54d158b4231fa685c3bb1e1d1e3e099878e98ab13c462a4d0987763e7a683c24d0445341654a842f14d90f9633f83e495e32adc21a8aa295d729cc2198a6491730d7c1bd475995d61d6445c8af09103122c4404d039ca2134c7784aeb95d634146814aeb962e2cc42168aea9a0b109c2198af49a072c1c2128b4e95e32c7c2148af0976318545d84cf3817212fa5c1c08d170533be0c880e3029d33b630e8a5099d3032c05c826699cb08f41074ce18b5e1a02524ca490b2216345254cdf8b2216345004cdd8942045422783f899b712bc3404cd998d6402a573c5a715cd0ade255842b056d2de6257866a82b305642374b0988b23ce2524cb7f0b2a2922523ca470a7a15245844a4796f2150c5874a41948e16542c98a40948f2de42cb8a4699af014c0564cd3891a12144bd4cd1885610d457c492d9312165c4964be989522fa2667c62909fa184a666c4af09522d3a664ccc916c212244c34cc9890a12344bf4cc38a8626ba65fc485122932f64a58485129932ee2578b48996f1d9c3194cb585ce0fda659cf1b0c5d32c656c848d12a932b62d084f10aa21472655c6270c2532a62c785911255325e2c78c9684b7169412d4ca5994a12142448962994b2c84246896098df163c6378f609947) (ReplayFast.packedGroup 6 0x47c45a848b113101c60ae880d03e6213448288850042023c03887211066080c14f8e7480e3203429d890b0c5215047f288fa8043018405f80bd0176008405880910116023c046827309020aac7408d591bea39fc73a8dbb01a200dc1c882d9040a01c20bcc7e5101a2134482815d03ee07e40f980bd005605e40f38cc111ba2fcc33b8c87853e0b2a5f9cfbd17e511ae1df846a97e702f4058808f011a098c41982031cbe3a4c6fc82851ab923763f2880d11da221424682c1109a241446e88990b1a16444858721106523760468619116a15a414f88dd02be2fca44cc84d120a321c485854d15ce2262643c721190e20ca660c0bd0056079c406906911f5213604787c711f615046d9890a82f31f940ae884d198a3304045808f011a37cc6ab8e5702f20a146c64cc5811602346ad8df71cb605e41428d9099830574045808d0662330415d8d3c9983080c653c0d11f21056e0ad8fac909b0184048808b0102023c0468e811ab237d473f8e7501a200dc0ad839105b208147d646498b4e3e320aec15d0c9214ec1d2884d194e3ef43e3808f207624144198203110a0a7c67a4ca78f8e02fc05e85c68c93057429d86490f8e02fc05e80bb004202c465380950e4209cc2e3841e994f3ef4747464982ba1924442815d0a761f1c05f80bd11fa329c2d085c6994f13c43108535096215ca324c08b011e02542d4823682bb057465388570162006403f8459055e1922657c49108fd1926048808b0a76192432e865f0701329e0ae884d8c521dec150827502720a5a35dc1d51f450576662808f011a41ac426848102ba1aec65382bb195d31f639386b08d77023c04686bb19960aec67d46bb8122023c04686bb198e0aec67c46bb8116023435d8f57057631f235dc6bb0e463d1c202808f011a1bd46604f578d763f641cb8067010203547ee415d8122022c310802d003214ec0ae84531eae0c441be415d812202fc0168815017602340ae48f38c4202fc05e8091011e00ac29d86430cba19b43d088f2909b188405f80bd016202440458019011e00ac29d82a70546190c32e866d0f4209ac4728237109941ae83582a110ad41ae42b88fb0c5209d414a880d20d31504485888500323e8c39081c099ef197411b4cc5811a331404782bb19ed05760ae849509852f562d38bd4a0cf16bc47450658c0a0a1a831c5a70a39307e2d28c1e8a2f127c184851717c532ce2a1861d1965418601883d31a7f2ea469f8478a0bf2adc2468946996732cc666505d92d6122c4c3505b891a122c4b24cbd997a12342448acaa0b30bf41c2505785ee14c21afc35f096a11e23e3c08f01221e2a187c5a9061e1f1a669c4f703922f8a5aeccd3130612245ae50538586123435644dd887a12cc26e50518e420252638c59318e1412634f868e8e2b036c38a50478096053a7bfc0471efd4116314829ca087167c81ec4f90b0940ee1518c40a073092411a502f837e176218ecba9063a11e276bc2bf1dad40b603781fea05709942d481cf0ae540a62d4851ea02f127c18483f09d173a2c01a500587420e745d24f758c563dd2398c64d20090d66254868085df0b541ac873105dd3d6e40a82db001d37a680783b91eb536ce27c8db29a9b405c6f48d4ca03f16e45d2501782f63532590c6031641380e04380851c051ac606f86b0a02b091410a4d5589521ebc3a98d550cd5362624f83f89b03186424786ac9a7734ec6c081771b1135366a681751a8137a60bc8de8a027151c5be427384e60332808c1f900f1400601d80729fff18b42b24ff7806e01ca69fc19502d11b8604380851a7d1a9637086a49feb167c60c47718cde139a121c0df0ee106c60d8824303cd3fbe0e08feb84ea0a7c02c828884230ca41084f618b363d827f3c2530ae93f8e1b38ba8895b16cc256866a9823129c6084fdf87120ec27ebce6f006a042c1444c3d854630f26c3c3b9084e361a7cfc2751f3d0fd608d844f07e93f4608f8f7c9f8b047c607436986d211e27e0c2a5058d3ede14f8f7c917f073c45f4fb589123ea616086ac9f470a7c466423589d61c0c38782350a150b362d782cd0492336228ac25d0a293d963268f649f4301745a44f9f85422f827ccc7b30b9a19aa2c3c6170b0d3c2e2138f0b17993e5e0c2816a9b270e5c6c94f8f871610046c94f8b87220b6418a4f7f85a60c8c1ef82ec9ec313cc2c243c381da0f0c2054f5f86a2160a3dfc06d00d61efa7a9c48b091a1f527a8c15f206d3d0e2d680ae8337035c0cd8fe300e522de42384ab095222da444c015095622227a0c4ab108132de2458431196d3b9e1ff84011dcd3ce67a8862e9e5b101400142359a9e06f410082349e3f169433a825d0bc91f1603487c49e171e4c5cac741201d21ae3108b950a69211e435806d00d61efc42348e98a9609342ca8cd8916316841818708804f0fec01388b1084623a276acf23042939e624b8e789b67166476a4b9781562e5a2bac58f0ae9353e2c78d4e994b127c6d94c9d993a32923edc5ab0fb52e762bf8b9c999b163c7b04be38b4e2f8a375c59d0dd530ae2d48ccc9737124c61546618c4a3c2a1bfc0631f89002e031800a86fb0dfc330837c8e2b0cd401e807280071c541968f471f9200440018b9a9947185c6514f1b837a1442064c0c70192171a78bc5850b6214e2789c08b01220e0a787c08d0122)) (q (ReplayFast.packedGroup 6 0x22e2667c4871a1109ee13d8cce8ff719b47b6409f813e1fea579caf309562bf25f2c47517c93dce02c8f72984f08bc6134c3f893630fc2734fc18936169c17f837a992b19cc64a4f2d8ce23cb27d9c34504953eb608d843a9ef311447bc47678b42157c2f643c18ece0f02258c1ab20290f0e2b9824709610b2630e8431091618cc65b87930f221d043a488f7201e0f0c023810501be0b22721c5cf1c8501d603a90549147122c4514f978b5a0cfa635c619179d1906244815f0c811f0e63586308db718543e145b78db616da271c6730936138a584c55b1611341e2ca8d069b8316346e04a118b1e165c5084f9185423f5c08b8f7c9eaf185c30c8aec842b13e427e82149e8f13cc11f8f3985fe3002797c2a311993cb615682870c0a19122dfc2750b7d3c7e24689229e37044c0ab48fb8b3623ea74cc1bd20113a4e1e68bd69d1f06f44664e6b9efa35b66b688cc8d4b0e2c1d8404380860bb4352809a9cbf0ee430e8f3880070e2c0014e5b85fe148272bc2bf1241391602d878c978b015c3c640f981f22f1225cc4b909bd388633982ab203536ae13a8f0d1b551cc62d2873097732f1c0e78ce283030b045dc818082d703d40b54e1f87aa0f4c7944e198ce6308a40ace6f102a184a70ac443083537e62c48371047117862ce85e09bef00cc1068213048a068a6f9c501194937c6017801b03a92ec61608bb08b0f163c2c34c238c96308a6c8c4590c4a191a60ac6750b4a09742f641fd8a96305481881fc8b7716f42dd4d8d9cde0a326c4c30b0255357632f83849ab73fac7d14d57823a0a326a6c2a11199350e1508d3d00b2013c0a94d3d806a042c3bd478f84ea1e3a69dce990576385269bc49909cd3446247895899f72d145af4cf98c520a5a5f2c1951a85242e036890a887710ec5f24cf784f2043c6014cf585fa3622671c5a90a45332e2ac8f1e998f0b9c78d4cc585ce092a660ce1f059d32961b387a699170734090828c98b74174247848d166130fe32e837a987b186470c4c318b563882613c0e51fc2128c8118bcb04cd306e07a8f969817197c0c84bf781be1eb25f9c36117e316745d24b83816e079a485c1a9107101de196807692030e2c194840112020034096490186521004005476987160c843b448fb89e6148a479c4c9098923b634d86e90ea123761c78fdc916b0e241d748b181ae01ca005c00b0629227634a8fd9209d1e76190879c91331dec258489785b20c5a44ac5d51fbd012616a80489123173c44e40e980fa03a2445c38d186121de03480e7019921160438fdc90730a6c62d482b81c217541da48179a9a34da402ca5d0ff3293c2188a548fe3128c1bd47e981da0dfa096c12d001607de008831483db07b47358e8703d634420f6c1f703e607b467141f79cb207dc67547d39d0a36ec73f8ceb071a3cb20f8c1f11c891f2e245848d122100ae24a802a8f5716642dc85e28e0b0cac19687aa80a3014403f46bb88ae111425e401d803a00cc188402b8b32302a010c0b1017a1f2c3f4821704c614ec0108817005616843e3870508ba0afc43b87f10b2232b42a782e7108a216c3e988390dbe0c0c1dd8c1b05421aea3f4c02b11e600842a7802b1f7a1fe23e9c85b116221823e5c8170056008439087cb0fd2153c3fc47cb902e1c840158095049e0a942818705011e02343e988051e5e1f2a3e9c0210a9e1f4c01587c710551f4e010854f0406205c390802b012a093c1528705011e02346fd815f0fa521ce1e28caa8d77108405f80bb09862fdc45e402b80421aec2a2802b0fe1213e24e8d1a908b024424384851122329446e46bb90e600ae00c802b0d75205e01088450f8e008440b89010a9220ae5738894902f205c57388970041205e3e38fbd1056213c44588170a76008444c81bd0c2a0afc04a86a904be3b5c1248fc0902f00842a488169133169c2b9488b89061922427c0210a921fe240bcae710b51f4e57387d28ff32b9c40b47058e0a15a43fc88b4909b044c5c147ed837a0a2e150828a8d771fb442686ba8e0b1c143fc88b511f6213a3fcc88b00411c1642687050ff223b2382c021113212546ca867708c61c1247dc0910116169c408488b91f6222a3fcc8fb0ff200823c1c091011e1e0a45ec90b084e10c445e490b914210ac45248fb892a37c46ca488b91f6234c3fcc8331116153c3fc48fb804215143fc48f78772109c1f148f39f7a1fa246cc5a711b123b600c802b0d761fb21d1c3a31a7523766f888a4912312146f88890900b20143e3880091b3127c1848f12912f225c2a78808916b008444cc8d90a961fe243ec499088e2fc21d5c4470755213e01088730a7a21f2426c0210e423ef4422c8451002152c47b48459f660082207c43b0236103a419c09101160bfc1be480d8b46322a3d0c091011e1e9a1d2c64d0663124433142738b3e1e7a102c617184d07e62d58f2682f31814307852e82bb164c2c688fb0f8e241204cc53b06620262010c53b004205740bc81f90c4a02f4058808b011e30f4151826b19ee190a0fcc1790c4a02fc05e80910032023c015853b04ea30f415182870c86075432e87a1074905e615788f282bb14ec038c2ab10890086442880d00421c84427890a804301c40ae880d03e621344828885004205e47c388ed03ee07e400c808f1066164410182bf1f460a7c7db81c1187e) (ReplayFast.packedGroup 6 0x8de32683d4808b0c7c25284e5100a01142698db4827701a402781a9043615540f380bd07ea04fc06381c10a4e156c03e852d170e01bc11b84a50b6e095c14484e51f6624cc4028bdf027636d4309817504661a1c6d6425780fa2e1c13f8150808b011412b45b7a06a095212bc6691b8d011607082571bae37846d780451b9d08de034804f0352086c0f380bd046e0fd677f83f4846f01a402781a9027e079c05e84bf0196031c2db82370bcf131c27242378b6e06a40f380cb017a013c293852d00d2124411b82331fee205212bc0e1071e095c39b8fd9062e37222dbc069009e06a409f81e7017a12fc06580c7206a14ac293855b00fa1c942968b87090219340a8827f07ab184c119c3d5046512fe70a83cf1619120625f8ddd1b8623746f142378352079c05e804f027e149c03e852d170e01a424b864d02a2062c13f81650c2608ce1e98034827f06a40278555038214ac2ad807d0e4a2e1c29d821b00d204e409f877b051206c481a81e709021844737904304aa031c1fa82371f6608cc0de8b930a6224cc2db895314ae2a7461b848f09122c9a2b8c953193a15c45b98c3716dd16de2f385b70b9e38140ba8d988b6f23846d045718ae216dc26a85e79c8638ba2dbced10b9e3a9a2b8c95314ba18542b88793202a1ab22b8c635086229da11bc0c71f963e7411b8b930cba139c499880507450ed61708f0c86ff00c40808814848f16ac79b4243884e10c44e8421b80d20d1410d802104860dfc1a181a905e2350a121c3450436008402781a900d2079c12383b51f420c4c4728242876b0d1417f81a903ce091c81a837f0dca086a121c3450352079c12382ff0362013c0e0837f206a086c0278255042e0d142f3834300d23c146f780cb018e0084372803505e6090a12ac2ab058d090e2db831f195e15c478184c9117605a40b98255048636c444c8e308487037c1da87390d7e090a12ac5b701c220ac39d870704aa1b0c52b46e5809e0d140bc85e700d200841a1803102163f5c7b782ab195e20e22dbc38b071e0e2476e45718ae2394c7268e331c8e0e3c044889701c2019c372457199f20e3c2b88dd91ba2022444b806718f915c61c780df00c61f0c76d8e9b1e4215c42db47c380c621143e18e9e908b018c06f8087108a222c3588fd90dd2225c1da88f31dd533e606f8de11d463b8c7778063010e0e2c3728896995f38e42ea85cd1d7617542e68dc712023ad21bfc345035204e41bf48bb89ca32bc263489988022b1a41ccadd1b9a2b92361c54514b90dfe09f836f9efa0a240f3824702f1086e1bf889910720dbc18f837f04361b0c45d8179051123762e78f0291770e2c033813f1b6e376c3e1c08918fa225a1b7c04f0f8606c417f81c106e20dbc11b4899848e226241cc7c320691b0e6ea813f1d8d095e1c785cf0769086e1bf8343063e086c3e181b1206a392c031838b0d863944200831b1fb2224c6cb82571b351b0e1c586c31f861c9c41c8401063520e60318eb91d42095e070884484370c7c1a187c301be018c0d481b1206a079c1238cf910723b847508ef50716021c2e788dd04ae3f6410d8dc506e235d241cc0df00c613544808e9d1dd2021c1c78fa68f871dec1bfc10b035201a47d0800f00d206a445d87c3010202340a28dbf10720d0c06f837f1d8d371618d889708023bb21bfc38b12020dfc0788e24917718a445d4cf999f23aca6dfc139050a372a45dc83906860c7c0d481bd03ae01bc03481b1206a079c09c8f05048e05141638b091c2a39046f28dd5117637146df838f01be173c03380872095390676385e703fa10047674cf992023ae20fec9b315922b1c67681fc9073051472047c3850620e22bbc13919f1086631887931f361f0c10c85769e073c0c5bb8b5908462cf2103cb6f09562d4a0d2c1a5040d377e2cf8501041616126a3c6152031225607083331129138604784e097070e2406f8f07177922ee26a8dde91232e0c03f4781871e224235ac0c7016a22ec6a3440781da00fc2034105820a1ad43c04fcb9f96062282ecb932022030424a8ff71cdd415617885308deb3d2437a4fcb9f96064a0e8c5a90abe07446158306a09f06541ce8f85006241ca0b0c38102c20dea0ddc20b037540c61b38bf0a047113c67a501f889e30ca6bec6170b263ea2661d01f0f252bf62dc880c92b7256c2448afc8ad710c4300451d8aaa15ca1cac56b072907460e8851c9973163c36d4ca1994215142a78aaa9943330c4dc45258b8a2e920e8cbc703a2149209dcca10276051465c4ca19afa04fc650501f8e82180271cc5d50b9a38e24a6d05f091e122c4a6501d9656163c596501b9532163c54e501595ba163c5704c3b8b02184a20cc3cd18762e6420c501181fe05ba204c3bf095e1022086c10d023200d2451c425114538563138e149203037c4804c938c3e324a7fbc36320c13b5e2c88ed69feb03648084e678c1a399a704c4471c113fae1c8901c8e6319d43984d91855236423cec38b0f393f7e2d58f649ee308b47b84da9893e36a21afc49106bd2e062d18b809f2b192c7fa40d181a23fda6c9c3fd1b251fee2d187fa9787124c5e14f6d8b32407a370c0830dc1064e0c98f949db3195c40643dd8b1e0f724f5c61913d514fe2c7853e905f122c4174531892a14c270bc64d1c2d34262cc8ed888c7126c23148b9892a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5408e8e70804719cc2f1401783c6374a00ac705002a0ab400a88450fa611643828f63002a3f544448846802b008c382806b00d2005c29d80c1004e031442387f70c3a10ac31787930e82005446e8103022a18e43fa40158182005c29d80c5108e009c01187f70856187431787930e820054081811b0e7500560608017018a211c01380230fee10ac0b48705055601ac0348153002a113c3f940278e0a0aac351806c804b0ee463540178046202c00b8069004a0ce40f9402580d20d3a00bc02700461c1406180b308420aac2aa806d111605b422188471ea61fd43fb83b90c3a005c3e28267039e16a426b40178e0a0aac2aa80230f9218540138017004a1ff4138880704ba1f9c0ea82c30b2e2ff40818bce84e314f43178d7d0f2507ce01187f283d7164c6c040c5911601b2013c027004603143fe87050d0a066e2d381de818b008c01387050cee1a1400b80250a06126c33185ab03aa3e8c3f5402780d2009c382806b05560552013c705055601b422180230fee030430e806d03360d041738421108e008c2aa844f0f961fd4013871b0f3618bc17f8705018a1ff20cdc421018201b4034834d089e110c0b4c7050a76211c01187f50fee187431787930e8218e40818fb70fd5031629e88070cea1b5a060c023101501b6736802380461c1400a87bf1075008e38287bf0182008c38282ab0aaa05a43e984431116211c06284c5108212ac138865f0e0a0aac16787d3088610840b685551116211c18f806d00d23a1468781eb03e63f84392819a8fa71c14155883483d701a40f588e08f9b201414642718e0a0aac3e6419b8fc21f543eb863504e21e4c3a086390072066a3e6c8e5111622ec44c88b70182222c06284c5108e1f4c0f788d50182222c06284c5108e01b40358fe1052623cc060802302d21c943e648f380d601b41498f408fa701b471580d700d601a43e941eb80da01ac03488f303d638ac06b87d291e738a42698e68916f0314060806d0046131414381690c2211ec45b8e8503d639a2472c8bb1116211c38280c5018201a426282ab11c333542698d0e91bb0aac0a648bb8e0a0aac35148998e0a0aac2aa48978b462f2a445c88b05561c12448c2c11b01222e22a88348aab01ac0348554908b115c41ac06b00d20552013c027201d124e2498c049057197c2f448058c220fda3e1c59f0cc50f0621583c08f1302ac2d5823a8e0f123c383416d889e046c0b646a380d601a422181548aab044c0a642718aaa32da08fc11f04e21a8a3bcc48f1e151cee3fb87c90fea123c47b4707884e403a382c06d00d620d413a904483eb07d4678457182362e322aac61d10810ac615f82c1126106ce15881b31ece09e4308855502362ff4155849f07ee017401a82fb17110ac60d98f6704f218442aa811b17fa07342b841798c1e181430586110a6a34d40bc41b38d0e113c7b386050562183c305861102360aac7be80bd012a06cc7de87210d87159429a46879ece184408d877882db01a40b6457780ba2e221d4c3a90e0a34922b8cda90069155613b8f668a5b18947bc44a189420fe2263c4f70352147a25fca1d1456109c51044818efa15d21fac04d00fd0dde4bb84af12dd0db62e685d51d75086e5238b7b17ce2dfa0f3c45b028b1d64767412d8e023b5a022c04513820ddc585854f13d101160228b13202627ba022c36d06ee15044e1400d8352013c0068891008a0f52037cedf06563bc2022c04f001a06a409f8890801b011409186c30e0e01bc10d84a509ca0114091853b028a1a1c18f804f035206f40348b090a5a15542ac85270a560704821811b02260a0c1ea903503ce02f411b82c7001a15c476485cf1d4900361c6840507ea002e096800d00150fd607080df1c5d0dfe04180891a89086e10d84810e0e01bc0a280450246013c0d480690a56079c05e80c7019614b429384bf050608dc2638ed284371c1c03781450d0e011402780690a5a149c141821b06fe15dc81a437f8506048c18f81a907ea079c05e80c7019612fc11b84c706fe1e2439d4781811a3c4411b816a843706a43838555043601a482081b11ee204ec1be473b80c61e0439d4789810e0214700473b9d623adc4808e348e73134c5c147259c7e35ac0bb8e128e0f086c34383488dcb1d6c26f4687828e01ba03ec6170c322cda037c07d00de1a1a361c3d503611a1e10d814b06910dfe11b837e8bcf12641fc4481808a0fd609183d486df3bfc1fb406f8ef601ba0fecd231d1501be03e81a9009e09fc29585270ab2156c29680450246086c0de81d700de01a481a81e70f12095405e80cb097e0fd411b84c709ca0dfc1b784811dce07f2240cf030b9e294420083ff1d610dfe1bf8f8286df14ac296807d0f1206a40f380cb00d2013c0228123017a12fc13f8527046e131c81a8255068e0c7c2408a5080fb0dbc022812300fa2e1c0a8448180c6179c2028e231de6120475b45e79c3a3b8c7578481810a1e021b7c1a906dd011610d804509020d221ccc06707323f6a2dbc08b01220df2240c1a9008a051c0a5836e87ab18a412b413f82721dea022c52d027e011412bc2a104ea0a5a09dc091076a3e42022c13f009e15540e081a90a56149c2ad807d0e4a14b45c3821b00d240d40f380bd018e032c25f83f50276051408581130506107412a816905a2011411b85e70901) (ReplayFast.packedGroup 6 0x59c5d44b0b885a10cc58c4543825e18b4060854f0a8626a20a4c14905952bde17c906295eb028c1c04af381fa0a5a2e8c48d0ba12bb622783f095d30b9c7854aa9865637a254ec5a91759298e27a8a629387031c05a82668487090c4e14573935e152c557412f825e13c4010853b0b4e418c2b982f90fad0a4e6b98e2302ee393a098c2a502620a4a536c00d1fc9299e625896294cb06cc22d47d783961f5a45cc8b90989298e27b810c948f0b6c0864a2b8582395a00fc033003e075250eccbb16b51a2e314868a9217112c69b450599a22c12097c629025e14ec2828c150d1709d414f8fa31fde0a521a7c29f0d150d3605a8d32825f328415082750c52095c14a812f001a04e4145412f8542117c0978275004214ec1a6834f121604f41454a1b972a1eca4f9c30101520df24edc65f06f527166de8b2a9387271421589c891932324340499f9ada0a224bbc13d052d0bde24f830b07e60fc417b810c8617127c1e4844f021a0c2c1fc44fb89fa13ea0a7c051029d13ee30684fb021a0fca4abc4ab1459254e1bd8bc5070124d657b842715d91a1e01381908a0b3e7c282862d008a118c3168687107314f441c491b81ea05ba479c3a104820332282c62d008a23cc34385450a7a278c4ea8505139a18ce08d90228a0b1a1c215861d091a185431987790f2614147d448f38d0e151429e824f1235237614f8fd0859312ac16448bb85e20dea343c68711762b7246ac1030ef522ee47986878d0e18b402284638cee118a45bc49109cd201631482948f8b123c24389788d0f093c34345d1895618542e846f784661dda2e8cf990ba21ab2343c8d5100a1bdc3438a4115ba3e8c0e380211ab618a429d81b3116e1f1459a84fb08623d0c2974687900a22ec37b82c1091a2b747db81030e962f24210868716691bde45d848d0a96237416086f71f3e274a483c12f006922de25284a9040e2fe45b24881895610ac0574805910223540d9894f04ea192c31484f910e6184c1e388049103241c45b88d51102152c7db81031332272c15f85951791220659a8431179a3edc3c981030e8215ac4408c0716c922de48388d50c96008413a8fa31ab63edc45d81c70c5213e445b82371009241e56e88f38a9626e2402c8f30a96274c40289da91e72d4c4028b6491cb416c247898091c309d43bd82a1083a0a1a46ec54b0b1a279a46acb6f0a96278245dc98b0a96246245bc0f919550f3e1e787be9117073401a47f5818229b21e8c64d09222eb2148c2c3194503060608a4d07a2299c0d9861b126a19d452f848f11161e543fa8bb10b2e0a42445c93514be123c30d867511162ec42c7859714d227cc24d864b0805222e21086ed8ce61bb21e8ca4d03660f423faca65179a1e443d7879314c61fd41ac88990b5a096c4f942358b1e08d21e8c88b149a03045338a5f07a229945e6848b0f26226428a89f291330afc651488b949a1274060867514ce186c28a89f3133e326c6118a6891132bcc25484af15e920ee0558f5c883319343c243698cf23c9a0f5c1b1083d030606081b31499056633b82ce818329b40228a5f02b203041b481eb084e10843ca8a6109220b36259841883d7299c52f86350f2629ac0f58934818301140ac8497018210845268113055606440258156818305641b48a4d14ce29ac52f85930b82122c3268a650cee0b340608a6886d30da4444416d8b5e05b21b4c369057e09c450d4369808a05641b4883b0842386c4208aa886d3299c52f86350f261dbc15f86530ca2302417389f301561bac1b48a68908312cc26f415994da01145268159107621020acc15911130b0449a4159808a056453648458b5a0804632415982b2293444582ab111121065358a6710822112445cf5714d6299c4208906911310840898d0502ae05443418193198105660ac8a6c908f06f40818bfc82b32934805879314ce056441dcd850f2905663aa87410ca6194452f8a6318120afc1dd860109460b9c4f9810302b107ce0f9883b12ad21162c985c09083297c2438a629077123c2448ae8906b170c2e280cc902b12745d1818b0096064c0a7480b9e46084a403c48d1a8d20160af8bb28ffb0a843f547f78406353a3faca65090a298a3f6c11b0fd91fce08d828a8fd7046c7be47e79b1200d22bbc9350912298a1fbc3f70f9a0f2c1e481cd038e00d213fc27f0aed0dbe3068538802b00541b744e1802a13823c0c0150f0108de00a82368467005411941fd802a07f209dc015027506ce00a81b28fc300547b9410d802a04320e8c01503a11f5e00a8f908fab00546c647d3802a387a3e4c01517711f1600a8d3c81f3005407c4313802a0c4a3dfc0151b711ea600a88148eef00546d545bb802a16ea3b0c0151d891cee00a8bc68e4b00547eb4705802a39ca36bc01516911a8e00a87a88b7f00542df4685802a39ba13ec01504f9178e00a8bd4860f0054183441d802a10722aac0151e51135e00a8f2a819b00540664035802a00d2227c0151dfd0da66628ccc85233f7c4f94271822631320acc0ab172e063c1a8815884d313e478b41f3890e3442096c12d0bb106d62d580ab047105b634685932072175a096c12d0eed05a60178d3882a735fc0728268818b005411983690069030e00a8290818312543b040b38b3a3d92036c11b181d01ae01e80d7204901a617b81b4804f)) (q (ReplayFast.packedGroup 6 0x126c3ea87750be90f6e0a78305171a18b424e811308ea062c0c88f870842115411f80a519be2ee42e0433388661702137c12b029f0c141f4814f1766295c1f48305029e2e3427581130c9e186c3188f1d0f2206f4146826f07b6293a0a7c483089615c4199811b07f20b9c0a78c01204615dc6598a7b091224e20a7c3331c12053a1f4c3e914ae2e3465c43e9997609c45dc4305860a0fa409583f7949e122c52a43ab927a12245424305860a17f43fc4305971a0fa41fb830510920eac24589fb1a6a269a1d5c9f51a6a2682182cb8d0c6a1e4c1f483f70c9e194c1828c05075634d468c4305823634443b78dfd060a2efc0de85d914ad0fde1fb85fd1692212430d8b5a8bfb103c08d90231ded0fde24186350bfa1e4c08d88b70ede30143e78ccd05ce0fda2fec6350f263e6c3b7864f169221242758c81172e33322fac7d51f7a073c7f48287022e1c121f4c62d0bea04ac65e8b8d0bea0fa45dc85c10b2227c21f4c12b0c5a1f540e781030226042c08b87c919760b9c17f87950c6a17043c9858d0e820fa468a8a768beb2cfc2fa8b8d0bfa32e453a45fd8bea2e342fe4b3f8bea2e34207811b20463bdc2fecbc10b8117d65c68bb90bfa29545278cbb0b562cfc2fa8b5b14ad17f620788b70bf932f657387949957337c6a345fd99da18cc2fe4a75993229d24c1ccab0916123c4c1412b91b2046c0954c9f811e022c7e34c8f971a1b6a63ec08f011608e2606c04b19d52f3e573823e8fab073c2d5828d0faa183c60647d5839e3ef414687d50c1e1f6a185c48f06152e465c98bce96b73314637484f88821bb2420c44110811ede427823e88eb044c5d1818b0f6e11d482344a181be0eba052c23f19ee300c05284a10e76181413b8c63018e032464f4b0b845a0df20a7c499023638340a7493596b612244c048b7823631323adc04b172208ea36fcb0b12690c2e243894a84c72364669830b202d07462d0867308aa157c0e886df191e098c27288b70eb51f3622a86ec89271de41738cac86570c24249412b8612298c688832b025517f65c6811b18fa3be43e685fc98fb32f424982e718de31f22fecb8d0bfa2f062c78a568f9b046c642865109d631bc64082e7037a127c3e64ba7839e16a428e41d19f7a07420b2c23f02ca178c5d3851b17812e9e2d3828d0a661c1617c86848bc72bdc2aa85e28943193424e823f0b52073c6018663014a1f5438285330c22136c16d8ba688eb044c24e818b1f82139423a81951fa5053e24e844b094233bc0a74bc18b4e059429885548a43169c2998520967f02ac5e0496f92de122459f49ed8abe396a0bfc64d092205fa4f3c9e70b2627b208fc11f1c9134d62c88d829a33269c68c890c9a671a141434bd384722f4c11d4d2582b60af2125c24b0dae30c268cc48d0b812f8e33c8fde87cb0edc1f247059f7a16a428f860f0e092e5e0de82e7172d1c1668c870494c72f8c46c8a630a2d0c163088304818318b406044098c3e102267cc49119f1084606f82108007035c00145e395ee178a485c6771c0d1ef633b890a89fb192c3de401789fa005a689c4951fed2bde27a8af686ff02141bf407d8c2a01f2688c3c91b512f062458bc082b702140ad4259893e416206ec0dd04b133e632e9056996710b46594cf1892a0c72108c38b042120be2c7882e8f933ef43e446a38d46047266ad01b0b26163454b4b97836a37b45cb4cd19d820c847634a6794ce10c4215895e998f0b0415f8922998324cc16189f099770b044994cb58c4e183c29c4cafa01605b43cc45fd9dee1a9a08fccc7023d0f6e30a84eb18de0f6c2fe4cab965a12344b34285837a0a1465a8510962b257c2448b1499531214246897894e329c42478487127529c65388489126d31f64a7848d15a9300649f8489150d212653a848b151d0eae48f848d13f50c1613b810d1b121a12179c30505e6043422783aa8f9f1f3c246884897930fc41fc83c902192e365e48b8d18fa3002650c981058628ea64bc2bf058224aa648ca2305862592642c2c1129d31f62a5853d025e26a2625c5af1925305647f8baf11e919061df84af0c81302622a8faa882b0f3420a4c05951e123449f4c01825e2a642a289aa882b110c20a4bf997f225a42468b2e97f3122c247898497d32cd42138b5297cf187453f4bdf82ae03cc0aa4a1d825e29dc29e8a7484f32fa450e4261886210ac58d41d183a2073c13c810b051903a613080e8938b32144e242798c1e09dc13c8307860e30022b9c573129d2f5651d859116d92f3e61c828897932b9c2a1411d850e0a3c08e8684978f009c1464bc5804e1a141444bb9857e27c25d9c933091e293a5a4cb4914e6123449b4b8d8a862b9c5c64bad975a27f42c789fe975b16442cb8a96972b284464b8ada971b31fc097899d0a8a295a496cca912592e1e08b8684944b289451185911665239682d88e516552e0e2238c328f972e0c3e589c886930bf41a44b0f80621c9250cc5ad06b10cce24c8fac86570f2c2aa409981320cac1998d128877043421d45738586283a2a1cb87161e15cc2a18a1903a6072c15584f1004214ec57b8724943304bc1558a18961f2e1c2a78549025e26aa50cc53b02f20a1a50bca17161e164450c4a178b1a165450b4b87825e31fc4ce854f14992e0e247848b122d2dce15587249693123c6484b0d8466) (ReplayFast.packedGroup 6 0x41447de8565062217d2165c2ab0f6201bc31382ab07360b2c144805906d6072c0d781a90d850b2e155839b058e05e42b2851b0b4e3f841c2865f05950e6e28b828686d70a0c07c810b0f7d0ce660181cf0c1e40a2193c64b09f20e6c1e7803485f70cd41968eac859f163c2c689e8847b00c4188406f80de044c155823d051e091634182c6847b308411e8d8514c908f603782ab1e3501be0d9806e83d716e40f58db283cf06c42958f60838308f467541499fc20b3a073c6850a7d032625e81c080e31034193406f80e201bc33a80c5855615ba037c07101920aac0a486b905f60aac0258faf009e00340ec865f0cee02c41a6845b0eb2039c02281cb0e4a00c406281c100de15dc2a48b1681cf3bc46818d751d2239441c6808300ca039a0a4c07105f603242b2859b029214cc35a8b8e829303243e3807105f60aac7d7804f03b2072c28d865f0cee1c941a6845b0eb200c406281c11d860c8475f407198fe01c406482ab02920914230804509fa079a122c07106d605260388bfd02923cb211ec32d1cfd07064448ecc82b309141064071855619c4249807101922f7c0e081590eb208f40228772838319c45ef849300e203240e0823d8f8e178a0e0c15700b22f7c11e83ed038207542808af0847b31d402c82830c9609cc20e823d06721fd2338c49300e2032427e845a8beb02643fa449384aa0aac064864b18ea124c61085650f16072c0e7813b07d9107627c859f04e61074170858883eb0ab4832884283df07d47fc8ce703de39920face7b03ea39722e3c05b062115be7d786b8819331fc064421b8a361c12073c0d31f4d032610d82ab0192056434180e706db0fd414740c984360bec064842508b615bc15586b905f61a0c0ec85f5016e02e45bf85c706d915be155821b0d72086c17d856500960aac7d785190a36357217dc2ab0ce1086e17d8d8504363e8c804851782f20dae1b585648437124c06486a704360ce4534421b9f6e040c06482fb04ea1a9c24984250ade1c1c155821b18aa0edc19c895d15de285c28b421b84363b3a353c49305f61c1c15585650d4e0fb217dc0c90c5a0bea383c2ab092603248068d8508e6159410d81e68927308424947059b4e0c42320c2c10c8117d61558b8d0c5a1a0c0ac81e68193032415586b9019205163418254819303240a282ab171a18b46c281e6828b0514064862d1ffe0dae15585f4828b032438387050eea2e341b5819b055605123bac7050e0e073c15583ed1b0a1dd21f6c3ed058d1dd638380c90c5a1c14353c2550eb215bc28d86a68ee70aac76747079b0a0aac38280c91ffe05165c6862d02891c16064862d092508a61148ce48d730a3c026807f0d6b039c12a45f5850e09dc14788cd022e14842fa82f9012a1c921f6c6b507d91a9e7f081cb02760df2338c6711f5e1a9a240c4810bb10ea667f83211a01026604c83a88d4f3cb40a3828e8bfb2d542578b6686db0db477a85cf1d7115de5a285768a9b183c172453f821a0a22193c3271d7d03266c280c88973123c243897e88e70aac2fa40c9855630843ac845b097211cc57d8b070b5e12ac7688ecd01920e8426244738972163462d87590bfa261c5988b4f077216bc29f8b710bea28fc4f282c30a9a09346c084728bfb0e9c25cc45b0eb2317462d8b1316ee26445ac8b3d0956187c45185fd16fa12e42fa86b70586292a2fec3b9105e0ba45544577969a12bc67d4475a04e3b9435c42fb85f611d435381b30aee143459d8b57084617f22bbc5770d4f14347cf8a9e8aef14342bb8b568bfb118c5ba457795ce143415587470bfa15dc4c745fd82063df454f457783662cec1dc8517891e0b04635450d85562c2223ac47505f510962128af915de108c58244258a1a207c2128b4a8a1b1dcc596447598423614588847516fd12e62fa8a488927361422d4475874e2dd2193cd0d064e3b0a0a4c67102910bee57182fb055e2c2217dc2fb0cde0abc22b900685f72ab457083a715ad0156593848912d1005628b88d90612127c2d382fb070a015400a8cd3015a02e48388f5887d30fa455c444189322faa1f4c42715850f9648a848712210f6e4a3848915690cce3b78f9b199a347c2ba43058f8a2c8c2448964859b2c6424789708503262c0af8b6484df245c24489d8847f344c13e423d98ae0c4c3b041d18f1206d411e8ed482cb187421586a6829f06f428640a594b20c1413780a50882053c24181d1059a29c20a7c165060a0294137814f171a0744199823f1982124a11fc4411f7a1f542fa81030216045c1408cbb0f9212e436d82e71eb616343df8a77047e0f92199c305029e169c0e88165171a0bfc30d8f370666330465543338faa02a408587c8847f29dc2198a6a83a30c1405284410226210440a8ae7029d0596052884f06090296052826f17660cca052c1d10666120c0a78305171a18b408984750322062c7c3842108aa029411f84871ade05944fc8a8b136a370211fc26f149d0746199826f029e0c1431681d1047e2eca199c3db04de053c1828b8d07d23304199849399be1b6a199cb8d060a053c13783db07d207442bb83330b22247c24989f6866733042fe833314c117f666089ea8aef29bc4fa893714be18742c8842d17610fa61f487d50c36042c08b8cbb0c621f246a3879305ce16343a0894314ee1c1c54043e98ce6))) (q (q (ReplayFast.packedGroup 6 0xefe02183be843316bc10c43bf923e250430d8c9b12190eae021900b0f26185c28184b9077e13041d58bad1f51130602183bf097201342d1900b0f26186c30b81df058213047da8fa91b02269427684410a3113b664d8441164913062c78ffc877f12e480587931b0a0eac44c891e829f16b44064043829e0b0402143ad81c21302021c3bf029e194427e804d00860eb42ce900b0f221ebc3c9875512760d642d68ba506a20ad437143bf89fa24f21d6d00b0f261dbc1b384951b2a344c0eb8685075a1834274831d2042142a1d6cca50ff2082c11941d781520c043754043903e013427e814f0c1e0b0418f86510b3a402c3c887af0f261d543b7882b09f2010c230856b0bee0efc21c850b122606fc492404389f2402c3cc86f30f261bec3b7861b12fa249c48a88e9087e09340df85ad1e3a07ec63283ad09da075c1008bed044a25b4164804290570afc494460f903e053c32882c109fa0d9c80587930ede20ac30787f90bc20f342d6888112ea24944748912905724a448b898511d216b45f8460f89d2183c74c850a8ad711841dd8cc688c30d642308c66829f13f4026814f0ad60eae1d5848d105d15ae5a4843b86ce16741e3843905fa2f0c7f181951171053e40f84fd029e1b6c2c9900b0f261d543a0861b10562a2c4a18a93087612a453b8cb71a1605d42b5414f8db6164c80587930ede2a4c0a787f90bc20f342d688811501053e1b3860d09d2183c6788f55051a0b9c0a7426f84de123465f484990921214244898490932d7c246897c9087210c24284891251210e518848d124d210651e848d125d20be242893a8877127c80587910f5e1e4c3aa8a8b10a6250c54983590b5a068c6ef843b1ea22a02415d00b0f26328c36d85931401207e33a8afd009920562b58ccf02ea304a3fcc5e117ae16b471d47f58b72332a220c44708811f3e09786da8f8f330c31a476189f21d823e2c1b120851efe0d989cc8f73080469240bb803602ea338c59b0a49137633984dc8973193433843c98ab212e2028c4ff00a101a61e480688f0318443c045d18c3e174210cc591043101ae030806a8ba712740c54585868a29b205dc0bb161915be046905c8a5332241ac45218ade351a0a5c14b0a7a266a0a5c9990a96290a04cc09902963342282c08d012211f226ec49109b90dbe629836e826b04d414b44618b5a3d7a1f0cbdb0a090a760f1829c826704cc0a841e78682116a0ddc3e11f7a06ec3078ce305f216120ddc52108c20a1c0f383e1050e06ec47d446193da01320f3c2a1014906ee17c82a108c213cc1468fbd03ce06ec39d452187c23ef42908ce30c1e13d427b873b051914861f0847307c23534052846109e6079c7de862d0f721484325810b00b640a47de81bb0e761b5c14d85290ba51ee63ea83e187c2093c0898d05055602540c880a48eeb183c27a84f7178d0f866a683e0874b19cc1d243e18b4e0f8402682ff055630721f0c0a511f60bfc1738a63171a293c1f0843314990f868058a4f0f221ebc3c98741021202945d983e1076e1cf452940958f8e025405247738b3216e42ac80228d4f082c6fc45498d4e26f2167c2cf13cd14fe02783a90a7e1dcc21885488ee7013c1d4853f0862288a3afc54113211b9e05a8cf2834b1b9c0d2474789f214e2353c6a715c91cee085811700691c1e2ca86c3849a0892290cae70b0a0be429046b99b3a2daa35ac9cf166e150459e46a7849a2852351c5950b262662195cc7b166d039e6458287038e039a00ac32b00291a0e6248b2c8cfb072c18343e587ca122424789c68487090c4f289d70846273a183c73b060d19c624a88968c0b32a449a4533931e12345ba43f3858225521d4c3f30a650bee17d83a88beb1d1c2c787b883230a3425180c5014e06422ddcb1f16523d445984181891206022c2c5a70c1e1a14186852287db185c3af407781ee00d201dc03b00ed0b2e2dd85848243030c165803482230444090803505360fb22b7c5f30299015602a848f090e25f228cc519091e122450f454d88d23bec1dd8b188a93165459a453f8b260fcc2cb8431144d14ce5b78595147514664918487124d145e28b85950b2e2b7228bca130a03164c50744b98b7213e463c449390560dea12cc5a304b111ee24b8c62883b0b9c4998a4f14a21de452e404f809e292c2c98a44881b0afc50a43f38b2e164c51e43ed82422bb21edc487091e25b21e7c4f90a4a31cc2c4439b846611ea1b5c6110a990c2e3268ff0859737dc028428f89722ca4244896a85070c2c1ed41598b3a1e9c0ac858284ff11441f9865f0c8909162a485c0818b1a146fb80c4829b185c61a41458a561612062c60f00a21a12037cd13092a365401a405186ca1e9a027c5950b2e2df2026c2ab00de013402580c50226302a026c06f009a051403780c50cba307435a8050809b01bc02780c50cba0914025828f04760134799404f80de19f40a6804f1f5e06cc32e865f0e0a0e120a6c6b900df01bc12782ca80df0b2c446806f04e20b2a08ec11d038e07345e2406f85560b1c04a82cb055609fc35180310bc60b2c155827f00de0a0c1478289206a146465a814d0482309c7e5428382260b2a13fcc7f059634a41b5828304fe1814155839b184215921cdc8430be90dae57582cb8556117c0378f6305963e7c03742cb83660b2c00c802d012a) (ReplayFast.packedGroup 6 0x93402088e5037e189464e864d04ca398400f8df11a3a1f847358b208033120c64e85ab0082156c00c82399a262382032c5a70c4a19341f584f1061a1d7c3098237098e399a020c483193a19342d38c471299003e303800f039e40a2007c65b0b5208e4007851b045a0e12007c64b04721dac326860b0c0e17fc30485a9042e196417f875b08ca119c032800f070e15b40208b9d0572199a11cc6070b52073c11c8c51001f0dc400749238f6a3e122b0c5610099247e1e3882e84530a7c7d18229058d245e30f85af16f1196629186590c25244e34a80d08d8b0ff436247238c9e19442e8c5d102c91b161918d930e461b1421b49118b9a0ec2486c45d09791e2e0278c2884ff046c3c5827e920f19bc78448fb8b2a349a3f5c2af0fd504ce22281328c87188432148b9839e06ea45bc04d155d228e0268aaa8e8f165c2a08d26838b18842ab81c48363410c0d887468f4b2e343d248798b1a2e346904077854613e432586291efa377c0c88f2f00b201da42bc5d910a706f46a64845809a2a923c5c6111edd0a76308860305391796033808907223f722dec65d1ab9106e20d8417079a3d2a2c2c5850e1114e630780a4873f0e7c29c4521825e1482106c1ab041a31d469785bd0b3217923bac42b17fd02ce3ba8aa1016629723bac5c90f1625144228775140521162e4878b128a1f0e1b38c308f532b9c026478b95421e2c54a88450b3a05cc42987c317ae13e480284e10c4e215c689882f00361ea23e1c3c7079a29e45418423180e1f0a422c48d0f162a5241fc8451e311e2e27e8a5c8ce31e2c3388c728eeb297402689ad057e193441f8aa10b2a0934429877515ce2a6c2a08d27025a1e1c54f84f90df632941008d068eeb215c0de887d15361dd42d3887890fb06fc4d648538b5a16bc8188a9e909b111c67a44618f261e443aa87af08c11d4602689ae8d4b18441e38952872f0e243a841f786421a92092cfbb1f6210141cb81f7024909ae06380b504d521063378f14847b006c11e45bf823621f213ecf7d00b2072c13e85be8c87154c321467f9c7239542e78e3687c7210433f8c6d07c521064728b1912ca2cd459582c102c920fe25188969073073c466452d8a5a3df215bc30f056e1a72306c39d098513de0548bd284fb13d409ac62b04fa04d401a430f8b5213dc0e48522856f1834187844e82cb05942e582b6906b2bcc309482f892a0d9c69f482b8b2a3844693414589f216c40a2475f85f20c3413e46eb8ebe2472296c6250cda191409e825688b33ddc22c804c88a31bac510848f12510c76228852d0cbe195c1e38b9b181e3da413d8a470639158e33685630c85207e2748c6486c3167405c836102c11f9e1b282e48f8b16bc61447c39436324a3b0c49f06f513865eb85e1194a3f8c1a6819509c11c161a887a68def05d481b46eb89163c7a242c48d090a10ac4b645eb8dd63dc465245dd906a3192165c599059514962d5805106ca08b479d44b58c961d821b4c2f106bf01441b28b0a8667193437b41438c5209f40a1829703c6241a125c64b0f850646325859f076a2e920c5c64b076a3db2086c0a90602091a062c10f049503063b58294805b16bc1994019803200b41888f12814f19341e38d1304f604343f340a189363c3c1af80cc8133010c05080990946183c052864b186202441b280a70bba377c0138c4c814f30c41b280910156128c3c481c70d0d028630780a50132167402184a30a062134089819101420c946d940a18946029c41f4099808609c4021860f014a0da404c863f09be35ec05084a30a06044c062818b1a6206546f88f8281330da422a89c10a0618b42b280c10c1e0294225863f008602646bd80c50e0a34c2050c59d06ce12d425b8f3b0142149406643698c1e02942ce864b008618b41b441b586ca00d20c6c0ab0b3a128c0da8789189a0634104820b01ea09ac41e85eb07091a0e6b48ca71a19098613086828c1f010c28184e689db0d9417884ff1a55139e08982ab1a0a35ec6268b88887726fc618441d82be333a059c6750165010e3168503008610ec41c841c89831f145f6441d8086107480587930876130220ec043014a13e431687f9078e0f3420e44c18c2e294c52d89330b263ed220ec41d1ea910ee21d80430a8a267221dc043014a192c21d87851eda0d4480587930eaa010c529893314aa057c371443b808602941b38f6c877f30cc223843a80872e3402140bb89f2167424a81d706ce344c5f88ca5041600d405d8af510690eae8048b8717f90a4624d844709cd096e2d6833281c3126c70c404383660384021851520161e642d5816d04b6013480587930b1e185c2318bf91f51096e07080430a2a402c3cc85ab02da250a021c04301c20eac6c2900b0f221ebc2818a9104b60b04148425b8972096c50c8a888757010c4a042919522335424686da81c3010c80587930c2e140c1d58a41077e013418f8291098236142768fb520161e4c30b80e10ad712347d444eda0161e4c4208fa881c3186c637900b0f263e6c2d78da51a423f9c070838d0e222ef2260c291008627fa148c04d077e140c02183ab1482402c3c9876f0c36185c161829120a6360424484c109d6176464d8219139a27745c189e28983402c3c9850300860eac52083bf0586360430b9053052201346c28b5d203e2cb210cc61b0431)) (q (ReplayFast.packedGroup 6 0xca41c580030992033c04d8cea819f39fc02d8e83027236ec4808e2a8137036c1d7407980b63a0c1948007000613247ec86951f1605dc67580d11c56033c6ac405b8006051c67584c91cfe070418640578006132402d40079c56000c264817301be067436e86e9000e026c7414007800e39f47158003099205cc06f819d0db21a5438a80dc800f001c6ac8e2b02e6000c26480df033a1b743748057038200da02bce7f071638ac00184c902e6037c0a38e830652015a01bc37101b1001e0b9800719d638ac0e08036800f38ac0018007028e3a0c0b984c91cfe0ca41c5805782d6067420080110da9001e0698e2a8007000c741800709aa38aa003c0031d0638ac00381391cfe24046dd40119f623eec18a8011024d001e71580df00f23a1402b8e7d00063a0c003831f19d6044c0678d5901a200dc0aa869b032e1ba41c380d9916a3a02067c0df06e23a040448389075e1cdc34a90011cb23f8406c8e76806f037c01b877e80f338ac00180571cfa001c03c8e831b760ffc26784a5063e05541a28e7f082e3a1c09289d10e9a10dc399854b0d8101e606f838d00063a0c2678007063e04e467583af00e7037c233405b91da1c5202bce2b05ce000c00380571b7604e41a5405780063a0c02b87370135015e0018e831fb23e3c73f40039cfe38ac09e8dbb028e33ac03080df000e110c18f838b0006101474280570682016c6fa80851fba01ae6758fd90d2a420202dcceb000e0c7c5f28e810bca1a5406880791ab207c40f681851fc1015e715814719d60e2c06f8ba11cf900ee37a879c800f38ac067803b027a36ec0038445108a016c73e805705a639fa02bc3fb1cfe00ec0a38ceb00b639f401e80d700e61a443888007024a3a1435d845d092a3fac6ca8e8117ca0d8c6fa873b010a03c40d0806a800f00ec02d8e7d0236116c0a38e2b19d6035c01e80570b92033c039869b0dd2001c3608e8480af016c73e803b0236051c675803d1c56035c09e8dbb08b60fec06780730d223eec7e4801100ae01fa067c03b00b6038c73e407f8aca0114743403b823600ec74187590f1e1e5201dc05b1cfa000403f803b07ea12f422e8ceb0e2a1a4438882531d020e7467e84c48077016c73e83fb033e00ea03fce850c5a3a0c715805b1cfa13443628e7e80b7000402d8e7f00fe086c74182db1d0a0ff406742db843601fc7418e7f065221140bb840119d636ec06d81971c56131426a839d0742223c7408e8905b20e6210dc11b00fe38ac09e8dbb028e33ac22d8e7f0382000c2028e850436171c16e82df05b61aec5d48195098a0e845fd421b88b607a445b85531d0e17542e68e771d1209041d0886a83d319b4321407f80fe051c675807f07f639fc715800306a901fe1fd8e7f1d0601fc6758e2b07160cbc10887371fb21a54263831480ff016c000807e819f211419780ce833f00041fa40e3866a03760a38cea819f01fc675409b842239fa02bc5030d7900ee67587150d223ec43ce8e7e800f16a473f400180ae356404d8e7d00020e242b6400180ae356401d8e83000e33ac71580e51cee101c06788b10002036603080dd01b1033e01d8e831c56135406786970d7e067a04dc0570a12356202bce2b000e33ac01b803b1d0607a420384d511621a4c34d869f0dd2101c06780b50d1e026c1d78d8f071210ea003ce7f071638ac0718d5900763a0c0f4840704221cdc39a8fd906b61a7c3478d8f00ae001c18a8177880205ae09c8dba80af038c6ac8e2b0d1e363c06780b50136015c0b9817708ba05ac6fa403b87d600ec73f81e9043638aa163cfd90ed1086e6ac8ceb006e0e2c20380cf096216a4350872f0e6e0ebc26486e708ba015e06780b50d1e026c7f58450807739fc20380cf01c603946758e770a1239f402b82c7007601cc7fa80391d0e363c1a083ef0146086a163ce7f0716101c06786910d361ba416383b08b530fec20880031b750b1e2848e7d1c56039473b8e7f0716019c20385d51d0e0d04163456d86e23a02163c0dd058e2162284c0e319d639fc1c580cf174113361c7891083d307a474284d31c5507a67428e7f03d23564715808300ce0e3420380cf17ee2ef2258c407122507a62588e84807733ac0f4803b1cb112c61c68407019e12c41d744c7800e22c2258ce2b01c633ac20380cf08cf018439b87330d2a2fdc0008072880f101c232ce83065239fa228cd8f08770e1c740440787d607021fbc1411b750fae0718d591c56051c0a08d8f080e36ea1c3c17302ee37d407a86c686ab04f46dd43538c2e164c35540d98daa03641a9430d8716036c1d7889d0e6d0ae63258c251e8d07be3368354803307bc00c83f680cb154c03240198f5200620d5c3670ce100662738018825b09340df85410259048609081ab1be50a9e2668ce0847f08cc731803483df093c00c41e7998a1422020c041048210ea020c7890962316200cc0191691007e2aa81ba8033327432684830032168c5e5894c8033253400c8c5b025e2fe464e864f003e23947d181bd0c3631c478e82e709d213ac2f58982803f1f2c314801918b604bc5fc8c9d0906169c3248ae709e2007c124824d08a21f6c11f82371c2e0c3c0e481e31856079c3ac875b03dd007e64e864f1a4233644c185ad06ce2e9200cc019054e253200cc2a30ab6006464e84831b2a01345fc87cb08a2) (ReplayFast.packedGroup 6 0x33e33781c281670e341d640ad8aa207aa04dc8f7002501fe33685570f5501e62ca86b680eb0bf421c869d088e0a442de83c70dca335a039c29f0f6101c61578d0480d70abc13f4067809a295201fc03f1405018e27583ec80af015c030c2af03d1015e3db8d1509c603842d08673074a0d747f085510bd901262c886da808f13d4291403f90fa2a6a01ec0b31519009630f84ab0772108c30c821d004a1adc61480df0e3a0e3c3f4840a80770eec230403984661fe201bcb8d18dd005600a83090b4e127c225811900d2098c1c280ad17de1d82018c6251a2d00262c98039001229fc2c68593152e139c27e893f0e462a3a004c0090b261634327812f00622d4446a8d868063162c01880390c96077c2c98037007600fc460803c807f172c057403d894a09e45eb83d311c100ee01c812f0b2600dc004864f11aa397a004c0390c5a16342c985c90c9e162c3288b331632287432581df02ca002201cc0310b1a164c2e4864f0b16327c52b812f0ef6353412788e10206042c08b81c700722ccc6c38b508073040c09780310b2617243278525138a01bc1f140378dbe118c4e240318b261654316861b0b92052c3518a411046209c412858b20161e443d78031125600dc02682ab09fa0c7c51d853f095a1c8c516844309f23b0c18d8fd900723a9c1288fdc807335fc67489c304ce21dc0728682806f16542804031849e27f2014cb091efa00dc29686250062191432e8c9f005100de32b845f028e3dea014c8cd039a3df4085852d04ea189441c8e450eee00a4018803700ee14ac4024037954601c40ec800d06dd00c67be82750c4a25da014c62512ee191a009c0290011002e2b081f4801300245958b3100060262004cb31001222e45104003956e000c160896304ea34a2001cb31025e006436d800b165e229400980032039004e0048a2104ba19d43258403053e04a2005c00914422cc4005859311722caa005c12f0015002600c8013165e165453982bf001200a66108ab680272adc00c89c900262cac2cb81bf00522cc430782bf0a4100a655b82ad009a18842b14003809a3e8c14f8d5b000619f2009c7a9156d00462798f388017006436d40098f9e2cc2003c2ab000700c4014802f0e490006715803d1ab2004400080611819000600080df00163a041c980890006363c39c8fdd1cfe001c0e08dbb00123fca003ce7f0026070419480068027002c74082d90d2a3f6406f80031b1e0c640048e8d19d5004673f831f007a356400084d301be002c74082d9002239f401b8e8307fa0c647ec80128023002c74082d90002134c06f839300220ebc675873700123f6418c4037863e00f46ac800109a6037c1a1806b00271cdc01b400980760002003c1411d0500060058e810712000401e8d588003000423280071cfa00047418e7f00ce002c740808901be135401c86b0800f0004741800b1d0202240018d8f07be001c675803f00c600246dd85371ab201240058e8105aa000c6c7804705da1c4c38c871100260d5c083845d02e605d407d8df4807f002c740808900023a0c0038ceb0006363c01f80491ab2034c824904c80930c7c025403f80023a0c06f800b1d02022416a80031b1e0f7c0238fdd0e2e0bb2003c061066e035c7dc800680731ba401b40019d0a000401c803d0382012c6ac403980723a1201ec003007e363a01cc00b1d0239fc1c882d9062e00e40058e811cfe0b641c8871f1fb21cdc01e84c9094100f61ad800b1d0224341ab40399cfe002c7408003007a363a000ce7f00163a040018d8f063e00e422a8001007b0fec2088f8b00f236ea01cc31f00163a0473f82d90722000c6c7834319d6037c01c8b9e800339f40058e8100020d1c67587150d221c444868252800339f406f831f1cfe3a1c01e8df5032a00040fb82c70e6d000601080010baa173473b88f31d1100f60058e8101be000c6c7804705b20e44033808901de05d401e8d5900e6225426680571cee3a2472c82410092141c38982ef057619ec2b38e75034208ac107407382ea03bc02386b280af002c740800103ee225426685c91cee3a24120822f04cd014e2ab81ee8017000c6c78e2b001600fc6ac400b9cfe38ac0018d8f00a639f40058df5010a03bc0ba805680b715fc33240578716019c06f804700e9002e02d80531cfa0c841c58e2b01be0dd41b98057185e198c26d8be507f610440058dba80b7014c73e8321071638ac06f8e8509a60ebc39b80731fb2016c67540799e92224a02dc03b0f39014e0018d8f06e2014c6ac405780ae35641b88e7d1d06000c6c78e7f1efe1c5c39b82111c55015e0018d8f00a738ac01fc17b007b000c6c7803d01da36ec0778df501263f2c5cc403d8006363c06a803f020900ee1fe840507ee3a0a008c715185a0e5a001c0031cfd001e01e88b08007004402d80070006000461780571ab2014c66b803b1b7603cc09c86ed0f9221041a5807e8077000400380571ab2335c2d580030936016c74180111cfa0c8c2008079108a0dec01d8df501ea1a64272407980b63a0c200812300ae35640088e7d0006105c25984bb183600ec6fa405780b63a0c0088e7d0646000c264838b01aa015c1d78ceb0e6e04e47ec8f8f1b75004673f805b1d060e2c194809b0e6e1ccc34a80791d020dc46ac80d119d604e46dd84010021026e73f805b1d06)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6414f8854836b022404281b50386308446d81b311662eac3ab874310aa3edc7cf81030c7223120e1cc2111d506d661081b50fc607060268ae709cd06d6475808102e6123402681b51062070405d8902838311cc47c8089010e0b043a741b5836a165425c8908836b0b0c24680850106021c0d988b30c32195436987010306211c11340c59f46356c7db81c7018906c612b813d827a3df20cec72100d105be04c87fd017905160978098822b151429e80de81ab0afc36d40bf9f460a7c7f78e2c817b026415f812f003202462cb86da80db168c2f44069811e024405e80bf1f7d012604881b4805b0bc43f3401f8b1e16345a94015803e00546c2802d07d20294150806d0092109c55d404980922b140348049028a0292036c4eb0b1e3a3c3d24069809200b41f440499b0a0052016cae7009a386a00ac01f002a18b45c68261117a1d64121802d014a14e44e288b90376074c25f800720ce038c781402d849e35340688a67037a1e4c161876f097e176445c89c4802b00545c6802d1172007c1308cb9138900b600f8015171a098402484be803f046c0d9877b0149005621080d5002a242c12780a4802b03542108b8d00da005400f8069084e02cc034861d0c621e4c3b785d909d6120c3768055043200b42d5851881672c942448966803f005403680d50842007c30e842d0166045401b82e70236179a08ac11512b902ce216848901662bfc08ac11b109902ce0218b8d0c3a18c43c9876f0fda176200fc06d022a005427580430c9e1fcc0de87a4802b01b4210801500d202cc00f8970816701a4244801f168101a61ed8b14802b005403680d50842109c216806902de1224329801f1146233c468844101662d92034c06912b225e42df896080d301a40b7c1f315ce0c12034cb8d003e228c3e6898b095e368a00fc06911b2405c1e5801e802b01b406a8115084e10b40b78489131200544b3416f95fe2b9c5b1411592e612245a1406d822a01340368e1a822b03542b8811502de109c0ce831f01aa194c2108ae71152259445380b30dda2fa20cfc463014906765738b3282df045421380d50906108402181451f562aea0a2c0d10f261dbc5c68856822b0c7c06a865308422e346198ae7059a05141ee81150dda2c720a2c973091e2c6a08ac65307ba257c44f889b0165035606a8145003201b6210806c81ab00642108fc501aa337400c40d5828a0064241842107c204541fc816f086a03520b7c61b05ce00dc00c8309160505160b78421090a25bc216895b171a0cfc5ae80190b5e0514424416f899605bc00c819d003229f446e8ac0833b10b466e888882df132c00c865308422d741bb896f091210b446588c7111202cc2bb81458ab20d220a1c751116e09345024079857e01e2053cc210aa640aa032c2c1091a12ac30f8065014e01ac0a1858d0b5e06c430b8c288287050c053c0a7028a019416081970b9217d40cf87b318962dec07d8b688287029c0a28065091a050c2c98b6302be172c634414398422b6c56780fb8c2e1902053c1450582065c24681730956187c26484951a2636540b786170b2630a42d7819d014e308407d8a58814f0f1c3268a9f15c6029c152827b0036050c17b419d891a0b040b786170956187c2c98c290b5e05140cb819d1206009459d419d891a0b040a2816f0b26185c255861f185216bc6108875004a2aea0b7c14500ca0b040cb848d0956187c0b7819d0362308456d41b1891a12ac30f858d0b5e30a430c8c21157106762e48b7b0bea01f43e2416f80ca0e9c80f88a2828b05bc0a2855b0c4216743cf84f902e6067405d8ca50b6214d20cec16f028a13e4160848d033a057c7a88c690eba1d4c2d6870d18ca080415e85f10b961aaa0cec55b1b221434529414582de1674160848d0956187c27c879f0c42067430b8593185216b4632858317f63f3c0a280770361067603283a7114505be2ce864b00ca0fec26484f9033a05bc24a836709c2180c352416f8582065c25583fb099212f40b786170b2619041d38b00833b0b040cb84f90c9601942e4848d02e612ac30f83fb0992067425e816f0c2e164c1a986410ea6236c5698025036616ea0b7c17316ce2b7c54d815f0c520a94709816f202220d20cfc2c1032e12343aa81771ea22d9a0cec59d0f3e40c41df80bb0b5a01f43c5406595ce0e9c16081970956187c03287b30cd616b402688fd156101963aa8f510582065c0268ab1154e216c0328a4c832f12342e8417b8c42241a0bbc6170ec505d637b8c1082d712641798bc882cb19c40dd4155838e08ea0a5c1cf1e5d02ce2c68b8d0c3616bc43c880701660cfa014c2a30051050655e8593136215042cf864b0992006431686db0cf23c9c1de41338c06305a06fc9ab01be27bc22c89ba82530f140d6811081bf26ec4d580d10f261d0409489d501be278c7db81030c721efa094c0df13c620244dd804d055606cc7cf89cd0c1e27a40dd81cb09ae074c39284f505ea0b945c68351110e0d8c4ee41278c9a248a092c52b0785048e2c2851c82330aa409941078c3a1dd2082c303056d03ee2b4831c81e7126c1b040f18f060b2a077c487134503b624383e6812b3ef404a40e58b862fca071c1d30cf903862d1849281bf36144dd40dd88ae1dc206cc5950489035e127809881ab10ac42240d1825e402a035c62100d5) (ReplayFast.packedGroup 6 0x165401381bb100606f401c40539ffa009c3078053104a13640dd87930eaa021404481ab103a2eac40c87a30cee1b8c41040538f261bec04180870b2a014c0de805a80a7009c30781bb1095010601587930ede01042c9805300f301e4013812f0102021404480831ab60a7c13a8fa31f6e071c0de850b09d218a4309805f1c1e359c0c2878080f3192c09381c280bf18a407b83b50069014e28180850106021c6ad829f1f463edc1928d5f1bf61abc0c28f8880831e4c7cd87550df6009c04080850112014c14f88b91f4606f402f80411052192c13e8165103611c4065881c80bf020c043859500b70afc11340538df6020c0438fa30ffe06f4383804111de192c7db81031f4609d414f8d5b0102209426c81c700a622fc0fe84ff0269014e3aa8741010a022423888d107a2238c31c81b3115100e604180870d8500ae0138083010e00ac43d88370072204c2ca87ef049a03443c986fb044a06f40df80528073009c41b812f005621ec04080390fa2016c1608275117221c430d80d10b26351c403879309061224247886d0ede092c433885f19f2247c1e380e7050a367a02dc837005621ec43a8041804e0224043879701a100e60138837025e00ac43d8081010a02240438275117221c430d80d10b261e4c385875500720af43298041037a071c0e68f1d09d217dc314846f046e219a020c02b10f602240438027106e03443c98f9b0af2063443a4039805621ec41b8027117221c406887930ede164c09785f903cd00ae015805710e219cc01c87d1093a009c61180a510ea03445db8bae8057009c43680390fa2020402081bd00b6017c4388099025e09d41468bbf1aae040c08780d110be00646c380c30f2200ac0f7405f837a06ec013405b808206f443680390fa2009c43a805b0f263e6c5d78053837621c2020c0390fa2009c316804110ea2e340298bcf10e1016e0138b8d0c6a10c400a8f6b10bd014e2ec877d175d0106013804110e2026401c824f0fa1010601c82b90fa100e63f7802701020214044804110e206ec45c80570396074c0de881310da0b0c24680530b2221d42798f3910b23c042a787930eaa1b8c01c886680a7009c30a8083010e320a020c173004e010c02988530081014e0138173008603443c986cb010a020c328864f11aa060a020c02702e6010c06887930e161dbc3f78545010a021c28585f905820af2013c1b5106e058c0da802710260b0c020808501061984154886d091a016c0c181030232218c032805310f5016e36487530d9e1c3c36687430da6058c0da80410cc221b4246802710260b0c04280890dc6017c433887500b606d402087eb10be1864367825f0da2058c330886d091a0aa401388130586020c043828b037a01e4113887b0b2e3104438405b820606d4020866110da02043f58275022e042c42f80c30c7200ae70b8862804f054c0b182c1091a009c02081b5010a022404188670dc61d7436981830206016a013c027036a02040a581870fa200ac43d849506ce019443183cd1f2620bc07f802f00360c9a015c14b005601020c7c6170f75061e0a5859f0082009c0e181b510da19bc198414b82a6058c24681b500820224043887505821d3c41b814b10e1058e01381b50fa1054e0208027038606d4420886c808306d44414027804e093c42a4027836a07a441b82a3106e009c04280890106359c0208e0e804f20dc0a9802703b618942ef8081010a020c68e810f054609d47978d4105c615547b84153804e076c0428087106e0aa46fd40cb8112021c2bc83671051017e04480870b2215ec2f786548083061468e40278082009c0c2805b9a3a20da013c027035a20da013c041004e3fec02d81ed08ee1884405405b8082009c02d85b100be107c7fd857d030e198c02d85810c7618f4065405f804e016c02f807f010635e443d85cf04ca359202fc66900bd032e0c281510bc2064a02fc5810afa009c02d80411ff621b402f81870196198c0a984d302c621ea02fc04100be009c436805b0106133c2228d7680bf009c436805f00b6020c2698d5280bf009c43685810afa016c7fd81870196198c0a9805f09a6058e33f84cf0c76394a02fc4ab11850106013804100b6009c02085b100be084c0dc8bfa80bf01040138085010615f42c0805f1a92389c06581531c16173c43d40cb8cda17a4684903e80bf01042c0886d095217844334041810a021c7008085010e21b42698de6804f30c402080ab004e1b840418087176a316402f8c2504d5017e7c180f51899009e3108041173a009c02f8c63043e07b43258c3a80bf032c0558085010635243348d4a804f01045ce80ab01021ed46ef84a30346017c013818e80bf192c61281a31bbe02ac040816300be00d402c818c8197032c0ca883a81970104055860d1e7e02240418bbb06fe318c19e86130986020c04480871ac2032c10a41ad8106021c1548d5e808302ac41d80410b560d9c41e40418102193424b8c1f008239e40fc81f308ee0d8c08e863703a206b444541f38112020c6b888750b5e21ea0f7c8670ea6021404486e283d307a43378f95024e07e20f6c7b517a23e0a093c0890106021c32685df01562ed40938bba83d319bc044808703d2177c7fd8c45209e3cc20f4cc190226115c5d1837506f230fa0dacc210369049e5e881268387176c2ef41b5836a)) (q (ReplayFast.packedGroup 6 0x4600880a480ab046402a80090222163c08780ad0936386456740558232002c3e78483022203443c9800d025e043c02a85a51c3219cc20184410242096c76c40558232002c3e78483022203443c9812f021e16ac08d8055195e049e09084fd05050486005897b1b022c9208dc00d0b563e343148275088e05ac27d8f8105fa078c304805d073e05c2088c11904ea003408788b90016234c08887cf09060c1417e844702d60fc40b884fb03c6180c304805d073d044645c8111023322e408c410f9172043c08cc043150d043e45c861501a21e4c08789790c0a3ea4088c0091599043e006812f1172002c3fe80190db6163c0048acf10d223846a6805106ca0bc47b8837c815b164c0048ad0811f210c28c807580ea2132046c00d009a294a040c04d001a02b4568400b8582023400586530ca21f6448a894b12f230844bf861b0086151406882751f6e3e8c6ad8793020606f40e3876f1e3a1764274897b064e18a4325896d0c26361c04089608017023445c81cf0582252c005897e811b0afc160892680430a842c58009193e0084047808d001a156469d40099f46073c08780090e423e92004cd5b010e0c4c7d181c71ab6021c01a82d1021e073c22c829f1f6e00341a783330bea08a43fe8f9f08c604440048577097a317c74b805f072a3b2a088c4590bea04bc00687fd1f3e118c0048577067d043e2c5810d833a3e8c0e3864b1f6e356c7d184f900be162463a8254820f2714195410188863dd207fc4970b5602ac1b182f1070503de0a3804b102d03d6006804d14990326026800d0149010602080c881d716c419d40e789363e3201ec03d153d032661581cf0672147c27a873a818314141cd40418abe157402088b9001a2972020c04d04ba010203bc1a507b100a65278029157e03443c887af0f321e4c09780170c2a00c43148abd10c216ac45c800d04ea2ae40b685931576192c27c81410c26004c03c810d064e08dc5598ab519b616b40c880351e7a3ed408085d3128d00a60188029149d00c601880771572281c5278017157a26c41328d2d0a820a8c006855b1d5500c603b8ab9002e2af45038595149e217455f80d1025e1e64379868d136234b447d81bf0c3616cc78e903303fe13bc06d81e11fda00c203bc077149d008e33782af0c85005e00b80571572071455f89b10c36008c5038c9b157600de32587730b3200345ee80428047071455f801700ae2ae43398023001a14e4021849d1845008e00b817f156a16940e28abf00ae2ae44d8854520161e443d7861b0ab21dcc0118abb0b5a00dc66d82e71bd62aca00bc1c5002e2ae403b801715722afc2a881eb0149005e55f8099002e03244664017813200342ac80c1002e03443c9876f04ea18a40b78a07136215140098861037a07342ec8abb1eda13e41e48351046e2acc0838ab481932afc15080988183026406887931f3600642d685b91576163c6a782b3191d003e24d800f153901de573800c80bb09d403c8080804f0c7c02e4025804e009202cc0270f5901160138f4c8063009c7ee400d854209d4143800d00b23df2006c62904ea01dc006845f00ba00c40d480c10a4e184c227823704ea00c47cf80450a760174026828902062ac45538e1b0f8e2a8a060c04d10b501de13a8804808b09d43128295008a2334006845f006214ac0e382750512016441c862500ba0134073865d0cbe3d3c336863b193e0444293807703fa08dc02f80c1019212f444482310849039e3128275052e189409e8644808b01143128275133e0a52022c05d009a216c02e804d2076050c1328c4f01ce013481d826500ba050c13a82870062189402e827503a6072c28982370cc212f44448ea8806309d4150828701ea03ac01882a104ea0a2408580f70042178c02240f7854209d4144810b00b21ff402e80f501d600c40268c611d9e03dc0e3885b15620c4c0fe8e1a81ef09940a18eaa81eb03ac01880f500ba04bc0268ab081eb1ff415080eb006231847678f9f0f0a1d62075c629054206c202ec2a100ba11d44668275001a3df409c829880bb353407582a107aa09d402e813f08be1dec08d86290f1903ae1ea82a104ea03ac150845f04ea18a414d82a11a9a1f5c28d808d011e008469d40e784fa3cba065c0b5200611ec75e40c5818634cc0e387248187073463b40bd8cde11240998c42811315640f540878036001a042c0bd1469020e50f816f16450206645844e80f3071c0f1820b1f99016e4c885af131d014e21e8c948073093441f882a805716343564027804e00ac01c8631171a009a01cc61b004d00ae01587930ede1b2c3aa8f9b0072014c02d802700e6183c425405b804e0204042808911ea3054307864b009a09d47d18fb700b6235c5d586e308e222bc47388c3088e1264315812880b7009c47a860f1f46356c040805b005e071c090405b804e23d43078fb702063e8c6ad80850106075403c86510c9e060c06287de80a7009c3c98053025e1d5438586fb010a02240418087009a356c45c8fa31f6e06f40e5805b105a0afc15e82270bf6193c2c8846f11fe06ac46b405b810219d4183855f01ea08347014053804e22e437d8027009a06ec0de880f0106021c15f822104922144020c6750ecd00e60158041004e183c425802711721e4c7cd8089010e15e4013860f0f261bec02988ef1052) (ReplayFast.packedGroup 6 0x12e44dc408d80020232043c001010e023601089ca810f172403484c9003200042188021100200c40cb874b13a61a8c16789b909da0aac0624069800201a44d48069010e00c4052859b0e120bfc018408780d200c4043808d037622e40e981cb012a0c1c06f8b8d1b0a265c2ca81b300320352046c0310002118c4f0406980d23edc08181b301a21e4c3a08f9f1b0a274400c809a80d300c40008ae71371008657380308007192c62b84b4800301a401886330002026406887930ede04bc1278d4d037a176400188e10fba22ac01088908007026409780d10f261dbc0008d4d037a17643bd8103049e01a401886330b560bc40018f9f0a6200543c98741000e1804059808c80af3f7c02b8678811b259c6be8b38800700c4178877b02063534150824f0c6609d406887910f5e1e4c3a085ab20aa001c0468fe100062e0407085ad17c2005430088c88007001c081863301a21e4c3aa87410c5a0b841b981011a360054300896716363d44001408d80620bc46c5837d0cb60ed2034c001013201a42db8d4d06be2382034c0991f3e00c417883010002192c03487850c660264047808d092a0d9c01b8d95047e02ea047c8bd11c1023601880690002026417882e701a21e4c3a08007021202341a88f6d00d10236316864b0f0a00c43198003000e03443c987551dfa228447040698062000404c85ab00d235341b488e080ef2384021c49b06ca22ea01cc1d7046d00de1058df28037006c2d58367046600e479d80a30141000601b80010cea321c3074001806e183c06887930ede04bc000808d0bb100060478593008600dc30780d10f261dbc09785031f46356c14f81bd1fde075419285110002068403b81e10dde1c9c3b48e94811f010c01b860f1f6e040c097824f125e06cc513848f1f3e361c517408d837a3e8a021c16f1b0a00de04784c900860454018808d0a06145c01b86da811f035c047404381ae023c264816f1242035c0478031008603443c987550c5a18542468fa9142218cc00b841d000e3d5417387791f3e008a047c0ad0112010c06887930ede04bc04780911242243c817843f180e2542048c08f008600c406887930c5a1854014848f012235f47d48a13142213740118ae91ea90246097808d0121023e021812f011a140c00380bd0912023c5ca86da817b010c0688793011a0a0c6518920811f192c0038043011a140c3c2808e815b05bc506408f8a2e00a424387ce811b02641278a2a811318cc018408581122b7c54d8fb7053e02142fe8007009a093c4c6891b02be384c23184bc810b2b7c0448b55055602144c68adf011a2f6456f408d96e2019425c8b7c81133e7c54d408589ce2b7a041c04d01fe047203fcca5000d01d620c800680df1ff459a4057810e01ba02ac1c7201100de319801880472b2401889b30046282401b8ae7158500de0a280370f81008e45c8ac313660264068879310a6008a01bc1bf00471dbc02b85d9158a00dc56385930a220b9c03a802308a603d405e82e90051008e3b78ac70b262b0403f80231412015400c889880ff164c30b856b129101d602b876f0bb22b1401b8ac70b26142c2fb84f90c962b248058075158205bc33c8a090b3e198c2308483000e35f4185894880eb015c3b785d9158a00dc56380990a0601d4319876f0bb22b1432584f90c5209d430985930a220b9c24d859d06f63d540b4813a80eb0034041403780fe2b2401b807f159221940b780991412062c47040579f361dbc30b853b0a8e15142a080f515922b1c03a8621089a01fc00c8ac50b1e143c35682e70ff6168c2d6857506a21fc41d94031801a00c201dc495000d00c604185430256402c3c887af0f261d0404188b9012a03242cd84f3009a03d40428007006210cc243810900760b9c044808d00ae2952046c08320161e6437981bb037a22e402680f504ca296c4f8808d049a40b2046c24d05f5022607a8993136e015c06f82bf01b102160dd87d30e79020e04c8081809a295a01cc4b702ce0302003c0070072294a03ac621019d0156157811e800f1ea427380068073093c0034023998a1442008c5ad2079002e17480f4800f001c157800716120232003c00700463324569801116ce185c4ef808d0016015451c8597037e1aa412f80750402080c5b48db309f21ae401c8b6a80eb088c683824916d619d46464055800e2b4c0088b67011a01542c9858f00122dac0448b6880ab001c0118cc916c22b4c00581b3165201540128b4680ab001c7cf8a8c8047001c5698463011900465738011009a03d40038ad115a60e9c0118aca8023001c0308ae7001a2a32003c0ad000e003400881bb0abe20cc57b87d68023001c0688793001a01540058011159a282c0b78ca300ea023c1f24011800e03443c98741001a02b402a800b053e3edc7d18d5b1fde19d40818149064a075412c81af1f3e118c09880e90032020c07887cf11ee02145a0400780862a1c05681bb03a6025404080e3000e0042040c0ad0b920202056c08d015a0154005810f151628dc3e7859715ce2d92087c10f015a015430d800b1ac6164c2ca8ae71465043e05680550016037c4ca85950f9e2692056c055015a09bc1f28075001a2692056c08f015a2b9c04640ad80aa181418280750119023e32780550c36010c068800d0f26023c0b78c9b00ea049a040c0810191))) (q (q (ReplayFast.packedGroup 6 0x4145ab80fb0109009e0008021004600545ba800f003e001c0e0898f02be0b0402689050c3230f432084a516ae10f47d18d5b1f6e071c07c8dfe802b070401184c90029008e0008021069e2a7a007c001001e17d200fc00100461934010890503ba007a00ac00116fe01340108015039e3e8c54f4023800200844828083009900860008a9f0f521a2a00ac001002a18cc59d4015800214cc4c782c1010a0d4c3a98b7500ca2d5c20e8007079a110c0008f75153d00162d382f9008d0006011802100020054040800509f218b42ce8633004e00c40838bcd0f261d5401987a7079e05640db80012012295a019c01906a20d9c00382790a9900c60008021002a00142ce864b03be295a013c021000200540408027093610f47d58a56804f00142ce80230c4e00840008015010209a42d683c90c6601a40138c9900022cd44748a22804f00142ce80230c4e008400a82690b5a2f343c887af000202bc2528a8f1d260d640034023800a008400a80010102008c01380330b5a01a4018854b0c96077480587910f5e2a3c19f8359094a1054003403389f21302018c021000200540408023000a1fd454c4027804600140108001002a02043fa8a990042000400280150102008c319864b03ba18b40838bcd006200643c9875500d2152c01380070a9a0d447cb8bf0804f09cc01340318042000400280150102008c32581dd04e609e4013c7c30175008e00a80210002295a00ac275002a001427c86290c96184c1db80d10f261d540108001006218cc01185b91eda1dcc81883510032009a011c0310c6600142ce8023002a13e4314864b0c2603443c887af0066010c02285ad00721a02022c4f918ca40c41eb80fd01d500e6252803109ca00ce01080010046005406887910f5e001427c8069006617842d68681040e23a44ab8a3a806700c43198019000a008c00a84f90c52192c30983b701a21e4c3aa80210002001c0b4827908d20d440ac4027804e001a011c005004609cc2cf80770061009e13c84688047001400a802104e613e4314864b0c260edc06887910f5e1e4c3aa8001006201e402e80390032001c13c846906a22fc42d68680802b001427c864b1a461e844708014802f13e43d080b7018e08242ee4015800a192c27c88731c2e00843148613076e008c30d812f00620f2400a8019002e0ea46a34015800a00c400a864b09f203942ce87a1087a126c314861309be12ec20980cd053a027c0fe4023800a167427c800708c2034200bc0210002093c650401589f217140f28bec800b008401886330002022400280150046009c01884630ae500560118015000a02245c6806900661b6c0348089000a0054011802700020c1424789891256419c00b898a8067009c5c6800114462ccc36d9067060a005c59a4027803200045c68c970db5008e00a8005011200044968a41144a008c01380a50972001c0438bd4804f001400a8275017e2e52011c84f1481005e26e8030802b001404480690002008c64b8015148201cc5ca4015802a2e342e08001060a19342418027091e288c5999067166a225c00b40278c9a00044c4892b20ce262c44b894e804700540028089171a00040528be70c5e1e4c3a080230032009c36d892d1482289425c8007010e2a3a013c0011942324401382c3011e28b2013c001059225c2011c001033e020200fcfdf0cea00ca002c089000218b400f88f1131200140118b33004e2db404380071fbe19e4019c2ab018603140198056804f00c424d800118122b6a011c0010ffa18cc0404005803e00040028b6d004e0d3c56d40058002007c0bf8a971c4200146a6401f8112008c0228031171a402c3c887af0f2616ac31980e7033e08e43aa8001000e0c140298f9f003d014e0038917095e0a04235401f800218544b8801f1f69011601187cd006100160038b8d00d206f4018867320161e443d787990de600043c2800503fe092403685ad067e336c25280531585008e0448023171a402c3c980450062000430a89810c6600647d4800915a901160008a8e804701640118027814a097433a85a5171a402c3c887af0a523d94003402380b201bc7cf85c9171a0d3c805879b0e5218b4011848d000222045fa85b5033221bc013804480df0164000806f0102029433a825d191901be044806f000200244a7406f8002022402c8b8d00de1b6c1a78c8480df000482d86050e62253a02ccb8d20161e443d7808900020164046806f0b1a312c15380911f3e25c2048d00b0f2618547d4406f811201640468b8d000218b44c5806f010e001c5f180011316123480587930c2a00247d4406f80b20224000806f011b2e3480587910f5e0004052808d000e0d642d7898b010e06cc59a408d8002023454c408f891a12ac1e0817d11ed02360528b8d20161e443d787931f36185467082a7094a00ac0468351056615e2046c5ab092a3e34408847d08f202a42b78055046501665c6900b0f221ebc000806911be2dbc670887904a20e3402c8733011a020418f83ae811b402c3c887af19c201a443c800111be094402c8733071a009c1d74083892e22342d580ab010603fc16281550d0d022612784e70149021e2188bcd0f361ca43c987550e822052034c089000201a401089190002139c4dc4069858201a4000808701be02342188021179a1e4c3aa841d000e) (ReplayFast.packedGroup 6 0x60018017013600440098005002a00040bb818f0f0e1c040218027007e04b43a38d070a82053400785ad0402207a00bc00909ce00563d48008802700246c2801880070024001847300f9000e0048037009a000c1a88013005a27cc00a8017045a01445b94017801201340018351002627cc01b802d00360df200ac009002600b41d5804d004218448044013802e022c0048037002a004c01d800306a201340b8801b85e22dca00bc01300060d4406240158b56073427b401380120134231800f002209c42e48005002606f40e78001002a02b42a080ab02be0b0402c84a91879005600885af04e2005c2ec8c370eda006c160806e8027000c1a88009006e16ac0268c7d17a602a4009868505e20daa009d0090011000e0088271002e00240098003001e16bc160820508e60002001c0090b56000c2b3810d0079004e00485ab04e2004c0868022802700442e48009001e016c0118fa3037a073c00080ad0901000e1388009009a004c23180910022002401b806f04da12a4007864b004613e47db829f1ab6017c001890d1d95004e13880091b0a005c0028015002612a41608f25003d00561608005008d004600880150f620022008c011004a0b04036402580220afc1388052802b0aac00440118022011400a8005004a02247cf80388023361400440039ab6000a004c0090102020c05e8033002206f405d4011817a02940028009002e00a4015803100220944014859f017a005c30c80050d5a1ecc32a870d09f202ec0e780010a8205347a285f30bf20b5c27782e705d601042c4835100d2011e0af80b68083023c100822d057a091c0ad84ad010d0046014859f017a005c30c80050d5a1e1c32a870d0d121bc4018808f017606f40e780010a8205347a281fb0bae07fc2fc81a705ae0bac1c7801101b61ee2015c031008e026427c802b037a06fc000859b0a3a0212015c6190d561d4c78c802b04020eec0af870508dd00ae78c820100fd00a600780bd010618640048005006216bc00b80a500561aa43c3805d001a00a42eb854115ce0002014c249013216ac0148ba7000100a62a08234800709d40018079064d002602e824f006600a4004807d008201740528005002e020c320815f0d6e1c6c36886ab0ea600340048001042e0eec46a841d030203b40c18c6b01a60bac04e86a10e560232020c0290012010400040098b4a0022020c04100d23db2020c02900820b9c02e85a500763c4c1bd806111c1010602e80290082012412780a480930064002885300c5010602a867300ae100a014c029000232b417f8084805300c40148047013e168c00281bf0092003c27580410406024c03280170182013c2c3800b0cbe053a032c09f0092003c0208093008e080c01881bf0052168c00284a3009e121c03a8018809f003c3a7806306a23542024c0290c32027c2d180050c9601245ee8019010e3db405980688093027c0198f6d06a201a40af80be808313ac0238031037e00a42d180050406089c37e86f90e5a1bfc287857b0fee0b9c00583510b5a276c4064009815e0102002c00900ca00042cb8005008601cc0234009800a145402e800500ca00042c7800f0ef635340858117038e01247b64005800a00e40028065009e0024040406595ce0192002c58b012a164c2c68001001e032406380048193164c00087a90b2a011a002c1cf0faa001439d40c789e60c3c0e486a6818b16ac01d838080c7018c00740c1802e0fb205fc619016d007e077846d02be007a05ec24f00b902de2438b8a81671aac3a988ad06a23db2046c31f0119029e19680f48147151c07a40a1885203d203bc42f01e9001e23f800680d30d9c003406186c6001a02bc491000d01563268006806f09dc02a403580c2029a016c59f033900962458024804313fc016401b856a355200bc0170146006c003864d0ad20f1c010827b0f7a017200dc4890036008a010c44b05ed006e3fe80178042028c00b80010142193400d848f0336020a00dc0a3002e0004050864d033600ca00bc017001e01dc0df801b00d2123c02b401b8146028432681dd0066123c01440178142028c241863f0b3a0d9c0598d13002e02a44084017806e00d400b801a8167140c05980a106ce1674051848301e60f444088161016e3efc7b880bb9a9a0172059c0a10b3a0e9405140778142028c059841900ed02ce050864d014615042d785d90ede1e1c47d80b3091e00cc0ee80688167015c0ee802880ef0054247806c804301dc247802081470064319804d01450216006805c80cb0034026805c801f003c03240018002021201ec0010079016e000805a807f000401f40af80022212056c0010dd502ae00086b4814b00041f940a3800232c2050c001051d013e000804e813f0004206409b80020ac204cc0010a910256000815c812300043f2408f800221fa046c001086d02260008b58810f000456c408380022afa040c00115c901de000891c80df00044c3406d80022642034c001126101960008ae280bb000452e40598002279202bc0011451014e0008a4a808f000450a404580022dda021c001140500e60008aa0806700044aa4031800226f2013c0011359008e0008944804300044e7401f800225aa00ac0011679003e000800f1676009c54f400f80020084011801516ea003c0e0898f009a007c00389050872)) (q (ReplayFast.packedGroup 4 0x13c432e81f1024a14ba001c0050006000431086430cba048a002c00100d600044ce8a57001e028c527800b002229440048a550142006480787450e0610fc4f887410eca1cfc3a9800308be001c7608ebf0c7616ac79389330142002479a80050075001e000899d14ae003c0518a4f00160044528800914aa028400c900f0e8a1c0c21f89f101861d043b2873f0ea61884001845f003a08f4188878d0dae16ac16e8179002624cc2b780150076001a00ac0a1001200160ba8004802700040898f270c76055a008c001001e002452a840f149e01dc0088445014e3b0a008c001001e103c527800914aa01dc00184451a19003e5848000801305ec0004005921a000c026800d149e294452a80770c02129c39f8d0f0e92029c204400380060004025800500e2044c0ec80cb0311001600281d906d90016000806b000a111400080b51722025c311804b009a003420d81390012293c4998077074500260068066800b000405c80b5000a0d345c2805701b900160008005016a01ac025800d009a137c0048c3914aa00340268a4f126601dc14984d31c790026002807b016a02c40068151026e00bc5874005816a051c1448b93009a003407b893280070abc000c003000218cc042400383660006004804d15ce00240008fa304ea0a7c0018fef1009) (ReplayFast.packedGroup 1 0x20abc0008c210002000c584800c800700044ce80050006188432180350aa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28540 : (runProg 6 (evenMask 217) (s28540,get4 s28540 0) p28540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h40 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4168 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5219 u27 27),Z1023,Z1023⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7340,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,(R Z4462 u32 32),Z194,Z194⟩,⟨(R u90 Z1317 90),(R Z5478 u27 27),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,Z6717,Z2347,Z2347⟩,⟨Z3322,(R Z7591 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1751 102),Z5685,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2551 121),(R Z6832 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3534⟩,⟨⟨Z675,Z5036,Z675,Z675⟩,⟨(R (R u102 Z1974 102) u104 104),Z5874,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2764,Z7064,Z2764,Z2764⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4227,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,Z5270,Z1097,Z1097⟩,⟨Z2242,(R Z6376 u99 99),Z2242,Z2242⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7381 u99 99),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4556,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5506 u27 27),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2393 126),Z6744,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z7683,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z486 90),(R Z4924 u32 32),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u40 Z1819 40),Z5761,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2610 u122 122),(R Z6865 u99 99),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3645⟩,⟨⟨Z811,(R (R Z5092 u27 27) u84 84),Z811,Z811⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),(R Z7136 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),Z5299,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2275 76),Z6464,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3118 u122 122),(R (R Z7451 u28 28) u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4600,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5618 u32 32),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2450 u127 127),Z6767,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3428,(R Z7746 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z581 76),(R Z4962 u27 27),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1858,Z5790,Z1858,Z1858⟩,⟨Z2679,(R Z6922 u28 28),Z2679,Z2679⟩,Z3708⟩,⟨⟨(R Z885 u26 26),(R Z5135 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2097 57),Z6120,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u115 Z2858 115),(R Z7241 u99 99),(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R Z3923 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4432 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,(R Z5445 u27 27),Z1228,Z1228⟩,⟨Z2304,(R Z6564 u28 28),Z2304,Z2304⟩,⟨(R u126 Z3207 126),(R Z7512 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4650,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u65 Z1703 65),(R Z5647 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u80 80),(R Z6791 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3489,(R Z7828 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z621 u15 15),Z5013,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u102 Z1900 102),Z5821,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2706,Z6976,Z2706,Z2706⟩,Z3756⟩,⟨⟨(R (R (R Z943 u23 23) u27 27) u51 51),(R Z5172 u84 84),(R (R (R Z943 u23 23) u27 27) u51 51),(R (R (R Z943 u23 23) u27 27) u51 51)⟩,⟨Z2157,Z6224,Z2157,Z2157⟩,⟨Z2922,Z7289,Z2922,Z2922⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4180 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1053,(R Z5238 u32 32),Z1053,Z1053⟩,⟨Z2210,(R Z6308 u80 80),Z2210,Z2210⟩,⟨(R u121 Z2959 121),Z7349,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5484 u27 27),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),Z6723,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,(R Z7596 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4723,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u102 Z1755 102),Z5694,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2581,(R (R Z6841 u28 28) u99 99),Z2581,Z2581⟩,Z3589⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5043,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5960,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2770,(R Z7078 u80 80),Z2770,Z2770⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4239,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨Z2247,Z6400,Z2247,Z2247⟩,⟨(R u121 (R u115 Z3059 115) 121),(R (R Z7401 u28 28) u80 80),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4567,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u76 Z1430 76),(R Z5591 u32 32),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2404 63),(R Z6749 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,(R Z7694 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4930,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u40 Z1823 40),Z5766,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u115 Z2644 115),Z6871,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R (R Z5096 u27 27) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z2048 40),Z6028,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z2816 126),(R Z7155 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4344 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨Z2280,Z6484,Z2280,Z2280⟩,⟨(R Z3123 u122 122),(R (R Z7471 u80 80) u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4622,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5623 u32 32),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2454,Z6775,Z2454,Z2454⟩,⟨Z3451,(R (R Z7753 u28 28) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z588 76),(R Z4982 u32 32),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5796,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2683,Z6929,Z2683,Z2683⟩,Z3716⟩,⟨⟨Z897,(R Z5150 u84 84),Z897,Z897⟩,⟨(R u121 Z2117 121),Z6156,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R (R Z7250 u28 28) u99 99),Z2878,Z2878⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4440 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1232,(R Z5450 u27 27),Z1232,Z1232⟩,⟨(R Z2316 u61 61),(R Z6644 u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7528 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4666,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1726,Z5664,Z1726,Z1726⟩,⟨Z2507,Z6803,Z2507,Z2507⟩,⟨Z3501,(R Z7832 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),Z5018,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,⟨Z2722,(R Z6997 u28 28),Z2722,Z2722⟩,Z3762⟩,⟨⟨Z971,(R Z5180 u84 84),Z971,Z971⟩,⟨Z2162,Z6240,Z2162,Z2162⟩,⟨(R Z2928 u104 104),(R (R Z7297 u28 28) u80 80),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4196 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1073 u93 93),(R Z5243 u32 32),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2222,(R Z6336 u80 80),Z2222,Z2222⟩,⟨(R u121 Z2963 121),(R Z7358 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4488,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,(R Z5490 u27 27),Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6731,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7628,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z476 90),(R Z4911 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1762,Z5703,Z1762,Z1762⟩,⟨Z2586,(R Z6846 u28 28),Z2586,Z2586⟩,Z3620⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5054,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1990 7),(R Z5972 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z7100 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5285,Z1118,Z1118⟩,⟨Z2254,Z6420,Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7437 u80 80) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4582,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u76 Z1439 76),(R Z5596 u32 32),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2423 u15 15),Z6753,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3390,(R Z7715 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z525 76),Z4935,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨(R u115 Z2661 115),Z6880,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3668⟩,⟨⟨(R u65 Z849 65),(R (R Z5117 u32 32) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6048,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2828,(R Z7191 u80 80),Z2828,Z2828⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4359 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R (R Z5434 u27 27) u32 32),Z1201,Z1201⟩,⟨(R u76 Z2284 76),(R Z6508 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3192 62),(R Z7484 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,(R Z5629 u32 32),Z1659,Z1659⟩,⟨Z2461,(R Z6780 u80 80),Z2461,Z2461⟩,⟨Z3456,(R Z7765 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4987 u32 32),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨(R u115 Z2693 115),(R Z6942 u80 80),(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3729⟩,⟨⟨Z909,(R Z5158 u84 84),Z909,Z909⟩,⟨(R u121 Z2125 121),(R Z6176 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u40 Z2890 40),(R Z7274 u99 99),(R u40 Z2890 40),(R u40 Z2890 40)⟩,(R Z4071 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4447 u32 32),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5465 u27 27),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2321 u61 61),Z6668,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7548 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4680,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u102 Z1739 102),Z5670,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6814,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3510,Z7849,Z3510,Z3510⟩⟩,⟨⟨(R Z651 u93 93),Z5023,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1957 102),Z5841,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2735,Z7026,Z2735,Z2735⟩,Z3778⟩,⟨⟨Z977,(R (R Z5209 u27 27) u32 32),Z977,Z977⟩,⟨(R Z2183 u122 122),Z6252,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2937 57),Z7316,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4140 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5255,Z1077,Z1077⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7370 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z268,Z4508,Z268,Z268⟩,⟨Z1391,(R Z5496 u27 27),Z1391,Z1391⟩,⟨(R u126 Z2386 126),(R Z6738 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R Z7650 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R Z4915 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1789 u51 51),Z5755,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2599,Z6860,Z2599,Z2599⟩,Z3637⟩,⟨⟨Z773,(R Z5067 u84 84),Z773,Z773⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),(R Z7118 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4320 u27 27) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2270,Z6444,Z2270,Z2270⟩,⟨Z3107,(R Z7443 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),Z4594,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 (R u29 Z1459 29) 31),(R Z5611 u32 32),(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨Z2432,Z6760,Z2432,Z2432⟩,⟨Z3422,Z7728,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z574 76),(R Z4957 u27 27),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u40 Z1835 40),Z5783,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u115 (R Z2665 u99 99) 115),(R Z6894 u99 99),(R u115 (R Z2665 u99 99) 115),(R u115 (R Z2665 u99 99) 115)⟩,Z3692⟩,⟨⟨(R u65 Z856 65),(R (R Z5121 u32 32) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R Z6076 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u115 Z2852 115),(R Z7208 u99 99),(R u115 Z2852 115),(R u115 Z2852 115)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4423 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5439 u27 27) u32 32),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u76 Z2288 76),Z6532,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),(R Z7491 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4640,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1672 1),(R Z5636 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,(R (R Z6786 u80 80) u99 99),Z2481,Z2481⟩,⟨Z3471,(R Z7801 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z599,Z4994,Z599,Z599⟩,⟨(R Z1894 u38 38),Z5814,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u115 Z2698 115),(R Z6961 u28 28),(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3738⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z5165 u84 84),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z2909,Z7279,Z2909,Z2909⟩,Z4092⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4458 u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5471 u27 27),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2342,Z6713,Z2342,Z2342⟩,⟨(R Z3315 u127 127),(R Z7581 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4687,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u102 Z1744 102),Z5676,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6823,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3527⟩,⟨⟨Z657,Z5030,Z657,Z657⟩,⟨(R u102 Z1969 102),Z5857,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2743 u61 61),Z7035,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3801⟩,⟨⟨Z989,(R Z5214 u27 27),Z989,Z989⟩,⟨(R Z2188 u122 122),(R Z6268 u99 99),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2946 57),Z7332,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4175 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1032 29),(R Z5220 u27 27),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2204,(R Z6296 u80 80),Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z7341,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4463 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1322 90),(R Z5479 u27 27),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2348,Z6718,Z2348,Z2348⟩,⟨Z3324,(R Z7593 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z440,Z4715,Z440,Z440⟩,⟨Z1752,Z5687,Z1752,Z1752⟩,⟨Z2560,Z6835,Z2560,Z2560⟩,Z3545⟩,⟨⟨Z677,Z5038,Z677,Z677⟩,⟨(R u102 Z1975 102),Z5890,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2766,Z7067,Z2766,Z2766⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4229,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z5271,Z1098,Z1098⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z7392,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4562,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1424 90),(R Z5588 u32 32),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6745,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3376,Z7684,Z3376,Z3376⟩⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨Z1820,Z5762,Z1820,Z1820⟩,⟨(R Z2611 u122 122),(R Z6866 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R (R Z5093 u27 27) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z2035 40),Z6016,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7145 u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z5300,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2277 76),(R Z6468 u99 99),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3119 u122 122),(R (R Z7452 u28 28) u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4611,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1520 62),(R Z5619 u32 32),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2451 u127 127),Z6771,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3430,(R (R Z7750 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z582 76),(R Z4963 u27 27),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1859,Z5792,Z1859,Z1859⟩,⟨Z2680,(R Z6925 u99 99),Z2680,Z2680⟩,Z3710⟩,⟨⟨Z887,(R Z5136 u84 84),Z887,Z887⟩,⟨(R u57 Z2099 57),Z6124,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u115 Z2863 115),Z7245,(R u115 Z2863 115),(R u115 Z2863 115)⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4435 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5446 u27 27),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,Z6628,Z2306,Z2306⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7515 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4651,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1704 65),(R Z5648 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6796 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3491,(R Z7829 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z626,Z5014,Z626,Z626⟩,⟨(R u102 Z1902 102),Z5824,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2709,Z6978,Z2709,Z2709⟩,Z3757⟩,⟨⟨(R u115 Z958 115),(R Z5175 u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2159,Z6228,Z2159,Z2159⟩,⟨(R Z2925 u104 104),Z7291,(R Z2925 u104 104),(R Z2925 u104 104)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4182 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,(R Z5239 u32 32),Z1056,Z1056⟩,⟨Z2212,(R (R Z6312 u28 28) u80 80),Z2212,Z2212⟩,⟨(R u121 Z2960 121),Z7350,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5485 u27 27),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2360 62),(R Z6724 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,(R Z7605 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4724,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u102 Z1756 102),Z5695,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2582,(R Z6842 u28 28),Z2582,Z2582⟩,Z3591⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5044,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5961,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2772,(R Z7088 u99 99),Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5278,Z1105,Z1105⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,⟨(R u121 Z3060 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4576,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5592 u32 32),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2407 63),Z6750,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3385,(R Z7695 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z4931,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R u40 Z1824 40),Z5768,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u115 Z2646 115),Z6872,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R Z5099 u27 27) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z2049 40),Z6036,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7156 u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4347 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z5310,Z1194,Z1194⟩,⟨(R u76 Z2281 76),Z6488,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7472 u80 80) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z5625 u32 32),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨Z2455,Z6776,Z2455,Z2455⟩,⟨Z3452,(R Z7756 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z592 76),(R Z4983 u32 32),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5798,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2684,Z6931,Z2684,Z2684⟩,Z3722⟩,⟨⟨(R u90 Z899 90),(R Z5151 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u40 Z2881 40),(R Z7255 u28 28),(R u40 Z2881 40),(R u40 Z2881 40)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4442 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1233 u84 84),(R Z5451 u27 27),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2318 u61 61),(R Z6652 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7529 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4667,Z387,Z387⟩,⟨Z1732,Z5665,Z1732,Z1732⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7837,Z3503,Z3503⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,⟨Z2723,(R Z6998 u28 28),Z2723,Z2723⟩,Z3763⟩,⟨⟨Z973,(R Z5181 u84 84),Z973,Z973⟩,⟨Z2164,Z6244,Z2164,Z2164⟩,⟨(R Z2929 u104 104),(R (R Z7300 u80 80) u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩,(R (R Z4130 u27 27) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4203 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u93 93),(R Z5244 u32 32),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2228,(R Z6340 u80 80),Z2228,Z2228⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7359 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z247,Z4498,Z247,Z247⟩,⟨(R Z1388 u95 95),(R Z5491 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2380 126),(R Z6733 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z7633 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4912 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1770,Z5705,Z1770,Z1770⟩,⟨Z2590,(R Z6856 u99 99),Z2590,Z2590⟩,Z3632⟩,⟨⟨(R u71 Z742 71),(R (R Z5060 u32 32) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),Z7107,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨Z2256,(R Z6424 u99 99),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7440 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4583,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u31 (R u29 Z1449 29) 31),(R Z5608 u32 32),(R u31 (R u29 Z1449 29) 31),(R u31 (R u29 Z1449 29) 31)⟩,⟨Z2428,(R Z6754 u28 28),Z2428,Z2428⟩,⟨Z3413,(R Z7716 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4953 u27 27) u32 32),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u40 Z1830 40),Z5775,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u115 (R Z2662 u99 99) 115),Z6881,(R u115 (R Z2662 u99 99) 115),(R u115 (R Z2662 u99 99) 115)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R (R Z5118 u32 32) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z6052,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u63 Z2833 63),(R (R Z7195 u80 80) u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4360 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5435 u27 27) u32 32),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2285,Z6512,Z2285,Z2285⟩,⟨(R u62 Z3193 62),(R Z7485 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4628,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R Z5630 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u40 Z2463 40),(R Z6782 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3458,(R Z7767 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z596 76),(R Z4988 u32 32),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1885,Z5804,Z1885,Z1885⟩,⟨(R u115 Z2694 115),(R Z6945 u80 80),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3733⟩,⟨⟨(R u90 Z910 90),(R Z5159 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2126 121),Z6180,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u40 Z2894 40),(R Z7275 u99 99),(R u40 Z2894 40),(R u40 Z2894 40)⟩,Z4076⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4448 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5466 u27 27),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2334,Z6672,Z2334,Z2334⟩,⟨(R u126 Z3304 126),(R Z7550 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1740,Z5672,Z1740,Z1740⟩,⟨(R u121 Z2538 121),Z6815,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,Z7850,Z3512,Z3512⟩⟩,⟨⟨Z652,Z5025,Z652,Z652⟩,⟨(R u102 Z1959 102),Z5847,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2738,Z7031,Z2738,Z2738⟩,Z3780⟩,⟨⟨Z980,(R Z5210 u27 27),Z980,Z980⟩,⟨(R Z2185 u122 122),(R Z6253 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2939 57),Z7320,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5256,Z1079,Z1079⟩,⟨(R Z2239 u99 99),Z6356,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7377 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4553,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1392 u95 95),(R Z5497 u27 27),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6740,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3359,(R Z7669 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4918 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1790 u51 51),Z5757,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2602,Z6861,Z2602,Z2602⟩,Z3641⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5070 u84 84),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z7126,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4322 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2272 76),Z6448,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3114,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z324 71),Z4595,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z5613 u32 32),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨Z2434,Z6761,Z2434,Z2434⟩,⟨Z3424,Z7729,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z575 76),(R Z4958 u27 27),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u40 Z1836 40),Z5784,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2666,Z6897,Z2666,Z2666⟩,Z3694⟩,⟨⟨Z859,(R (R Z5124 u32 32) u84 84),Z859,Z859⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,(R Z7217 u28 28),Z2854,Z2854⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4424 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1217,(R (R Z5440 u27 27) u32 32),Z1217,Z1217⟩,⟨Z2289,(R Z6548 u28 28),Z2289,Z2289⟩,⟨(R u126 Z3198 126),(R Z7494 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4643,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u65 Z1692 65),(R Z5639 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,(R Z6787 u80 80),Z2486,Z2486⟩,⟨Z3472,(R Z7819 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u29 Z605 29),Z4995,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R Z1895 u38 38),Z5817,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u115 Z2700 115),(R Z6964 u99 99),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3739⟩,⟨⟨(R (R Z940 u23 23) u51 51),(R Z5166 u84 84),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨Z2141,(R Z6208 u99 99),Z2141,Z2141⟩,⟨Z2911,Z7281,Z2911,Z2911⟩,Z4094⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4459 u32 32),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u121 Z1276 121),(R Z5473 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2344,Z6714,Z2344,Z2344⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4688,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1746,Z5678,Z1746,Z1746⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6826,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3528⟩,⟨⟨Z663,Z5032,Z663,Z663⟩,⟨(R (R u102 Z1971 102) u104 104),Z5858,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2744 u61 61),(R Z7046 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3803⟩,⟨⟨(R Z992 u28 28),(R Z5215 u27 27),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z7333 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4176 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1041 29),(R Z5235 u32 32),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2207,(R Z6300 u80 80),Z2207,Z2207⟩,⟨(R u121 Z2957 121),(R Z7343 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4464 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1328 90),(R Z5481 u27 27),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2351 62),Z6720,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,(R Z7594 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4716,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1753,Z5689,Z1753,Z1753⟩,⟨Z2572,Z6836,Z2572,Z2572⟩,Z3547⟩,⟨⟨Z683,Z5039,Z683,Z683⟩,⟨(R (R u102 Z1976 102) u104 104),Z5906,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2767,(R (R Z7072 u28 28) u80 80),Z2767,Z2767⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,Z5273,Z1099,Z1099⟩,⟨Z2244,Z6392,Z2244,Z2244⟩,⟨(R u121 Z3048 121),Z7393,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,Z4564,Z290,Z290⟩,⟨(R u76 Z1426 76),(R Z5589 u32 32),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6746,Z2401,Z2401⟩,⟨Z3380,(R (R Z7690 u28 28) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4928,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1821,Z5764,Z1821,Z1821⟩,⟨(R Z2612 u122 122),(R Z6867 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R (R Z5094 u27 27) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z2036 40),Z6020,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z2813 126),(R Z7152 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2278 76),Z6472,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3120 u122 122),(R (R Z7461 u80 80) u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4615,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1650,(R Z5621 u32 32),Z1650,Z1650⟩,⟨(R Z2452 u127 127),(R Z6772 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R (R Z7751 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z586 76),(R Z4964 u27 27),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1860,Z5793,Z1860,Z1860⟩,⟨Z2681,Z6926,Z2681,Z2681⟩,Z3712⟩,⟨⟨(R Z888 u26 26),(R Z5148 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 Z2112 121),Z6128,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u115 Z2864 115),Z7246,(R u115 Z2864 115),(R u115 Z2864 115)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4436 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1230 u84 84),(R Z5447 u27 27),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2310,(R Z6632 u99 99),Z2310,Z2310⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7518,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4662,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1706 u99 99),(R Z5650 u32 32),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6799 u99 99),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3498,(R Z7830 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R u102 Z1903 102),Z5825,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2718 u84 84),Z6989,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3759⟩,⟨⟨(R u115 Z961 115),(R Z5176 u84 84),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2160,Z6232,Z2160,Z2160⟩,⟨Z2926,Z7292,Z2926,Z2926⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),(R Z5240 u32 32),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2216,(R (R Z6324 u80 80) u99 99),Z2216,Z2216⟩,⟨(R u121 Z2961 121),(R (R Z7355 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5486 u27 27),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),Z6728,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,(R Z7614 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4906 u27 27) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u102 Z1757 102),Z5696,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2584,(R Z6844 u28 28),Z2584,Z2584⟩,Z3596⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5045,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5964,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 Z2774 62),Z7095,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4243,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5279,Z1108,Z1108⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,⟨Z3071,(R (R Z7416 u80 80) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z294,Z4578,Z294,Z294⟩,⟨(R u90 Z1433 90),(R Z5594 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2409 63),Z6751,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3386,(R Z7705 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4933,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u40 Z1825 40),Z5770,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u115 Z2648 115),Z6878,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5100 u27 27) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z2050 40),Z6040,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2825,Z7184,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4348 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,(R (R Z5431 u27 27) u32 32),Z1195,Z1195⟩,⟨Z2282,Z6492,Z2282,Z2282⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7475 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R Z5626 u32 32),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R u40 Z2456 40),Z6777,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3454,(R Z7763 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4984 u32 32),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5799,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2685,(R (R Z6936 u28 28) u80 80),Z2685,Z2685⟩,Z3725⟩,⟨⟨(R u90 Z907 90),(R Z5154 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2121 121),Z6168,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u40 Z2884 40),(R Z7265 u99 99),(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4062 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4443 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1234 u84 84),(R Z5452 u27 27),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2319 u61 61),Z6660,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),(R Z7539 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4668,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1734 u38 38),Z5666,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2515 57),(R Z6811 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,Z7838,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u93 93),Z5021,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1955 102),Z5839,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2729,(R Z7009 u99 99),Z2729,Z2729⟩,Z3775⟩,⟨⟨Z974,(R Z5187 u84 84),Z974,Z974⟩,⟨Z2173,Z6245,Z2173,Z2173⟩,⟨(R Z2930 u104 104),(R Z7303 u80 80),(R Z2930 u104 104),(R Z2930 u104 104)⟩,(R (R Z4132 u27 27) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u93 93),(R Z5245 u32 32),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2236 u99 99),(R Z6344 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z261,Z4500,Z261,Z261⟩,⟨(R Z1389 u95 95),(R Z5492 u27 27),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6734,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3353,(R (R Z7645 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),(R Z4913 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1787,Z5753,Z1787,Z1787⟩,⟨Z2596,Z6857,Z2596,Z2596⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R Z5065 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),Z7114,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4318 u27 27) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),Z5288,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2259,Z6428,Z2259,Z2259⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7441 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u31 (R u29 Z1450 29) 31),(R Z5609 u32 32),(R u31 (R u29 Z1450 29) 31),(R u31 (R u29 Z1450 29) 31)⟩,⟨Z2429,Z6756,Z2429,Z2429⟩,⟨Z3415,(R Z7717 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z535,(R Z4954 u27 27),Z535,Z535⟩,⟨(R u40 Z1831 40),Z5776,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u115 (R Z2663 u99 99) 115),Z6882,(R u115 (R Z2663 u99 99) 115),(R u115 (R Z2663 u99 99) 115)⟩,Z3690⟩,⟨⟨(R u65 Z853 65),(R (R Z5119 u32 32) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2055 40),Z6056,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z2839 63),(R Z7198 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4363 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u23 23),(R (R Z5436 u27 27) u32 32),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u76 Z2286 76),Z6520,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7488 u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4638,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u1 Z1666 1),(R Z5632 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2472 40),(R (R Z6783 u28 28) u80 80),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3469,(R Z7799 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4989 u32 32),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨(R u115 Z2695 115),(R Z6952 u99 99),(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3735⟩,⟨⟨(R Z913 u84 84),(R Z5162 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z6184,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u40 Z2897 40),(R Z7276 u99 99),(R u40 Z2897 40),(R u40 Z2897 40)⟩,Z4082⟩⟩,⟨⟨⟨Z164,(R Z4455 u32 32),Z164,Z164⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5467 u27 27),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2336,Z6704,Z2336,Z2336⟩,⟨(R u126 Z3305 126),(R Z7568 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4683,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1741,Z5673,Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z6819 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7851,Z3519,Z3519⟩⟩,⟨⟨Z653,Z5026,Z653,Z653⟩,⟨(R u102 Z1960 102),Z5848,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2740 u61 61),Z7032,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3782⟩,⟨⟨Z982,(R Z5212 u27 27),Z982,Z982⟩,⟨(R Z2186 u122 122),(R Z6256 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4223,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5268,Z1082,Z1082⟩,⟨(R Z2240 u99 99),Z6360,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z3021 57),(R Z7379 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4554,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1393 u95 95),(R Z5503 u27 27),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2390 126),(R Z6741 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z7671 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z483 90),(R Z4919 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1791 u51 51),Z5758,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R Z2607 u122 122),Z6862,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3642⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z5089 u27 27) u32 32) u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u71 Z2018 71),(R Z6001 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7130 u28 28) u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4324 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),Z5295,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2273,Z6452,Z2273,Z2273⟩,⟨Z3115,(R (R Z7449 u28 28) u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z325 71),Z4596,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5614 u32 32),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2448 u127 127),Z6762,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3425,(R (R Z7741 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z576 76),(R Z4959 u27 27),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u40 Z1837 40),Z5786,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2677,Z6919,Z2677,Z2677⟩,Z3696⟩,⟨⟨Z864,(R (R Z5125 u32 32) u84 84),Z864,Z864⟩,⟨(R u57 Z2091 57),Z6100,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2855,(R Z7220 u99 99),Z2855,Z2855⟩,(R Z3914 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4429 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,(R (R Z5441 u27 27) u32 32),Z1223,Z1223⟩,⟨Z2295,(R Z6553 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3201 126),Z7497,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1694 65),(R Z5640 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u104 104),(R Z6789 u80 80),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3475,(R Z7822 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z606,Z4998,Z606,Z606⟩,⟨(R u102 Z1898 102),Z5819,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2703,Z6971,Z2703,Z2703⟩,Z3741⟩,⟨⟨(R (R Z941 u27 27) u51 51),(R Z5169 u84 84),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨Z2147,Z6212,Z2147,Z2147⟩,⟨Z2913,Z7287,Z2913,Z2913⟩,Z4108⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4460 u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1277 121),(R Z5474 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2345,Z6715,Z2345,Z2345⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4710,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1749 102),Z5680,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z6829 u28 28),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3530⟩,⟨⟨Z664,Z5033,Z664,Z664⟩,⟨(R (R u102 Z1972 102) u104 104),Z5860,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2755,Z7049,Z2755,Z2755⟩,Z3805⟩,⟨⟨(R Z994 u28 28),(R Z5216 u27 27),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨(R (R u57 Z2948 57) u61 61),Z7337,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4178 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u23 23),(R Z5237 u32 32),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2208,(R Z6304 u80 80),Z2208,Z2208⟩,⟨(R u121 Z2958 121),(R Z7346 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5482 u27 27),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),(R Z6721 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R Z7595 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),Z4722,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,Z3550⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨Z2769,(R (R Z7075 u80 80) u99 99),Z2769,Z2769⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z5274,Z1101,Z1101⟩,⟨Z2245,Z6396,Z2245,Z2245⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7396,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4565,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1427,(R Z5590 u32 32),Z1427,Z1427⟩,⟨Z2402,Z6748,Z2402,Z2402⟩,⟨Z3382,(R Z7693 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4929,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1822,Z5765,Z1822,Z1822⟩,⟨(R u115 Z2643 115),Z6870,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3651⟩,⟨⟨(R u1 Z827 1),(R (R Z5095 u27 27) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z2047 40),Z6024,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7154 u99 99),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4342 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z5307,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,Z6480,Z2279,Z2279⟩,⟨(R Z3121 u122 122),(R (R Z7470 u80 80) u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4621,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z5622 u32 32),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R Z2453 u127 127),Z6773,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3445,(R (R Z7752 u28 28) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z587 76),(R Z4981 u32 32),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1864,Z5794,Z1864,Z1864⟩,⟨Z2682,Z6928,Z2682,Z2682⟩,Z3713⟩,⟨⟨(R u90 Z895 90),(R Z5149 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2115 121),Z6148,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2875 u127 127),Z7247,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4439 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1231 u84 84),(R Z5448 u27 27),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2313,(R Z6640 u99 99),Z2313,Z2313⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z7524 u28 28) u99 99),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4663,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1712,Z5663,Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u104 104),Z6802,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3500,(R Z7831 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z638,Z5017,Z638,Z638⟩,⟨(R u102 Z1905 102),Z5826,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2719,(R Z6995 u28 28),Z2719,Z2719⟩,Z3760⟩,⟨⟨(R Z964 u84 84),(R Z5179 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2161,(R Z6236 u80 80),Z2161,Z2161⟩,⟨(R Z2927 u104 104),(R Z7295 u80 80),(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4195 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1072,(R Z5241 u32 32),Z1072,Z1072⟩,⟨Z2221,(R Z6328 u80 80),Z2221,Z2221⟩,⟨(R u121 Z2962 121),(R Z7356 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4487,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5488 u27 27),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),Z6729,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z7616 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4908 u32 32) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1758,Z5702,Z1758,Z1758⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,Z3613⟩,⟨⟨(R Z703 u94 94),Z5052,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5968,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2777 62),(R Z7097 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5282,Z1114,Z1114⟩,⟨Z2253,(R Z6412 u28 28),Z2253,Z2253⟩,⟨(R Z3092 u64 64),(R (R Z7434 u28 28) u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z4579,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5595 u32 32),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2413 63),Z6752,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,(R Z7714 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z522 76),Z4934,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1827,Z5771,Z1827,Z1827⟩,⟨(R u115 (R Z2660 u99 99) 115),Z6879,(R u115 (R Z2660 u99 99) 115),(R u115 (R Z2660 u99 99) 115)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R (R Z5115 u32 32) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z6044 u80 80),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u63 Z2827 63),Z7187,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4356 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1198,(R (R Z5433 u27 27) u32 32),Z1198,Z1198⟩,⟨(R u76 Z2283 76),(R Z6496 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3191 62),(R Z7483 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z334,Z4625,Z334,Z334⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5628 u32 32),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u40 Z2459 40),(R Z6779 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3455,(R Z7764 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4985 u32 32),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5800,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2686,(R (R Z6939 u80 80) u99 99),Z2686,Z2686⟩,Z3727⟩,⟨⟨(R u90 Z908 90),(R Z5155 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u40 Z2888 40),Z7271,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4064 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z4445 u32 32),Z141,Z141⟩,⟨Z1235,(R Z5464 u27 27),Z1235,Z1235⟩,⟨(R Z2320 u61 61),Z6664,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7546 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4679,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1735 u38 38),Z5668,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2516 57),Z6812,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3506,Z7839,Z3506,Z3506⟩⟩,⟨⟨(R Z650 u93 93),Z5022,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1956 102),Z5840,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2731,(R Z7019 u99 99),Z2731,Z2731⟩,Z3776⟩,⟨⟨Z976,(R Z5190 u84 84),Z976,Z976⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,⟨(R u57 Z2935 57),(R Z7306 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z5254,Z1076,Z1076⟩,⟨(R Z2237 u99 99),(R Z6348 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7361 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z264,Z4504,Z264,Z264⟩,⟨(R Z1390 u95 95),(R Z5495 u27 27),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2384 126),Z6735,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R Z7649 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4914 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1788 u51 51),Z5754,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2598,Z6859,Z2598,Z2598⟩,Z3635⟩,⟨⟨(R u71 Z749 71),(R Z5066 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),Z5984,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z7116,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4319 u27 27) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),Z5289,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2267 u12 12),Z6440,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3104,(R Z7442 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u29 Z1458 29) 31),(R Z5610 u32 32),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨Z2431,(R Z6757 u99 99),Z2431,Z2431⟩,⟨Z3417,Z7727,Z3417,Z3417⟩⟩,⟨⟨Z545,(R Z4956 u27 27),Z545,Z545⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u115 (R Z2664 u99 99) 115),(R Z6891 u28 28),(R u115 (R Z2664 u99 99) 115),(R u115 (R Z2664 u99 99) 115)⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R (R Z5120 u32 32) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R (R Z2848 u23 23) u51 51),(R Z7200 u80 80),(R (R Z2848 u23 23) u51 51),(R (R Z2848 u23 23) u51 51)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4364 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5437 u27 27) u32 32),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u76 Z2287 76),Z6524,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),Z7489,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4639,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1669 1),(R Z5634 u32 32),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2477 u64 64),(R Z6785 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,(R Z7800 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4992,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1893 u38 38),Z5812,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u115 Z2697 115),Z6959,(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3737⟩,⟨⟨Z917,(R Z5163 u84 84),Z917,Z917⟩,⟨Z2131,Z6188,Z2131,Z2131⟩,⟨(R Z2900 u64 64),(R Z7277 u99 99),(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4086⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4456 u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5470 u27 27),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2339,Z6708,Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z7578 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u102 Z1743 102),Z5674,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2542 121),(R Z6822 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3525⟩,⟨⟨Z654,Z5029,Z654,Z654⟩,⟨(R u102 Z1968 102),Z5850,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2741 u61 61),Z7033,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3783⟩,⟨⟨Z986,(R Z5213 u27 27),Z986,Z986⟩,⟨(R Z2187 u122 122),Z6264,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7325 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4226,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R Z2241 u99 99),(R Z6364 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7380 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4555,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1421 90),(R Z5504 u27 27),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6742,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z485 90),(R Z4922 u27 27),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R Z2608 u122 122),(R Z6863 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3644⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R (R Z5090 u27 27) u84 84),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨(R u71 Z2019 71),(R Z6004 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2807 126),(R Z7133 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2274,(R Z6453 u28 28),Z2274,Z2274⟩,⟨Z3117,(R (R Z7450 u28 28) u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z326 71),Z4599,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5615 u32 32),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2449,(R Z6764 u80 80),Z2449,Z2449⟩,⟨Z3427,(R Z7744 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z580 76),(R Z4960 u27 27),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1842,Z5789,Z1842,Z1842⟩,⟨Z2678,Z6920,Z2678,Z2678⟩,Z3707⟩,⟨⟨Z877,(R Z5132 u84 84),Z877,Z877⟩,⟨(R u57 Z2095 57),(R Z6112 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u115 Z2857 115),Z7236,(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R Z3915 u27 27)⟩⟩,⟨⟨⟨Z88,(R Z4431 u32 32),Z88,Z88⟩,⟨Z1224,(R Z5444 u27 27),Z1224,Z1224⟩,⟨Z2297,(R Z6560 u28 28),Z2297,Z2297⟩,⟨(R u126 Z3202 126),Z7501,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4649,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u65 Z1695 65),(R Z5641 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6790 u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3488,(R Z7827 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u29 Z609 29),Z5012,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u102 Z1899 102),Z5820,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2704,(R Z6972 u28 28),Z2704,Z2704⟩,Z3754⟩,⟨⟨(R (R (R Z942 u23 23) u27 27) u51 51),(R Z5170 u84 84),(R (R (R Z942 u23 23) u27 27) u51 51),(R (R (R Z942 u23 23) u27 27) u51 51)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨Z2917,Z7288,Z2917,Z2917⟩,Z4111⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4461 u32 32),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z1316 90),(R Z5475 u27 27),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2346,(R Z6716 u80 80),Z2346,Z2346⟩,⟨Z3319,(R (R Z7590 u28 28) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4711,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1750 102),Z5683,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2550 121),Z6831,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩,⟨⟨Z665,Z5034,Z665,Z665⟩,⟨(R (R u102 Z1973 102) u104 104),Z5869,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2761,(R Z7058 u28 28),Z2761,Z2761⟩,Z3806⟩,⟨⟨(R Z996 u28 28),(R Z5218 u27 27),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2196,Z6288,Z2196,Z2196⟩,⟨(R u121 Z2954 121),Z7339,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4167 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28540 ok28540)
