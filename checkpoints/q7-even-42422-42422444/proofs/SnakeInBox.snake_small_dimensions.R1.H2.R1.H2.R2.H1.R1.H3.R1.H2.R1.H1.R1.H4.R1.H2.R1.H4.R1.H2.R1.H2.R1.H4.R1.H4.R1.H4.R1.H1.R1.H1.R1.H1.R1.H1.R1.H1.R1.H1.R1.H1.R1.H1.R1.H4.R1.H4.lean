import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 134703731900490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 882806692101259286) (lf 2023669) (lf 2023669))) (node (node (lf 79791760605869320014209030) (lf 9328836660) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 954857685043019820) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 6493992579054663139336) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388927) (lf 972878685588357156) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5436219409) (lf 327704) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 9371864826031473524794) (lf 16644571321) (lf 16644571321)) (node (lf 2105567) (lf 5682263784414951669772) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 7453340386469849055280) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 139651667968076) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 7231871355800711905300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 8191327255104513048646) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204359) (lf 9328869400) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 589864) (lf 6912548903) (lf 6912548903)) (node (lf 114912724082829) (lf 972891876976427088) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 8191246163922941165590) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 9328836680) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 12482723892) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070629994644) (lf 7969741112153366380552) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 864793387331960856) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454618) (lf 12885491776) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859747) (lf 7305586270103599759372) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 1044939579503476798) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873654468620) (lf 102265050841116) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 15301640278) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093924) (lf 7969849205141493235732) (lf 136355080093924) (lf 136355080093924)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1117018059967332392) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 828743704423596040) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 828755800259641370) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 909828288926007304) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 954875276826345496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551866543) (lf 112155958018120) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 972878683977744396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 972888582535184458) (lf 3424567) (lf 3424567))) (node (node (lf 1564831) (lf 954848888949997596) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 1103473177297993736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 7969930269934786052116) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 188423) (lf 954857688331354156) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 105564659515436) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 7231799291609604079624) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 828753601907441700) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 16644104312) (lf 1302667) (lf 1302667)) (node (lf 434227) (lf 15435874356) (lf 434227) (lf 434227)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 7453340383171314171946) (lf 3326229) (lf 3326229))) (node (node (lf 84023517438318590189256710) (lf 15301640216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526449) (lf 15301640264) (lf 12953526449) (lf 12953526449)) (node (lf 135805726957799) (lf 6272568606372032331796) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 7969885260326791331908) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 94562832187432) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 1103492969447112726) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718415) (lf 7453223278585886048278) (lf 17114718415) (lf 17114718415)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 9328459800) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 864793387331960872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1103492972131467326) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 972878684648833046) (lf 2023651) (lf 2023651))) (node (node (lf 9195012228) (lf 425995) (lf 9195012228) (lf 9195012228)) (node (lf 97318390243469) (lf 11543429164) (lf 97318390243469) (lf 97318390243469)) (node (lf 116562394103954) (lf 7453223270889304653832) (lf 116562394103954) (lf 116562394103954)) (node (lf 1153061708850118846) (lf 7305793448880598712356) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14026940557) (lf 94562832187416) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 9371900854828492554298) (lf 16644571321) (lf 16644571321)) (node (lf 2105553) (lf 6493920523659648335884) (lf 2105553) (lf 2105553)) (node (lf 3162407) (lf 7674737344151785357360) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128323) (lf 1026937269984641108) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273498665) (lf 7969741118750436147220) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 8191327257303536304202) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 1335435) (lf 1335435)) (node (lf 95668720124038) (lf 1144026463994478632) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323589) (lf 828739306377019400) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147495) (lf 8191264178321450680342) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 954875276826345483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1144019866924613684) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 105557948629016) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 918820090991411228) (lf 10537361549) (lf 10537361549)) (node (lf 954875284410613892) (lf 15301640282) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960203) (lf 7969876226739257507860) (lf 16040960203) (lf 16040960203)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 9328721960) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 17046683688) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 7453151213295266594824) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988130267224) (lf 882806692369694746) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 385041) (lf 125353386082390) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 1026937269984591924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900403601361141784) (lf 1044936277747367944) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293453) (lf 7969885243834116915238) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 1144026463994478616) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287689374) (lf 13690830920) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1044949475108126800) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 113263053914246) (lf 1103496267042521096) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941677) (lf 6051225692985136201750) (lf 1941677) (lf 1941677)) (lf 3359091))) (node (node (node (lf 1237127) (lf 94567328858156) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 7969669054559328321544) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 8560036937906308562980) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 85764591550488) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 7822284280641524072506) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 7674755336560062316552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079))) (node (node (lf 10604437638) (lf 774704900767809564) (lf 10604437638) (lf 10604437638)) (node (lf 1153027620231119024) (lf 17046683720) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805324288167) (lf 7453160227091591118868) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 7969930296323065118788) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 1026915279751708712) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 792723702625468452) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712428351662) (lf 7305658333195195957270) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 102263909990424) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 102260621656104) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1103509465208782916) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7969849206241004863510) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 954865381221548043) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 9150611975841031946284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400632852) (lf 6272640657369000624136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249067257) (lf 7969885242734605287460) (lf 17249067257) (lf 17249067257))) (node (node (lf 1450129) (lf 4832264216) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 12482986042) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 7305577262904345001996) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 7969930285327948841008) (lf 3326247) (lf 3326247))) (node (node (lf 6862900449933387776138) (lf 954848888547082268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 882806691967041556) (lf 66527500738633) (lf 66527500738633)) (lf 3539285))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 14227767336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697860) (lf 7674476113383164837896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1040503) (lf 828752501724708890) (lf 1040503) (lf 1040503))) (node (node (lf 95118293049477) (lf 112159514902604) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 125351037042740) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 7231916385199915925512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 1144019866924613656) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 125357211287616) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076771388835266596) (lf 7453232280287582666764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 1071964475802632260) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 10469572636) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 126459138850916) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040681643) (lf 7674737328758622568468) (lf 16040681643) (lf 16040681643)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 125351036780555) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702001000833034) (lf 11543150636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448523) (lf 8559955857719852957704) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 999900282681540634) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 136348502523990) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 6040502324) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 8191264187117543702566) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 1035944469373550616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 1035944469373550664) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 8191246158425383026700) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 8560172060188781084734) (lf 3408193) (lf 3408193))) (node (node (lf 1302685) (lf 10469720092) (lf 1302685) (lf 1302685)) (node (lf 1035941177349128326) (lf 134702523645972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 7305604289999667413014) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 102258474123275) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 828747002958528520) (lf 14027448525) (lf 14027448525)) (node (lf 17181868268) (lf 7305703376888051138596) (lf 17181868268) (lf 17181868268))) (node (node (lf 1695919) (lf 954848888546885656) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 9150449853951027707962) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105785658223678075989245982) (lf 7969930263337716285448) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522841) (lf 855785096081817648) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 918820090991149084) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 116561923440716) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 6125057704176870785044) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8560262135479863541828) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 1144008871808172072) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 134702523793446) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 116557561364504) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 1103496271471706186) (lf 59928820162573) (lf 59928820162573)) (node (lf 958565) (lf 7969876227838769135638) (lf 958565) (lf 958565))) (node (node (lf 1155211) (lf 12482723851) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 139649520484396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 7231871349203642138632) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018049) (lf 828755801064947750) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 125351036878872) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 9371981919621785370682) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 8191020978444014092300) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 909831590682116158) (lf 3244331) (lf 3244331))) (node (node (lf 837756402512576650) (lf 10469408796) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 9372062998708729348180) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 972878684514615316) (lf 136904835916005) (lf 136904835916005)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 954848892238331932) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 136347495612456) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 6051198663690790535176) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114800375) (lf 7305658335394219212826) (lf 17114800375) (lf 17114800375))) (node (node (lf 6346382602072256233604) (lf 116557292945492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 139646433034292) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 8560081958509419560968) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 7305766428382346068006) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 6040387608) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691405471) (lf 136352327729216) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132901) (lf 855785093665898508) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 999907981276201030) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 139653412798566) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757540335786) (lf 7674755343157132083220) (lf 129757540335786) (lf 129757540335786)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 837764094462738476) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 7674755346455666966554) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187975) (lf 15301640203) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 139646433181748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 7969876220142187741192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178773) (lf 8560262118987189125158) (lf 3178773) (lf 3178773))) (node (node (lf 1677910035) (lf 125351037157400) (lf 1677910035) (lf 1677910035)) (node (lf 106115691389105) (lf 125351037157448) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 8560199054298754662412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457347) (lf 8191264200311683235902) (lf 3457347) (lf 3457347))) (node (node (lf 1581213) (lf 136349911810076) (lf 1581213) (lf 1581213)) (node (lf 40136939708425) (lf 936830094205911060) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 6125057705276382412822) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 116553870114827) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 882806693040783396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 10469212184) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759832051750) (lf 1116994970222919738) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 14967054545) (lf 8191327221019652587528) (lf 14967054545) (lf 14967054545)) (node (lf 3293467) (lf 936849889374634032) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853262856) (lf 1026906483658653724) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 14161584323) (lf 13690945612) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 7453223277486374420500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 8560199086184591867974) (lf 3342667) (lf 3342667))) (node (node (lf 8338730055520019054755) (lf 112155286732840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 1103492970789290026) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7453277321781414592534) (lf 811091) (lf 811091)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 426024) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175202411205714526218) (lf 111063023444042) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 891813891356016662) (lf 2007267) (lf 2007267))) (node (node (lf 79174032212100) (lf 6040223755) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 828752500516749320) (lf 6107586579) (lf 6107586579)) (node (lf 140204310257855) (lf 1044936279626416164) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9731940489) (lf 136347495235608) (lf 9731940489) (lf 9731940489)) (node (lf 16644571321) (lf 954865381624414266) (lf 16644571321) (lf 16644571321)) (node (lf 17248755921) (lf 6051198665889813790732) (lf 17248755921) (lf 17248755921)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173))) (node (node (lf 32437673615379) (lf 7822194192156302082076) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161633475) (lf 1026937269984608340) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 8560262136579375169606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 126452897726488) (lf 1335431) (lf 1335431)) (node (lf 6912532515) (lf 954875276826345512) (lf 6912532515) (lf 6912532515)) (node (lf 130305886871749) (lf 1103509466953613406) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 8560181045397803286550) (lf 2007253) (lf 2007253))) (node (node (lf 42334217707533) (lf 1105992) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485359) (lf 918839882200645684) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 8191102041038283653128) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 7969786164642314584102) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 102259413696536) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 1144019866924679232) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 1071961177267748926) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 9371783744745506291740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 15435874390) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644907238) (lf 7305793440084505690132) (lf 16644907238) (lf 16644907238)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 3489988619) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1144039658134208552) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 7010429355525432049672) (lf 7449747535) (lf 7449747535)) (node (lf 13872496543863466164312) (lf 7453250302382673575962) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 139275) (lf 1144030862041055243) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 1144026463994478644) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 936849886690279432) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 7969876236634862157862) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 1026932871938015256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200551866527) (lf 112156226453576) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 1044936278015803404) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 999910180299456586) (lf 3522871) (lf 3522871))) (node (node (lf 1826975) (lf 8412670146501176623132) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768226848774) (lf 134702523547656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 8191291198819703324692) (lf 7315497005) (lf 7315497005)) (lf 3309935))) (node (node (node (lf 319495) (lf 94567060389932) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 9150449846254446313516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 7305658340891777351716) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 16643981323) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 16643981364) (lf 3959857203) (lf 3959857203)) (node (lf 6241820701) (lf 7969885227341442498568) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 7305793452179133595690) (lf 3162391) (lf 3162391))) (node (node (lf 86871553228934) (lf 1144039658134208536) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695665) (lf 1117018059967332424) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 828744804740546580) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1103500666028621846) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 7674584207470803320854) (lf 17114718383) (lf 17114718383)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 94567060045848) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 102259413696552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 909831586588475454) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 1044936278686892054) (lf 2023635) (lf 2023635))) (node (node (lf 9664798854) (lf 1138740) (lf 9664798854) (lf 9664798854)) (node (lf 130304007577765) (lf 1116987273641639980) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 1153061708849987774) (lf 7453367401470543560740) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1187977) (lf 954857684640038936) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 1026922976333447226) (lf 1531963) (lf 1531963)) (node (lf 140752388292816) (lf 828743704692031500) (lf 140752388292816) (lf 140752388292816)) (node (lf 3211559) (lf 7969885249331675054128) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 864776894657495068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 14227816532) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 7453250299084138692628) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 8191327260602071187536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 116554273030184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 7231754255613330292744) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 8781559988681230073878) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017446539126980612) (lf 112159246434380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 112155286896692) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 7453250292487068925960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 918839882200645656) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 9371900858127027437632) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 7453223273088327909388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 972885284000301124) (lf 3211569) (lf 3211569))) (node (node (lf 10537312397) (lf 954848888547246108) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878448541828) (lf 15435874394) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960171) (lf 8191237155624174780436) (lf 16040960171) (lf 16040960171)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 116553870016523) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 864785690750517292) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 7674512142180183867400) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456473) (lf 891813891624452122) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647185) (lf 125353654517846) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 1035944469373550644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885013) (lf 1071957875511640072) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 8560181054193896308774) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 116554004594712) (lf 85771907383428) (lf 85771907383428)) (node (lf 9371810785588751483038) (lf 1117004865827602504) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616135) (lf 7453376395475658784780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 999917876880851032) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 1026906483659030556) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1103500665089097736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 6125012669280108625942) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 94563771940908) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396576851988690042896) (lf 8191029983444245594120) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711434936395595868) (lf 7305676355290286866468) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 774704900767711256) (lf 1695879) (lf 1695879)) (node (lf 102266595197074) (lf 8412580091001303466042) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825364451415) (lf 7969903241739952013320) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7969903260431649685546) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 85765396955164) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 954875277229064268) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 7674521155976508391444) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 8191291225207982391364) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 1035922479140667432) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 909817292534661156) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 7453232285785140805654) (lf 1007735) (lf 1007735)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 12482723880) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 1103496271203270726) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7305793441184017317910) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 102263641784378) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9371972904725949218860) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974708232082422267924) (lf 6494001586253917896712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105599) (lf 7674755351953225105444) (lf 2105599) (lf 2105599))) (node (node (lf 1712273) (lf 116553870114840) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957909034) (lf 1144016568389943354) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 8191327243009885143088) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 85767947190300) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 126458065109076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 891813891221798932) (lf 66527500738601) (lf 66527500738601)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 7969624018563054534664) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 7305649328194964455450) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 1035940073810214988) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 126450682888244) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 7305703361494888349704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 112155286896664) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 9371972915721065496640) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304034852) (lf 828755799320117260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 909835988728627270) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 7822338307344378200092) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 130857723248842) (lf 7969885233938512265236) (lf 130857723248842) (lf 130857723248842)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 126453166161960) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 1116987273641361452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 5682272789415183171592) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 1044936278955327514) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647215) (lf 125351037190155) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 125351037157428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 7305793433487435923464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 8560199068592405823526) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 14227767368) (lf 175926223028272) (lf 175926223028272)) (node (lf 65428391780423) (lf 7674755338759085572108) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 7453376422963449479230) (lf 3440961) (lf 3440961))) (node (node (lf 1581215) (lf 125354795368476) (lf 1581215) (lf 1581215)) (node (lf 44535120453701) (lf 1103489670777962516) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 7453178242589612261398) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 102263909990452) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 918828887755554860) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432081) (lf 7010456377123196321800) (lf 14027432081) (lf 14027432081)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574581133446) (lf 85767678558232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 102260353335354) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17114587343) (lf 8191291192222633558024) (lf 17114587343) (lf 17114587343)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395))) (node (node (lf 1261021641035644936) (lf 954848888546983964) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97322144410151951708749891) (lf 9371900864724097204300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143297191) (lf 6493992585651732906004) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 8560289157077627813956) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 102258474123304) (lf 15235080355) (lf 15235080355)) (node (lf 57730333810761) (lf 101166210834470) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007715) (lf 7969759134248457289750) (lf 1007715) (lf 1007715)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 9060401176) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1144019866924613672) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 1103509465611436106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958549) (lf 7453376400973216923670) (lf 958549) (lf 958549))) (node (node (lf 1269899) (lf 12483387450) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109380) (lf 7305658325498614562824) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105537) (lf 7453250308979743342630) (lf 2105537) (lf 2105537))) (node (node (lf 1812111379) (lf 126450682724376) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 8559955859918876213260) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 936853188446388286) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 1116978477548339228) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 125351037190230) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 1044936278552674324) (lf 136355080093924) (lf 136355080093924)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 85771235803164) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 737320) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7453232287984164061210) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 116554273030155) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 954875276826345524) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 855785093397463048) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 7453340380972290916390) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 125351037042712) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117051) (lf 139650862661696) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108474179749) (lf 882806691430170636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 1044943977549987910) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 139654620758136) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857051963562) (lf 7969903248337021779988) (lf 130857051963562) (lf 130857051963562)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 94561490010123) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 9150422824656682041388) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 9187586568371679461560) (lf 7969903251635556663322) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302673) (lf 15301959780) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 15301640244) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869909) (lf 8191237149027105013768) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 7305703380186586021930) (lf 3195157) (lf 3195157))) (node (node (lf 2080579607) (lf 704536) (lf 2080579607) (lf 2080579607)) (node (lf 12953575609) (lf 704584) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777123) (lf 7969930265536739541004) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178821) (lf 8560199081786545356862) (lf 3178821) (lf 3178821))) (node (node (lf 1581201) (lf 94561490010152) (lf 1581201) (lf 1581201)) (node (lf 48933703852103) (lf 936830094608564244) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718439) (lf 6493992586751244533782) (lf 17114718439) (lf 17114718439)) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 9150503889449974857772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933443) (lf 7674539163777948139528) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902398014) (lf 891813892295540772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5435957261) (lf 1116978477548142616) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759832051734) (lf 1144016568389795898) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1827033) (lf 8560262102494514708488) (lf 1827033) (lf 1827033)) (node (lf 3326235) (lf 972878686393663536) (lf 3326235) (lf 3326235))) (node (node (lf 1261056275853246472) (lf 10469310492) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 8781695141208057757862) (lf 7674584206371291693076) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 7969930297422576746566) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 116553870114856) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 134703329247300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 85771235328024) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500821782538) (lf 134705745166440) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007251) (lf 909828289865531414) (lf 2007251) (lf 2007251))) (node (node (lf 79174032212100) (lf 9328869428) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 8486457131592242069548) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 7231862342004387381256) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 7305766427282834440228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187981) (lf 94561490010136) (lf 1187981) (lf 1187981)) (node (lf 2031801) (lf 8412670162993851039802) (lf 2031801) (lf 2031801)) (node (lf 1777873) (lf 6124985642184786214924) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 7674728336952530599984) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 14227783764) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 7453232284685629177876) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 8560289158177139441734) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 126453166161944) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1026932871938015272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7674755344256643710998) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 589835) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 105559156588596) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 8560036922513145774088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 8560081975002093977638) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 12482723864) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 918839882871832640) (lf 102816283967642) (lf 102816283967642)) (node (lf 59930162520101) (lf 7674521151578461880332) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873654419468) (lf 105563585773596) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377182341) (lf 16643981398) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644907236) (lf 7453367392674450538516) (lf 16644907236) (lf 16644907236)) (lf 3211615))) (node (node (node (lf 2483200005) (lf 9328558120) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 15435874344) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 7305703371390492999706) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 139271) (lf 9060434006) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 116554004594740) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 972878683709308936) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301))) (node (node (lf 83418980840614172431630340) (lf 1035940071326973976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864796144299262110) (lf 1026932871938015304) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074083391570215076) (lf 7453340366678639755276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 972891881070067792) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 1103490769484300296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 8560226080294565445652) (lf 1941733) (lf 1941733)) (lf 3342703))) (node (node (node (lf 581639) (lf 94567328825388) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 9371810775139363586092) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7453160220494521352200) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 7453232293481722200100) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 483379) (lf 17046683700) (lf 483379) (lf 483379)) (node (lf 6241755165) (lf 8191246156226359771144) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7453367404769078444074) (lf 3211543) (lf 3211543))) (node (node (lf 86871553228934) (lf 15435874328) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248559289) (lf 15435874376) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777063) (lf 7010438369321756573716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 8560181070686570725444) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 1103492969715548186) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452495) (lf 6494001593950499291158) (lf 140203773452495) (lf 140203773452495)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 94567328481304) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 954865381221548072) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1103490773510832196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 9664798852) (lf 102263910105146) (lf 9664798852) (lf 9664798852)) (node (lf 130304007577741) (lf 11543461932) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 7969732104954111623176) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061708313116862) (lf 7453376408669798318116) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11879456905) (lf 94563771711512) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 12482953274) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 8191246178216592326704) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 85766739230748) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505183301) (lf 1117009263874228308) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 7969759133148945661972) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 8560262142076933308496) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 774704900767711243) (lf 1335443) (lf 1335443)) (node (lf 126455045701766) (lf 1026937269984591912) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 7305541231908302716936) (lf 130306155323533) (lf 130306155323533)) (node (lf 991351) (lf 7969930271034297679894) (lf 991351) (lf 991351))) (node (node (lf 95118293082253) (lf 112159514869836) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 116553870278708) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7969759126551875895304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 105558888153112) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 12885606464) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280612) (lf 828753600296828940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 999906881764573252) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 85767947354140) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276495052932) (lf 16643981402) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906463915) (lf 8560172037099036901396) (lf 15906463915) (lf 15906463915)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 9060401192) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 918828887084269612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 7969660047360073564168) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 909828290133966874) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385035) (lf 126453166162006) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 14227767348) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16644776148) (lf 7305766411889671651336) (lf 16644776148) (lf 16644776148)) (node (lf 3162383) (lf 7674755353052736733222) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 116554273030168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 116554273030216) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616103) (lf 7674737324360576057356) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 1044953873154637912) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 10469687324) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 1103463281961631756) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676909) (lf 828747003898052630) (lf 15906676909) (lf 15906676909)) (lf 3473779))) (node (node (node (lf 1630343) (lf 11543085067) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 11543314476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525584) (lf 8559964864919107715080) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2105581) (lf 7453250307880231714852) (lf 2105581) (lf 2105581))) (node (node (lf 1433759) (lf 85766739034136) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 8486367067296275890234) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12913148743045081579550) (lf 8191264170624869285896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408153) (lf 8191264189316566958122) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346069) (lf 837755296490520604) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 6125012668180596998164) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 8560226106682844512324) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 909817292937314340) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 112159246352408) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 1144016568389681192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1103500669249847366) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 7453367393773962166294) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 352267) (lf 102260621656075) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 126455380754476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726246480931749908) (lf 828753600028393480) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249067201) (lf 7969930278730879074340) (lf 17249067201) (lf 17249067201))) (node (node (lf 14027202705) (lf 5771788312) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 125356808634426) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 882809992917844030) (lf 3162411) (lf 3162411))) (node (node (lf 837756402579759242) (lf 1026906483658752028) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 909828289731313684) (lf 57731139051561) (lf 57731139051561)) (lf 3178841))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1144030862041055272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 8559919828922833928200) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974951) (lf 7453223280784909303834) (lf 974951) (lf 974951))) (node (node (lf 112711552835717) (lf 13691314252) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 589876) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603545) (lf 7674638242969750470664) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 1044936279760633894) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 116553870278680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341883) (lf 126456722931776) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425541) (lf 7453250294686092181516) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424565) (lf 936857586492899398) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 918820091662532636) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 139653278580836) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857723248810) (lf 8191246162823429537812) (lf 130857723248810) (lf 130857723248810)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 1144008871808237612) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 6051207670890045292552) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360920) (lf 7453340374375221149722) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81605370723245044590002182) (lf 737291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 704564) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961242) (lf 7453367386077380771848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 7969930279830390702118) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747780) (lf 1117009263874179096) (lf 116558702747780) (lf 116558702747780)) (node (lf 21475369022) (lf 1117009263874179144) (lf 21475369022) (lf 21475369022)) (node (lf 61029808136231) (lf 7969903243938975268876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 7674755366246876266558) (lf 3522881) (lf 3522881))) (node (node (lf 12953297041) (lf 9371972895929856196636) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964805) (lf 1103490770289606676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1648386740299874350) (lf 7674539171474529533974) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 9328721972) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 918828888023990316) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912791199888) (lf 7231817306008113594376) (lf 114912791199888) (lf 114912791199888)) (node (lf 69826438225983) (lf 8560081973902582349860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 1026906483658555416) (lf 1187857) (lf 1187857)) (node (lf 4228177943) (lf 1035930175722291258) (lf 4228177943) (lf 4228177943)) (node (lf 17114587295) (lf 8560226073697495678984) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163))) (node (node (lf 1261056275853262868) (lf 85767678656540) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13356277955) (lf 1144026463994560588) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 828752501322055700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 8781695121958818873412) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 105557411659816) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1103492970520854566) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 828759098526138390) (lf 1007699) (lf 1007699)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 9328836632) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 116553870278696) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 972891876573773904) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 7674737329858134196246) (lf 958517) (lf 958517))) (node (node (lf 1400971) (lf 12885426187) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 864793387331960884) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109332) (lf 7453232278088559411208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 828759099599880230) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 426008) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 8781316788803793485836) (lf 1892579) (lf 1892579)) (node (lf 3309867) (lf 972881985465417790) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 737366) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355080093924) (lf 7305766418486741418004) (lf 136355080093924) (lf 136355080093924)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 139646433181736) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 6272559592575707807752) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 7969741122048971030554) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 116557561413716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 112156226453556) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 589848) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117039) (lf 9372062987713613070400) (lf 140200686117039) (lf 140200686117039)) (node (lf 130307497435301) (lf 909828289194442764) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 1071965575314260038) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 112160655638556) (lf 1302683) (lf 1302683)) (node (lf 56630151012419) (lf 1103463281693196296) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941613) (lf 8191264177221939052564) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 9445854496202495295672) (lf 8191264180520473935898) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 8560172030501967134728) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 909828291207708714) (lf 3227925) (lf 3227925))) (node (node (lf 47830836387863) (lf 139646433148952) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575601) (lf 125351037190216) (lf 12953575601) (lf 12953575601)) (node (lf 128108608643271) (lf 8191327223218675843084) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 8781560010671462629438) (lf 3195205) (lf 3195205))) (node (node (lf 105563720745104) (lf 837764092583575592) (lf 105563720745104) (lf 105563720745104)) (node (lf 57729796874311) (lf 134702523662358) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911055) (lf 828752501456273430) (lf 16040911055) (lf 16040911055)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 9060401204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 9371864818334892130348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 7969687068957837836296) (lf 6107619411) (lf 6107619411)) (node (lf 141304358887647) (lf 909828290805055524) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288473609) (lf 94560953106456) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759026647062) (lf 918836584605384762) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 17248805073) (lf 8560289124092278980616) (lf 17248805073) (lf 17248805073)) (node (lf 3375389) (lf 1044936280431722544) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 9371972922318135263308) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 8560027921910960783380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 8191291226307494019142) (lf 3490125) (lf 3490125))) (node (node (lf 55528894275619) (lf 5771788328) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 134703463465030) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7969786155846221561878) (lf 679987) (lf 679987)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 9060024344) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 139646432870440) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175256455500754599946) (lf 909831586185822270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 936849887629803542) (lf 2007219) (lf 2007219))) (node (node (lf 79174032212100) (lf 125351036878859) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 116559775957036) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118878) (lf 7453340379872779288612) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11879456909) (lf 864785690750451736) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 116560715481146) (lf 16644571321) (lf 16644571321)) (node (lf 2105561) (lf 6272559594774731063308) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 7969876242132420296752) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1117009263874195540) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 7674593213570546450452) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 7969930299621600002122) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 1105944) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 13690830888) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871693) (lf 6124949611188743929864) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523817079) (lf 7969903249436533407766) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 1138760) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 8781397851398063046664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 855785095410728998) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1144016568389681176) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 8412634137495366893632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 55531981545509) (lf 828747003226963980) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506477) (lf 909834889216999492) (lf 3506477) (lf 3506477))) (node (node (lf 10537361557) (lf 9371810766343270563868) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276964839618) (lf 17046683734) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960227) (lf 7674728321559367811092) (lf 16040960227) (lf 16040960227)) (lf 3244383))) (node (node (node (lf 4630683653) (lf 102263909990440) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 16643981352) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 855785094605422618) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253969) (lf 9328869462) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 116554273030196) (lf 35737416605737) (lf 35737416605737)) (node (lf 103972048106303450790821912) (lf 999900281473581064) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 13690830872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287689390) (lf 1035940071326974024) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9003074085041038983332) (lf 7305793435686459179020) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 999913478834339920) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 1103492968507588616) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941709) (lf 8191327227616722354196) (lf 1941709) (lf 1941709)) (lf 3482023))) (node (node (node (lf 1122439) (lf 94564040146955) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 918828887084433452) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 7674521149379438624776) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007709) (lf 7969741127546529169444) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 17046683659) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 864793387868880954) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8560172049193664806954) (lf 3227927) (lf 3227927))) (node (node (lf 10134634630) (lf 16643981336) (lf 10134634630) (lf 10134634630)) (node (lf 17248559281) (lf 16643981384) (lf 17248559281) (lf 17248559281)) (node (lf 135805324288199) (lf 7305586274501646270484) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 8560199085085080240196) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 94564040146984) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1103509462390210586) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452463) (lf 828753600967917590) (lf 140203773452463) (lf 140203773452463)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 9328558104) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 102260353220648) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1103500669115629636) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7453340372176197894166) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 918836587893719098) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 8560027915313891016712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1148553160883421374) (lf 7674737337554715590692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14026940553) (lf 11543085080) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 1026922976333479994) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 918820090991247388) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 125358553464916) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 7674638249566820237332) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490133) (lf 8560289168072744091736) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 126455515504774) (lf 1035944469373550632) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886822541) (lf 7453115184498247565320) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 8560226081394077073430) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552868493) (lf 112156226453515) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 5771952180) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 828759097586614280) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 12885426200) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 12885639232) (lf 8523358271) (lf 8523358271)) (node (lf 107598678058756990325784612) (lf 7305658327697637818380) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309873) (lf 1044942878038360132) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 1026906483658915868) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 17046683738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040878251) (lf 7453376399873705295892) (lf 16040878251) (lf 16040878251)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 6040125451) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 954857684640104492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 136905775325369) (lf 936849887898239002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385055) (lf 1106006) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 1117009263874179124) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 7453340364479616499720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 7969903258232626429990) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747794) (lf 1026937269984591896) (lf 116558702747794) (lf 116558702747794)) (node (lf 1144019321196232862) (lf 1026937269984591944) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 7969885229540465754124) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7453367415764194721854) (lf 3375425) (lf 3375425))) (node (node (lf 12953313437) (lf 1026906483659063324) (lf 12953313437) (lf 12953313437)) (node (lf 126457663250566) (lf 792710508485935116) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906480301) (lf 7231817313704694988822) (lf 15906480301) (lf 15906480301)) (lf 3539315))) (node (node (node (lf 1122313) (lf 11543863340) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 1116987273641525292) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252492816) (lf 6125012661583527231496) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007277) (lf 828759099465662500) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 918820090991050776) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 105565599039546) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913288357382309134366) (lf 8560199052099731406856) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3490073) (lf 8781559999676346351658) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346057) (lf 864776894657396764) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 7453178241490100633620) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 8191327254005001420868) (lf 3457353) (lf 3457353))) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 101166210785318) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 7305676347593705472022) (lf 974931) (lf 974931)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 112159514787864) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1026926274868150312) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 1103503967784779846) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 7674728322658879438870) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 1026922976333217803) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400518164) (lf 7010510420318724866056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105593) (lf 8191327236412815376420) (lf 2105593) (lf 2105593))) (node (node (lf 1204243) (lf 6040223768) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9371972912422530613306) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 7969660049559096819724) (lf 1876195) (lf 1876195)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179))) (node (node (lf 837755303000948874) (lf 1035913683047710748) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926681115943860034904068) (lf 139652204838996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500509225) (lf 936849887495585812) (lf 66527500509225) (lf 66527500509225)) (lf 3227993))) (node (node (node (lf 872488965) (lf 85771235688476) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 704552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 5534689829625983565832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974935) (lf 828753601236353050) (lf 974935) (lf 974935))) (node (node (lf 112711552966797) (lf 13690830859) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 136347495497780) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 7969786148149640167432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 5771952152) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 9371981922920320254016) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132933) (lf 7305703363693911605260) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 972886383511928902) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 918820091930968092) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 136354877866086) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857723052202) (lf 8560181044298291658772) (lf 130857723052202) (lf 130857723052202)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 1138728) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 7084387488397454164012) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 8560172040397571784730) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187979) (lf 1138778) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 737332) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584816600607743361050) (lf 7674728314962298044424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 8191327237512327004198) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 1144030862041055256) (lf 1237015) (lf 1237015)) (node (lf 21475369008) (lf 1144030862041055304) (lf 21475369008) (lf 21475369008)) (node (lf 65427854647335) (lf 8191264172823892541452) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 7969903271426765963326) (lf 3547567) (lf 3547567))) (node (node (lf 1286289) (lf 126454307012636) (lf 1286289) (lf 1286289)) (node (lf 57729259987013) (lf 1103492969312894996) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 8559982887014198624278) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 112155286732811) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 8412634126500250615852) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529118) (lf 855785095276511268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1140957193) (lf 1035913683047514136) (lf 1140957193) (lf 1140957193)) (node (lf 7986274327) (lf 12482838586) (lf 7986274327) (lf 7986274327)) (node (lf 139652943691934) (lf 8781587002582412951560) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277083) (lf 909828291610361904) (lf 3277083) (lf 3277083))) (node (node (lf 10330573011789929414664) (lf 85767947091996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713411) (lf 1026932871938129996) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7231862348601457147924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293515) (lf 7969903275824812474438) (lf 3293515) (lf 3293515))) (node (node (lf 15235113123) (lf 4832264232) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 909818392448942118) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 7305703369191469744150) (lf 1007667) (lf 1007667)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 9060433944) (lf 1138823) (lf 1138823)) (node (lf 2751782947) (lf 5771952168) (lf 2751782947) (lf 2751782947)) (node (lf 130306155323595) (lf 1103500669920936016) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 7969885235038023893014) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 112159514787912) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 918836583665713204) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 7674593206973476683784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075))) (node (node (lf 3422740499) (lf 136347495333912) (lf 3422740499) (lf 3422740499)) (node (lf 104466155454634) (lf 9372062984415078187066) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859779) (lf 7231799293808627335180) (lf 1859779) (lf 1859779)) (node (lf 3326251) (lf 999903583229689918) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873654468628) (lf 8412553052910864777244) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 136347495645270) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249700) (lf 7453340371076686266388) (lf 15638249700) (lf 15638249700)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 15301640232) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 6493920521460625080328) (lf 5436465223) (lf 5436465223)) (node (lf 139654621749478) (lf 8191102050933888303130) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7527046286980976582794) (lf 1026937269984591883) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1026932871938015284) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 891813890416492552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 7453367402570055188518) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 139646433034264) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117023) (lf 954875276826345544) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041039229124) (lf 936849886958714892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 936859785516154954) (lf 3408183) (lf 3408183))) (node (node (lf 1302679) (lf 9150503880653881835548) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 1103464381204840456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 8781559987581718446100) (lf 7315693645) (lf 7315693645)) (lf 3162479))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 12550791339) (lf 7527136367765052981292) (lf 12550791339) (lf 12550791339)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 6494001601647080685604) (lf 1040507) (lf 1040507))) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1144039658134208564) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 7453376393276635529224) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 1044936280029069354) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 737304) (lf 5838675991) (lf 5838675991)) (node (lf 17248559295) (lf 737352) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643239) (lf 5682272796012252938260) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 7674737355146901635140) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 1103490770423824406) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 7305649325995941199894) (lf 16040911023) (lf 16040911023)) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 5771788299) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 954857684774584364) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 6125057697579801018376) (lf 5839151171) (lf 5839151171)) (node (lf 141304358887615) (lf 936849888569327652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957257) (lf 5771690008) (lf 5435957257) (lf 5435957257)) (node (lf 1573049) (lf 112162668904506) (lf 1573049) (lf 1573049)) (node (lf 1827025) (lf 5534689831825006821388) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 7305766433879904206896) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 774704901304713244) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 136353133035596) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266164902) (lf 828753600833699860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 8560226107782356140102) (lf 3178833) (lf 3178833))) (node (node (lf 29140078370853) (lf 6040223784) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 111063023394890) (lf 50033081294923) (lf 50033081294923)) (node (lf 111830139851395718072385586) (lf 855785094336987158) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9059893259))))))
set_option maxRecDepth 524288 in
private def p28471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c07882d6a21f118c27b510d806e02aa885c0d50daa1eac3e185d6a213037c16d5107a12a1c6287bc0fd088a43da881c43d00be0dc4881510580be440e1ef83c0a20303f4225854f21ed1b4636880d4a1ff420405346d18da2425403e50fd8512418236bc6d701a943ee06d80ed05ad43e684a8782a1ef09141f286a580be1a9285ec6cd01a9086e10d82248f971fa43e585fe8e1f42f438750f580ae052a879c05f046a00ec03c50f1a12a1cb2877c0ed05b543b613282d2a1d70d8414482dca0a7004c06a90530d4143a63d5871ca1cf048c87150e58efe11ba871c06903960592870c35b06111d7e3e8875ea1bf07a414a50dd80d206fc0b2476d8e9a1db286dc35905b5420684080d4a1b307a410850d78d9e035282ac30f01aa41540c350d58c820c12851c1232145434e84a86c4849b0c3c126503d80d640f2864c0ed2191434604a824ca15f185c85750cf858e0d5a866c32d06a51d1e3f48746a1971f0438d50c981b60b6a043c0670096021a85ac1072169431e3298308a18b044416d50c38f0a1d3436550c180da114c1e4c375079142fe38e90bd8f561b2285dc2b305b542e604c81070512422a85bc7d70ea51aa635487848d4f1c7400987ab0d4d42d614482d684530acc11450b38c8a42c633587d50fd21f9a123c2470e6e1c4e3e3871282cf01a409181668c8f185c23c84c109b6191a357c6af0f1d40f6159903ca15f189c32247d98fee1e7e3f4879e8faf1f643eb4ff18daa03523c4c7e90f111d3e30e82e305dd1c5638a8ff105911d161a9874f0e8942b617182eca1570b9419a8314a153041482047f38fea1fcc81946db8db61f8c35b50a788ae03ca852c1c5069d418e0819062a127187484950a380d207240b1408580320212850c35b02160772849c2e32125427e06a90530e2d42763f08714a13701347e950998fa21c3284bc1c902d142563e886b882d301a40b4504b80c608e4825408980960222849c2ed203a0c52848c7f50e89423e077834ea0df1c5c83782caa11b012c7e9504b807201e2361c7e30d851ca639482ca8d671b3438a80d5030a094a33dc6b30cf51ec62ff904b0f61422e02980b8a0f3025403181e520f2093c844c70b210f1f8c38b508580c641e2841c0d50152420636687e10d81418e04c804901711aae3b686a981aa1aac36b469f8e121c3c34f86a90d6a1dac83147678da20352352c0d50d9a1b4434f86a50d6a1d9c831d06300f941fe3e88766a0fb1c2483c507b8e1e1eac3b5507983ca089283bc1ab03b941d61b884a9078941ce0268fcaa0e3029c16486c320df1f8c395506d8096020a835c09f20d3114407950678fa21b9a832c6e70fa21b42397c6a90e5d418e00383c0a0c3014c1085041813206ac82046e38fc21b8a82fc20314a1410e03c80d520861ad282ec2bf20b701ac11450598f821bda827d04f0e11415e3f087088deb1f8c37a47638fc21d8a82ac6f520a71f8c367419581360652828c1030105413e3f086b4a09b1f8c36d504b8fea1f22824c6a90e1d411e024808284371c3c06a86a90da9084e109801b04354116164872981aa1ca4821c7e10d99410602880b8a07f01ac15f903d83ce08a281dc49902a140e615a8fc8a06f01b41ba83cc9f3f007401882108fcb013c7d846b38fe61acc3a1c7e50cd5066604d81988693189c7cf4347869203b41a346b18d621d0a80ed01d0e8907ce0f881f30c29191e248878f0c8e1abe35787dca06b188c33850338c4e4082818c7d50e671fa439946ad8fae1ab43a98352a05f0b141a9502d8d3e1dfc235502b8c660eec255502983da00ca3a7c6b30e9d409e0f4805304294096318867aa0471d3c39ec7f50e79408632f867a8e6b1cd41aa86ad0ea5407e3f9901d8fea1cc280dc2ef1fc719ac7f18734a033185c323501782be0bea3c5c7d90f1540563ce87f50df9404e31c86888ddf1abc377501180ee12e4634500f8fea1e723a0c6ad0e820bea806c7870f271fd43c9500b8fb21cd2804c15f0959401e3018670a00b0aec131448388f2120c1c980130eb61f8434e50038d22195a800c631065e0be27ffc61b096211dc2474ffd803200bc1d441eb83d607a41924ffb86760c827e0c37d1f813fe67fc8cf107ba338a32ec6970cb93fe67f68cf507c233827fbc14b005a085a7fac2cb1fe71c247f8c7e10e513fbe34a86709fdb0fcc1ed8ce69fd701b41e4408582160212374c7c10dd13fa61e585678aba159c30a4fe781ca03ac0194fe58c3214cc3dac66b0f6a3f8e3ec87ea83db07ac0f686149fc301b422c83c89fbf01b432a863b07a13f760858fdb837e07727ecc46301e53f5e31d865a9fab10f42364fd382163f2a7e8c61f0cb93f3e30f86390cb13f360338087821a021a7e5c067010d3f260888fc786c20b6a7e2c6390c7a166a7e1c2b70bd13f0604f845908193efe28486709f7b13f43384fbb83863ee60ee8fb78d3619c27d7c09f06ee3eba7dac4531f6701b41ba83ca9f63019c08780849f5f1074228840c9f5b114c1e44fab89a619ac3ce87f50fc93ea60f782629f4f185c322852d0faa1ece3f487b29f4b19ac39287c70fd93e8e2e786709f4315cc1184f9f8c8a19e47cec7d31f371fd43f94f998266064a7cbc6170c5a191a7cac485090e00ca7c9c66305ca0cac189423183de0ae41184f918442091a321c6170c85) (ReplayFast.packedGroup 6 0x1dc63f087be8eaf1f843b847558eae1d523a5c7570e951cee3ab873a8de31d5c37847a38f5e1e8a3c7c7af0f1d1df63d7877c8e031ebc38043738f8e0dca3b7c7c70edd1ede3e387b68d471fd4351474d8e9a1f123d6c74d0f591e6e3a6879a8f0b1d343c247618e9a1d823d5c7ab0f851c1e3d587068f531f043d447998f821e62350c7e30d411d763f1875c8e071f8c381466b8fe219aa3f3c7ef0cd51f3e3f3866a8f9b1fb433547c98fd619aa2ffc7cf0bfd1d663e685fe8d471f242ff43738eb20dca009c6a300251a8635080128d3b1a74009504b88a64482114c06b0451410630e90aca00b07048505003813a40127f0c61f2005197630f865c9faf187c7eb4fad80da3eb2206c09f0819030604c80c0817b026405e45418c4215027d0c06b1f4108b6035822c845701ac115422f80d608ba131c09d04c53ea604e8fa88cab187c32a449d8c461272045c067011502ee04c80ba8173026405c40bf813202fa0b2c06902c914fe310853e8a8f18842a345438c42150a2a2c6210a89128631184a08937188c24d449f8c46127a32bc61f0cad196e30f865a8cb3187c32c4f9981363e620c9c09b0325064604d8190832f026c0cb43cd80da0f321e7c06d079d3c061be8fe09d43043c839404f809e3f4a118c06b046137e634986709bd70b0c85347158e2a093a5fbc5cb0ce11e76624819d185d058e0f28069037e058c00c81170e111cae28f80328e4b1cdc38ec7c70e491c5e07e904a8e1b10b47df4709820a026435c819b017602e40ee85cf0d3619c430185b88113022437ec1bf02d11bde0828099017602e4379c0d503b91b9e12787170e3a1f8c3d5872b0d920b24053835122451b3e13482671a551ae604a81b3061e452c0c343d1809201a4828408580d206fc04240d58d363e8a044c0d501123aec7808e551dc244ac6a283d10d67426c74343d1853e024c0f28269049e1c5c3f1872b01f2094611982ca8113022475082f51bf10226895808904a20bd46f84251854202540f282f51ba6348c18782530e2e1f8c3958e0504d203e484d8de10466452416440898542019c74d8e3b1bd634c404a81b3061e047413482510e3a1eac37c8187033a02246c243b78b9e10c206ad1470dee3aec7808e551dc2333c7078063053e024c0f281b101aa05bc0b58f571b3e04141db40d581aa04740d880fd03ca024c14f806307a2367c3598051181202640829041017609942e7824f20c23eec7ac46b387a206ac6cf43d1823a03f40f2809304720a7c031803920961ad43f0869d0e121acc009822508760dac1de8f5300da0f2603183c907a21ad42a487e120f90f2603c803d07923d3a06ac1b103ca024c14f8063020a03540b7816b1eae367c1dbd04109f609947ac824f0e2e1f8c36791350a0a3d5206ac11d036203f40f2809304720a7c03186f320f2093c2a487190e2e1c743e887e30f561ae437386cf0df2412c03c808102c203540c48d9f006a0edc21d819b02963d4c1e5c021005e0f2a379c10501fa024c04c826504ce42a47438d9f00a6412c05c86b503361f8437981888def451c3868ea11d36327471d8deb012a0c3c0d9811d0dee062c0c384df033603f402f809505422fdc050810521161c643e886b90dce453c768915702c211f426984fb09fe1e747678ecd0fea0fd437e807b007206928a7c7170fc61b3c38c87d10dce4552845c0950132094c12881e304ca422c73250618e321c5c3e887e30dce1b3c8a781608def0c3c04a82a10dee1f0438d825304a2077c0f1826520c239928abc16f09f63b3a386d14700c60aac17a8dd31bf231946f88093036608e418781e504a61c6438b871d0fa21f8c3d586b90e1a1b3c39586f9044a15248ab8e29036604140e1915906a207748adc093033606ac0c3811b1ad1456607e823905560b2413290a909f635a471381712095455e07e80d5226a112c7128e1b1f6a385401e807d07de45362828e26a2930d4417f5147a29a45248a38ea11d36327471d8deb1a620a8404a830f00be03f40d9811d006e09a412887190e2e1f443f186b90dce1b3c8aa8ed109f613fc7678ecd02de0fd403d515581fa017c15080d5226a13a4766816102de1414767514785ea451c6e9515380da0f428a8c1c309ed453e27480d4a29b3aec7808e551dc2333c6a2829f0126079411c80fd04d241bc127514ba196094a8a4d1491c760bd46e95149812606cc8a38ea11d3637ac69882a1061e0474134818b04a2432e86586f6a28f024c15582f51bf231946f88d23047203f418781e504d241bc12951459dee08e466051439d5a450617a8e048ef31d343bc513f8fc21bca89ec10705b544ee0f382c120b544e60df80f2a26f036c06f84f6a13f427c1294fcd809a3f3289ac101088203527d8c0491f611b4e36980d4a2670d8417f5131822a114c079512f822a44b622a80f28107008c00d8082a1034204055499d865e2672895c0491fa502160428164811b013c0465129856e0b6a36fc7c10dbd40b613282ca8d9b035481686cca24f1d8c35a46ab80be025c3559102a24b1bd43b2512383360772890c06b0ad60f3a36ac0d50daa1eac3e186750bad447e3b287738fc61dca88ec09d056203ca88dc11101e5446602f80d50d9a1f8435a807d000a086a88bc36103b9419606a906502c1445603582b301e5444e1f58468a223)) (q (ReplayFast.packedGroup 6 0xad416d41418282022219cc33901e544be15a81cd225d3f660e68fd8a2af17a477bc51d0b711fae1b683be8283019c3f540898112050477b4deb839201a46f55155805e3faa0a0c08902823b72880c4632201452622f9152a28f0dcc3ac4fd985863f628a2c45f079d441e28b85b8828302240a08e4ca20b117c7f551018d0a1b3a865c26d220942fe01b80f7217d431e1718312a127105c0544089a1ee0222837c031042d41b617687330ea20d4a802c56322a53fd608281dc9d2704148364d598ca61692147c28f0ce1355e2a485a298070dd47f54c01843200c41d547158f5e1b5c35a876d00fa001c1df46e79fea0892367c2c30bd11b2624681428283440404481410dce08e411981e50d92423487b91448d930a743648d3d1b2a09a407c819d007e42fa364c29d0d9e093c87486c91802040407c8715185e3a846954c01a2b23f4c84d9005006a300469546cf84d21b3c84d8c2e8e2b33a484d8e928dcf1b9c89591448dcf08e4119835b020a44ac5e38c89212619c434b83068283050438a910101121b9c06e811301fa079460191611ab203f40f2829d06b6428c8a381c103ca018c6a98d23036205bc6aa8da5012a094c84390d7088213ec6ab4d59838207946ac8d1302d605a46914d5981fa451a601c0fd03ca0a7460181c101fa0a741ad8f430d6a01e404080371aa60fd41fb8d55218e35627a1c1e5213a38561298da586160d12601cd3d04d200dc88347a983ca018c04a835b2146348c0d8816f1aaa141427d8d531aae11047f886d321d21ea4129815f061613bc33983468dcf44040f2871501120704373814122b91b9e07e829d012a09a401b86e69803066c0534bff8ce2172c1094bed8d0a13da37bc1872196094a0a0c71501fa44040f280950112070408281410dee455c08280fd00c60a7404a8d9502e230047a091551cfa014c28284fb0a0e3cfc7a18671036a110414790ab0f5e02f4793877f081e3f7a37bc105038203f4031829d012a0d6c0ee81ab0dee05a45ff805317d92ffe082803902d605c45f08e270a0a13ec2838e251c5219c40da8441215638543b383eb212a01f25f6c10517ae35a40b78dbb0a0a141c6dc867122ce103c5eb81b102de36ec27d85071b7a19c4220842f0f5e36943bf8fde97d706c40b790d71b76110427d8dbc8def0704082835b03ba06ac07e86f702d6452413381691bc11bde07e81e520de35e20a0c1c117d645940298bed03ca018c14e809517fe300460190610dee36540cd8140a2cb2fac73e8bed81fa0a74133911297d704140e081e5053a0d6c0ee819b03562fac8498bed0d6a4274129830b068e1a4c33891638c3e0c0a5f6c105212607740d580fd0e2e02045eb91650ce236e428383f51b752fae0f28063053a02548b182671af22fac5f6814182361c5c01c86b50d6e415c84e869d209a421412985110282050c31a8311208211ec3518730a2c703f40f2829d2226093c6bc8719212a1c5a38ad1010112458c38a80f922bb43dc69e471583ca02548ae8c2f04d21c541a882ff1981459e14780bca2c7022489591628e1b1c3405d5165a1263efa8b1d0f7198110b621680bca2b330bc3ce91591891457684d915ca2c334f48a3c269228d457e23080f2a2bb07943679146a2b300fc0535157a15206ac132871506a207728aac1e520df0a74133906ea29f171c338514b8d0a0b0c1a6514983ca451e14e906e9da70fd41fb83df1d9e3b4c7628499226b14ec898c3750759444e0f1803b220f093c8838078a21b172414a51058082078c85fc0a7217e093a880c0891d5a43de1ad82fea17b19ac856c75506a90de61bd83790c2942ae029828f214310bc05e509380a60a3c2e380bca11719441805081858619fc1a64fcf8d223f3a83ec2f920f71cf43985079853a099c0f1906fa0de093a025c04b1f9541d60ce9050a04b03e40208271204941c627d85051dda1104774506d8e1a11d2830c05103561bda828c11b0d71411e83d83c08e2b0a7438a5025812241c27fcc0912101086e031821a8cf7197c33d44838902120a7f4c06d1fd13fde04b90f69fdb0a7c88046ab888a1aaa34fc0650d3d1ae615386b8849b02541264fdf81fe444a3fac44720e90d2632f83488fe3187c7ef47ef8b063fe23f6c0571fed1fae08690468fd301b489847e3887e44123f0c09122191f4633190928f9f198c85547c780ae08423e2c65f20491f0e1fa8fec80fb017c03e407980be01e203fc05f00fd01ee02f807a8103017c04044d98cc21362269c66109a514be30c852e8a63186429841878126061a055c0910155093e04a824e8313024c0c4418b8126062a1e0c0650781029e04880a68807025c20143bf80ca0efa1e2c06507890f0e03283c2844b018c112416180c20582200c0970801101604b84048153024405442f18c3a0bc2177c61d05dd0bce30e82f28927186c24944978c36125a24ac61b0929124630d849085db18741764253812a094a203c097080d191630b86448cef197c33b43138cc60c4a26bc66109ad135633084d4862f198c18b43158cc60c52324c6170c91123e30d848e8cf3197c33c45338c3214ca295c6190a5514b630c852c8f8301a483647bf8fd21f3a3bdc7e90ef51c863f487208dff1fa437f40138fa2004a3cbc7d10f2d1c163e887048dbb1f4436e47af8fc242f234ec7e10d39) (ReplayFast.packedGroup 6 0x42141b583b50a9245dc7994ed181ea032407f917306c23b440b18c0922b93b4607a80c901fe45cc0619175023600e48bc836118123b428bcc1e500c60c3c1298719212a4264009807f05ea42141b583b50a92386c8bbc45322a545d66cf82f51ad145ce0f28f551b72046c35c819b05ea389423d8f3e810b055c042916798f241de07a808a810b055c0448d8501093a360e09076885b0a342164d8581ea45ba042c0850112029c0ab80f51b0a3a3489ed08d19813a3607a808706c22f1c61780fb19d23a347df4d85826e02840d58d8522ce33023cecf1903ca1202042c0a703ca02240ab80f50f3a45ac042913ca2d7333c8288c48a27b03d404591468f3b066c3ce9167227a34f41e88cc0a2cf11ec8a3912b1a8a0bd46915147999e0bd4632513da2823c62899c2b502220d74169511788f2134a889c1eb042d055e0ab8edd21d744cc0444f5b82ce37c2736ce6d0bfe0dce08383729ea704340454e8d8b920b720abc08917ea055a745c11505b5399608891669a931ad422087ae839301a40e480f298170ad489e415782ae302c0444d2b805a052a605d1331c991d6637e8dd282af022408881568d6700dc1f5841700f6060e86980a882af1acc05382a503ca02240ab8235030606cc7328e871e320d8423d90eb03361d646a24c078f0a11ba0c1c089030644cc78c4bff833a1d6685f826505b9060e05381e505ea02243598157046a060c3ac8ecf02ce0bfc7024759871212042ffc1ad08f512068ba8d3c88f706fc88b43bd9a5641d46bc43899a4641d46b44183830630247438f1906e70a2402980bd17fe0d8c16e4183854a079404a8063061e094c38d908720b2435c17a818300d210ec04c81bf01e60adc1b9819b22d2046c0d5843b17ae36fc2218e931b710dce0df90b9222e39f20c1c30f1bc2456c85c41578d66029c15281e5012a018c044917302ae0ef40d98c07181612046a2803700f21ad435b9057213a1b0c826908504a6093c31a831102fe060c136816701521a747438d9f081e0dac2888143091611ec1c487591e9e0dcc02d83af0a9e14ec7ad44818366302c60382a503ca025403191132152367c08d803900f21ad435b9057213a1a74826908504a6144431a831102fe050c23d85ff0d620bea1dec089014e1acc8b982a503ca025403183bd1a92094c331830f0622301c6a2803700f21ad435b90570f5e1b0c82690850c6a12040b38d9e890344fc2404d49854a02540318719210e425484c90d700f20204842843b007a00dc1dc85491a923ecc6a543bd8112029c35991731d160a9488983bc8793171c2dc43bd80d20a940f2809500c642a46cf811b007201e435a90570f5e1a74842843b06d60ef41e48f529d170a940f2809500c60c3c8b5825303361c6484390b9212a426486b90f300f20204842843b007a0ee42a48e8b1f663a32240c11b033a1a740c480a9028614441de84810712451a8bad0751b2945ce15281e522e6383c187916b04a6066c38c909521e601e46f0803722e945ce17a8f1905fe45cc7078361228145d685c8d22a2e70bd41b08f18a227099414491131d0d1ace0448bf50d6544e62f08686a247319466090a322723124185811b0ded3f6e8918fda9d773aec86b51718a2e14fa89cc1c9056a0d641a24e15854a079404a80631fe243a470a5005a256348a7edc1c106ba0ad415281e5036204746d286f69d770b4c8438265049d1ace0448111014e02243598e5518f20a9475d819b225634a48658fcd1c693aee17a8dd31fba1f061b08e4c8d67029c04487c103ca1e743598ccf20ea0bd4624816718c91ace15290cb1d761aca766c2b705ad3aee0f290751f9a42346bc479d8142066c0ce8d85199e1e7417a8ecf1fb631926c2cd85211a367a6c2c2f51b0a3f741b08ecf1b2936168468d688f83361405381e501121f046678c2f0d720bd408d8c65189206fc0d58ecf03b91f066c280a703ca44ac6a286b905ea046c69187c11a2536166c280a7054a079404a80631d76333c617830f03660264129908721ae0bd421d8c651d7f01a489c4ebb814e0a940f2809500c6019c8958d45061e06cc129908721ae0bd421d8d23037e03cc19188109ccb06cc0d88e0e9b0b066c0448d851c7703b40ee4d85859e0d8469e9063198134c61ba9004814f02240538bf586ba0ad4862414186ba07040ee40a78282327474d8ebb054e2fd469880f722e2432c73280371c76003435a807b0d8202a4053826522e6361475f8ecd081e02240888ed301e23b3c1694ed3822211d275fc05707d63b4c75f5173801a1b6408d90750286077c1c5821100b63afa8b8c0890336044475690fd86c207740768fc89d9f0d840b3914297eb3b3c04481071d3638ec5fa81ab1b0a43f475d916f856a459e1ae82daa1fb046c87e86b89d9f066c5fac141193a02247568e9b1c762fd41b08ed11d9a03fc76790391d753b3e85c8e6503c6024c153830f0366094c38c9087212a3b3a768c10722b93b3e85c8e650076017c86b807b22ce3b341fa84411d9e13ec768516d839a0d128b5c00d0d6a01e400180050d71003618782a7227e42748b4800d04a543f60ef81e321fa39928b4c30f0366061a8b3c10717ea45961b0915d85b603c474941419c7602240a0915ca2c30d648ac515d9d5a42346c28d31021a3a6c1b0909b1cca078c83a8ebb22b3))) (q (q (ReplayFast.packedGroup 6 0x59c04480a701ea1c340f2808708f6066c84b8fdb22d5021e04380a701ea1c340f2808501120d842b6908d18ca35e438d456d8d7214142b646b99ad21c248b790751c1d15b608e87590d7245bc2b647598336396a2b6cd9f02da3d5a043c56d014e1c3404380888adb029c38680890ada3304895872a8adb03d41b090ef01ea45bc2b64087810e44f2395cf3f01f634f2043c0f5010e0d846328ce901f630bc746871b85ea333a384d00518c915b607a81e51b0a03ec2b645ff9e8236540b68e048adb0d840ee819b22d644ac68990511a89120608a82d682af14843954141805e049c09491530ada15c430a40a782821c3415280850112029c0ab8d6f0bfe39643e08481037e374c0b783728bff055c6b782a50f8217fc72a81c1090117fe3e082a50bfe12062408e4c8bff044407681c31cba11042ff81bf1ba517fe15281e500c602540db8eba89032f9408881dd033606ac8278d29219638d20abc16b0eb1029e044811102821c3404281570902456404480850e1a05040ab8481014e1c242ff81bf17ad17fe08881e503ba066c28285ff02ce3812384c11121de044415281e503ba066c0d585050bfe059c38445ff823a05bc38d448186ba1202053c089010a1c340a0815702220a940f280a706ba07040ee81ab0f5204441ae81c103ba066c15a85ff1a791ea60ab81c106ba0ad4152811103ba066c0d581e50f5217fe87690be814f044424080a721de07740cd8f1903ca1ae408b811d02ca3812053c11121de044415281dd033606ac0538c09209e3a1a053c11103ca018c0d980a70d72047489485fe8e13348c5f090cb209e37822ffc1671c4a110c715448186c23b3c78c41578222055c1c481bf09020d742ff448182ae0ef678c81e5077a12020abc1570e1207042828169178f2f1c0b581711c4d2f1e6b4816f1b751c261b0811103ca018c5e381dd0e1202640d64bc7837e45d40b5817122991c26384811103ba1fa40cd850509fe2f1c6cf8dbd1b5e06cc22580a68e13044407682b703ba066c28284ff0e122f1e08d81710e371ae47ab47099b3e36fc6de81b3089e029a0abc11102ae0d740e085ff83ba302c0d64389871238120abc15703ca3c6424081571e320ef60f282a5228236540df816502360064384438982d636520abc11106c2055c0e081dd035a04441b0815703820ad41a68693212e0e245f08bc6871307040d8816b02de36e46dd84fb1c2a11046de415786c2044415281e500c6055c1c48d9f17fe35121c4c111061e094c84383bd0bfe0e221dec09502d62fac6dc415786c204440ab8019077a367c0b590dd1c1d0ef615281e5061e06cc1de825301da1c6c0ee905905ea058c8ad415786c2044415281e500c6055c1de8d9f181205c47ab8507178f19c414682d8877b0a940f28063061e06cc053825308761c6c82c82f5077a06fc0e18e25088238a21dec09903ba03cc034915a82af044404a80ed056e055c7aa8d9f18123d740b884431eae141c27d86711eb20a340da80bd0f5e103c217877f1fbe3d3a0abc1b3014e1c2408d8db9088636fa0a0c70d054a0214044811102ae05048468bc71dde32240e081bf228d050615281e5028231e462483bd033645ac28284ff19d633b40b681b522450ef6660811108f63194282816d19d505061528fcd028238d41de819b219644ac69443bd9cb639320a0cfcd054a07940a0819b022244ac8b783bc8283044472d81408f3b44ac3ce41578112044438682a503ca018c768908d18f22f1c67481571dde32260ee819b035630bc8658c891982413e08883090d2e19c414582dc9ddf0d747678cce9da3022438680851da2330404480850e1a3b447268089010a1c347688eef1fb744ac0d64eef8222050689581410f393b461528ed118f23f348958e5b1c6a34a40cd90ca9da30d846c28111054a079403180951da231240ab81dd033645ac15a909718ca06c40b68ceb09f633b42208eba82af06bc0e081c3199e055c6764ed182223f34895916f1cb6066c1dec3bd1d0f35148658e86877b1ae41de811b2196344a72dc11121f936160f28ce91cb236e4088912b22de354c83a8f549a6b0e041bf86148e1b43ac75641578882029a064c095054e4152053c095054e0c3c84f40858112055c07a808517f2029c65580ff01ee3ba469a80c900a206ac38640c99b0a03224abd04f0449032676e8ee11b162fe41b084ff0a1214147df8eed1dd60a3421682d900aa0adc77284a11dde1a34246867512ad029e83b8156810b055c07a8089010a03fc07b80a71cb2032469443738a0a396a064ce4d17ca4592053c157010a03dc07f80f5014e02240648d5306e63b446a281c106ba428c7ed8d229da30bd473ec1671a450dce689811b06e635146c2c35d1af30ad4745437383ca1ae40cd82f5071211ec24040c982ae03d404480c906e60d7474643738192055c04280ff014e0224854828d02ce0dcc37b8bd7a2863c6237bc36122c63efa1b9cf5505ea3892064c1570112361404280a703ca055c06380c901ea0224768823506e63c646ca8e7d061e046c85c819b0ded0dce5eb811b1af230241b98e869af3079417a86b9033642e423d8de097af2f5c1b98d789da3055c04280ff0186032407a80a7011245cc7688d95023600e48ae8f1886cf0d9c338515d83ca018c18782530e32425484c801300fe) (ReplayFast.packedGroup 6 0x21d6271813b214109be13788e490e7026404d88731162227c2688c531baa0fac6e7487390e634942088d1e90e7104c20a8e1690df038c420c02920b509be838817310de076442088d70c2e038c04c809d0052026c26f818105ca198c7208d271b9a09bc335874b062a0bd482d8e36906b027c04e8087013200ac00b85c71069211e2f485ba908b027c04e8086906b0eb421b483185de1cec3ef90189057026404e82950522173482a481d8a5a20663db873690230b8409c82ee901f0b8417748098892442a1a4c617066a0d223f8cfe3208105ce18281d902e51f4623c849082e7038c014905b20e220640b9882b002e035c7e58831101e20444048821030220743f884cb0fa11fc640480d7002e3f2c014809b1b96314c1108235047a20946e48dd70b32085a3e8c0d7002e3f2c34c80e501c200ac04d88350fa238f425284a706b638fc71c84f722a61fc42b190128fa30bd411a87d0906b026c63782f506b631ca418c13910e6211444281811062057c44048318136314c03b88749057005c06b8fcb100a20ac265883b02be404441b481982e620c441a880f027e206241ac13b027221ea418c805106204f441c417381c600a482d8847106a0b9441882ef0e721bbc4158805004e005c0a580d71f960d6c0b98077106d211e01380170296038c014905b01ae3f2c6b0881110e6211c17082ef0e721bbc1ad817300ee22320b9c17318860bd461d4d61804e005c0a5907101c600a482d90a305ca027404d90b705de1cc48528d6102be0bd446381811ad935866b0830f1abd42de04d8885110206040af8d5ea14b0b9439e9091062a060446390178c6e405a851c2e50136203c41082ef03021cc46af8d6d21220bd418a50a188ee12d424844ad89c618dc0af84b5027612b48068490a13f124483bc2ef20eb1cec3c84211802e00a4108507181c2009c0b2455b8ab6185237bc6f7052d41963e687b70a551c6e222871aa0ab005c01482168d630bec3588644a0a3198c3df47418e821fe27edc73b1fb51ac635887dea09f0b8c80d5039806e01ec86987e0a00b1abc24850019b0a123a7edc7df0c893e1e1598f5a84eb015405e41f78c3a1ccc3df827505e507d60fa81f70c293d7604a829d1fe13d6e0f3822a9eb3018c0f0869c9eaf11241b8855507893d5604b84470f5d3d3e1228eb49e830aac0dd8766841308d40f082089e33071418d81909e0f0444777c1c101e5108e21186709ddb0444775c1c301e53ba66cb83eb1b213b9623083ce9dc3114c23a4edd856209fc0f4c1e904c53b460e082b506ba0d123f9c7f30fa53b3e72a80f301360c923eccd1702de33fa26ac7d909a93aee2dd85c708193a6e34b8e869d1b05ac0b88dfc9d0f0bfc32c4e7d8226041468a4e6d806e104c0544e5d80ae054272dc1b1023a061a72cd0f908d51b2602386c89cab027415d80f29c9b3f04721c5c70b691b6e1f7848d00f61b6c0a14e35826206621d7c37500aa10bc05e85cd075d38ae03090649c53016c713c53b042d38960f1826d21a1385616885cf015e0a52707c29d03c6099c1274daf88b236ba702c1c506360aec1a24df18636400a6f5c28d05bb041c05e42d585ba037416a4753a0161d4a6f0cae31ba7280c2c98ada9b7f143c2964dbd8d3219c20a7c1550032053a6ddc2bb069936be1be91529b3f0bc42fd8530876318743e643a7874e00741d84d9580aa10941bb83a89b170b8439d82ec9b0b1e3c3f34d7985c20cbc1a9900104660bb26b7c7890f6614ac2fc848e9aab13841c8841a9aa71a6c2854d45873e1512694c25d0649348e2598ccf092133b628b85b299d7146c0194ccf8f1e1f7480c4cab8c4e4062644c7d5203131e63108bf698cb146c28c803297c3136c5f04c49a16e0d52617c1d703a203ca0d1c13f034530662598be4981709742da4c098e860b8c848831697ff42c43214bf984ba0c7a5f5c2e3062d2f96858901897c311e426b4bd785760c6c8524bc780c61dac83f90490ece002411247c1812e11243d747a981320414079479d803208423acc05501751cae02b82168e370dc41f2870d8782449c03e47098386044c89646f78c42085a35cc03d01fa09141f8807c8adb14742d9447b87b20f8c78343bd809202ea1c4c12b21b90dce2e78436814f0434046408981f6010c20b80aa810f171488340858112021404380a71d35058e0788474814f3b740538f5b05ea40e477040a782223d4c6558bf91b1605ac0b88df11dd6029c11a8e6c814f390c08884fb1dda06d42828ee90a0e11ec8388d8b007206b407f81111c86024c0318bf9212e3b8433882ab051a1ebc35a807d07d63b9402a90a0810f0214044870d014e03d404380ff01ee15b40b18e4d02c60dcc69e90a90356014414681550c463efa1b9c163071234f41de8099037e01a415a835d1bd644bc1a6850905b21a1c14686011f7d058e0b18d290d7235bc0b8837282c7058c35c8e7d02de14146aa46b9a1520a3437b41638d7214140b18d1302e235520b1c2a5212e058c6cf81711ead1ae62828bc68adb354c60c856d1c4a05ac0b78db91f0e42a414685ff8a0e19c22b6ce59054a425c0b18f54810f15b4043913c8adb021c7268087014e03d4386808501121ae428285ff037e1c241ae81dd0ada06b2384c79d19811ae605380870e56021c2b6d12b1981021e0539167010e)) (q (ReplayFast.packedGroup 6 0xfd47b18ce51ef913f671f8f8a87730ee41ef83e30a0214247c543b980da0ee479b8f3907ea13f479a43b98d2e1a6c180404185ee313c0368067004646043f791850772338c6e18ce119ce0f9c669872b190e010434d8dc910aa32ca020c06700da008c3958c8700d2318c5e28ce101d2017401280150ce214dc7e483ab1966103c211842f0b9e040414f8cdf185a10f4020886384e2202c7fc43b9a30a01b403387ef1c7a03a4035806900ba009400a802317922f2c6348ca119e233ec1e98cd90e5632340f085010ce214dc7e483ab196e103c21785cf02020a7c1198c33008209c41dc880b901605744314bc980da019c3f78e3d07b60f5467a8cd70a022f223f9c7f3215d2f260338bc9004a005433885370b8e0eaa8c2c06d00ce32fc66283db1985460e1388728a3030bdc27f8e3ca2ff0a7c0f0827107733fe405583b90d8a45f684c8224a2f70d146664855846621528bcc2331a4d45d631c8654a2e73f6c4074ef7804a00543118621075938f671e88ce99cb19c4470c42908e90bde2828ef7189e019c17b84fb19e60f4c6eb8cda912717142d244ab80420054255487d8042005481a81508957188c0a842f79dee313c036806719c20bdc1f48dd719a50bde17b8ef700ce01b465f8ce70ca601a463184af11c218ac32187d30f2612ac23e815f103d0bde77b806700da32fc673865311a23bdc033806d197e339c3298ce500d6326c0348c63095e03ac07382f705ea190c66687d50e6613dc43e83030e9e0cec44947d189b61f4277bc06d1dee0fac1ec850509f63df277bcef7189d45be0128015075a172c1d44f6b8a0a3daa6ebc4991bad45ae23a91678b96169277bc021002a40ec0368ef707be13ec7b14ef78a0a13ec7b54dc7846a39fa6e1c06d00d63b2477b8ec69b6b3a441fa8e8e9b5736ac1fa83f71f0536ae7bd83f91efd313e627806d00ce311c6d58db107ea36cc27d8db49b5701b462784ff1b69313e62783d907c60f7c6d584ff09f637026d5cbd31b8e370c6d591658a0632e42148670997303ac06c8474989f019c627806709f613fc414cc4d07b6312a124c7370e260922350c3d719ad155e28a85408aa332e4652415981d203642d285cd05ad047e14f805d21ae349c35085570aa2047c09086a302b21f4c3218828a2c7143c295472b8a761caa2bfc73305e515ee2bf86090af52f4e01280150c4618841d68bd2a2bb45741fc83e31e75457679b83e51e99456e79a915987b23ca26cfcd6d1b3d357e29d8d5e916b188433885cb1169453629b8670a28f20043d751438c4e19da8a0c235100d44f62e780b7087144be1969032a25b01ac0338ca100d231a4341906ca2471f54883c73305d943f610285c10a6543be8528cbea1d701b40338cbf07ba3322865c011000a1c3285bc06d00d2019c63683dd18c53f8631c8fe0a0a70fac709415b80da056c1ef83eb1b45056e0368067188e0f4c622415982b6056482950a587be0fac79250a38b9a3fba67ec3df07ba33f284fc3df1e7141c62e68670a0db0bd4668502388ee123a80ac2e120d937662538dd8a02301b4035806719363c4e731823f1d3d3bde036806b00ce0f6c1fa8c9a9ca308cc11a8cb69c8320641764c3f98b605b461f4e3f9d163c4a71ec06d00d2019c67c8c6b094e339271cc4a7119d375e010801502a137560b58e069b9f22e409e887c9b9b14742be47fd86a61d543fe4cb9846632e26e5c73305dd372607480d905b50b4e13f82d2904741d43a748139046204c1dd881a9b3f01ac0338c951d3a08fc7304d6d847208d47374d698472201a6b0c5150af9357e00a8023042d349e14f821a8d3f1a7c1124d1fa0460d52639c60f0c2607e24abc36d07aa0efa48cc1e111af0ab411248c78ebe1dd245ec46122a522c628e85ba915b15ac7ad48a7884a227e1bb840c913707cc82d488d89a2062a442c06103723fc2440c3850c291c7e127871f0e9a174a43dc87b110223d409e89c2910304e409f894e90f724644ca813b159121ce035822b005203ca434c7d50f6614aa0d0d0150341219631e868690c30e3c43084930bf217f4298881905dd21863c687910f6e1cec6cf48478bde17c484f483d8382395241dc51704ae16d241cc66d081210d241bc5cf016e0a5241ac5c104020b1c13e4821865e0d5240bc09f013a3bda123c817113602140b9824710411fc630e87f0905f325475483d91d55091e42b88df0442091c423859f0959091e04c809d0b9a0a5414b888b058a07ec12390409043027c04e8821010e1672410c81701c600a482d817310ae237c1108eb4902f205c42b88df0b1e229a40bc8210c76205a410c58302e612b440bc8e5101b215c2cb88a6900b18ec256c6990cad09be4ab807c810b226c0b990710d360764137808510ca205c417809f004e005c04d84cb029a218440684770276057c2568d5f1ad21344434408582e61a6c0ec9071010a20ec04f802b002e02740438847107a19642658839100a20dc1d6815f071e3802042c1730d3621bc83888210302021440bc8470cb1021604d80991a4e0294265850509f6394406b80171f96027c015809d0136021c41a8085075a22b440b815f10e520860b9869b03b2211c32c84cb106a2082423c0e501c6027c04e86090c7618e44234821a0e202640138017029a231c45e88b11042029409d815f19fd) (ReplayFast.packedGroup 6 0x1a841fd889319b9056e282836d07a6112c39580eb01d2039c033805d02b61dbc0dc84a920c230c47e48cb510aa1db43d683c509de15242aa86730bd233da42ac091053e03e436b47db80e2000c17b87c780da019c65f8cbd07a61414661476f80d2019c63083d318cd1a861ee86a082b7019c0ad8c4a8e57019c01080150c4605445de43fb80ce187c32986970996337445c838f071623245fb88aa82b301c400182f700da01ac0338c9b192a32641e983d7193e3294281865300ce01ac5e083fb0ce101c603882f70e560564281806d10fa2f5433841598e5605641f883eb00e2000c17b806d1e6a21547bf86531f6e0c22395c72b02b20fac00182f700da14148ad472b82b20fc41f5807105ee01b439585051efd1cae17b865311250fee07580d922d50a1613880aa82b301c400182f7008201b40348f251b46303470981b907f63d7c07f844107ee3d9432985070ce20a14036806b1d7a05647818239053e1cac6ab8224850b01b40358ebd004607940f08ee31d120a143e3472b80da01ac75e829f00ba426482487671eba02447718d47050e42a2276c5150a7d0fee28282f680e30f7c1ec804100060bdc66f8070844712a440d411f89da1eb4375407180d2141470b400385ee009400a8003075212640208c1501d60364034807107be11d466f8d6a80e30bdc00a80250006019c1d48499182a01040348bd280070bdc01080152076305477b82f7116a000c03883e522ca3712038c0670a0a312a001c041182a0bdc39588b500e212a41c384af0b06194c00183fb0ede1f6c32488d080070bdc39586530082305445a8071095206e42258ef7095e01ac6ac811f044610ac2128d8717b62f646c78db9012e0dc400142238a0a345208fcef70896103c03881b90ca635642828d271b1d01c677b806922ca35aa001c29f047203f41f2805d00061d9c038907f023e088c1e24d5982b237241b1c3630ce1349e07b803700d6361c02e8015004608e414f917f1ff235ec1328c218a76085245ac2f71842103c28388b48d531aa42364c21982a0f7c39583dd00ce31446ac82f6982b1cac17b806d182a30846d8806d00ce311c1fb8db70ca601a46b3806b1b060bd4181835b1b3930866eb82f6983b1abc3244c1585ee3bdc8b2472b9dee0bdc8b2872a97bf1cec17948298a0619c2395c2f700da019c3958499100731046c983df1b2d1cae17b872b1bae365a395c72b002a019c01083df02a23102395c2f700da375c6c946518c56406217bc04109ce01ac034806705ee2f7c71e88290e5619446348ca105ea33447b1850a8ca3200c40584e709461942401c06d00ce1fbc273806919c6318c67384a50ca3142c32888d10986206a395c06d00d2200c6e1872b07ea387478484a51d211cae0368dab1b86139c03480231ef63c2c70f83eb01fe110414f81b91ec21cac6da803b01ce0364036805d0a161a6c0ee819b0356353c048827121fd200e71e84e700d601a4011844b07720f641f283e307be3da476a8c211c5a3074788872b037212a407e82391da63a54401807103c2349c28583b50ca2047a5efc0691b662f7c1ec83e3181e305471f8e18982b010466f8bdf9b6601b40348c1517be387c1f78e3f1c2530566d980eb01b201b4413816f182a3efc7c5c5c708e93e0e322903105dd3d8e07480e70d361a4c1a64ed3889601740dc84a91006000e07e8239053e1ebc71586b5000601e2748c23910993a3e252884c9b670104036806900ce36cc6718cdf18d136ce020806d00d2019c6d98c63094a233a6d9c4a3119d2f4e66f8c3685ef03a4036806705ee20a45e98c47177a31341ea8e8f18892f4e17b882901d236cc1ec83e317a636a4747ce8b11c23eda6d9c04100da01a46b38e8f1b65398e252881a905301b44148e631b660fd46d84e6387c60f7c6e0482980da019c4148c4685ef0104036806705ee38f47318cbf198a2f0c1ea8e3f1979398e03680691cc63cdc7018e8f894a05bc40d4e639c7a0f641f18c0f1e5638fe4708fbe9c7b01b48c28e259c4a0f8c1ef8f449c4b3cdc6adc3f51e69202e036806707721fbc40583db19e90bde02082f706c6372266fc4a9119d12ae2558f6107f23d92255c3ef07e23e0a17bc4ab05ed304e60a83ef1819215660983eb18190bde27382f687730f8c1dc480b80da019c3f78cfa87730f7c1f28f8c85ef19c407580e901b20d842858ed30b9e0b62020c0e905ee010442a83df07c6202c1dc8fc91e890ee61ec83e30772313e60780eb01d2036466f84749017010442a8c4f05ee202a697c1e50435307e1528e2490c72064299480b87b20f8c60783b910c6202a607cef7181d218e1f183d90ce2238427f8f6e90170f8c1f283d907be01ac034805d004a00540118f8d1daa307c7b48e2d1e2219c439580fd047214dc74a83ab0076103c2e7842f1ab609c4405917e90ab313c17b8041077201b4034802310aa36ac6e1886307de0fd47af8e1d0e5605bc8a08e8e90c7370c0368dab01d201a402e8025002a008c79b8e1f1ef630541f580ff1ec21cac748803b0ce214dc7e483ab1e16103c21185cf085e0a7c7bb8d4f087a218a672c2a52109238607580d911c1215602082f709fe215266fcfa305ad305e5e480fd00da01ac7318d2f007609c43f090d300f12f261628239202121561dc80eb01b201b47c08c1707de)))) (q (q (q (ReplayFast.packedGroup 6 0x1424001805d02d601cc1ec83e300d63b0c7b78c4f1da611ea16cc07307ca0f7c001803907c603a40358f8f1dae35747c484fd01220dc438b86b51eb2357c74b405d80ba38e4039405d81ce01d4001805d00ce13a4678807305b203a40358ca105ea33441a683d319b23d8c285912d229604dc036881307f616048b7860f09390b66035806705b23282274c05d00e6019c27f822319f101760338073000604dc02e8cd907a633c427f84a119f212a46e7405d80ea019c0358ca100ba0b661ad906c80bb01cc033800300ea0b64678843f101601ac65080e901ce036402e8025002a07740cd83fb1f9214dc65b83ab053e0404207842f119e30cc0ae8091007e420a1fdc07300ce2f2c338850119be33e216cc067179638fa03ac00300ce01d416c83fb02d605b466243fb85b201cc034806718ba0f8c70442d9800601d4033807300d20b6462e83df0a0a375216cc00300ea05ac3e3806700ea000c0b58bc30a0a330c87585070ce245bc29b84cb0b4901d6033807500d23174039822300ea019c16c8e3d09f6331a16cc07500e6019c28284ff198a331c251881a80eb0b6403a880685b301cc1f283df00da01ac16c83fb22b63abc7a490f31abe39fa1fdc00305b201cc1ec80e901b201ac1fd8bfb1d5243cc38b8e791de60b5c745828b1f6d0fee001803905b201e41fd84ab1abe367a255c8e11dee03a47db8e8a88cf107423a43fb80da14148ae42d98d6a1b8c03983df000601a416c8e3d1c0e046427d82091e8d0d961af867085b301cc1f1806905b2141470442d980e60f8c282807309fe088c7a54209837212a40b0407380da0fec039820905b242941b242d984120fec036807305b23cec1fb83658a0a3cd216cc209000601a403680731c060fec0b5806b1d56005401185051e6a03fc16c86b521e6389c73d42d980e60fec034806d1c0608242828f3501fe13ec79c81b908820d942838bfd08ce3bd41ae82d90ce1119e036806b1d56017411c829f228d0d96034806d1c0601ac75582f51e2d08261fd800300d201b40398e0302d6389479b84ff1cc63ce2039c3fb000601b40348025002a2154449807304123a347858df707ea0fe47848f0f06ca0eac27f853b1e1a1cac747436580da061c69b80f700d63a7c20783650d6e43cc6af8e7086cb03dc03680691bee01ac74f803900421b0c05480ab1abe066c0ce8e711c8a09b476d8f1905ea3bfa104c07311263bdc00183fb007208240b5811908ce12ac0c38dc30e2e1adc82684e9085e19c41b2908a89d30364012801501760ea40cd87da895701b46d584ab1f7d119e104816b01fa01b4035805d09d236ac7d786f907f23b2c7bc829f0e2e1ad427f84671f091be60b580fd00da01ac02e8ec91eee0a7c38b86b509fe119c7c044e9841205ac07e8855007201b42748dc304721c5c35b86c30e06357c6da86f91a9a0fd46a746f983c2009400a86f904e2103c1058523075513a607580d908ea13a46af872a89d31074207816b01fa00e403c86b50d6e1b0c6af8c17053e1be427f84e88df301b401180a901560674142826504d222d47198df11cd513a6036805d1aa2352c233c1b91ea9082607e803900da01ac0348015004637a470f823907ea05c41fc8e1d00f2388c35b86c3030e348465c840f015609941388c211bbd061e77b80eb1d2501ce4498ef700060fec42a806d00d2141427486531abe1cac233816b00e638746fb8ddf0ffe38341048d21102a061c0d4811b1ba10826034806d00d605ac6f4803900ba024413886f9027213ec1048e210e0a11047a046f9853e40941a88300830f01a4036806b1bd20a7c77b85051c3a036402e8015102a06a40c38dd10df2416404981b30e5e1b4c21e82cb1c36099421280bc902b039c06c801503ba02ec2178fb6830f01a403680e90046066c0d48dd1036645a40c38def0616098c14385fe8fff194c870446787f6000c42a806d11261414274865300d2207c2338d691bee0bd48708efe88cf01b428284e91abe194c42a803900d63a7c034806d00d637a407f87ff00ba1cac03c86b521c23ae415081b70f5e119c21e8815182e109476248b580da01a46ef82f51d09207e1fd806d0a0a21540358ec71ad23c22274c85500da01ac02e88b502d604643ff84fb11720fdc7638f091efa0a7c07e871703721ad437187af02c213a440f48b982d601b4035805d1d963dfc7878f85053e03fc38b81b91a9122d603680691c3a0fdc711489387f6000c44988b502d6209a45ac06d00d2414c70e489381d603647c5806d0a0a304c7df487d90fa0fac1f88f7e90fb3d7c1fb8f6485b303a406c8025002a0b642e785cd075512ae0368dab11c212aa42ac3611b911f6e24581428e572f24036901109df08d473843fb80da019c0018cbf09de01b4033872b19c614141fd87db03b20c223edc06b00da019c64d806918c6039c06c81dd06b60bd4666472b80ce01b40348c6302da206a277c06700da01a4631815f104d0fee033806d0a0e2f1432984cb02b245bc33842f78a7e056e307849e82b301b4033807119a633841f48ce680e31a8466e83d319e9010661883d31855000e038800305ee010407480e700da01a4033805d02b21f6c395815b19a6318c6238505037233848308441185a024407d84171f9232cc14f86a882b71cac034806702b6318425485050bfe) (ReplayFast.packedGroup 6 0xe8421c4be58c2e2f926d5ceaf0472330a5ffc61717fd367e308831e9b3b01641d54d8f826e127a4cacabf09ca26526c5c05b00ae127a679c61d19e535be8058cfc8d5b1ab43224d6b865e40525c3c47d170d35a62e087be973f11dc5cf4d67840a080c4ef4d5f89b613845bb4d5d89b6138455e4d598f561daa6abc3911a4d322617087cb191135461c88d6e97b304f45ec4d4f803a3f2a6a6c105017128b60ff8a2c9a970cec3e14d49a0ee125a6a3c2e101420bb2675c20313e11a8e17086350d450e8e2a38541074633aa69bc329205d279610189e49a4f186c80048ed827a23b2692c205194b32947cb470fa0ee1c3a691c6390d0d337e3148cde8183014c0604d21840a33f617082ec91030e0c4404bdf97be19aa67bc20505e533ce6c5866a99db014c05d47bb85c233a23dcc7b90f761cec3c78ced05e133be162829297b3211c5ec4735865e1cd2676c5fd092933a60fd82ec99bf16143224cdb8e721cec3c7866b0bea125266ac61d17c91f0e3e1868a999b0c7c0e2819299731ed42964ca585c2448a63dc0b5052931d631d858098db027c7ca849b093a0ddc0a3803298d713ac269467b8c5e13ac33d4c4f81de0d32470c32b11c130d6348888c98670cbc470434b857607141a54c31805e00740a84c2b827a0bba610c61f0d2e19c260bc631065e19e260ac13702fa06b2609c4771739303e80e90c6981b198c30e904e98131e3c3dc4bfd8c7a1602468c8d10ff12fee25984bd16b52f8e407901f0cf12f6e2598ad497b34064434c7d50e661e2443447358e6a203a449c33b1125231632f88c497a7166428a8bd289db16642764bd59b0a12525e9c63b0aed15fe39882ec877b15fc3ea43b987720ef25e5cd6f0fa91b3608086cc936f11dc4db46478276191a5e4c01d042d2f16300867091271a544494bc38c3e36f25e0c32d16192efe1c78ffe977b3fac2c049b7827e18ac691497980b610e2470cc491f2d235e1d1820f841e1512468c7d7215d233e4ec813f1729232630b861b159d23163df87d5215d22e615882da916b1f5432148ab892e229683a82f2912716c4346488d8c721a2a434c4910bfa0bba42cc6631811215632f862717c903260d980c8828b011c0a240418b0a010237bc66f0ded21360318f40828311840a046ab81fe1aaa23dc46508f501d62e480748d430f94350483b836a2232413c0fb2125207e08a8ee08d670ad478342a781f61aca126c2a704991fd603287f4903707c41164815838e064a409c2b71f91202e2e4883a885b042421647e181ee1f82403c5c519d905e60e381788fdf1a448ba477d838e3e62393c69120251c5e15c8fa88837171446c88890e2e024404b85bd012a1724436820504f61c9c3be841b071a22923eec55509f91f6e049809517d51f1e23182bd01e51f0e306831e8edf081413d472b83ce416a38bc5c7116d1c3e09e90a08cef18bc33b47058b1208042e08dbe8e070acc1174145891a051237cc02d0032085a361c1e704591a7e28b85c50a8117fe75d85b48a1303f427ed0cb0d3d13be349868a89d3136c27184e1136d12ae4b089470722254a23dc3df10f90ee61dc87ee877b0ee467a87c319f50ee61dc8daa8207040c1de43e181f6110c7fc4285864a0d3a111c563117905e6099819882b33c4c11c84ee81d7042c04540e78b8e147c20585b281430284073897f0406261a073c1ff04022652050c96912f208144b5407584ba0a4a039c08b1fa6037c038c01d1fd501762df852a808318a428788690c8900562aa88d68007000c0208073002a0f8c03483df1c5a0f6470c88e117c63efa00ac06900ce01ac6348c5707b60f541f08c6718c231b447084ab18b6005463584a31abe3154119884c802b01a40338bbf1f79000e2828041000601a40338c67216e01cc02e80151abe315200ac0690082019c0018c6700ea01cc02e8ef7216e194c6ac8c5b07ba01ac62b84af0466201c42c884d0c56190c3ee86ef02f1000e039804100ba01a403a800300720f7c1f28e2f0ca601a40358ded1dee009400a8d5f0a0e378c11a81e110aa37ec07e829f0ce214dc1d5859b081e10bc2a48d25044a1c3c142405d80d21dbc1ec83df1c2d0106039805d014201041ec83df09f63dac001804102d6088c03940418142017403a807300e2019c26686230a0a13ec07383d319b612a40ac88c507a603ac06c8067004a0054455840d19aa104c268804118ea108e0d480ba81cf13ec07580e700ce00940108cf319ae12a446281591156103467484d1082a31ec02081a9032505660ac91670bfd01c603386530a0a01c21fdc4db08f2123a050c0a100ba01cc001882702d6019c28383fb11c213ec66f8cf287f73bdc33842d983c245e2050c0a100e60f741ef8ef700ba01d4033850705b20fec61a842f0bfd0fee77b86530ce214dc2d242d980ba141c03983dd07be3bdc0338025002a0eac1fd82d918690fee06c8015017a17342ff42d9804a00541d58ef722990286039805d05b23bdc01280150a0e13ec05083ab229a0f741ef806719de33f420984a91155028605084650b8e10d216cc05d1dee03ac012840d0a0e108a0c3c4890c290176039805d07be0f8c0c3800300ea0b6442a8f1085b301ac76a816b1ad1061e039805d07c60f64607800302d6046427f83fb1f5e061c4708fb7103612a416c43fb89fe)) (q (ReplayFast.packedGroup 6 0x7d60fa8262a063071418d81948c5712dc31585970c8640c46f1518f9b8a0f7c6db50f188b6227a10cc53b04310b2687882c8a31b19042d2518b875600bc0a55189894e13128c3c371088a0f028c2c03700f5460606d80ef08e945fe00c917e862b0b9418a41cb839605a28bfc02f075545e617a8d04a08b025414e8267208945d614e82cca2df1d84365516b821e022a8b4c5c91841459e0f782b920b5002e0058011043545961218c3aa2130adc8848fc2a16f171485b447fa0ce004c23f8f089b970b041174dc3827a372a2f8cdc30bda17c26e1cdc30c891abe357865099131874644515f887a11aa10cc05b0431457622d840ca2b7171c5e1514b89be1efa8a3c61709ca23128a1c05b1e813bf60378f631df9142614f85088e8318c43a087c4a0d306f404d811320d145062e782d48da3017c368512d8ad63eca891c1b9094a3c224abc44b12ad441e21f84a712ad39361be8e4d0a3a454a87fc09d057203ca879c44506e20efa875c12b10291b6e01c86daa1c30db41ea848d0725434e0848451084202ec865c01d081942de28b85b4a10b42143a850938a3a302a845c44d03c209ca842c74720ed420e09f880ea0ef0b8c18a506d87b23db2823c4e3092d4016802864285f30b9419582f89e87302c12e8d9e981717246054d4b816e0dca46bc5cf11ad35162e58d449627197c5894809812e20221abc2a51e8509ce2aa9047002909c61f5803d00f507de138866504e607dc6a542718f7e1f243a8900b04e20d5a6b4c6191ad1418616882cf01e5414e26e87c8a09f18f42f38688a07704fc3a74e3989c238e2817c059075140ae08990a6989331243225025827220c2704c2b71dd90cfe19f833d01e536666cc8cc502d6382280fc099013e10da80ec60b0c1a04d2710c0e101c60d34710501b8a320e7429f5015837a066258fcb1f1679404e753823519754046019818f1c3535766ae8ac709ba2aea4fbc9fb13ee0e2c4fc500984ce0d4a589c6610cc62c4a800c09b013a0c927ffcf151e5a19d47984f41813e3d027fcc2b1056e16d27c4c05b0a7d209e02188268f3b00b43ce4f4186ee00ca784c11902c10e0e1c1840c9e0b145c7a048c98c3a23226d0c2bf04552c7e1958b1e973f0cb41aa4b8d996a3c141ec8f08970f2e1c5cf8b8c99a333446d04f79865e3e226b6cf79190635b47304fbd83fe3ea616382769f3b07fc8204a35946a0fec51e4f8587ba0fdc65f4f799f0a3de27a0cf410b693e3e197833514113e2e160822a9cd7189c7354f89866a2bc27c2c23f046632527c0ccc91dfb3bf411c8eb49efb11f4275902a9c233e5401981470939216630e885899a3334470849278656249a668c16b19a13de674e8d6d195d2ba619a8ae89eef049c09486149ed70bfc32b4f639ec63a7411e8cae9eb341041968c0e9e8317247b58f411eb13dbe26e867a9ed70a5c14980ad22513d6601285c91842145c2dc845d041a3d6444f853e9ec708ec1228c949eb3117428b8621081a00bc1c182eb0c2a158431f4025804a0ce428b85c904ba3d562da8f41906e0adc86240258a2e172412e85b50b72117404f840d004a3d0415b8c2e9e9711f426b48d191a2450a7a0c25d0a2e17242da85b908ba1034012809f052a3d041618c2e9e8306a41914f198d02185219cc6211e250cde19b83389e2717247db4f0f95aa12dc55a4f0d974e12dc5b4490d972a259c25a8ba49213242453584c31219242625b84bb12113c2e5fd8b850976254a53fca7f097a12cc5354a7f94fe12dc5344f0789d62b5277fc59114d92b6656184dd15b137ee6fd850a9def16442c98a209daf13ac76b4c1388f2304a771c2b506993b865c584dd16e13b6e19783529daf11f480449e5840a2792769ca97040a2b8a763c343031a0c82762c391071e2d0a6fdc4f3185d2e1e23c8b8688e70d046fd831e88e311cc23880f28be317c42964ebb8732127a600c05b18013ae62c98a489d3f04042354e9782020a8c3944c898c5a322274ad07509293a461c8838f16911356317847d09d613548104c2b85c230aa675c20519d535be1028d6e99d733ac52a4e8f8b0643f2746c38f16e53a2610189ec9d0f1ccc376488d8d221c9c231888c9d0b01b48af4e038c72380a73dcc090a65054602881509cf30b0444d4e6ba0323e7433c4e638c7a1a2242ac61710a9391682687649c83305c5944e3f9c1a36ee1928dbb064138f6016803109111c3e09e870e9c730e2c7ff4bd989822f6234ec69d0eb60e52719c5150a8530663158c189c5f06b408280bc9c5b006c01883a8945f28bc2c5858d143928be5a88597145d389e173831e9c4b0b8431682f89c470b1c1a94e218136007c70d4e1f9c1a0c7a2bdcfeb0af5387622d845d1a45386e1908323013a383270bc2e11c0d384e04d809d0645228e00188a29c1b0b9c17480329c0f187480d4e038d223a1a6fdc2bd0d1137de33686889bdf1a5419d868a9bdb18b45ff465b8b32196a6f4c4af09411ff63fe86789bc707fc176467789d619da6efc4eb2285375e2be85791bab11847f54dd1a20e1fda635c47d18d5373e0ff8cfc9a971d441ab427184e20bca691c6911a45224e44986951a9533563158cd49b873e9c3ea85fb220d17c62f88e409b7f014405c4db58b8236d26dec47d09a51cd609c87349b6b08146794db3840a080c4f743a18166) (ReplayFast.packedGroup 6 0xa44133823f13c1449614e8267059544662548c2c97db1d8c7d082311a2215242b283c307ca346a0e6c1cd17d940fe81f8d0280cf019c08680f2a1130f7c1f18d1509f2345a065c0cb01a210fc21e8441088634446898d191a3a027c6d78e0918de342281ccd351f592dbe0dc81b516dd3e066f18d09020208fc01d807d0d7e1e147c0501f9a1208fc08082a304620b2c1338d069f0310ec080846e9ef3042c73e8c251bc608fc01d8e5e9ec70d646854efd9fd6037c7e54ea186c2342a72fc0ff00f9378e1ef83d3184a013c687425184ce09426e6c1b703662dba6dcc1010ee21dfc22683df08dd34be3958d028e3f0aa438f4ca99e023442169c0df05760b4a653c0951a5d328e7028d0096df2dbc67f4c9d846608e46818c25192f324c7508d149927324484d8c2499230404156823907be1f72640c41d1a1d0df61be8fac98ff0a7c031826f983e3fc2000c001001209ba637c5490386117c03685730ac6341468d829f0476007c637870901e634540858c2507ee316463bc097087a4462637c5631a3615cc682823b053e152415e8d07012a079410d84ff1a2a10f462ccf011a2530f617a8cfe985b059467f4c27966633fa60fc7ab0ba52dbe1c48d00966706bc0b44b1f8aaa0db422683c48ab715842ad4b199c461d4c6f14b17962e33641ef8f68962f0f4c1ec8cf095db17042df8a7c95d72bb41958b1894cb2ccc1958b1694bb0cbc19a8aea94af0cbc57649319262295c19a8a6492630cbc1958a5c924f249c4984a4f9ef22c7a485cc3d02da3162482c01b01760a42475c8eb120a260c09e897e920b04e409d8a4e91d7242c475813f12092cae5958db9082a3452595c4170822344a584c0f72071285e0288152932f10444cb878113eb1dcc20149978822457a472c0ff07ea474a235d0c308d5237e30f83011809175615485d4919b003c1df48a191423a0c75a823519912286450823d046e320a450ce6104863252192c325038a0c7a2c3c8f7138a04f44cb45519ec63e02120c5510482161c45085510482161c64048cb821e012a459cb0906562caa458c9f51ace285a120c5510482090c11b8c92914308ec63f487d8b7e299a382c705143921be1ef83d319b921ae00d80310759215e27184e516dd209609f91bc901b172c1cf901e803f2034072802b1fd6007a3d3c09f013a22c23d2c60d0c2215da256d1570b6d028e2c183e510f9007e05188e5003e12b417f401f803e038407280d701c62104256858301c6035c16d8efd10ad12b62c184ad02e6201412344ad81c2038c2c1809d0136384c19d82850c1a12b22c3c23d048a090c72f44ad86b612b2051c845014609b606b80171f95028e437826d01c2009c00b80290b0e028c2a7882502ca214c10b87a702be08dc62a40a381c603942f480e3005208ac04f8c9d088a0264613809b18de0274648806501c2329c2a585b70b7617242e3861110d622cc14287a5014a028c0648c968f4f153c46645878b0e153c46f458781c600a411580e1004e161c466816518ae057c41247a5813631bc0708027023a1e922c3c02701c2038c014822b0b0e1e960b28c568b0f038c014822b0ce61e946518587094e13ec65045879142161c46547a5813631bc0d8809f193a0dc4222802b002e12a426884f10f4e1e9483f8773077e10041eb840f07563262437c8e50b0618ec4378dcc8feb1fd4892883a91b718f428e91b684db236c47285830c7609b432b866d102d09b631d854901c60274014809b0b06416c2be861104da0c940b9426d81c600a482d8c9b002e478c04e8ca9046e09b48448ce484db027465481e5013631dc04c8c2d01c603841368c1f049a0c2c8bd48dba3ca236c2c48856a3cb214c0718017005208ac64d823723c7085c64343a38b960e8a124c24905e10ef62c98203077a42ba8f0c031005e0baa8efc5cb0a7d056e1cf815b1a89477614082b5064a071407951db8cd246ce2c991b2a3b31174206420f8b9a0e9410751d784ba01d414b810701751b3e22e86ce8def10242d940858c0e00a404e80170132400437b8084a3ab18b47ed8cfca3a701ec603cc070d7d41be02d906f075947462fd82ec8f2b1d8c3ca51cfa24e43ca858d0b119bd46e62e091b8a39b1ec429551cb8d6a01e23adc7630eb510ae2158758a39306dc7844c498a1e4192138c0ff04e127263168c489337272409e899aa38f2e3c2c28b92a38b164c5d051c389822562870c04721c147062e4851d0b693c8675a8e0b05ea3c828dfc51d0bb616d2677c32b1f260d4c1258ceea37b138c70351bb86760da28dcc2050be146de2ed8576a36b0afc44d51b3840617c28d8c5cd0a813a961cf849a9c13118c7044e758bb6348a734c63d0bb615e22a8ce690aa2323a734ce69047208d473a4e699cd208fc75251af80be01840328c62918f0dbc20188c7072946b602c849aa3570cd41728312a3530974191831f026220528d3c5cb0a8d2cde04e82bd20552bb659b833515d91f7622687dca34b0d8489451a381ee01f28d0c453079d1d167c9832b0e89467e34a833f0d154676089850aa3371a5c265865497832cb45e08ba6a3332ec48cc8a4693df2904502820513dd2b760ff820115b92ec65d88a3f0b0a29125d8c58d0b262ec28cccbb30b122eda8cbc5951765210642080f2a32b00ec03d5193823a05828c8c11d0311))) (q (q (ReplayFast.packedGroup 6 0x9bc0dc8d0b0266344425481171c561f6417a87ff1a19002e5e3800b0789005600a818a839b15cc6824015802a3474010802701060adc2ba911b002a347441d8cff0362024c0998d1100c209bc21d845d08c6115c36b8d131a3234543b681cc8317005468e883b19fe06c404981331a2201841378d091f8e1cb436b876d0316117423184571a26346468a81cd86e212a46f183be831734247e3883b19fe06c4137809300c21cb436b87ad0316341417a8d0d05b2005468e817d005e006401080270106073468c834f050a04cc688883b19fe12a400a8d1d03622f34339867f09e2134468985a90ce10d3e0998d11107633fc00a8d1d1a120b640c58d0505ea34340e68d1909523f1c0d8826f0126018439686d70f5a435c37a8117069e19cc27884d1080f16c4689434f81060d3c2d8830b080d1cb641d8cff0316341417a8d0d05b2005468e817d0266344401780190042009c041844b088a346468986850b620a161a78e0d050915de8808d1885b3005468e818b05a7341441d8cff0586455a00ac18b1a0a20ec67f81b1012604cc688826f0aaa113400a82d31a120b6461282f51eba3432169c0151076457c67f4015826634440c58d050aaa20ec67f81170042009c041801501ea0c9c7e380f31a2a342417a845508a234346858d191a260d646d287f4802b04cc688844d031634142aa883b19fe06c4049806104de3fc436b90490eda0b4c6848c9d05b200546128011000a0f140af904285a720ec67f818b1a0a342c17a8d0d0266344422681b104de024c0308ff10f5615540418359069a19cc2ec418b83160b36016822c8317062c68d85650abe00bc016905b22ce03c42ff418b907604cc0be858303160b04237418ba03a1e942bb860f026904ce41d8cff005e04cc0dc91051a3104ce41d8cff0316341468582f51a1a3bf46128c971c9a1524030826f005e0064010802701062f347ae82cd1a121fa41ac8d15069a0d1419386730c7a3834169823d1a3615742b186151a3a04cc680809322150b4e0178027107633fc17a8d0d04de39342a48c971dfa30947ae80831a160b3468483590fd234541938ca71a0e381468080930436078468182d31fd50b360178dd504de3f1c64b8e4d0a923bf46128239194e341c41d8cff05ea343468e8c7f059a024c1a88ca2859b3f1c63f82cd001245f43964f5d856a0aec6848d071f8e08e4653418b9dfa309464b8e4d107633fc030802d0ad608a48b3905b1a36342468382bf1f8e091468681b703163d74195872f22e93bf601780191df945566868e551a0d393601783cc8adf44b468d418b831634242b98d0507970acc237418b907633fc8bc818b1a0204cc098802d179a15bc1e586d381e208aa1e5cbcd0316340409881330ade0f2a2b9c83b1879062e08b883b19fe06dc369818b1c9a15cc8bc4e4d88be116468c84d11a2515ce137883b19fe06dc030824b1c9a3d743d5802f0ae634741e585d38a92174a726c02f087639342b9c57322a5393621d8d1d0892393468946d3907633fc0db809500c209bc82c86d3192f10ec8aa42d99f8e155416c8c971a05434668985491b5d15d60108027010603d419380f308ae34522b7c56f0aea185241dc08302d109be14d802d20b609ba237c02d20b5101e41d8d1284df00840138d0505560a7c6868d090d6634141558d0d0536020c137834f055a347422e8d1308c234441b884631a320a9468382ab1a1a034c08b830b06363404268883b0df61de4203426f855a178468e425980620f32112c54d055a08f411287110f0a11ba011c02d010630b422183270a9201848fe80231a0a07bc6838095055209ba011d1fd0052008c0418259012a025c6838d130562116488d4259855a0184221832703be020c7f890e905ea342c68682b506b20d1418582d504ca09648688d06a3fb00a401181b9036e3464686845f0d6547ee22182af0ecd37366e68d0c84ff0ac413f50a7856e429a145c28b1f7d47e6154824e9027152440991f78e063412409c5551a3a204c6854729812a099c39451eb8f0a11a2193c0ff064d469603d800707813f261e987ea810746948f5808322f112067e48d0a84ff09fc24051f59806343a8d2c1c11a193f1e07e832781d630920d7c2a30599020e04181ae83e315ac11541af83e234740d78c2483e303b482d81e703de341c0f88fc701b606f40e08d01064e3434685830f234a341c6818d090522099c4ee408381da416c06d80829f8f03b482d801b01b63f2c7e351eb837e33fa7e3cc2501b603b482d81e71a0608fc68482db184a342c11f83611a11175e82d8d0486ff0dfc24f41af837e070467f8d0d22f2342c03080db01da06bc07e8fc6835f070468682af0386346433a844f037a340404981af01da1b5c3a691eb0bad3f1e7e38d08a3e7459c04a8d06a3e309fc16b446f8876114c68a83f701fe11ba8f7c0ff0da147b60888d08a3d7152411751e99cbe090c8f3d03d1a05479621e836f0805478e1f891bda2a60dd4687517b8a9245ec68a82b91a0e0acc68482c11a3a018414d8f5d0f5646f42eb4c81990211d28dec675236f13fc68c517b8572341c04a82b31a120b0468e8061053603c4076810108861b5c3a685d70ce619d427b8d189fe7040414d82bf057634146838c93193a340c6728ff304a1457e15982b51a0a455e17a8d0c93c3) (ReplayFast.packedGroup 6 0x343c1ec8d110046090c074827f1a26119c687836d0006347413980e901d630945e6823505aa0a2c681427f9a22008c07480031a3a11340138371069e0f043b2908705b60b5415882651a0e07948fc4273889a09cc84581e51a0609fc683434f81d63094155c3e30a0a345a074c2431a22009c0418d1506d6344c1a78d07013a447488a8d0506c601a467f80eb184a0dcc35582ab01d10dce0db80e8869f344401380eb184a34541b58d1306e60f1c68282a5069e309c35543c78486020c03582b310810dce1b58d131a2234541b983c3a17634121b9c02701d630948818765210e079415286ab225234746e691f9056a43b21b5c243002a020c04f91151a0a3a8416d82b51a1a0bd461643638106372488e434f9a160d648ab424381e21202112cbcd06c6342a105c3df1cbd03a61ae8d0c804f009c682854901d244a468e85551a2236bc1058d15103e3ed41b982d48417008c68d80e9225234740138d050aaa34442a48daf1a2603ac61281af206e343a0d7c465089200f41f58b2b118e148c2cf40e9804e34142a480231a3603a476682d71a3a03c42aa8d111f66343c2cf91531b5e0dac68981af1a2a207c2e58436835f11240758c25064e0fac4cb40e9859e03a44098d10833308d40f0803b1cbe082c38386bc81d3008c68d85490b46009c682808301d2117c0cc84611a39066668c85d11a463d8c686867504422922074c06d01e600ac8a940278a921c0a011c0230a9247dc011801f010615342a78d1d1a220adc74240239a16008c01380e921b5009e0358d0500d230f4686402381d63094011823d0486479c6824023804e347400f808300463414112834f01e5008e0cc80271a3a007c0758c25002a020c88a80231a2240f468183c302ca06ba011c43b0566007c00a80830fd20f1c68a84e7006a008c7f344e781d63094159801f01061fa468a83f7064e101e6038e5e833306648fb43c381d630941f2803b08760054041871b00fa344c35a845b0ec6346488c83c28333009c68e801f01d6309404182ad044a44740798d070332339482b86b5080e3444226846e880f03ac61291e301d6309403e803d23790896156801f01d6309404180f10876101c2378d110fd2117c22c8d151a32344c1fb8c77044a06d40dd81e51a023434683831b1dba0784681446f87ca13f2203c0eb184a20ec0d74027803e03ac6128083004e0adc68a80f3064e10ec230845d08c634446898d192206025c83f846f09ce1c6c01d8d031f0e34142f0840689cf03ac612823d048634147c38d0288df020c00f80271a2a03ac612845d1a26118468891030eda1afc83f809708c6346421d83f7064e0adc2f284071a0a47a40758c250076479a203c083109a34341ae834c879734246818357856247c2198c2d704ca47e216cd0e31a3109666888d0505b2096468142d9853e0194193843b002a020c6498d1d08ba118c6898d19012e0dc46f18b6f0ece41fc88c83be84b30b140758f81184907be68e84631a320194193843b03ce07bc6818d07053a2dbc39441f184b207c2169c0150106129c61642cd8a2e1512137c03b05463f1c3ee807d1a0a1ad4035909d01060a8c70787dd1a0e43fc682400384de342468d8d0b08ae020c0758113184a000c11c8d050582159443940038a0a345c0898fc708ae000c16c8d070d6a42741698d0505820b3216cc0eb184a115c00a8083095e0b6404081650fb10b661f783e31a1e34c468842d3802a020c86e8cff05ea3434161835b06ad000e0758c250226115c041809d057a2cdc75f806d000633fc68885051a2e1f642538081224e43cc20342cd810601ac2b290ff1eb6341c7078d02850b0dd4111426f88ae2f3408a82b708ea342c08a8e8b06c6173c16b41af835e33fc00f8fc71a120c9c68a808303321fa468883e509fe34642548936835f0c9c68a85050fb1066641d8cff1f8e457c684418b83323402099c08300d643fc68386bd0e5e1ad43b8805f003e03cc88a82c1057e342468e8d0d1f8e091422487c1035e0cc42ea4027822a429a00ac1331a220054225843f1a32008627f8d14802b00840138083002a346416982d91a3a118c0798e7d026634441668d051bc6009c01082d91a3a005468c8e091a1211bc0758c250a12152441d8cff04de01841e582d303160a1438a81b722023432237c2d91a3a0b3468280151a32008401380eb1c12309411c8d0885b30b4c2378d09107633fc16682d91a0911be0998d11059a341400a8d1905a6008401380eb0e1230946488d1485a70f2c1668d050266344441d8cff05a634742aa82f51a1a0ad415d8d091a0e32747f98ce51a2a1c443b68f57163e344c7d78d0e85a70b3416943cb8266344441d8cff094e345c00a83c589f63462166c46f059a0acc6848fc7107633fc15f8d0d036e45ea0c5c021004e020c07a832701e6115468a4015805a0054682905d1a1a005468283cb1a123f1c41d8cff037200b4116917b20b5005641d8cff05ea34340c58d09002a0d3c27380831a160d641a68d23060d0d3e41d8cff056a455a16cc2f51a1a342c1ac90c4802b062c684883b19fe00546808083056e0bd4686835d02220d140c781dc831700640c58fd31849002e2aa8c9d0015062e7e3883b19fe06e40998d11095209bc11c800b0aaa153c68e8d1b03160a1604a8097080e341a0c5c83b19fe)) (q (ReplayFast.packedGroup 6 0x15ba000c0031a220004005845f16de3462005c0031a2203ac6128023004e341411c8001107633fc0db8d0d010601b472a8d07053e3f1c00586b50d7a415c3978ce5059609442a482651a063e7c8a9400b802a34540018d1101d6309401180271a0a08e401091f48003005468a800b0006344401180271a0a0a7c0758c2504723f1c0348d0f007a0fac3688001012e4342034c0031a220dd40018d111fd6002c0018d110046009c6828fc708c2116468e8d13012e0f342a48c7e804300f41f58e5e802b000c68880d10042344c0018d1108a6020c03680d500d2395468380271a0a07940058023053e03ac6128239002a339438590870ee6094c1858475081e10140c2818a81ab000c6888453001601b401180271a0a0a7c0758c2504723f1c04180e9194e03548aa40e980063444068c549234101a668681bb236d00860018ca88017000c688800b1a3a112462c400b8042002c68c4021804e341441d8c3d1a1a000c688806d0106110422784471a2a347468982c320d5002e06880031a22008c7e38c6f1dc900162288466800701a468a8003002a020c0b28cff037246da001c015010605940348d150046009c682829f01d6309411c8fc7000a15240058d1d000611bc2258d1900d20082005c0eb184a008c0138d0519fe01a468a829f04723f1c3ee844d00160f8c2548d1709f23462002ccff0046009c682829f01d6309411c8fc700be03a468e8555089a002c46e821b0f5e00140af91ca81d301a468a8023004e34140758c250006153c46e8fed236d01a61d98023004e341414f80eb184a08e47e38083192209641ef843f1a3a13f42a480e91a0e027415e80f300d233fc099880100be1ebc38a86b502be0202099c1b702663432074c0271a0a03ac612802304720a7c21f8fc707be13f42a48c911a3a0ecc12c801501aa343416180e9026633fc0e4809b1a0206d416c4133837215da074c0271a0a025421f80eb184a0f7c011829f04723f1c02f801501061ebc38a86b50102057c61640d5839a009e01180eb184a009c14d82c11a3a035468a8443026634446dc85d301d630940118fc7004e0ae468380d51a2a04cc68883df01d21b0c681413381aa345401382c11a3a03c40758c25026644b42b58d0f1b5e06bc68941338046035468a80eb184a346c12283f7144103a601d823f00fa1af4397912481ab009c15c8d0700463f1c0758c2501aa346c12280e920f2340a074c02301aa346c0758c25048a01ac00a81e701d2450c68783f1144103a60f3802301d6309401382b905820a6c07880e300d6005468981330d72343c02d803306f616ea06ac0d52096344206ac0270582347406a80f1004603ac61281e101d2340c1a7826e83c303ac612823f1a0603a60f38e2881ab03ac6128d0f07b2035401382b91a0e008c16286c313c2340a06ac0270582347422682b91a0e025415f8d0d053603c40118fc701d630942a4855f044e03a468984671a1e00f41b683d901aa1c32074c3fd0b7503562a4844d1f8e03ac612805f002a020c11f8d031c52343c1ec83c120fe05943b381b719fd009e035802301d6309404180271a2a41ac68980e91a2207bc06a40e9804e3454035808308a603cc015801f1a3615ac8bb40d5804e3454035808301aa346422a80f301d63094844884881ab009c68a80eb184a0aac2228097004e345403580231f8e03ac61280d5000634741518b6f0d4a1b442a4803b1eb6340a06ac02301d63094041801f01e6115c68e854b05462dbc7fb4027804e03ac6128d1b07ee008c1228a20804f008c0758c25004e344406a85490aca347415180e903c207be11f8d2e83c33f1c0758c25041600d4003803d00761f8c6878d030ed614ec0f3872f205a0852074c43f01d630941ef8fc7180d03560138d1100460b140758c2501063d6c681803b047e082c35e872f203e08ac0f78872804f15ac0f840239a12008c68d80e9004e34142b58702804f035468a8d0901d201b40418243004e110c21e8d1d1a260adc04f80f2804f090c6858d0901d201b404180271a3a0adc89480f302e60d6470940279a12009c0f08d07054a035468a832701d6309402f8273012a3fc487486d70e9a079411282b50bb2094c19a8d0c84e7342c68491611b99090e0f08d0703ca0a940758c2501aa34541938d0901d2017c078843b08be118468c8d1d16de089604a8ff121d20cc20f0c0eb184a078411a83ca83c3035468a83271a1203a403680270106090c88e82250876117c22c84611a0634646898d1d03c2025c48c82ad209209fc10d424381aa34541938d0901d201b401380231a3603ac612805f0106341c04a82a519ca42648248273048603cc21d845f1fe2346413fcb33110a33fa121c09f0486214a139cd07012a0c9c0758c2500be0adc15a8d1d1a1a37348fd42438aba158c2dd422586ae342206acd090106008c68d80e908a6089468280d5103e45046858c2106010896159856b10e5035601180e908a62f3406a80031a3a020c036911d1a0e0aa440f840f004e079416b82b5044a343420f84291a26343c224836f08061ddc87487ab04a60cd42ec40e9804e008c688824301d2000c68e827308ea09fc207844d01d63094112841f0852344c68783d90806447c1e0427f86e20db46408d1281ab035423a4273878603a41218d1101d6309413f8d1308ce) (ReplayFast.packedGroup 6 0x144628885128ee312cc8114711847e328222cc33b1c2611621e2c33f078911ee23d8cf520da3dfa2bec6110c1a184c2be8e790f4911ee23d877119cd0bde2e5839f05ed17de38882ef0bee17f45ea48ab8cd222aa28dd07b05f9079e28d81e70a8121660c08858963f3014236c46d162f3bdc5b08597147d11b65b39197148d02ae055846c95ff116c1c144d58302135257dca99058e2cea565c2c7152d02ae86180aa954b3e5424f4135832a04d24dfc4f70d261a224dac9b3137e26d4274871a9027070c28544f98a2e204c27c4a9d80fa11746054a6580a6085a52ec4c3096e256a52ad03b171d278624c814e849f0794152824e93931724290825b0b69269e12e910c93471874271813f17bd1f1e04e87c68fff129436a47f58ffe1fd44d1452f8a1e080c297499d86760c7a4cdc201040629524cbc4e51281262e11288f9027e2472366c4430d99255e71f834692ab1a24704868a924f0b5477c492184ba42da48fc5c10b7e29e2297c5890a5d246e752860f1a8921360be884c9233168c34f47dd8caa12bc3ee4917954a262c0c08a9c921b071c0ca48fb827a1f72463c4bd0c9123161978afa90e7176c2b6486f8c52163432248539d023bec1198eb0909b42141aa4849810e476485b4841988605bc6b2483b81320a42411caff0b7e2c5240fc62d1f05204e2ef856c9003016c89a47ff933a1fd61958335134d086e10d894d027e245a3f4d19d03b91f7641187d08fb31f644cd813b02722b3a3ecc95511f604fc48f47c58f9e2a723e0c32b217907c60f889668f5b0cac18a47aba2fe127a38fc44f0e3d1de652e8a648eef0cd45f145098a3a14222bac5bf0ae91dc61ee886e8edf110c74f41a389c6068a3b5c2391e9d1d9621f8fc885070a0c813474d8a3a39a2397c0f723091cb601b91a28e5305b489147258946255a035c06b21fd1c1e0158706878f1a4c1e342ab83560aaa158c1a7056110ae2e2917082130424215471b8c36306238ac4431d2d1c4630d8cda8e1b18ec5de470b8c5e3b5a384c5c10edd1c1e00b8e208df73c2c486437f86ea0dfa08fc11f1e111b6e78090c10869041608287588847041421146d780ae40a236ac1b123251b4602a8377084a0eaa35ec0f9230506ee0dd86d4835f06bc58b83e307b60f5466b41af835e1af41f783e719c11af67af83f519a506be0d78f608d5743bc79a46a589961a5c28542bf857e08ba295c50f0b0a12cc295469d9796192233fc32b0bad144e28785130d390f1634a83c4863b173c18e8c7b1c1917fe2c285c117fd155e31d8bd31ac244ec2ab452b8a56408a2ebc2e5202d1756265849c8ba7048c097849c8b53173c81a45879e020eda2bbc5151a8915d62708d508ae7185c462456f8c4241c2295cc090a5515962c782211d9506be0d78f7a8abf467423a850a8a5b1ecc3c4852d0cd242822aec13f208d09f605284e51f4a09f22aac1ff04022b6a284c5db0ada16ec2e4871689fb186430d8b4e89f316e42d982bd0bd10f0e24c83c289e3478469a41f984c207e2273c5db0e4d125e29b859e8903132c32e43c5878a1a2a237c62d08cf185c859445986760f146f742cd8b8a0b32226c69523751126021839322de02a220fc61d0f9a19ac3db873b083d10a62e082050f661ccc20fd1d10a590bd67308e7705ea3772202ce9116a60e345b843cb8aca372a1e3c63d09e6179434343c58d2a0da470486888787016461883ac874734d47f5437b857e45b21b9c0dd1c750dae01680311c5a0e8c1d6436395622aac1c88aac86b3161c1ac813b027e246a1acc95102722b2a1abc105017d0d3e195833516450cc6228840c864f046c36d42d980ae014c0d642d38f9217cc29542cb8b922f0a15cc12503250ac609281bd03250aae082829f80a202ea14ec13902ea3a1c407428b81e20adc15885fe84ff16e414b845d114d09ce2e4825d052d09be19589c880bb0e4402e42598be63e9a128c5cf0531090e27189ac844f00bc00e814a844b089409d813d133108964e381391599086e10d89c102722b1a10dc13b027a264a10ac09f08b63baa0f8c9d902722b8a0f7c66d06d107865bc85bf175107366cc81cd1ac605c462e41cd82de05b462041c99f1616d20d7cb1707d6338a0c5c5cf08e9061617090248267138c09f8823092d03d613b872505d903a62e890b681b30ff406ac5d1100d034e17d84a50f8903461978e22819712cc041c47707221384247407d8b9209742dc406d821202e2034c44103761eba013c2c31ddd008e493832f066a2482010c44101f6104c26881890df641643bc86c70802001c05440158bd211742dc400b8812000e2e3856c8003000c00081111a120a7468382a31a3a0a7c68280d3107633fc0758c250016344400a86b517da0b4c25483c51a2d005600081111a12002c68880030542343414f8d051ef240fa005c003053a341c1518d1d053e3e8468240038002036400180cb1cf9000e00190f71a15000e00091ed01d63094001823f0472008468181e71a09000e41d8cff1a1a45e40758c25000600ec68181e70002037482d4003907633fc68681b701d6309402f800101ea002c3d786b5002a343c06e8e7d0e56000c6814021800203740758c250472175a00ac00101d630940108e7c801720ec67f8d0d23e645e2001c0eb184a08fc00080f501be01f47bc8d1107ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc2b642439f32064c15c87aa8343068426b40cb81962444121893d126626c42658c2d09ce2d6c194833b15ee175c39f8747062a06045af4a6789762d6a4dbc5bd2069058e06e8162935f037c07781dc935b06343d848b58d2a0d7445a49a9935226b420984111a7526b679384171a7926a669f8f3f082a3ca24abcdf51bba08fc62e4955a02a06b2499c1d91223032c4888243819625545b08b67127a090c3118c430d2618b48a7893316b525560658b67127a188c62186931bf218b47d18b5b0b7a24ce5af8b49097613745f249118996380a47dd1e1074523b609d88ec817f041c05f48db82be3862451c8a315491f1e45187c6878b228c1e244599146116236bc8a30dad22d6451895490fb228c4ab431d91460c7210ac8a304290dae451836a90b3228c835483d9146450a013c8a3004d1f9e45191dc8fbb228c63247cd9146467a3dac8a31c3d1ec64519060867f228c19f47a9914640aa3c6c8a320d11c364518e088e0b228c80846b391463d0219bc8a3066d1a8e4518e108d0b228c70646839146386a33ec8a318d918a6451883c8c0b228c72a45ef91463b3a2cdc8a30d6513f645187a888e7228c617447191463f62079c8a301e500ce4518032880b228c7ca40cb81962d4a09dc13f02762442065c0cb0d22187c5b0914f080a2ad48b48a6d18ee348425787370fde1edc7474363872224ca0bcc1571815032e065817884871704536417984862d6c5b38ab5136e26c2065c8a30d2605e4065914f0c0e18048008ec708e611c426688a30d2637ea065cb5b0c0a2d840bc80cb0bb6424c1b184b316cd0d8e2f7847718860d8c5a58cd515550d8e6218d5681970e9c5b084fd188646642cd8405182237e42de85c906c61f9c7f2878f040a032a302c4db09c22d0a2ffcf010b0117be2e0887c819729bc53380cb14d517660af8b5a8b57173c7f7457f86a6092c16288368a57349c2f78be48a13173c5e1441f8aea22d215dc2030a1e0b84351857e8487136c121417996a60aec31c869102f2160c57b8b5f156a1f7409e893c82f30aec0bc831116be136c5b08a6d156a17041028c43083d0c46348861f1f450aee5a98b6715ee2d7c55a893d098223ea0fac5cf016e0a5a0bccb4916a62d7c23c8b61072231fc57b81f5057605e427e831082f318e430f8e750a3a05e40e38e350c2907d60fa86050c16183c30982bb0d220e0c2958e750bb621cc2848c071a6a117c386452b96922d4c5b082bb09fa16ac5af42bb857616941c2c8db0e9a3f0428442bb9692466463f82bb169a2d545a8862909ba19f21c1c60b07062bfc89c42bb89c2466463f84fd16c20e446218c4916c907d60fa8fc10576387420683850bb214ac5a445d98c3e18e42ed8c75236a1c9a295cb5316be31fc27e847915ee2d841c8831196ca176425783fb0f1a1edc8b1858914410aee5a481f51f820aec2d288da85772d7c26e919918fe310c34184dd18fe2d9c5b28b61080a14ac5ad41f583ea0aec5a4869106222d7c63f830d09fa13745b085ab14d22d4462187cd0f6e1c122d5c4dd18fe0e442d545d996ca143c62187ef0b06017417286350f6116ae6218c2d095e36141fd45538b3e3f821ffc5e11a450c4630f8c3c857707d45a4830d074e0aec5af430d8a3a176c2dd42bb89ba31fc27e8c432332166c5b0868309ba19cc621847907223b9c5588e571ece0ffc15d830f06223d4434285bb1eea143428f82a9239a45247b285530bb2461a15dc39115f22bd42958af283eb07d415d861f0d221c9c2d58670857707d43da8c4305760c345a18b4b167e299c5a28b470c52136c2ff84b316810c360fa8b5f061a1ed631e85db1bee21ca186c4dd18fe0e9c27e8c432332166c5b0830d0d072d545a8862908cd0c3623c83911ea20c3472b45d99ab21762186cc4315ee2d9c5b2830d0c52143c8e642bb96922d7c2e4887318fe166c8cc83a709fa2d8426e85c910e6310c15d8b5516a218a433ecc4308cd0aee26e85c90722304455886710cfa16cc28687b500b907d612581f516922d7c63f84e515ee216455a41f585760e9c5ae85bd0cde17240fa82630c4a18f431c8fc50d06006c8cc8aaf135a26ac4d789a907222ac2557cc431c5e04dc5578b43167e299c5a28aab09b636d2557cb5f23320e9c62184dd06c62ac45578b4f1b6a29a2557c4dd08f20e445574ab19ee63d9c2688e56955f2d645b184b320090d8e55b8aad15660d8c558852b155d2d765ae861f0d2219c25aec3a71bf2180c2d986850bb646642cd8c1b17ce308c60884d116ba3b145a64c7f8b7e2d8263dc25d1b3e01f263bcb5b14da2d845a48d2120ea020a0abc8a302ad31be2ed9092933b228c19d8e1308b211343068eed04be2672074c24b01d131662e28670988719845af48658bb6219261ec5c90ce130c628e85db0b6a19b44324c2d8b3e1fba613c6611f5530960de81a703b930664518099142e00cc7ca8399093522e608888b8980f14742e485bb0e2e31d25fec36d07252fb60fd8ca497c7327c645823319692f7e2e485b497ab19842334bcd89ca119a5e5c6231bf108d611a8de4978f466c265860b09392ef62e6903496df18842e68fbe8e1f0b843874b37865640247c94b338cc2414a595c2e1103d094605b82509647031c03d47718d26398a357c4b30d5e138c3b847a58c761962289c5db17f9) (ReplayFast.packedGroup 6 0x44dc1fc8c12807700ec105418786f2061a2afc55f01de1fa2491c923126e24fc49487ab127126162f68c808ab3143c2ac49839696138c26d89d08e2f260c27184df15010dee28e85db0c7a1c5c61885b506f637da4c1c98309b626122bcc63d0af132762e38df89933463c6284c758b7e170452f45798a3a390c38b8578869b0c7c192834c8d5f1fd44598bc10d5e293a2b8c5710b6524ee63a8a9686c724d41b1893a992f05a4077889e9827204c0ee440b8a42102a21ac6b30869102e0ab840b013a304a627c0f1189d16be64b8bb28b4f037406f85e88817055c2d785a701c6102a649c6ed02ed29c664985bf0b8229c264bc5bf16fd324e54185c316d92dd68e38b94943b287478e4b2596ea0cbc5924c91928e16fc4b04c818c3232e2587c6610cc62c3a63fc6610cc62c42205c51f18263f9c2f443c988160f2263bc91f151e170c5bd4c499892243a63ac5c1176531262e08960985b172414c4c11871a0e3c5384b838816021a22acc2d17050fe622a847487e7312460883f907da0fcc66b4c6d844223da632c3eb07be3c0a624cc1118920fbc1f38cf4989333741fa8f6c875b00bc1d64c11982231241f483eb19f5312667883f11f1930be2728d68984713ac61343cba2ce0f2c85b49039846325247fc05b0755203624d880d08091e9647f89028a9f1a643d2416f9d6205bc6f3454d99360f5464c454b8a9615342a78f3c8a973aac2a58eb6985b30b464f83ef1d8130b61fa83e71931308e75583df1d5d005600a85b4857b0af41314c1b98263f0c00a851f1fcd304e2da85b7013e055a608cf711ed20fdc66c47118e22394464682391ce51c4675187111ccd2e0e6508ec307d63b525accca11d860f647644001807200dc000447b99620f4c65940a3814611ea481c903097228e25a6cb4d16b20fdc1f48cbc96b333241f58f2e95632ac45c146ab8d562d648ac8cc297cf2f9c66183db197d2f9e1f18d5a970733247a483df1e752dae8a28ee51a452d8e03b817696bb16644024b59a14a0f4c65e4b5781e2423a5aad09f1e8d2d3e1c78e7b177d2d367a48cc307e23ca25a5cb8b09be271a55ec2dd1dc1270e26184b712b1263e4c784e5157926064c084e509ba26124c0c98109be29d24c8c9c31326136c4c849c389c6137c56347418e822e2426f89c29573032c55c4b4785821a22169c6450faa1f5c3d982d2968b198c23745f98bf2125214bc09d01320a5a274c66909d121f6382887d00652d0e32085a2814f44ac0538298931f263c26e89928e3f266426f8ad6843f087c38f4b41849646aa59fc20319f92c1e0fd813702b52c060af8ad495f30b1c5444a4b84a222e40fa498d93a6204456d498b814a35023eec149028e1f72476c15b1a8a05240a3880d0fb921f60c781c110f9232e11c8ef09163359c4588201149508964c5822512a5199e46583d91991123e2e184e10716123a09dc13b11da26321b9c37309f914660658b5686d7138c33342598bd60962014c02906d50e6e28c839a95eb121475d40d38c5e034a23fc61d21610486090847e83ef18740fb427f84fe16d2169c61905a52bce02f904295d71a5c7b546cd85461b323f3c0990fcd155e2cc855684b3199412c41858c5a06121b5c01b06d50c9e0b88326804306d40104ae98b92475a3f8c6630fe12b9e2e48f048f6b384c3da4abd89be2af2557cf2f1e760f4c7a4492d898624b2511c38b1c720fec5cd49cf9e0210c24ddc38f071a2502496c4b712591af604886bc8baf0cd42eb45ef86860d042f7466d8cda0a4a16ec4db14450a2614482dc936b471451b45d38ba6437248bcba10b0a2e8a477c9cf09ca2aba333c4e111dd13a6274866709ca137c5b54857922e215c4dd49b193622644270898e9363138c2728aba8ccf199c27489b1136929166098a44958b0b8455b48b3960e22cc1968ae894af23d42728942943b37fc0b78cba83d707ac4e2c1c52101181e52b8aea8afb181c2be49b99abe2db426e8b88889f113c50e89c2922f215c4e247c5922e1f124b8c94916ea19fc580444f89c613844dc41bb889e06ea489c97109c6244a29fc39f0a7d287e50f8292956f138c09f8d48904b0b8441245dd8c821772533ca6712791a8635089bd09ba2742350c4e509be2de2051c0a30d42334c1f48ce095633e1466183e51e69273e4e784dd13712abe26f8b7695572fec652452b8c42172c6fc448f891e14aa2fac3fb15ad123e2fa848e8cf33e3c33c48bd917a4524343439b8736477a552d0b7010e17842064a6f8a2a35841ba8dd694d70e7c8ef453f8b06172c17b91a7028e14fa522c3fb091e288e2708b7892e3288c2728972922713844b846d7922612f4518458b8b1628842c68b648b17165c2c58a448a7f160c80d8621003e14fc30786090dad29a61f283dd1895072611881c8943f33b414a4547a136013c2a347538ea6470c5c1467b865a19ea4ddc4e1137528762728b6c936313744e048ff896e130c47f49338526299414a4913943e12cc50e4911a35a127236bc6d7093d23165ed891309762b123d5c4eb225d09f62e1827c89ab137c26a4753897612cc4a7474189c6136c4e745e7a0821d4c86645e58bce179407945dd88da17743ea873316c22ad417082ed040628822ffc15f09d61d022eec62d0c89139e2ee85df01e50d3e273834f15cd139e19588c4862b)) (q (ReplayFast.packedGroup 6 0x119a1fdc035162e0fea2aeceb9176913a63a9885488333bfc54743fb87f600d427481d90831146640c90fc87f70fec01a86410a32266c18285a51d0514661fd803515be286c549448f87220e3428c43fb83b20fec01a864113d20804182918d1d050fee0ec90af0faa1ccc01a855d07f6123a2aeca7718ee07648a389868a27476c4d844e993e2290c8dc8a068833247c85787d50e66197c20c84e9085227e4617896a89d323f44b4881113b5123e8d9857312fe13945264419a15e1f54399857314ae26544088d46880b0a8c35443fb8b8216fc59f8a4c873b478444042e783fe39ba13fd181102507e60ac8c81190d066630787dd093d03a600c814912a9034e34a9034814f141c351403581a6173431080351bf209fc053862d144a19040128fb70c8a1f4c7cd83470a2e0b3434f85cd04ca148c18083cb141a3e3c33c85d10b663f0444f8faf01be02340cc40d38c4217146fc86210b8a3edc13f80a7144a07e450182e10c5a19143e9873d1f361f543a387d70c2e17cc2ae8f8f01d2034c50741f9944a00d431085c51f6e029c0fc862d0c8a1f5c30b85f30aba2af42b9427f84fe173431080351bf228943168643014e00947db856f068e19041808a0d1f1e141c78e427f8c82171434f82cd04fe0b9c2d1427f8b8a00d43108fb7144a10140fc862d0c861f7c3aa87d50e8e1ccc3eb861706ae0fec13f8cfc83f30b341d2839d108a21f428b81f886af0d5c56b8b33158110161668387144a18b432187d50f121f5c24743fb95de30cc58e427f81d22cec59b8a9881d30d2407491aa814f09fc01a86410b9a18847db80a684ff19042e286211f6e09fa1f0c5f515990dee1ab8dec814f0c0434f83cb059a1714310827f014e37e46b688b915cd09fe34f83cb059a0b5413f435794a2170c560434f827e211c4348642862b04fc74a9082860708948b942e7878e227c439427f860a1a82086c10d053107be2e686211fdd02fe32287d50e66373a01ac0350d3615bc512864103de02fc7a9862d04fe0c147ed83171b9e26645608ab5123a029461442ad860a228213fca0312f609fc09c890084ff18b48b98a0283df07bc1ab8641060a03ac156813504fd0ab64808a21144e25ec4f684c3131507be3168035144a188432084af0c860c143ea80eb0e660c5c7db81ef212e0ab46e78901102225ea156ca03123a2b540af895684ff3a04662823f1df5065e5108a0312f6061e2618184826b297453340358c820b3401a839f0df6190451282cd0d3e0b9c01a81350c5a190c3e98f9b0faa1e243a383cb06020e7c1c385c50a2e03bc1a386af014e329c5058a34815703ec05541358796304c2d140ef84ba09fa01ac0351e160dec01a82cd05ce144c34f83cb0c820c04166862d144a19143e98f9b193e12bc1a386410ba6013c50e8ca70f4a248a031cbc1069e0eec303403586f60b341738513162619041a38265070e1a7c28b8a250c4218b40778e2d1ffa0bac0cb8b47030e15a42b08301100e1abc27483771f5e45746ca86b31e3e34e47538f1b1c8e3c8c5ff8035036a018c20c82ad07c103be166839d10920b341ce851705ce083c1bd869f04b603bc4228033080a145c3108641093a3ddc093863f0ab6201c4d7840c81df18b451286430fa63e6c32082e704b6145c10782cd073a21141818033080a0dec31685130b8a1a7c51283cb0b46013c077860d062a17441fd88b91ad903be24c839d0c42156c403840d192e03bc09a437b859a0b9c1bd851395d20154139437b942a0dec60943fb8cf2328a173ca150d3e0b541e5864106020b341c38a2505ce15dc35086d70c921f543c4897307f628c2173c69f142a0b341e5864106020b5451285171422144c17386a1809e35b2173c5f314921a842b941f985ce07e22aeca29166628f21fdc3fb0aba27fa4b9c97707f625ca50dc1ff23a9123e30b848f16962dc45998b8a891f0fec5bc8b5f091e2a3250acb430d3d0c5e52889891022243a172c2e5062d28462b18fc1100d066665d8ea71e3639dc5f38198941b1f7c3aa87d50e8e28546778a1a83f31a7c1e581f8830f18fc0c34a0b8c4e19e42e88e43049646ac5068a0b142232a625e83fa8983130420f49e98c4e197c4778c7708cd247e48f89e8944b160c34f49e993d2170c5124ca7a02639da08fc1b9023d328e50d826f142930a603b8c2884c742dc403826301e2227a64fcbc1096e0d3a618c0a301952b2e5658a46968f171428b8b4683e738f40f940d781ae038c16d882a861b30c457f830c9903056464d82331965319628e831495972b2c59c4bb18b061d345d84c138a2e171431e85db06292e362f185e101e50a26029828896972dc42e18a8695fb2bf451f433d8d2a0cf482746b18c5a0b94358437b8bb6459c8e0837a9607092c1fe808695fb16fc51341e78b8a08b41e581e68be727b42e18a2680bb191423387d50cc217cc3318b0f0f662c0c02e8afc9253160c215455f8abe2a5a432c6930bb64704432877104ae24a223dcb8d18ca11ea5a3c1870a89199e79d8f2f0cce2aba4a1c38b12852a062dc85b30bc607a249ccaa506ee021a49bc4cb1f9d08ae1158da1168d24a627a83448d170704345468f84c6400c07680f10bc626fc34747e98b6a16dc28f840c8397425c0e5868a838b06540e281c70d15157e2e18b7e86f317842d9420b8abe) (ReplayFast.packedGroup 6 0x1d3205acef704b204840bf80b523aa07ec057831682ff18b432287d502fe02d48ea91b905c20484181861918fe07f43e585250a1e119c26f8a8d10ca2eaa0fec1fd04de123c58841fd965e11f4596417f8606269413789a0816b18b4090825913322b5c2e38bcb09222b32057c5c704ba09cc05a80af055e026434287b5064a17bc5c684090b6d04861818259024205fc0fe91d503f6010423c41fd860604840bf862d060619148dc87df0eaa09648ea81fb00822084530404184ba01d413982af013202d434287b5189e01020bfcae50c5a19143ef87550fa63e6c291817f154e3b6c60b82c50ba201d44d389c914c905fe31686450faa197c528871f1ad1048618182590a3e0994289862d0c8a1f7c3aa8355024209bc4108b1c824318b432287d50fa61cf459591d503fa081c30c8aef16761d1c3ed86630e662044170862d066a0d248d587cf1c4a0bec286824f02fe1f2c090871886ab0c0c31686450fbe1d543fa83551349147e181862d0c8a1f7c3aa8513237224c41aa8a608a270c0c31686450fbe1d543ea87470a262a8419583548a271f1455444e984ba0d32226c2610f690f262ed857886073bdc22683c90606188c12c85cf1fde2b948ea820314910c0e274862d060513a656689990c5a2b5c248c64712390f261e491b91d1247521e4c2590792188c22685c71fde2b9218bd1b90c5a0c5c322447999d647521e4c52308f246e41e48717150e0d3c4c444798a460f244c88649159a2b5c3ea84790f12089424843178faa1ccc18b433784ba2fe454e8e15066d123e23e8b0c889b096422685c71f6e15a43208305029e08945e84349a15e1f543a38349235617441258e42889b197c85787d50c32123c3df82590d36171c81a844d1321123e2e090af0faa123c52842598a460962272c25d2126177c1a644c1871e32a223fc5a50ccd096623f859304b2289a23fc47f017e12560fd91d488ff2b0412cc0bf03f609642df855d0be109666e985bf017e07ec4c78258817f00d405f8b7b098202fc01a849509ca11fc3308ba888ff185c3e4900b08fd130601a80bf092a13e45d084c11921125605f803513a5113e1c8849486a72fe469b8074820f0b4c1c38de91bd902fe28f80bf23b615cc56040bf8afa15cc28f8593002a18b432287d50fbe1ccc3aa8b3f089e02fc1398075020e0b14894851306a502fe2c98a4d09d202fa227c0350c2e13e4227457d8ae6147c00a862d0b262a8c7ed8b3e8ae715cc2df851f2366263a2b9c5bf0a3e164c169838d0ae646cc01a8ab88adb31bc432451f944e00d428f855d8b22177228fc5bf006a147c2ae85f10ada139405085c312da0cac474897502be1ac22b6c5bf05a60e34621846e8abb147c00a896f09ca16fc8dc846f13be198c2e18a088a3f00d428f84e512d5147e2df82d3071a15cc55c451386523d0a169c61705a617b42f5906489f30fec56d436b86d6265c478436393760d8a274c5c10b7e2932260c4bb0309123e3998429062d11fe4c68960889b46e438b43c994fe1d4c8dc88c4877b1274488918b09350c76291848e86270e7c406421b8b8a086a157c51f0791048603081208343137c0d0405180a230620ddc2af03750aee30e82ba861b301c2b6421b81e213e2033c19b0435017604d831c8083041c3f3401f9822010200ac035002a01740ec801e80bb1a543209199176218f42ed851d22ce1a2418685b50cde46d200fc067002a00d400f8afd062615a4489805c803f00d400f83bd089a18b432287d504061ccc82088232365113e8288a9e889b007c1fd83bd00ce00d42b4851300bb18b402e43fb8b7e2b021dec0670626005200fc035002a019c56d83130c5a19143ea85690e66185c22785f320a2007a189c695055b0cec10fc25d23521f0a0e2d1b913d902fe100825880cf02fc01a806718ee071418991b913022d144ee41c5806a31dc03382ad002a087c31e80670c8202fc34a8a5104022b5c0e28aa1133206041828e30843f00d463b8067017e087c1de91b913ba27ac4f189690cc6139423f43bd843e0c4e01a8c77236602fa10fc03518ee019c10f82ad8c5a27cc4fc896b0cc62f3210fc641006a167405f8a5104020c147414067817e00d463b862d00ce087c8dc89812372119c33089e6843f263c5ea89fe80cf190400a83bd067600d418987030b3a444487d8e13043e0adc03382ac817f00d43168a3f15b602fc54743bd860a1132189c5db0ee1087e19d86950d1a13cc182899c803f267c5828b0b09660d3a00ac3bd09820fec01a856903b2157432f80150b2628c44bd8afd104900561fd83bd0ad2130401a844f002a13a457e86270ad209942c68b150be62e3c4e982e30e620cd409f8f9b0e7a424481983131c4a087c3bb401587f60ef400f8583006a190403a82cf05a2466428e807d002a3c042be43bd8bea0ef4260860723662922303c5bf170117d61de803517690ef60ec83bc8b8709745748019003a10343088ccd1a51103603e8a9d08190ef61fd8569098200d42fa85c3044a0ef22fac035089e189c32f846719222f645c745f3904629544e945c395fa46cc489857289832b9401a86411bc213022b0c25d18f60c8c7a1845d135913061fd8561158213042b4c6231e25130631384c0802b172412e8c0b064a139c00a44c1959a130448e4561806a2b6a12cc259130a))) (q (q (ReplayFast.packedGroup 6 0x1afc3c286470c611b6e21e8eac8c0b18140ba46cf82ce379a342c1b90a4900ee64a8d6d0076398233ac76b0e5918c67808eac8c0b181406f863118063aa2318c1131d5e0fac0858c948c0b044c75789031d560f4c2fbc04f1d5115ee58482690b623a62292ce370712379a239c43f01fe11a43c1907f212a4692195c32b035910260fd8a24873718ec26642518c76195209dc13b126a26ac09c8aac80d718143e389be80172114310914f001602dc2e68df91f7e2b9c41c825708e5002e31085ab016e17348a7884500d6002c1b381d5039e20dc12b80f3081220e4292880680d71734310836703aa073c12888370a76095c6a588592279002e42285cd0c420e6c1b381d5039e20dc318800b00d615ea2bfd03b0e62403c8488be116062faa0d6c1ad026e1d3c398873321221d442bf90c6835b02dc42681ac88bb0cb405b8b9f0ea21ccc3a3874f182a41da157c61b0bed01765fc825d1e8631ec8d482af0c1a0c8c70a845d0f9a3f0c02e45a78b9209747a18c7b2352224c22e85a71f86287a2fccb41216d0bc617887b90e7214c43c785f8891f1884247465b827a22ac4304631902e139a2eec53b074d08e676a8f11047233c2119c2330e2117662d28b1e8037006c695455793de155c56e8db314a5170e0d781748aaf290456e8a908a57188434a8bf6892b18ec32d417582ea2d9c24a85dd0b061a7c0fd862d0a5640643ea873319fa2ad2295c175026a2d9a24ac55716d2032c0ba8b67092a14ac01a449582ea2ad424a8b668aaf05d45b385dd156a05d45b390af0faa1ccc3dd8557164218840ba8b67006a172c7db44d98ba219d440383fd09b1155e0ba8b67215e1f543ef87550fa61cf43998a211af22ad228dc13519491396607874e866f145c46b825d181601f45c187b50d0a1b3c19b84e4843b347c80b41758c3e1a5c8a7821d02ea2d845a485bf0a3618645b48b5b1ede2d7a28dc21d16d20cbc5908a2102ea2d8455a8b3f20161a6430c861f229e2d242df8b3316bd05d60ba893c8903173428b80ef059905d655a848116a62d6c25a813d05c2057c6e186ed02e9120610e8b690aae2d6c3178697099612042e986590b32057c3058b65144203ac62e85d509363a94110851b02de14ec53682ab0b85155e5ad82fd16ca08745b48631156a24f40af855714da288428dc2e10442146c6e7455785960bfa17ec5990d3e0b0617e85cd1f3e14542cc863b1bae1cac07882c11fd62f4a17ec63b0b321454276855706ea1b6c6eb421d956a032c1708a21127a17645368dcf0e621cf410e870516c9087617e8b21043a2bdc31c8691067618de2ed86888bb31a4430f907085fb288417e86fb14d90bf630f869120e2032a10ec0cb043a16645b28a21156a1a4449e863504420b8c06586f70e621cf42ec421d94422ad4171830b0c721a44065861f127a1bdc398873d16b618dc80b815f06520bf4446821d044219e46b08b648e0b088431a85d98bb20bf237bcc2b0dee2d4a37dc351156a18e40658dcf03fe0b1c57587370b0616643898f9116c91bde7ce8bbd14d9087e012821e8db71cac0788c028987130c59846b189961ac236bc3db188e05b463146b18c163a6a357ca8d058e28ea351d0f11f5e142a000c00100f51a860328097088a1d9a274c59923610c0e5418a2d1591086e34a833b0606087a0f4cd290c2201f2043c087043607a2192c6210a2e248412e88d7055e1ed434282c31a520c942748f991e311a3634d8c788cf323ec7f5466f8ac63b92323c43d08223f7a225c6e30ec612a422588cd041117ce71e81ec8be32df41978b26846b17c42f98906846708d4323866f046632042538c568cdf321c2538c548c8f056411f82391bb117d60e081c3186917ce163890e8be30b1c497458d9a6a22f211ac58d094e376c11a8c5a8bdf30d439384f5171917b66c68cad02d637ca2f5ca3715f22cb22efc5db18c9045616a8e8b022a177a2f4ccd1108205c40b68c5e8bbf03c40c545c3a2ce1c0c14843ad80320eb22dcc2b50e4d16366408e708afb0afc6e587268af30f3c1e680df1a9d15ce6388e4f07be392a2b0d1451dca1a1a2aecb55198d149622b85e88a3f056c01a45139d56112c759450d9b2e36441e98d92898728fc1638a8e88f7273c23d44919b5e468481b8430891f17147db4479870e07ec166446780a63532226d00d0fa110e67fc8c1a878b0b1c52842018402417c4f6420184020814501437f844e0dfa1d0c38f157501b6029806c87333c0436d8436863b0c74746435598e6126a0abc5231161043e8959073021e10e2074c0b101d1035e04e883a80070d242e380b50c82148c00180d70b4a3bdc46f8fbe81af292c06b85c701661be410b815704b63d52001c0030a46177477b84c3096e0d52059c0b312f10d5648491b91229081e2c891b880070d2405a86410a460c1c10383550c820c1c2ee85a50a0a171c1d08fd315622d347808399206e375400142078c820d24183820706ab190429185a51dee3d32103c6410999002e273800a83fb171c34a8bc508b222d40e781d5040e171c80381fd06d1081e2e38695200e2f1410383c48693076405a43178b3a3012181c561134d09860738e4304c200ca17dc031179109be8ec85b884b31134382424f84260052103c5c7171a1bda0fecb57004e18a4721417f98de4662090d1bf22ce) (ReplayFast.packedGroup 6 0x325402181091a5a001c75580591d62008439786b50d761b8c3cc81a70916054c09181251bce38dc25386d4834f00ec758802123121b3a0b2c0071d5600ec75883db015305945ad400780b218140038fcb1929001e00390c11d5d001e0038d2d01c2103c20980a881c3008401d8eb107ea1cbc35f878501ee11a4221843d1d6e3ab404f857b0e1a3a72003c03b1d62010c0108605053e0424212840f1d5e3ab421e81a7192a03fc1fa80e10f061e0484a877300f6001c20141a780b21c4a070c04302123abc302829f00763ac407f83f5034d02067578eb50097114c7f4403b8096020401d8ea900b212641ba9131205e172c1cc403b81c200ea040c60500862fc46df829f0b9e02044148eae81031814021829f1b7e012c23280810932161a040c043029d012e302804b192a008475585051d5e240c21f80ff03563aa424c81dd081e11cc23485490f064254040872f232a34b4730842f0a7630842d041dd83563aa407f8043004218143ac902f1a5a0ddc3978ead0d7e104c8f541ab808600840df827121f23f7a021c043035634b20d3c40f084a1b6c2344043a11a010c754819b034e07440ec8e370d9e00840d881dd09fe14147598eb10ffe1b9437a919109a23ebc75641dd992a03dc02f80911d5e077408e843f087a18c475541dd9d5e325407b80210d821ad4736872f1d5a3c04481411d836244fc3d78e5b05360ccc18583451d4d010e02180f7211a3252021c60500863ac4025819b00423254153803a80871b3c0ee84a7094a3aac75981a7008502a67e08eac8087117c5f88043193a4542021ce37023a06c422f81d90086066c0108bf117de2fcc11180a90d8244fc0c48e5b1f8245447568df91256133c2de87c08447105c20a8eaf06fa3ab20eec0430336088c3b486c703ba209c0548eab1d5e0a0e207845304d3181423a422380421ba436a81a71c6d077688387251d5e070627f8eb283071cbc07b818280ff3254010807f0e5e154445090b91a5905863b186e3077e003c0b040819d6a0ecc64a802120fe4254397807b010234b4003855111421f8c2a582b7216906fe302840f082e0a7c69640e181c205d20dac4a5220a3aca0d9c6f704e105c61ed817482df110447241658946129c75990e71bcd05764b0858512cd038630283eb019f012c64a40c78c0a012a04dc795098d01a61f184a7239e1cba010c685192a026c010803b8a0a3aba01bc14f029604a424d402180d200843028bf102de038464a81650c0a01a40b781dd02ba031c067869b06a22fc401080e1006e3aac1328fb9051e0a3474e8d6d059200ea0b7c021225600dc75581bf1bce070c75984a908ca240c5ad415d80d200843028bf103a6038464a815d02cb42a46a68d7f003205ac0b28de682bb2fc4302802100d2074c0708c9501fe1a6c1a880371d5610fc032828f1f723984143828d02b9038608186f320c501a601081ab1afe038403440c986a2325407f809317e205bc1b283671d4e3a7406482a11d3247bc2a88d6d0a760a0a0b7c0550c0a42ac2178e6104ea37ac143815d9d3a35b48228e9881c344ac0104037804244ac0108465192a00dc0348d7f1e0242a41db82aa80d301a464a4037804218145f880371afe01a60b5814c806f0aac0d5842f1f7206fc4f0816e804334b401081bd1c6e057437e8de700d23aa464a816f02d635fc24c811d03823a9c01b80e10e1a018407d814f0336073c06488b91d31057603485f682ab181404640218dfa379c0108eb102de05b464a908d1afd00860348ea9006e1bf46f380611a5a03ec3028bf1009e32540b58d7f17ea3a9c0aa81dd184a066c27d85071c6e19c4759811d004105560348ea90dfa379c0278c9502d635fc24c805903b20552010c4410042032475685ad1d3100de0348ea90c0a023464a80370135053637e8de6806f18140348ea9011a325401b812f80ee05d201bc60509f63acc220812f1d6a01a4754808d192a017c74e8d2d01f60244232803712060a1475b82a3036a1c5435e86a904ca3984207853b180100de01b80fb080d04be30280691d52023464a811787ee05d204dceb102de05c40b38d7e811303ec23580a880d3181403483eb01163252034cd2d082e0e1c2328685022e01a45fa809a80d31c3464a841700d2099404486cb0f0a3f7a034cbf51d4e1c3464a805f01f6024430280690336209c36082d705361ebc0db81b30a4901a65fa8ea70e1a325402f841701f602443028fdf0efe0b5c14d87af00d206dc0d98eb31bce43ac71b409b9d4e026c04e809f1c2638dc74c8433061e223a08bc685192a34b474e812f0ebe1a1464a8e9d1a5a045c097c4170d8a1dd43c187e10ede09a475b8e990b62479475641179d3a325402f84170086024483f90950e5a19d435c8d6d047e04bc6bf8057022e0534755816700be379c0ae86cd0cde3ada0aec15d16b505366bf836d087e0f045fe8765072a18cc245850f029a059c29681a71bce1ef471b81b10d9a156208bcd7f00be00bc08b8123024a379c71b81b10d9a3adc1118eab06da10fc1e08bfd0eca0e5431985110ab214b43de412f97e205ac6f387171d5604b486e802f025e159c1e6471786da0e5429186f921b91c3622184411d6e1c3475947138c0a3f2a224c41708911c163428c948df744ac69646858c0a022a096c12d21b906d60da86848def)) (q (ReplayFast.packedGroup 6 0x10446968ea900aa041413a8423033638dc00280ff007d00160d880071afe046475580011d5a001437290670dea1a840c4829b09a23acc0e184fd08c63adc15182a91d3a0a0474c4005836211940038d7f023200047568eab088a019404b802104123acc0e1804f192a240c01c807b0192047435a4001800a14147578089029a0014055802100023aa40078c9504e21ad437182090021003e37d8007000235fc00c8e37033a003c8b5808c8033024400280071afe00841c48de7023213ec75981b900321e3414d8f011d56144c2548e2b01ee03e464a8f531d39006600283891bce13ec75980071afe04640008ea900423abc04483d3087e003610484a90dd61db43f54001800a001c6bf8021001a34b47808eab00fe3abc00780fb033a38dc0278c951206000435a83891bce112c008c4fb1d65003602a8605084a09d41bb800507521b445de800d0a063aba006c605084a015405d83770752122c0038d7f001a325401c819b1e023aac01083df01fe01ec35b904d0152050a006c0550e25001603c8d2d0086001475484251f81001601e819b000a004471b800d1d66001c6bf811b00f234b475880210d92006436c403d808601e469680050092001c30280bb08421094250803c80331b8c3948018808701e46968005009200347598eb1000e35fc3028eab0946010c05d840f084210947578ea90eca1d6c8704043801a3acc7588eab0946001c6bf80111c6e046c010819b00863aa47d78eaf018e2d6a002c00d1d66004471b80791a5a3ac41fe8c95000a048c07e8eaf1d3a108478082891d560f8c023819b0095011e25180071afe008408480bf1d52123404d872480330f446f3400d801a01e46968019016e109c3028bf11f75006600380791a5a003421284a11d5218146bf80111c6e046c20784211d5e006405c819b00423ac436486df0d7609c43824019800e35fc758848d008e0f9c010804900a6325473082710d6e1d74826839713ca0512006c45b00f234b4302800d219602f2006c45b2196006475480071afe004471b811b00f234b475880210c0a02ec0cd86c90db217240cd845b1c6e027c302821504ae3a640068ea708e21fa200cc0791a5a18145f882750a0230f2008c0791a5a027c30280c51d66116c0e380f30022066c40a8195005a006409880bb01722fe4213825508e20ad440589328023033c7578eb100f234b40628eb308b6229c75483e7000e35fc2468047038e181404f80f3004203846f381190d921b64370909d0ec61d848838eab1f82103c1c98011020606a4486410385360c2c12f82531d3103860628eb30256438a062c0791a5a06a406280791a5a0ff40678eaf02463ac40038d7f0206109475484a1091a271a062c0791a5a0ff40678eaf02463ac422080071afe00840cd8103081e10947548047091a0f9c06284690f061d7c3cb8397016a1322062c0cf1d5e3ac403c8d2d03360ff40918103084a3aa41f380071afe011c2079063088205f401080c50186040474e80e1050242e46f38e991cc212940f1811f09060682091cc9501fe0012067c0791a5a06a486940799d62001c6bf8685192a03dc0678e37033a0c9c03c800e819f1a141fe80cf1d6613fc1fe8685019e3acc64a8eb11e023aac1f180f71d5e003c0cd90eb1bce00845f881231d66140440a802f229e4572091c43f08964392070d0eb1aa63f72067cc9501ee00167588ead000e35fc64a8039004200140b78eae80a30fbc0ba4005992a18140028eb1000e35fc01c80211d520fbc03d86b50ec61c94028400f800e35fc054800e818f0f6c044cf011d5500fe0aa8c94801f3abc07d80071afe00fc010800f192a031c75684131cda060c36289030dba0222063c00f1e02240c0ba400f809e3abc0038d7f007e008475488270d8a1b7400783d31d5602ac044c143091600f2007ceaf1d5200840038d7f007e003c2458089007a3aaa055c0071afe02a608c811b0a49003e41386c50dba03ec01f8449001e050a044c43f082e0f4c044407f883a01fa046c0071afe38dc0ce8c9501ee008475482a7064e3abc040c5051d6101fe228826880f33ebc754405186fa3aaa025c0071afe046c0108faf1d52010e3928e450d9100f6302803d011a00f41ba8eaf000e35fc0108c95007203fc7f5843b00863ad41fb91d280873abc01e83751e023ab40218feb08be3acc04b8dd51d6e10ec07890370a92325407f80071afe00e402f80210c0a2fc440081bb1faa3a9c3c1909500f235b4028804b1a59014605582652265012e1d7836705b5010e207841307520154696403d9d523abc01086850366325201dc27121f2191a003c6cf01523aac0038ea900763ac4021802117e2014401781270252049471b8081018e325401e80cf1d5e012c03f86b50dc606d436a40cf818e325402880a91d56001c7548bf10356110c0a08eb6810304a4093802f01523aac0038ea900763ac45f883e707da0202028c0071d5200ec758860500a20fbc0674051800e3aa401d80430c0a2fc40918eb30a02070c27f8eaf037e423464a80e1035634b42218dbf053e3adc14787c702a20d540284123856238dc01d8eb10042181425287ff0dd61ba43cd86bb098a122c067804300421cbc50b8d2c815300ec75880071d520f54054400782ca3abc0038eab00763ac43f28c9507c600ec0b28eaf0fca) (ReplayFast.packedGroup 6 0x48e10180d2823f21ec1c6838f06c626cc09c8aba823b35b4069411ba0b61cac482410980b2089c0a58d9d0a6a3dda067c2c1019d041628b8a6a8207056c0034083837a020a07fc4e1089d03f626d911681f7145427440f780322b8a077c4e30629039e2e480ee81c3147420540d381c2292406c80d31431038651d869302ea0384523862d01ce28c426d84bd20321f5451b8789177e38e451f8c79144d039e06c80e1148e18b430b817514761a4c51b84b720321f5c81a85bd1666289c2e785cb000d038651d80e1126e28c426d8901146e1c3c50140e181b20bfa069c0d3120103660ec8901140625ec51d84df01c2036409b80e701ee385a07cc38b02e903de07c80f7147d03e62de86211f6d03de2de83491786291a073c661147503860cb8a4681b325ec5018a3705c2204409c87310e721cf4380878f202e21d41948a310baa184c51d84df033e05f40c083211425034e51b832f147617fc1708a02819f166471940c98c5a35ac19781fb144a1ab202ec05d0b4d031e0058324818b18ec2cc8a6f0a8502f657d8a48817708d448040b99b2e194c6e040ab871a16fc2ca820310c62cfa054cbbb065a2ce204dcc3d000d0236452849281131aac0ba408383520dca040cb8d02f101fe0fb81a480f7351401a403983f604dc28f403783b2188c85184af0a5600dc03d849d0c16183c309807f010200e46f74081895e1a5435190a312ce00d429e8a8080ff12bc31180370d2a45343f7407b874a052c09381251ff60e940a5802d12720af41314037895e128401b8057059901e62cc825080d318e426640659f12150202ac0551f3e45da02ad1771f6a0e042a24053830215fa025c8cb1975012652d8a9b065a298a023c5571d05010e271834e807f076c0e9833d078e03ca010c4e72125006600c8021007717143108df8803300045728aa1066a2b940108001154200645668bdb195639ac3ea85d10e8e17e2000cad70042222c28b803b00fa2a7460585d100022b9419b889f12523c1c4684001807600842408a03041a145c03e85c50c8231bc57081c904420004180803d86761a5410f403b80322b345ed8021003200ec494862d070e333c1f0403b8c921f7c3aa803b154e29448678a028077008400c8acd15ae136c33086210d362fdc1bd40398efa3fea010c019159a2b6c56a84b30ca21f543c4808300062b0200ccf0f15ae00645728cab123a00ec56a40198d2618b400c861720321f5c0108adb0ade0d5a010c0191582185c1fd8b328033190401085c700321a4c06985a9000d006657280390c82171c3118fb700322b5c78790af0fa61e4c7cd802115aa2ad455386410f56377c7be8aa10ba22b848498006807300e4010c03d15ca0e7c49480211e1e18b432187d31f361f543cf888b0332351456a848f154e00fc56b847d09d6377c3f985d106521364073825902fa0b6201fcae515421eac56b403d8b962f2a01dc7d30f261c2a010c39f15ae198438f862d12523c3c5ff839f12520084572862d15aa19a432287d31f361f543cf8ad709d611f46ef80d909a500e605a8ada80431c7c787862d0d262b5c33089b717c90066571853f00062b6a009c221000900460588294801f17241bc400d865e1ff2003c213000e2a3c56d8309001d001e008800d0402001c8ea8a50800f003400880130402084c16a8019154e0f140034019801a00448dc4013838a280a008c00d042610646f08301001e164c6928901097626d2007c2d509860b9c51f400d85aa2b2c1098557000f0c24737400580223abc00380050381001e0088eaf001a3aa43428c9507de0202002c0111d5e003c3428c9500422fc4002872f1d2634b2002cb5b00023ab42238005001a3aa41b780071afe1a1464a803900421ad435b87570eba0e54200852309d6032c49f400580223abc141800480230004756800d1d521a1464a80210075003e0068ea90d0a325400280011d5a0084229803b1d5d003600283751fd6375481b86fd000a117c7598685192a430475780ff1d6e10ec2a480071afe00e402f80011d5a025c0108de70372003c0068e9d054606ec4048af31d4e19cc2a88d6d16ae2f5c29d805b2225003e3428c9501fe3adc0008ead012e3a641548c1f1109003675b800508be3acc3428c9501fe152402f80011d5a025c00681bb1d4d00360788e64800b1bf47558de7000a12a42538eb309f63ac2002c00500023ab47558371088a003c0008ead1d56379c0028371088a00340038d7f0232019404b80210c0a2fc436a91c91c6e3a9c8398e61008a100c3ba801303be078c74c8e051be20d741af8c2d050e19c2006cde71d56000475680071afe008464a8039001a006400890f28033001c6bf80051bce04640008ead1d560dc42228021120613fc7598209001f27d4372400d992a00146f38eab09523acc00684ff120500360038d7f007200047568eab088a008427f8eaf01fe396403d4005800e35fc6f3811900023ab475584450042181420780051d5e003c75484151a5a3ec4417800d07f23aca008c7690eda1ba435f8b231e11003e6f380051d5e3aac0078d2d007e000475680210a0a01a4758400f9bce001475780011d5a3aac22280071afe00845f88109035238dc0d8800f1d3a1f9464a803901fa02041f184a700f6058435a400f80aa10b47df4005881e000475686050826)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc67e879f02e506be2078733023e22fc01a81fb035733f443c41a98fae1dec2df81a30351058e0ad83510b9209740b18f428353047c30b8b331175056e08f815b01a618b432281a78b2e05d20c8c62d023d056e44e815b032106963ed88788347025c04885bf1aa9068667e8886833f221c3ed889683171e7c3a38093012e05cc0cf87db0315067e3cf874711221f6c0b94191823e0d2446c415b8faa1ccc37f888902b621b46e780d282b7047c049809119fa203c0fd8137006a002c0ad883f034623020c5cbe1112905ce049809702e506263a38093012a0624172887083131d1c3ed87330dfe047c0498091106633f40d181fb00f622420c1c85f03032f84433417390f22f8444140f585c2024404a82c703fe03d20b1cc4f0fd1047e08f88e282c31734276415987a605d20a1cd2904ba0ba41918343010104ee070807c804302b405880b7031a063c12e8075004202ac0708438823f45a44448c2108361a5c30f811f027631e445b84dd11a904ee46c8091012a1c246b78722823f453c42e84dd10cd03a60ff884a81cb038c368883d04e5038e12e85c918f607a44e285b6813f183c2438485015610340748032813b027404f80e301ca12b208dd0df053102ae01885c90a42096c055410d9b16085a055c26f0b6901e6895810d1f9500de0c48174805b02ac0ec8079005a047c3be82b9093900b60ec8161015601e48ad80d3005a1a6430f8d53233a3edc1b081d3006e090a03cc1d902c202ac016915b01a61a6430f811b1aa646747db835b06c200dc1de860b0c26121432a903906420cc42cf847508ae0c3201bc1990ba601e45b791a108ea03c41178036823707640b080ab033200b42e980d30d320d845e1811b00f215bc8a2813b006f08cc3ce90f5006e2f1a09dc57d045e03c48a8411b8156456c0b08361023e07640cc802d0ba6034c34c83bd0c16183c2428aff0caa441408d81430426443c11991670b75046e1ad817303b60d842cf803f221e13dc2c080f122ce046a08fd15b0d3209fa055c1d90dfa456c069802d0d32056431d80790caa0e9c2c180ab02c604ec08f84b911b5058e01680d322b6056434c80790c7619542c180ab029e05d40698181005902ae1d3814f123a05d46488163015612c46d489bb128502ae4a080ab129d058e1b5891d10f6080c5a780ab128105660ac91452342354a0acc14f22b6034c016815906b2215c0b18183030303ac0c0418395661c3c5a8418180ee12e4626416390ae0d6448e8175128a2544170838b096235220acc16122b6034c016818322d605d40b183bb1c5a08b41108565193617741b0815882c745ac8ad80d302ea08840c08163045d060e0b0915b01a600b40c1804f1c5a08b40ba8189077617741b081f8830705d407581ae82db08dc8b2414382c20d6c0b981db0bdd049e8b387030525049630f86390b19042672e8fa30f3903b60ff8203151d016628c8d20805b034c5ad812515aa042402c802d0d3218ec32a859903b20b2c0764119844a30e2076c213040603ac61c80ed12b5042601686990c7619542cc8ba080b300b408481d900b2052c31d861f0a3a3dda084c1d9005a1a6431d86550b321fb4846822716b60464084812580ee256a08cc1d9029e00b434c863b0caa2b5430e8599040625644e58b9b1022198426f873b136e19aa084cc8d190a0f541f38c871f5a322a076c13913990116118881b057e0c7a01bc5390b3d00b65ad8ba3005a247431a822101da049c02280370af240dc0c14037805a2e8c31a891d044203b4093804516b600dc0c0908d22d60682022c3290afa08c440d895d063e011201bc02d123a0764076880f0e6e1edc5d186350442049c5ad858f070e14bc4ac81e702c2013c5ad8109006e30ec1f18d82806f0ca4113814f00b200dc0a5895d024a0cd434189248213187c6c48ed9029e19341cf810881db076401688f3026e247409f894b0c3e12845e384971f6d011619a8924805b2d6c5d181d900ee067c11080eb026e2d6c0b0835b034a08c440d822d0d8608bc381816f063e00b40ef80dd01da03c40c890dd0bd246bc5e1816d19c631a40a185ed191a31f41da8119012a099c02286a7049905b609b8b5b02da242c61f86d718a631541338c67061e062c52c41a5994205b437e8c568343361c6c483e71b01067e56a8b5b00ee2e8c2c7822105c20924101819f0d3215bc5d0419f85c22d6c2c78077044209240ff8a888333013c84684a0832f138410185bf07220bc20cac51d0ac63f042d94189877240dc1f941739c2605ca0c1d1a108a90596258817482c305840b2418196b215341f783e31d7905be1e683cf00621b4a0b2c6990cb2182c0ec816502de16a419c83bc82df1a6432c860b02ca126c7e885d503b201640a5802d0432174c2a7861f211a08b40698d6d22660d9c29b8a950aaa0bd20b2c54f172607640b2854f1746275c271870f12c905962a78ae082c31a642a780d3044200140aec2bf0e060da20aacc6919f212a4671415386fe3faa0a8c15f122d05360ae8964828b1a4c27a868a828737f40b58cb682830adc2dc41318482034a095cdc7198504a60af8c60824f0b8483e880e8107020c0d489ae818b18b480587d719fa102432240298a2a166419e82c10a860314014905a818f143c59f82030b12207201ec337007a031a07dc2c101f5) (ReplayFast.packedGroup 6 0xfe02085db0f4e00fa020c0130082021407f9199001e1a546028c3d0426011a07fc04100261672042c3050083004c34a802d0c7217d4020833b1c2611642be8689116a2e34329800d0216084c09840418082178c2fa8639005a004c34a82471b9622d45c687a90216021432981310bc617d42f084fd04260bec37c85c9023623fc175812518610216009855280831c9c009835b0aa5004e310869518b1003e00781ef00260102021c66122950106020800f0c421a5401a80430b8a145c5408383073a07b43478aa48087010486a84588083003c2e281d302d2003c009803503b2119c0ed863d0c1219043ce90730d860c140c980050c820c142c585a300ca394c7058d431992052c6cd816b033a31b406940138a56003e02081cf0082190434a800f229e021418281fc801f093c0218641060a01040ea85c90d2a0da41678013052e003c079404380821a5419d81d51da220ac19f800f81be30f45c686010c061a1c22d800e80831a5409082ad0692048434a80410b521d4c09080410d2a16a41a4811f0c8246644e9801900862e3a020c3490d2a0484020811f0c82466407f85690ea5004e1ae836120aa004c45a40ff817e07ec58780ff1bd904861a480cb151e00641708ba10c56034a020c04111dd040e3d882d10205047e8c6811f0b92048208fc11f067646341e48384823f1a5431e8636820713d43e640ff994a13e207ac3cb0b4618f42ef40e98c82329407b40e79b62311c1fb8db681b30cbc85640d18b3218ec57540cd87c605d2062d09b009e1512000c001080901ae279806a81870e4410185bf032e17ec2fe8531181203fa05bc6c3024d02ce1c683a0815f194c3554095975e05d456b809512be0b84057802d01b212bc2658077173a2e2c0af813d1b86324a057c95f15ae380c2658b9d0e1e2e2a04ac0af012a2e2a057c0af17522ebc3488c7905b902be56b8175012a2e2c1c7895f097e048c32d40a7899600b204bc6af165d02562658baf01273f3c01682fe811f04fc40f405d95ae2a348dc8ba8808316a43a0400d86760034637805c802b0f540ba40138d2a18f40ae86390dfa023c34a863d03b2057431c8015176e01044b3801302be28144be829d0f4a05d200ac69518f20da400a83390222182416b8f9f051502460fd8a14811f46642ce8f2080eb001411080d28083004c51c400d86761a5410d825d0f863d0c0568323038e2e32004c479055d0006069800111ce047c0ad800d0faa21bc46e851d00121fdc3a88c1701a21744605886c8003056c08f800d0faa21bc46e800918de000407a886c80132264444809502b63e4c3a4900b023e1d1400687d50c5a191439f82f90476030c00480cd0082337c69086e68083025408f815b1f261d24062800d0faa18b432287450e7e0be411d8850801b02440fd80e9011e09cc03a8481012e02cc08f8641008202fc05881910c8a4064257817f02b60d4405582c504ba058c2e882b7069a184403e867d001a230a020c15b06a202bc020408f8e8e056c049808f0f5a21c2047c09103f6025c07480b30e8e1ccc08f808f0fb622443168f97101e19142578137144a067c00180b5013e1272048c1730e66040c0d5809101d21724059811f0c5a3e5c67e8645095e160c05380b5110e145c80d840c814f03a42e4879f02b60d4404780e7206a027c24d80ab01c6362c1bb80a6812302440b980e90e66056c1a8811f011e0c9405a81a0812305cc074825d02b60d4408f86410122025405b83071a6505ce3a3873302b6024c3d6818282071e7c245873319fa05ca04bc48b01d2056c1a88097020601040c54097812e024c3cf8be10ef606cc0d188ae8207122c07480af031503a6059811f020603a40c48181035e06e451281a881d3040c0d2885f01d221e20d2c11f03f6069451280b30353231c0ba41a58302040e08181a510da222410288d8834b040c3908091012a062413d85c111b1040e390811f0a2e01ec0fd810283131ccc0d8418399fa21c2081c15b012202540da886c81cf0974049809703ea21dc43f888309ba3d2a059c8890e8e1f6c44c80b301ce047c3eb87210c2e024404a8103006a2364384885d0b7e2ccc43341038e661eea059c0e70306040c059839f042502ce0c1873302b6040c0fd82f3026e0bb42fe80e70e42024404a80b30312219c7d4884e83131e7c3908093012e024404a84d70cd2137c13d882c8167127c243860f09422bd42e3862302b60d4404786710166228c13081eb04b102ce31188290165040e17080e702b6047c0c1873306a2190417781370205039e0ad81830fbe1d54399818903f60d4c30982df0c220bbc0738d8e83131ccc67e41838e8e023c0d48183031222a40d28891037600f445f41bb823e06240d48003115106260d4879f023e024c04b8be1031206ec00188d28377025c049879f17c222ba0c4c09701261e7c5f08183115e002c28b808f007a06220dcc1fb0e42056c0488095036b09dc16380d2835f1c840ad8091012a217c13b82c710950606390815b012223640c0885f106a212a0c0c8d90e42056c048809503021c2441a88428303025c049879f0301060e3cf8093012e060c390815b012202540d788791f7a212a0d7c09701261e7c5f088d4835306a40d741b199fa216a0d7c09701261e7c0d78be1081e06cc0fd81b08367047c01a88d28363)) (q (ReplayFast.packedGroup 6 0x194c8b38130810b1a5c05f80d70126021431c8145007e3fd2042d12b09961a5c2b780ad06220e9c28281750c721a5c0a28085078e17940798727067a0d0417f809b0d5502160ba859f0ac2028a040c081010902ae04084f0813f020481c409d810217ca04dc0810cf1025e0408c3c812b02042d5408f8102453a03dc0811bf101e60408fb680ef020444d407181020a3a037c08103d900ee17f8fd6803327941814003800604d401d40038032000c5128175059a0e1c00d806f0c4e145c03d8a25091e031459440198006289428b807b02ea0b341c3801b00de00645cb406f897a3074654405d8cc2006a007c31d02e9000e0ba806f0b2201c4007806f000600640ba85910c2e3c3432487d50fae01745b985bf1666006a02ec7330aea25246158ac2801f05d40378591001e0174038d0af0fbe1d544108070801f0204320800f0d26026a02ec08100de000c007807102ea164405a861700363c3432487d50fa61f5c39e805d00ee172461e80ab013a181c04f8b33093e45fc072897080bb04dc786800f02ea01bc2c886490faa1f5c316801b0cc2000c3208307016a01dc03c860700ba37b416f883115b101de00d86610c2e2bb46f68b3315b210a453e407182ea01bc2c8800f003601c459484bd183a1302038c06f02ea1644007800300ee24b4316807080ef020403780b500ee000c320800f060e051c0ba8591187a02ac496807901c60394780847e80f302042e48c3d0d26027404f8149028e0384055817505d6185431f808f093620a403c8aaf1e0215c203cc5c902ea0654355909b00f1023e04083c30d663d342ad85b280ef02040ba800f00de006c04780b5000601dc2e48c3d013a027c283849c80ef1644316892d0c861f54399800318ea01dc26e8661020d023e040862d0b221a4c61e892d000601c63218c750faa1ecc3998077071a01c203bcaa31a42297a038c1570a6501be0078b31010218b40ba80c70d26270c80c87d70036185c6fc914f0b7a2ccc5bd404389d6006a01ac4db0035003e1a481751386010c01a8349001e076403740438102010c2de8fb680870d2465587d50fa61e4c00d8617008607644e5870b11e901be4ea818512c500d61a48ada8037006c01a406782ea01dc17f80eb18b9006e0ec801a806b2cbc01a8ad680bb09742e4831f069a313c16187e8806b00d4197895f05c208745ce40399632034a01ac09500ce01745d68b2f01a600d404b803901922b5a01ccbaf02ea00642cb803915ad00d65d6801b001600d456b81fb034e4752033cbad01a62ea400181e123662b5a02ecbad0692123c5d44057871e05d200dc95f02ea006c5d689d1030e2b5a00dc9d100ce01bc00d86b10ba9006e04a805d00de059c047806703322b5c339801b0fda034c03b8c8d135e080c0a9915102aa2e6a00dc01b0d2e019c038820b00ae0c4a047c4b9173901c634b806712360254339820a80df034c0a78ad70272017403b806f097e2e2a037c0eb1899017602e807701a5017604080670996053c56b808f00de193c32984af02f61bb439982ef05be03ac4d7850507460172037c9af0a0a01bc620804f1fa601c4286406f80de3ba46018802817f02047d1408f827204f44e0406780ce023c5d680b51751023e0338bad15ae023c05f81fb0a35023e56b89d1011e24a4512839f03f62aac5c5408f85c200e40478b8a80cf00b425781750996032c4c9891d158e2b44033887502be1e444ff86f116c5032e5ce895f019600b426589830e1d032e01684cb02ea12bc4e0894d00ce057c408873914561bbc5b140c7976a2c5c31680c58c8a03643ef40818102188430f85d881670f9c0ba40b187d605d2057c0f701da034a04cc3df02e9024617d8fea8103187c1824069865a42f201cd1d500722caa02ecc9914d2039a01dc1fb01d1007e04c80ad0162050c0c7818d0101006600f801900761a4c61e800f0ada15bc3208307062d00ee3498c3d001e15b42b78641060e05340e5815117b9006600c806900760172034c1750b2200ec5d440198cc200ec03484db012200640018c770e3636d45444091807601a4316809100322f6462440918ea62f92034cb8f0006006455e8db5150d019607e8dbd1709007e31c80f70c023274032801f17f61a4c3008c3d00d2019400f86391192189465280911372138426d820514e9024680c87d50f121f5c63b80910f9219845bb8a2302e9024680c87d50f1202442948a448123081420f869d14e629d429384770cc23222034c065023601945fd801e80cb18e403480c70b8a18f434986090b4610ac34f8065127215bc86c4069818e18e4349863d0c1218044b380690dfa171448c80c5060a04240e6401f8c722e5400f86390c7a28bc04891d501ed007e31c863d003e2edc5c38acf172202bc519401f8d2618e446486250c0203fc08f90190fae007c5c48b6d02422cca00fc625023e40643ea80ff0d2618f43008c3d019629c42c8801f0852357405982d2803f007c542411f8d26180408f8c3d14fe032c10388c4823f03fc349860113722e24330811f08de048661e8a70823f18f431c8b7481ff000c3a9800f00062b245948ca511c22c1407f830282372fb401a40ff8c1218345fc86811815031e06386391765031e31c8a470c7218f45db8b87015f0aec33280c6810b07cc1154047815e028a020c53b0239) (ReplayFast.packedGroup 6 0x1c09384dd003e02b407080c50092027431784eb11da408417181fb1ba1007e05a84dd024e000c00380f700d207ec47680d8800700ac01c803500ba02d401080d90042041c0018619007a007c26e801a8043019407b80af00e2008422e805c8043008401580390196056c010803901ca0b8c01580cb165a000c068820502420bb4398873d0bad01c601080b480d341043988f9b05c60cb458c80a30c5e010c8104065815e0194034805d01ae006c26a80e680d301940158039015101960158039001a02d202ec0c9005700fc01580ae807b038c01cc01b03b203dc0a981270cc2053470b400b824a001a004c4b5089a1c2a003c00900161a34003400b801203dc003869b029a025430d803d0006076409380bf0122006c0aa8cf68013001c01f80c90cbe076407b803d0109001e07b80070016049c01e811b181a02d4006802b007d001e07b80070016035c04a803d001201744d140098016046c04a8127007a002201ac00d000d007e32f80688023171c008400b80f6025400580e901ee0b8400f80e30072024200fc0e3001603a405a80f7007a18740ab80d909c20192005c0b50cc603dc01e803f012a038c01a800b00060cac00f400b81c600fc00580910cc6187403e40658cc642f201ec03d0212006c01e8065091e041a032c03d0286003405a809501ee00f40a180a9020e01e4573824b00e2139201ec03d0206010401e8103011e0324006815b01ae02d4001809500ae03dc099816501cd014e2de80110169011e7ac826b0bcd00f633485bd0a2e00f404a80e708ee006c0238545011e032427580650ba219dc3fb879f09a60ff421b843100a6021a032c0e70036023c06484eb0a2e19a42de85b307fa019404a80e70036023c06484eb0c5e1e8c3fd90210f421e2c33480a521420482052c5bd029a02a405a801101f9011e04a80e7003619a41c3816520461e1c807804707fa31ac04bc08f0191011e33480e7070e02540b290230f0e3e6c00d85bd100e174433b804680a70044036403d8016025401e80d7016a03dc029801a811f00fc349808e807f036400d84dd01ee187401f866302863f8c04b809101ee00fc7ce80d2807f025c05a80d9007e01ec0a582d5012203dc06980d70c3a07fc13e80a501822fa20a5c03f01fd050e08480978d26025a09ec5cf1841047e08f8143028e330a08fc14b199104360868cbd01323c92086c159016232fa042c12701fa385a006c0f7001a0212063c135197d02de7948cc3028a3cd2052c0a505aa03fc5e7827c810b038c06480d70e6a048203dc0210b8a004203cc0d700a60252038c13d0241004603c80e301ee0044023832f05c200e2023c07b0191009e26e80d8804b187407b4021801a0764003401f81ee047c679401181220036008802504ca066c2e48c6f008e097400f9199016e167482a89a7001a0c040028edf1a860a940f290bf1f9a3322008c1d9004e06340c78021010a025c2e487071dc64204008402183b201c4013802504ba0c7c7138613021a0082038cbf9004e006c0be81d902c21e843fc85c900e23d0c1fe85d117c239040634161a01603dc16f802703b233a4010c5c90e0e00841394027804e0974191402783b2075c0e887071b76313c3088319004e2f7a008c01102f1057609780d282b719cc05a80a902af038c0d680f6815f0c1405741558cc23f8a0a9c5bd00f1054662081451b2505360ec814d044902be05785a5042611b4741414d83b2029c079414b81323d220a4c4cd0736195a0a3c3dd02e905161ec817482870f940ba41418b1e05d209fc59502e904ee1f4817482730f5c0ba413787e205d209ac3f502e904061dd817480030404000413188f605d2000c443000100f6422803c824f035c26f801a824b05d41cf82f7060a199a091cc39047a35c2001c0031765048600189668153000c05440498006012208fc0031da5046e00188ce8213000c2af4107800616ba081c003127503fe0018aca81fb000c3ec40f3800607c2074c003149d039e0018ba481cb000c57840e380062ce2070c00314f503660018b7e81af000c4ec40d18006298a065c003167903260018bba818f000c5cc40c58006296a05ac003163502b60018a8a8147000c51c409d8006294a04ac003172902460018a96810b0c6c1a54081952a0b1c59a407f827201fa03ec7bf0cd61fc43a8874b166d01c60c7825d027601f42db80110a3a4422035c61d0e85011e00f82728083173c03c40299e5a3c9c2688e488027024c27d809309961a5c0238013002f023c1d3401380261a5c04984cb0c7200a40408047009e005c57582ff05aa0102014c093099600a406840478126348c023817500d6194c33780eb0d5501ae31c84ef1fc20d6c57540478a0a024a00bc093002e426c282804716d60f1c6018161002e011c5b583c70121011e00b869700e218e4265809d02ea15bc02383a700b60eb42e784348057173c03d401780d604440358141002e00b416d401780d6005c2798084802f05d426581410146005c015826d1fd602541d48475008d025604a82da8147050431c80f302064322042c63917ea13ba035c639010a0a44051806b07fe021431c8291014601ac31484ee80d713d403540a3812603ac0ba80850522006c31c850509f6075c2778d23206216c40518fe10cde15742b984d11e7e33041ef8f328147))) (q (q (ReplayFast.packedGroup 6 0xc406f8feb0216044c00880370042004600880dd0226042c2e1801310d614ec088822f003e0472009c11300a6037c06d84f700d10046089810b0b86044406e803d007221ac03d806f00ee034c00980110e21004e11c81f9019a2f8a005c05d00ae0192004c0090015000e00980028103002404040678012019a031c00900c5021617e8002810700242f5407f801202f203ec009010501ee00180090d6101e6004811480e700242f8407180122c92036c009189d01ae0048bc080d31a94001406580121de2011c0090045017600488b280b73f3c00140598012450202ac0090e0d014e049800280a33084001404980124312023c65d0005010634b8002807f192c001403d8c76000a01dc009068d00e62cc8002806b002416a402b8cb2000a013c53b20dd00960128f45006a009c0158579198500ae01380251e8a014481b8f28804f000c0128f4500563f5c24a80d3004e03ac6618051019a3ca479a83750ad60014095805b027a0eaa01acf35019a0054661804f1e510096016802b004900b62658002805703ac0ae8cc2804f002405d8926804b000c0048697004e3be416a80bf0049009e00480d3017603ac6618dab005a091411f80f11e9239fc0158026805b330c6d58245047e3d2473f802b0bba4484044402b827a000a012c0030d2e15bc1d38024804f22b42ee80b68043002401d8002803f002417f401982022e9a008c17103f10026010800300321a642b780030022002401684af003e0b8455b80f900ae2dea008c00300220764112801901a6002401389d3018614244de40278006034c01381d911f204bc00882250032053c01686530b9a151c628814101f6275a00cc00303b2034c004802d095e00441128019004200ac4c481ff011a11dc4e6402b8006002401684af15890086001801103b20894069802d001212bc4e38953102204bc39c86ef0055006600181d900220894069802d001212bc01082f30e721bbc00c8953025e00ae0bb815f170900660018387002207640138019044a053c069802d0ca603e4015812f0162051409b89471b6e37142e584ed00a900ae001802d002207640138019044a00840a78653006a00ac6288f9f058204e41e68c468043000c1c3801901a600b40138653001200440fd81ff234e2a1c07c8a788033034c00480ed0032084c00881d9029e0084112813b026e30e48b58d7a8043000c0138213002207640a7802d0ca605346be40198006009c109801103b2053c01686530012006401c804f10d600846be887b00b223aa010c02b002207640a780d3044a008412282291ae500e600881d9029e08946bb402b802207640a781188033000c0ec8009005a12bc00c8ac50141006600480110031009e0ec8011044a034c01581d90022053c013803f007a11dc0ec8011029e00ac0048039188201046c98151020203bc47b4041a06e46846c880b11b2d00fe0088953002200ac0ec814f004f00e4013403d81a600440ec814f0056053401c8c41025e256a01cc04f22d6022c7e98d911b2e037c00e815922a6364a015c00301a62d740ec8011029e089401c8961025e3104027916b00e6364401581591b2500e6001803900220764112814f01a62d74004820300ae35d48378d90807300440ec8225029e034c01c89528057000c40281d9005a12bc008802a807303ac013402b829e02e2013c12f188100962558f2880130094008891d029a07640a78009009e3ff486e80d3025e2c0461b4009800600440a68013123a009c4fe89fb140e002400d4027800600b40158653002207640a7814d123a04bc0138dad188a01cc8b58da3028e369a013c003123a04bc016802b0ca6193c00881d9029e053401a8c51027204ec6238c4b2342027c09680cf004d00d6001865300e645ac01a8db7027636c201ac13902b23712015c01103b2053c0a6891d0056364401a812f188201cc8b58d9302b2365a01ac025002227da015c003002207640a7814d123a009402783a718822d740978a01206e27f40808d92804f0094008813f025e2afc5698ac901f204a2012c003123a010434c8c7915b629440698003005a04bc09f8555042603ac6478653190500860b68122800f047c81b8006803f456c0014007997e047c0038f3a8023029c001400b994e002c2b582b304523a2c4358088801b000c653800b04521c0c15980310c76122403b400b997639dc11f8ef0800f045c79a40038072048400380030016145c10780970ce600341848fd301d20d1c069812f1975002e01e801b001616f408480110192000c00380f5020900460018007001604241cf8091059a07ec28b80f70cd216f433080e7008e014c06b80110cee17442d983fd18d61e8480580f305e500463fb86ff00fe0482005c00b004e03dc00580e7007e004427580c8802311f4330861d00d63e6c01f8c27002219dc064401187fa0354001400b8122007c0088003000e008438e80250016160c082402581ee187400380e708fa049c001839f0b9600e42bb80ff021e0b540fd813104f201b4125843707fa46fc61180c88017000c2e584910b46002a010c6610022049c1d880f6803f007c01080b50192049c0018007007e03dc47681fb20821cc407381210e7a19fa010c01f019200fc07b80b50cc20b8c00180071c0e2c1c3f8401f803e02d407380250cf5007e33980390006) (ReplayFast.packedGroup 4 0x2c47008ef300523cc40db807d13520002005c003001601b465d80b11e29002e008802d00823fac1e7802f010a052417d856b001a166c6b640098a0a0042002c0110a0a000c01d80d3002200b40128005000e009c0058085001201ac011815f00cd002e001803b206e002c65f80631975002e001803b025e02640118f16800f004401680410292001a002c025002200b4020810d000a05241e7816f01e201242a84005802200940868003007600b401f80ab01360f3407880850ad60124002804b0016008c0978cbc8023004427f802b006a00c400980150032040404080d2803300ac0414015802a3bea009c02b002200d401891a10026020c77a4013802200c48d08f3900860062008c03101a600940158021002641cc1088f9f0f3a01340088032802700ac01a80131df6214c041808102de00da009c02502e202cc01c8f25228a004a01cc025009e0082015c0310082014c023401980320104023802b007a014c01a4019803200c601e8041005500560b88015019a009477987e5195d006602d8bb9008e01d401c80f100b608b4018805722a6006477a40578d8608c402d807f0cda014e2b7859e807308bc03a403782023cda010c037004240dc0638f36806f00dc0598135197900de79580b1198900860b880991989004e020850a8023)) (q (ReplayFast.packedGroup 2 0x15402880d3002200b40208009004a022478084fb0036002c19480011fd60f3c00e8085029215ac17d866f1ada01646f589a900e601c4006812f01623ffc4a4400d802200b40018cbd198e13ac007400181123c0401280f108c201240068cbd18ba32bc6608ccb00c206dc2088000801b004427d802500be) (ReplayFast.packedGroup 1 0x1f0dfa03ac008802d0082034c00280510002000c0a48007008a01e42a8400380a2004401680410a6e005a000c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28471 : (runProg 6 (evenMask 217) (s28471,get4 s28471 0) p28471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h112 h117 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨Z1893,(R Z6546 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z7249 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z166,(R (R Z4280 u90 90) u107 107),Z166,Z166⟩,⟨Z1105,(R Z5269 u109 109),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6795,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3255,(R Z7527 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5541,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u112 (R u80 Z2490 80) 112),Z6885,(R u112 (R u80 Z2490 80) 112),(R u112 (R u80 Z2490 80) 112)⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩,⟨⟨Z609,Z4926,Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5751 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7099,Z2665,Z2665⟩,⟨Z3690,Z7827,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4020 u76 76) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z926 27),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1954,Z6675,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7275,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4480 u100 100) u107 107),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2188 u110 110),Z6814,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3319,Z7582,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R Z4813 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,(R Z7739 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4976 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1756,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1756,Z1756⟩,⟨(R (R Z2716 u84 84) u100 100),Z7141,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4112 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5181 u84 84),Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z6738 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7333 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z298,(R (R Z4579 u56 56) u120 120),Z298,Z298⟩,⟨(R u71 Z1174 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,(R Z6842 u28 28),Z2258,Z2258⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨Z461,(R Z4849 u76 76),Z461,Z461⟩,⟨Z1594,(R (R Z5654 u100 100) u107 107),Z1594,Z1594⟩,⟨Z2608,(R Z6997 u28 28),Z2608,Z2608⟩,⟨Z3575,(R Z7755 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5013 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨(R u62 Z2790 62),Z7163,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4216,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5244 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2022 71),Z6756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4722 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 Z2365 62),Z6864,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3420,Z7654,Z3420,Z3420⟩⟩,⟨⟨Z515,(R (R (R Z4891 u56 56) u76 76) u120 120),Z515,Z515⟩,⟨(R u80 Z1649 80),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2644,Z7041,Z2644,Z2644⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5061 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z6210,Z1826,Z1826⟩,⟨(R u117 Z2865 117),Z7209,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3980 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R Z5102 u84 84),Z885,Z885⟩,⟨(R u117 Z1900 117),Z6578,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2955 121),(R Z7253 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1114,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1114,Z1114⟩,⟨(R (R Z2131 u107 107) u109 109),Z6800,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3259 u125 125),Z7539,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4772 u76 76) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5550,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u80 Z2500 80) 112),Z6890,(R u112 (R u80 Z2500 80) 112),(R u112 (R u80 Z2500 80) 112)⟩,⟨Z3498,Z7713,Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R Z4934 u56 56) u120 120),Z621,Z621⟩,⟨Z1717,(R Z5762 u109 109),Z1717,Z1717⟩,⟨Z2670,Z7103,Z2670,Z2670⟩,⟨Z3708,Z7837,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5147 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1962,(R Z6721 u28 28),Z1962,Z1962⟩,⟨(R u57 Z3020 57),Z7280,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z269,Z4515,Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5351 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4826 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z5614 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,⟨Z3545,(R Z7743 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z680 80),(R Z4991 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1760 u100 100),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2748 117),Z7148,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4144 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),Z6742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7354 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4598 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z5376 u90 90),Z1203,Z1203⟩,⟨(R Z2268 u48 48),(R Z6846 u28 28),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨Z484,(R Z4858 u76 76),Z484,Z484⟩,⟨(R Z1602 u91 91),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2613,Z7010,Z2613,Z2613⟩,⟨Z3593,(R Z7761 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6010,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7174,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R Z2052 u48 48),Z6760,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u62 Z3191 62),Z7499,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4733 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5511,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,Z6869,Z2412,Z2412⟩,⟨Z3427,Z7673,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4904 u84 84),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1654 u94 94),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2648,Z7047,Z2648,Z2648⟩,⟨Z3647,Z7808,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R Z5067 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z6359,Z1830,Z1830⟩,⟨(R Z2876 u120 120),Z7220,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3996 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5107 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z6622,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7261,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4383,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5301,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2159,Z6806,Z2159,Z2159⟩,⟨(R u126 Z3291 126),Z7548,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1464,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1464,Z1464⟩,⟨(R u57 Z2521 57),Z6894,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z7723,Z3506,Z3506⟩⟩,⟨⟨Z646,(R Z4942 u90 90),Z646,Z646⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨Z2680,(R Z7129 u28 28),Z2680,Z2680⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1971 u110 110),Z6726,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7310 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z290,(R Z4524 u109 109),Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z6831,Z2244,Z2244⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R Z4837 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1563,(R (R Z5640 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2585,Z6965,Z2585,Z2585⟩,⟨Z3563,(R Z7747 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),(R (R Z5854 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2761 117),Z7153,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4167 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2007 71),Z6746,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R Z7359 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1222,Z1222⟩,⟨Z2310,Z6852,Z2310,Z2310⟩,⟨Z3385,Z7620,Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4863 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R Z5667 u100 100),Z1606,Z1606⟩,⟨Z2629,Z7019,Z2629,Z2629⟩,⟨Z3615,Z7774,Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R Z1817 u107 107),(R Z6130 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z7181,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨Z156,(R Z4259 u90 90),Z156,Z156⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨(R u112 Z2058 112),(R Z6769 u28 28),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7515,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4741 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),Z5519,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2427,Z6874,Z2427,Z2427⟩,⟨Z3439,(R Z7688 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z561,(R Z4910 u84 84),Z561,Z561⟩,⟨(R u1 Z1672 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z7082,Z2656,Z2656⟩,⟨Z3661,Z7813,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R Z5072 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z6410 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1940,Z6654,Z1940,Z1940⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7268,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5311 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6810,Z2177,Z2177⟩,⟨(R u126 Z3303 126),(R Z7568 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4793 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z5580,Z1484,Z1484⟩,⟨(R u121 Z2541 121),Z6898,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7735 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1743,Z5788,Z1743,Z1743⟩,⟨Z2694,(R Z7133 u28 28),Z2694,Z2694⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z5163 u84 84) u107 107),Z976,Z976⟩,⟨(R Z1976 u110 110),Z6734,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3045 121),Z7325,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z294,(R Z4554 u107 107),Z294,Z294⟩,⟨(R u71 Z1167 71),(R (R Z5362 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,Z6837,Z2251,Z2251⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩,⟨⟨Z452,(R (R (R Z4841 u76 76) u100 100) u109 109),Z452,Z452⟩,⟨Z1582,(R (R Z5650 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2599,(R Z6992 u28 28),Z2599,Z2599⟩,⟨Z3569,(R Z7751 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R (R Z5867 u56 56) u120 120),Z1771,Z1771⟩,⟨(R (R u117 Z2770 117) u125 125),Z7158,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5226 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,Z7383,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4683 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R (R Z5396 u90 90) u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2321,Z6859,Z2321,Z2321⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩,⟨⟨(R u27 Z496 27),(R (R Z4870 u76 76) u107 107),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z1637,(R (R Z5674 u100 100) u107 107),Z1637,Z1637⟩,⟨Z2635,Z7025,Z2635,Z2635⟩,⟨Z3627,Z7784,Z3627,Z3627⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R Z5054 u56 56) u120 120),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1822,Z6149,Z1822,Z1822⟩,⟨(R Z2851 u53 53),Z7202,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3861⟩⟩,⟨⟨⟨Z162,(R Z4275 u90 90),Z162,Z162⟩,⟨(R Z1098 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),(R Z7523 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5530 u100 100),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u112 Z2485 112),Z6878,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3447,(R Z7692 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4915 u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1694 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,⟨Z3670,Z7821,Z3670,Z3670⟩⟩,⟨⟨Z859,(R (R Z5077 u84 84) u90 90),Z859,Z859⟩,⟨Z1838,Z6470,Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z7242,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z879,Z879⟩,⟨(R Z1894 u53 53),(R Z6547 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2951 121),(R Z7250 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4283 u90 90) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨(R u57 Z2102 57),(R Z6796 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3256,(R Z7529 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4766 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5543 u109 109),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u112 Z2497 112),Z6887,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩,⟨⟨Z611,Z4927,Z611,Z611⟩,⟨(R u65 Z1703 65),(R Z5755 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7100,Z2666,Z2666⟩,⟨Z3691,Z7828,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z932 27),(R Z5138 u84 84),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1956,Z6702,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7276,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z263,(R (R (R Z4502 u56 56) u100 100) u120 120),Z263,Z263⟩,⟨(R u7 Z1139 7),(R Z5341 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6815,Z2194,Z2194⟩,⟨Z3321,Z7584,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4814 u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5597 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,⟨Z3530,(R Z7740 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z677 u30 30),Z4978,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1757,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1757,Z1757⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7145,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4127 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z5182 u84 84),Z986,Z986⟩,⟨(R u7 Z1987 7),Z6739,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3092 u64 64),Z7337,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4587,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5372 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,(R Z6843 u28 28),Z2262,Z2262⟩,⟨Z3373,Z7608,Z3373,Z3373⟩⟩,⟨⟨Z462,(R Z4853 u76 76),Z462,Z462⟩,⟨Z1595,(R (R Z5655 u100 100) u109 109),Z1595,Z1595⟩,⟨Z2610,(R Z6999 u28 28),Z2610,Z2610⟩,⟨Z3579,(R Z7756 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5015,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1790,(R Z5990 u28 28),Z1790,Z1790⟩,⟨(R u62 Z2792 62),Z7164,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z5245,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7494,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4723 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2367 62),Z6865,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z7660,Z3422,Z3422⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4893 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1650,(R Z5696 u100 100),Z1650,Z1650⟩,⟨Z2645,(R Z7043 u28 28),Z2645,Z2645⟩,⟨Z3642,Z7800,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z6218,Z1827,Z1827⟩,⟨(R u117 Z2866 117),Z7210,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5103 u84 84) u100 100),Z887,Z887⟩,⟨(R u117 Z1903 117),Z6579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2956 121),(R Z7255 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1115,(R Z5283 u107 107),Z1115,Z1115⟩,⟨Z2136,Z6801,Z2136,Z2136⟩,⟨(R Z3260 u125 125),Z7540,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4774 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1447,(R Z5553 u107 107),Z1447,Z1447⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6891 u28 28),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3500,Z7714,Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z4939 u90 90),Z625,Z625⟩,⟨Z1723,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1723,Z1723⟩,⟨Z2674,Z7112,Z2674,Z2674⟩,⟨Z3710,Z7843,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5149 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z6723,Z1963,Z1963⟩,⟨(R u57 Z3021 57),Z7282,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z270,(R Z4518 u107 107),Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z6823,Z2210,Z2210⟩,⟨Z3328,(R Z7590 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R Z4827 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1554 27),Z5616,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,⟨Z3546,(R Z7744 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z689 80),(R Z4992 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1761 u100 100),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2749 117),Z7149,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4151 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5195 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3105,(R Z7355 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z306 7),(R Z4600 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R Z5377 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2280 112),(R Z6847 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3380,Z7616,Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4859 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1603,(R Z5661 u100 100),Z1603,Z1603⟩,⟨Z2619,Z7016,Z2619,Z2619⟩,⟨Z3596,(R Z7763 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R Z5023 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),Z6014,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2815 126),Z7175,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,(R (R Z5249 u100 100) u107 107),Z1080,Z1080⟩,⟨(R Z2053 u56 56),Z6761,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7505,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4734 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5515,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2413,Z6870,Z2413,Z2413⟩,⟨Z3430,Z7674,Z3430,Z3430⟩⟩,⟨⟨Z548,(R (R Z4905 u84 84) u90 90),Z548,Z548⟩,⟨Z1659,(R Z5709 u109 109),Z1659,Z1659⟩,⟨Z2649,Z7048,Z2649,Z2649⟩,⟨Z3649,Z7809,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R Z5068 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6377,Z1831,Z1831⟩,⟨(R u57 Z2938 57),Z7221,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z6634,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z7265,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5302,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2160,Z6807,Z2160,Z2160⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7552,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4789 u76 76) u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1469 u30 30),(R Z5565 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,Z7727,Z3512,Z3512⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4944 u90 90) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1734,(R (R Z5780 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2681,(R Z7130 u28 28),Z2681,Z2681⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4067,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨(R Z1972 u110 110),Z6727,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3032 57),Z7313,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z291,Z4536,Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z6832,Z2245,Z2245⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4838 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1564 27),Z5642,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R Z6972 u28 28),Z2586,Z2586⟩,⟨Z3564,(R Z7748 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),Z5002,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z5860 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R u117 Z2766 117) u125 125),Z7154,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),(R Z5206 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),Z6748,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3117,(R Z7360 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z316 7),(R Z4627 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R (R Z5384 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,Z6856,Z2316,Z2316⟩,⟨Z3386,Z7621,Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5669 u56 56) u100 100) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z7022,Z2630,Z2630⟩,⟨Z3616,Z7776,Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R (R Z5044 u56 56) u120 120),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1819,Z6138,Z1819,Z1819⟩,⟨(R (R Z2848 u53 53) u56 56),Z7182,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3858⟩⟩,⟨⟨⟨Z159,(R Z4260 u90 90),Z159,Z159⟩,⟨Z1092,(R Z5259 u107 107),Z1092,Z1092⟩,⟨(R u112 Z2071 112),Z6770,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4742 u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5523 u100 100) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u112 Z2435 112),Z6875,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4911 u84 84),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1680,Z5716,Z1680,Z1680⟩,⟨Z2658,Z7084,Z2658,Z2658⟩,⟨Z3663,Z7815,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5074 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1835,(R Z6411 u28 28),Z1835,Z1835⟩,⟨(R u57 Z2942 57),Z7234,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4014 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5126 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,Z6666,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7272,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R Z2183 u110 110),Z6811,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7572,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4794 u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5584 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6899,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z7736 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4950 u90 90),Z652,Z652⟩,⟨Z1744,(R (R Z5790 u107 107) u109 109),Z1744,Z1744⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7135 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z977,Z977⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z7326,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R Z4559 u109 109),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5363 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,(R Z6839 u28 28),Z2252,Z2252⟩,⟨Z3355,Z7599,Z3355,Z3355⟩⟩,⟨⟨Z453,(R (R Z4843 u76 76) u100 100),Z453,Z453⟩,⟨Z1583,(R (R Z5651 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2602,(R Z6993 u28 28),Z2602,Z2602⟩,⟨Z3570,(R Z7752 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z5872 u56 56) u120 120),Z1773,Z1773⟩,⟨(R (R u117 Z2771 117) u125 125),Z7159,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),Z5233,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3121,Z7384,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4684 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),Z6860,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,Z7636,Z3413,Z3413⟩⟩,⟨⟨(R u27 Z499 27),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u80 Z1638 80),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2640,Z7027,Z2640,Z2640⟩,⟨Z3632,Z7785,Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R Z5057 u84 84) u90 90),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1823,Z6151,Z1823,Z1823⟩,⟨(R u117 Z2862 117),Z7204,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3862⟩⟩,⟨⟨⟨Z163,(R Z4276 u90 90),Z163,Z163⟩,⟨(R Z1101 u30 30),Z5266,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2091 57),Z6774,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3234 u64 64),(R Z7524 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4749 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5531 u100 100),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6879,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3449,(R Z7693 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2662,Z7090,Z2662,Z2662⟩,⟨Z3672,Z7823,Z3672,Z3672⟩⟩,⟨⟨Z864,(R (R Z5078 u84 84) u90 90),Z864,Z864⟩,⟨Z1844,(R Z6538 u28 28),Z1844,Z1844⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨(R Z1895 u53 53),(R Z6562 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2952 121),(R Z7251 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4284 u90 90) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1109,Z5272,Z1109,Z1109⟩,⟨(R u121 Z2117 121),Z6798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z7532,Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4768 u76 76) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5545,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6888,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3491,Z7707,Z3491,Z3491⟩⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨(R u65 Z1704 65),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z7101,Z2668,Z2668⟩,⟨Z3696,Z7830,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4032 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5142 u84 84),Z940,Z940⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨Z3018,Z7278,Z3018,Z3018⟩⟩,⟨⟨Z267,(R (R (R Z4503 u56 56) u100 100) u120 120),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5344 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6816,Z2196,Z2196⟩,⟨Z3322,Z7586,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5599 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2567,Z6912,Z2567,Z2567⟩,⟨Z3531,(R Z7741 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4988 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1758,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1758,Z1758⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7146,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z5184 u56 56) u84 84) u120 120),Z989,Z989⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7346,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4590 u107 107) u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R (R Z5373 u90 90) u107 107),Z1182,Z1182⟩,⟨(R Z2264 u48 48),(R Z6844 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩,⟨⟨Z464,(R Z4854 u76 76),Z464,Z464⟩,⟨(R Z1600 u91 91),(R Z5657 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2611,Z7003,Z2611,Z2611⟩,⟨Z3589,(R Z7759 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z6002,Z1791,Z1791⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7165,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5246,Z1076,Z1076⟩,⟨Z2030,Z6758,Z2030,Z2030⟩,⟨(R u62 Z3181 62),Z7495,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4724 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 Z2368 62),Z6866,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z7661,Z3424,Z3424⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u80 Z1651 80),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2646,Z7044,Z2646,Z2646⟩,⟨Z3644,Z7801,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z6270,Z1828,Z1828⟩,⟨Z2868,Z7216,Z2868,Z2868⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5105 u84 84),Z897,Z897⟩,⟨(R Z1919 u109 109),Z6602,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4376 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1118,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1118,Z1118⟩,⟨Z2151,Z6802,Z2151,Z2151⟩,⟨(R Z3261 u125 125),Z7546,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4775 u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1459,Z1459⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,⟨Z3501,Z7715,Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R Z4940 u90 90) u100 100),Z628,Z628⟩,⟨Z1724,(R Z5766 u109 109),Z1724,Z1724⟩,⟨Z2675,Z7114,Z2675,Z2675⟩,⟨Z3712,Z7844,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5151 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1966,Z6724,Z1966,Z1966⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7283,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z287,(R Z4520 u107 107),Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R Z5353 u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6825,Z2212,Z2212⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4829 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1557,Z1557⟩,⟨Z2582,(R Z6961 u28 28),Z2582,Z2582⟩,⟨Z3547,(R Z7745 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4994 u100 100) u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1762 u100 100),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2755 117),Z7150,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z5197 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6744,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,(R Z7356 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z309 7),(R Z4604 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6849,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3382,Z7618,Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4860 u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1604 u91 91),(R (R Z5664 u100 100) u109 109),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2620,Z7017,Z2620,Z2620⟩,⟨Z3613,(R Z7764 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6030,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2816 126),(R Z7178 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1082,Z1082⟩,⟨(R (R Z2054 u48 48) u56 56),Z6762,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3201 126),Z7506,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4739 u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5516,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2423 u48 48),Z6871,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3433,Z7675,Z3433,Z3433⟩⟩,⟨⟨Z550,(R Z4907 u84 84),Z550,Z550⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z7055,Z2651,Z2651⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,Z6379,Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5114 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),Z7266,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5304 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2161,(R Z6808 u28 28),Z2161,Z2161⟩,⟨(R u126 Z3294 126),Z7557,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),(R (R Z5574 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z6896,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7733 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z649 u109 109),(R Z4946 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1735,(R (R Z5786 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2682,(R Z7131 u28 28),Z2682,Z2682⟩,Z3725⟩⟩,⟨⟨⟨Z35,Z4068,Z35,Z35⟩,⟨Z973,(R Z5156 u84 84),Z973,Z973⟩,⟨(R Z1974 u110 110),Z6729,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7314,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z292,(R (R Z4542 u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2246,Z6834,Z2246,Z2246⟩,⟨Z3351,(R Z7595 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z436,(R (R Z4839 u76 76) u100 100),Z436,Z436⟩,⟨(R u27 Z1566 27),(R (R Z5644 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,Z6976,Z2589,Z2589⟩,⟨Z3566,(R Z7749 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),(R Z5003 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,(R (R Z5861 u56 56) u120 120),Z1768,Z1768⟩,⟨(R (R u117 Z2767 117) u125 125),Z7155,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z5207 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z6750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3118,Z7364,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2318,Z6857,Z2318,Z2318⟩,⟨Z3388,Z7623,Z3388,Z3388⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4866 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5670 u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7023,Z2632,Z2632⟩,⟨Z3619,Z7782,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z798 80),Z5046,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1820,Z6142,Z1820,Z1820⟩,⟨(R (R Z2849 u53 53) u56 56),Z7183,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨Z160,(R (R Z4268 u90 90) u100 100),Z160,Z160⟩,⟨Z1095,(R Z5260 u109 109),Z1095,Z1095⟩,⟨(R (R Z2079 u100 100) u120 120),Z6771,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3231,Z7520,Z3231,Z3231⟩⟩,⟨⟨Z334,(R Z4745 u76 76),Z334,Z334⟩,⟨(R u27 Z1358 27),(R Z5527 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u112 Z2437 112),Z6876,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4912 u84 84) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1689 65),(R Z5724 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7085 u28 28),Z2659,Z2659⟩,⟨Z3665,Z7817,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5075 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,Z6426,Z1836,Z1836⟩,⟨(R u57 Z2943 57),(R Z7238 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4016 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5128 u84 84) u100 100),Z917,Z917⟩,⟨Z1951,Z6673,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7273,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5327 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u110 110),Z6812,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3317,(R Z7578 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z5585 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6900,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3524,(R Z7737 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z657,Z4966,Z657,Z657⟩,⟨Z1746,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1746,Z1746⟩,⟨(R (R Z2714 u84 84) u120 120),Z7138,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5171 u84 84) u109 109),Z980,Z980⟩,⟨(R u7 Z1981 7),Z6736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),Z7328,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,(R Z4560 u109 109),Z296,Z296⟩,⟨(R u71 Z1171 71),(R (R Z5365 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,⟨Z3357,Z7605,Z3357,Z3357⟩⟩,⟨⟨Z456,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z456,Z456⟩,⟨Z1588,Z5652,Z1588,Z1588⟩,⟨Z2605,(R Z6995 u28 28),Z2605,Z2605⟩,⟨Z3572,(R Z7753 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1777,Z5958,Z1777,Z1777⟩,⟨Z2772,Z7160,Z2772,Z2772⟩,Z3786⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨(R u117 Z1058 117),Z5234,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3123,Z7385,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4699 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6861,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R Z7646 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z500,(R (R Z4875 u76 76) u107 107),Z500,Z500⟩,⟨(R u80 Z1640 80),(R (R Z5681 u100 100) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2642,Z7031,Z2642,Z2642⟩,⟨Z3633,Z7786,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5059 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1824,(R Z6194 u28 28),Z1824,Z1824⟩,⟨(R u117 Z2863 117),(R Z7205 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3863⟩⟩,⟨⟨⟨Z164,(R (R Z4278 u90 90) u107 107),Z164,Z164⟩,⟨(R Z1102 u30 30),Z5267,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),Z6775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3245,(R Z7525 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4751 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5534 u109 109),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u112 Z2488 112),Z6881,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3451,(R Z7695 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4919 u84 84),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5742,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z7093,Z2663,Z2663⟩,⟨Z3677,Z7824,Z3677,Z3677⟩⟩,⟨⟨Z873,(R (R (R Z5079 u84 84) u90 90) u107 107),Z873,Z873⟩,⟨Z1871,(R Z6542 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3978 u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R (R Z5087 u84 84) u90 90),Z884,Z884⟩,⟨(R Z1897 u53 53),Z6577,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),(R Z7252 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4291 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1112,(R (R Z5274 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u121 Z2119 121),Z6799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u125 125),Z7533,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4771 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5548 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u112 (R u80 Z2499 80) 112),Z6889,(R u112 (R u80 Z2499 80) 112),(R u112 (R u80 Z2499 80) 112)⟩,⟨Z3495,Z7708,Z3495,Z3495⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨Z1712,(R Z5759 u107 107),Z1712,Z1712⟩,⟨Z2669,Z7102,Z2669,Z2669⟩,⟨Z3707,Z7833,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R (R Z5145 u56 56) u84 84) u120 120),Z956,Z956⟩,⟨Z1960,Z6718,Z1960,Z1960⟩,⟨(R u57 Z3019 57),Z7279,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,(R (R (R Z4504 u56 56) u100 100) u120 120),Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6817,Z2198,Z2198⟩,⟨Z3325,(R Z7588 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4825 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),Z5602,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2570,(R Z6922 u28 28),Z2570,Z2570⟩,⟨Z3533,(R Z7742 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z679 80),Z4990,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1759 u100 100),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2746 117),Z7147,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4136 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7353 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4592 u107 107) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R (R Z5374 u90 90) u109 109),Z1193,Z1193⟩,⟨Z2266,(R Z6845 u28 28),Z2266,Z2266⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R (R Z4856 u56 56) u76 76) u120 120),Z473,Z473⟩,⟨(R Z1601 u91 91),(R Z5658 u100 100),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2612,Z7009,Z2612,Z2612⟩,⟨Z3591,(R Z7760 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5018 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1803,Z6006,Z1803,Z1803⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7167,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5247 u100 100),Z1077,Z1077⟩,⟨Z2031,Z6759,Z2031,Z2031⟩,⟨(R u62 Z3182 62),Z7497,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4727 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z5509 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,⟨Z3425,Z7665,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1652 80),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2647,Z7046,Z2647,Z2647⟩,⟨Z3645,Z7806,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z6286,Z1829,Z1829⟩,⟨Z2869,(R Z7217 u28 28),Z2869,Z2869⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5106 u84 84) u107 107),Z909,Z909⟩,⟨Z1924,Z6614,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7259,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,Z4380,Z194,Z194⟩,⟨Z1121,(R (R Z5300 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2157,Z6804,Z2157,Z2157⟩,⟨(R Z3263 u125 125),Z7547,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z5560 u109 109),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7716,Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z4941 u90 90),Z631,Z631⟩,⟨Z1726,(R (R Z5776 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2676,Z7123,Z2676,Z2676⟩,⟨Z3713,Z7849,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5152 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1969,Z6725,Z1969,Z1969⟩,⟨(R u57 Z3030 57),Z7285,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z289,(R Z4523 u109 109),Z289,Z289⟩,⟨(R u7 Z1149 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6829 u28 28),Z2242,Z2242⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1560 27),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2584,Z6964,Z2584,Z2584⟩,⟨Z3550,(R Z7746 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z705,(R Z4996 u100 100),Z705,Z705⟩,⟨Z1763,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1763,Z1763⟩,⟨(R u117 Z2758 117),Z7152,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4159 u84 84) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u53 53),(R Z5198 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3107,(R Z7357 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5380 u90 90),Z1210,Z1210⟩,⟨Z2304,Z6850,Z2304,Z2304⟩,⟨Z3384,Z7619,Z3384,Z3384⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4862 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1605 u91 91),(R Z5666 u100 100),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2623,Z7018,Z2623,Z2623⟩,⟨Z3614,Z7770,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z787 80),(R Z5030 u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6059,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2818 126),Z7180,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3841⟩⟩,⟨⟨⟨Z141,(R (R Z4244 u56 56) u120 120),Z141,Z141⟩,⟨Z1086,(R Z5256 u100 100),Z1086,Z1086⟩,⟨(R (R Z2055 u48 48) u56 56),Z6766,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3204 126),(R Z7512 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4740 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5518 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2426 u48 48),Z6872,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3437,Z7677,Z3437,Z3437⟩⟩,⟨⟨Z555,(R Z4908 u84 84),Z555,Z555⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z7062,Z2655,Z2655⟩,⟨Z3656,Z7812,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z6409 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z7231,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5121 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z6642,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7267,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4399,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5310 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2162,Z6809,Z2162,Z2162⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7561,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z387,(R (R (R Z4791 u76 76) u90 90) u109 109),Z387,Z387⟩,⟨(R Z1472 u30 30),Z5576,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6897,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z650 u109 109),(R Z4947 u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1738,(R (R Z5787 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2686,(R Z7132 u28 28),Z2686,Z2686⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4076 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z974,Z974⟩,⟨(R Z1975 u110 110),Z6731,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7322 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z293,(R (R Z4543 u56 56) u120 120),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z6835,Z2250,Z2250⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R (R Z4840 u76 76) u100 100) u107 107),Z440,Z440⟩,⟨Z1581,Z5646,Z1581,Z1581⟩,⟨Z2598,Z6985,Z2598,Z2598⟩,⟨Z3568,(R Z7750 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R Z5004 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R (R Z5866 u56 56) u120 120),Z1770,Z1770⟩,⟨(R (R u117 Z2769 117) u125 125),Z7156,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),Z5222,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,Z7375,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2320,Z6858,Z2320,Z2320⟩,⟨Z3390,Z7627,Z3390,Z3390⟩⟩,⟨⟨Z493,(R Z4867 u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5671 u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2633,Z7024,Z2633,Z2633⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R (R Z5048 u56 56) u120 120),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1821,Z6146,Z1821,Z1821⟩,⟨(R Z2850 u56 56),Z7186,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨Z161,(R Z4271 u90 90),Z161,Z161⟩,⟨(R Z1097 u30 30),Z5262,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3232 u64 64),(R Z7522 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4746 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u27 Z1361 27),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6877,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3446,(R Z7691 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4913 u84 84) u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5726 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7087,Z2660,Z2660⟩,⟨Z3668,Z7819,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,Z6427,Z1837,Z1837⟩,⟨(R u57 Z2944 57),Z7241,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4018 u76 76) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z919 27),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1953,Z6674,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7274,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5329 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u110 110),Z6813,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,Z7581,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4797 u76 76) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5586,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6909,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3525,(R Z7738 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4973,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1755,(R (R Z5794 u107 107) u109 109),Z1755,Z1755⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7139,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4111 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R (R Z5180 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u7 Z1984 7),Z6737,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7329,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z297,Z4567,Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5367 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,(R Z6841 u28 28),Z2257,Z2257⟩,⟨Z3359,Z7606,Z3359,Z3359⟩⟩,⟨⟨Z459,(R (R Z4848 u76 76) u100 100),Z459,Z459⟩,⟨Z1589,(R Z5653 u100 100),Z1589,Z1589⟩,⟨Z2607,(R Z6996 u28 28),Z2607,Z2607⟩,⟨Z3574,(R Z7754 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5010,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R u62 Z2789 62),Z7162,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1064 117),Z5236,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7490,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4700 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5407 u90 90),Z1235,Z1235⟩,⟨(R u62 Z2358 62),Z6863,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,(R Z7650 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z503 27),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u80 Z1642 80),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2643,Z7037,Z2643,Z2643⟩,⟨Z3635,Z7798,Z3635,Z3635⟩⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨Z1825,Z6206,Z1825,Z1825⟩,⟨(R u117 Z2864 117),Z7208,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3864⟩⟩,⟨⟨⟨Z165,(R (R Z4279 u90 90) u107 107),Z165,Z165⟩,⟨Z1103,(R Z5268 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2097 57),Z6793,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3246,(R Z7526 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5539 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6884,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3452,Z7698,Z3452,Z3452⟩⟩,⟨⟨Z602,(R Z4921 u90 90),Z602,Z602⟩,⟨(R u65 Z1700 65),(R (R Z5750 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2664,(R Z7097 u28 28),Z2664,Z2664⟩,⟨Z3689,Z7825,Z3689,Z3689⟩⟩,⟨⟨Z875,(R (R (R Z5080 u84 84) u90 90) u109 109),Z875,Z875⟩,⟨Z1873,(R Z6545 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2948 57),(R Z7248 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3895 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28471 ok28471)
