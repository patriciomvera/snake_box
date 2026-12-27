import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35477 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125354795368459) (lf 548883) (lf 548883)) (node (lf 19864535076) (lf 123157517402166) (lf 19864535076) (lf 19864535076)) (node (lf 1035941177349128326) (lf 1026940574290968634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 130855037943876) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 112162668757003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 6863008545114027376684) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 119860190232648) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 1044953870738587668) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 125352782102539) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513974) (lf 100064014286900) (lf 16644513974) (lf 16644513974)) (node (lf 122060489179290) (lf 2007224) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522871) (lf 1071957878195994672) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 837769594705231926) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219110) (lf 122055857782806) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321))) (node (node (node (lf 1597603) (lf 900814492802809900) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1026926278626541632) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8412616123096857378880) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023543) (lf 15571075166) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1035933474257109003) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 918839888643096620) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 14631403646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 8781541974282720559126) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 136349911810072) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 1026926274868150324) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 1103489671851704356) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 127556637884486) (lf 3227975) (lf 3227975))) (node (node (lf 8265006124671624773776) (lf 14630436888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545760) (lf 900819989488533558) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394278) (lf 91270471270436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10469179399))) (node (node (node (lf 319495) (lf 102258474123275) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 136353133330552) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 105561572687936) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161176) (lf 1044928581433901068) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 119860459044908) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 1117018059967332438) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 7305703376888051138596) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 105557411659800) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244511) (lf 126457528238132) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 118756651761676) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 1071984269159415896) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 123157517156406) (lf 15235342531) (lf 15235342531)) (node (lf 15906463915) (lf 122056931524646) (lf 15906463915) (lf 15906463915)) (lf 109960223064088))) (node (node (node (lf 1206973497100812292) (lf 136347495333899) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228259887) (lf 125354795581540) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 112163608510536) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812229816) (lf 7305649324896429572116) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3556941829) (lf 136348502523990) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 1035951071141085228) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 1117019166458445926) (lf 5973286937) (lf 5973286937)) (node (lf 3260715) (lf 972878685722574886) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 864793387331960856) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 136354475212852) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497681061) (lf 122055723565076) (lf 130307497681061) (lf 130307497681061)) (lf 3457383)) (node (node (lf 1026915284114751620) (lf 105563585773620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 981894682412384314) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735143) (lf 12752191550) (lf 8523735143) (lf 8523735143)) (lf 100066027552775)))) (node (node (node (node (lf 1204357) (lf 136349911965816) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 900822190525055034) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852103) (lf 1035951072080609338) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 122059079008326) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 1433745) (lf 1433745)) (node (lf 3288719405) (lf 819749695953223724) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 8486529204579442917448) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 1044926383081701398) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 94568469331992) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 102260353220660) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102153994270) (lf 16443326538) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3473723) (lf 1044942877501194288) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808763408) (lf 119860189790232) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691323553) (lf 981890284097372214) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 108861986488346) (lf 128108608643271) (lf 128108608643271)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 119858310512651) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 112163609083976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 112163071639616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147447) (lf 6493947545257412608012) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 105562176995392) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 8412580083304722071596) (lf 97318457409680) (lf 97318457409680)) (node (lf 680003) (lf 15034056830) (lf 680003) (lf 680003)) (node (lf 3244303) (lf 972878684917268506) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 864785690750451736) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 112163608395828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345441441) (lf 134705745428568) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457353) (lf 127557845844056) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 136347495612440) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1026932877441138742) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 108862657576996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567060045848))) (node (node (node (lf 1630343) (lf 105562444922932) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 126454307012694) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1117012567241195584) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956300009) (lf 855785093665898508) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094675) (lf 13691314262) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 112161729789996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 125359359737956) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211553) (lf 855785095276511268) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 15032811544) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956087) (lf 15033090100) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 87970862596116) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 55528894275619) (lf 819749700650844204) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778593349) (lf 1035927978309894198) (lf 6778593349) (lf 6778593349)) (node (lf 130857723248842) (lf 108863060230186) (lf 130857723248842) (lf 130857723248842)) (lf 9060401176))) (node (node (node (lf 95118293082253) (lf 9329164340) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 819749693805723692) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1035940077903855688) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 7969786154746709934100) (lf 2105581) (lf 2105581))) (node (node (lf 10000416900) (lf 126458467762187) (lf 10000416900) (lf 10000416900)) (node (lf 105015642841255) (lf 1026915281496997932) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007624) (lf 1035953267077333092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440941) (lf 1044953871946547238) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 119859250151448) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 125352782102580) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108474179749) (lf 87970996813846) (lf 128108474179749) (lf 128108474179749)) (lf 3441009)) (node (node (lf 6912663591) (lf 14631010356) (lf 6912663591) (lf 6912663591)) (node (lf 56629748359235) (lf 9150485882748046737466) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523735087) (lf 13960151120) (lf 8523735087) (lf 8523735087)) (lf 102265051504698)))) (node (node (node (node (lf 1204359) (lf 94567060111404) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1026922980091658298) (lf 11745468587) (lf 11745468587)) (node (lf 1477229061658452038) (lf 9150611983537613340730) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2023635) (lf 15570911306) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 900825487919087680) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 7084387488397454164012) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 1035937873914544200) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 105563585773592) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414162721943142426) (lf 1035930175722176564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 2007272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 882809992917844030) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 1117002666804314136) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 9150449851752004452406) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 96767761055776) (lf 131407277777063) (lf 131407277777063)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 1026915279751708683) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 1026930676673052744) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1486230763019452426) (lf 1035940077366984768) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986798679) (lf 8191048000041778364428) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 109960223178824) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 918844286689673260) (lf 1466419) (lf 1466419)) (node (lf 729157) (lf 136353133084792) (lf 729157) (lf 729157)) (node (lf 3162391) (lf 882806692772347936) (lf 3162391) (lf 3162391))) (node (node (lf 6862900449933387776138) (lf 119858310512664) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 1026930672914726964) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 90169349013516) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178833) (lf 130857454469230) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 126458467762200) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 100064014549046) (lf 5570617411) (lf 5570617411)) (node (lf 136904835899593) (lf 15570599972) (lf 136904835899593) (lf 136904835899593)) (lf 3489857547))) (node (node (node (lf 352267) (lf 9060401204) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 126458468204646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1117015865776078912) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775456441) (lf 6051207677487115059220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 125358016593931) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1035922479141011500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1035953273251348580) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 127555698196516) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 8456142872) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823216705567) (lf 8456421428) (lf 69823216705567) (lf 69823216705567)) (node (lf 195719848542276) (lf 96766955749396) (lf 195719848542276) (lf 195719848542276)) (lf 3375461)) (node (node (lf 29140078338053) (lf 112161730035756) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311491) (lf 864793388808405050) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857051963562) (lf 12349472816) (lf 130857051963562) (lf 130857051963562)) (lf 136348502523928))) (node (node (node (lf 112710479093893) (lf 100064618528822) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 112161729183788) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 123158724788296) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 891813891221798932) (lf 1941693) (lf 1941693))) (node (node (lf 30238650343447) (lf 125359358771211) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 864791188308672564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 16442884116) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 7969786166841337839658) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 102263037575192) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 7379535399074901999670) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003056068993060733092) (lf 96767089967126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 127005875364007) (lf 136349911810100) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1026932877709574202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449747505) (lf 15973417070) (lf 7449747505) (lf 7449747505)) (lf 109961632899144)))) (node (node (node (node (lf 1335435) (lf 837764092583575563) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 112163072213056) (lf 11745452195) (lf 11745452195)) (node (lf 128106595147973) (lf 1116994970625966138) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 130855843250256) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 105562445103168) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 8412553061706957799468) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 13691240534) (lf 123709085524113) (lf 123709085524113)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567))) (node (node (lf 1270031589404983306) (lf 14631010328) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 103916399648939) (lf 112163071459380) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025179345) (lf 1103486372243030036) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473729) (lf 127556101013566) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454609) (lf 125358016593944) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 981894682143948854) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 114359947362336) (lf 131407143526567) (lf 131407143526567)) (lf 94567060045835))) (node (node (node (lf 13221666949) (lf 94567329153068) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 14631403676) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 123158187917376) (lf 13758980291) (lf 13758980291)) (node (lf 16712130743) (lf 7969732107153134878732) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 1026930675532202056) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257321074708) (lf 126458870415446) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3326231) (lf 828755800930730020) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 1116987273641295896) (lf 88521223397525) (lf 88521223397525)) (node (lf 864795044787617948) (lf 13690912820) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913040483) (lf 12349177868) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 1071984267817238596) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 136354475212824) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1117012566570106934) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 107763280150566) (lf 136355080093896) (lf 136355080093896)) (lf 102258473893899))) (node (node (node (lf 1400971) (lf 125351036878859) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 126458870857830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1026926276613275712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956054201) (lf 1044917586854330388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 15033491542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1026940573351444524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 126458467958886) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424553) (lf 828759099599880230) (lf 3424553) (lf 3424553))) (node (node (lf 2214846491) (lf 112162400288792) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 136354072559668) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848296484) (lf 108861583835156) (lf 195719848296484) (lf 195719848296484)) (lf 3539301)) (node (node (lf 94569074278532) (lf 1116987276057837612) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311429) (lf 8486367067296275890234) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 114361021104176) (lf 15906676941) (lf 15906676941)) (lf 94568469331979))) (node (node (node (lf 7526974222789667537028) (lf 1035927976698888203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1026915279751774252) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 109959619199048) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 7969885233938512265236) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 15033491582) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 119858981683252) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 16443015204) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 882806693846089776) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 119859652853784) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 1008908583326662710) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 108861718052886) (lf 56631493189671) (lf 56631493189671)) (lf 3424633)) (node (node (lf 1035927981531652230) (lf 900819991501799478) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927851487757353094) (lf 123157785264186) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 24696717360) (lf 108864805060676) (lf 24696717360) (lf 24696717360)) (lf 10470121558))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126454307012619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 19864616998) (lf 1026920781068402742) (lf 19864616998) (lf 19864616998)) (node (lf 1646665) (lf 1117012566838542394) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 111063962566726) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 119859250151435) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1026943873765376072) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 6125057705276382412822) (lf 17248821441) (lf 17248821441))) (node (node (lf 100065692762246) (lf 1117019159478976523) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 864793387331960884) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 16443228222) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359035) (lf 7305766433879904206896) (lf 3359035) (lf 3359035))) (node (node (lf 35736342700049) (lf 105561572507672) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 7379562420672666271798) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 15570485270) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 112161729118219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1035933477881299008) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 8486403099391829803072) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523817079) (lf 15973810286) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 1116998268757737479) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 864785692227010604) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 125359359623268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326221) (lf 8781623039076013375510) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 10470015000) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 1035933474257109044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490593) (lf 134705745002532) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453079184) (lf 15033090072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 112162400550966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8781695141208057757862) (lf 93469494558756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 10470088728))) (node (node (node (lf 581639) (lf 102263909990452) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 13691486334) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 123159933616192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924214) (lf 828759097855049740) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422740499) (lf 109959619084295) (lf 3422740499) (lf 3422740499)) (node (lf 837769598262853778) (lf 123158993928236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 125352782102614) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 13690634264) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956091) (lf 136353133035572) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 15570403340) (lf 15369789603) (lf 15369789603)) (node (lf 3473751) (lf 1071984269562069086) (lf 3473751) (lf 3473751))) (node (node (lf 8338730055520019054755) (lf 126452293746712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 16040878251) (lf 15570616358) (lf 16040878251) (lf 16040878251)) (lf 109960491499544))) (node (node (node (lf 9887652990688889487364) (lf 136348770959412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1117019161895043174) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 119860459274312) (lf 5436465223) (lf 5436465223)) (node (lf 9187586568371679461560) (lf 7969732111551181389844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85771907383428) (lf 9060728918) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 1117015864433901612) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 126458870612070) (lf 8120901657) (lf 8120901657)) (node (lf 3309867) (lf 127555698212902) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 900822184887795736) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 15033417780) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 15570468884) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 125355869642884) (lf 109961632350260) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878448541828) (lf 1008916280176607290) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927759) (lf 13154844740) (lf 7449927759) (lf 7449927759)) (lf 100066028216374)))) (node (node (node (node (lf 1335429) (lf 10470014983) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 112162669559866) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1117015865373425722) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007251) (lf 15570878534) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 1116994970222805003) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 981884785868062764) (lf 4362477615) (lf 4362477615)) (node (lf 1513254010252492816) (lf 9150611991234194735176) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195139) (lf 828759098526138390) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 10469408792) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814629418) (lf 119859250151476) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382309134366) (lf 16443375696) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522875) (lf 7969885249331675054128) (lf 3522875) (lf 3522875))) (node (node (lf 1297071879269580816) (lf 123158724673560) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 141300197744817) (lf 1008911881861595190) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 118757591285786) (lf 128108608643239) (lf 128108608643239)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 123156846141484) (lf 4630618117) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 109961632464968) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044953874296258756) (lf 119860459208768) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 105561572507659) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8486367059599694495788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 1117018065604640868) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 6493992592248802672672) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820755) (lf 900814488306286616) (lf 120407194820755) (lf 120407194820755)) (node (lf 855786745484361882) (lf 109956934729780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345375905) (lf 81373255860236) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490121) (lf 1071975470918910040) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 8456421400) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 112162400878646) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 111061680865316) (lf 136904835916005) (lf 136904835916005)) (lf 94560952975371))) (node (node (node (lf 1138699) (lf 109955995041799) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 136349911810134) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 119859653361728) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956299993) (lf 882806691430170636) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 14631403531) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 119858310856748) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 126458871365734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244321) (lf 882806693040783396) (lf 3244321) (lf 3244321))) (node (node (lf 103914386137229) (lf 125351036878872) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956079) (lf 125351037157428) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859779) (lf 90169885884436) (lf 1859779) (lf 1859779)) (lf 3318163)) (node (node (lf 3557138469) (lf 837764099160358956) (lf 3557138469) (lf 3557138469)) (node (lf 11953940559313576148996) (lf 1116992771602710582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857723248810) (lf 111062083518506) (lf 130857723248810) (lf 130857723248810)) (lf 15033491480))) (node (node (node (lf 112710479126669) (lf 864791193073483830) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 837764092583641132) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1117004871196672072) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 1044931880505704468) (lf 2105533) (lf 2105533))) (node (node (lf 85771907383428) (lf 136354072559627) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163400) (lf 1117018060370149476) (lf 15034163400) (lf 15034163400)) (node (lf 3457325) (lf 1044957170481479718) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 1026922976333217816) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 1117019159478976564) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307497435301) (lf 90170020102166) (lf 130307497435301) (lf 130307497435301)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 15033663540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 900822188511789114) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 14497022040) (lf 16040911055) (lf 16040911055)) (lf 105563585773579)))) (node (node (node (node (lf 1335431) (lf 94561490010123) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1116994972639232058) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477229061658452036) (lf 1026922978078392378) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2023603) (lf 118761215164496) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 112163071459339) (lf 1302663) (lf 1302663)) (node (lf 401453) (lf 7379535393577343860780) (lf 401453) (lf 401453)) (node (lf 123709085556937) (lf 1117002667207360584) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 882806692101259286) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262868) (lf 109961632350232) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11584834533905444192282) (lf 1116994970222805044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008928926708908190) (lf 16443621486) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 891817192172601406) (lf 3375425) (lf 3375425))) (node (node (lf 106113677893777) (lf 109959619084312) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 864791192469504054) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 12349341728) (lf 135805324288199) (lf 135805324288199)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510409228) (lf 1035937875927810120) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 1117004870659801152) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 1044919785340747788) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 109956934729739) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 900814489246040108) (lf 3691421747) (lf 3691421747)) (node (lf 729109) (lf 125358956118102) (lf 729109) (lf 729109)) (node (lf 3211543) (lf 972878685319921696) (lf 3211543) (lf 3211543))) (node (node (lf 8043492070650799079562) (lf 123156845395992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 1035937872303685684) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564843680) (lf 91268860657676) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 1044942878440718398) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 136354072559640) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 123159933534262) (lf 6644359235) (lf 6644359235)) (node (lf 1117020816129425608) (lf 130852890460196) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9328558104))) (node (node (node (lf 614411) (lf 14630158347) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 136354072854648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 123158188245056) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775325369) (lf 828744804740546580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 126457528238091) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1116987273641639980) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1117018066544164964) (lf 5973401673) (lf 5973401673)) (node (lf 3309863) (lf 1044939578160955428) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 837769590141796376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216672815) (lf 15034171444) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848542244) (lf 12349243412) (lf 195719848542244) (lf 195719848542244)) (lf 3391845)) (node (node (lf 55528894341157) (lf 119858311430188) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 981890284365807674) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941733) (lf 107763951239216) (lf 1941733) (lf 1941733)) (lf 136348770959384))) (node (node (node (lf 112711552835717) (lf 123157517230134) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 94563771777068) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1026930672914841672) (lf 14027448519) (lf 14027448519)) (node (lf 140753864851644) (lf 999900282278887444) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 47830836387863) (lf 126458870685798) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 900819985864507444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 16442900502) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424565) (lf 1044931881982099498) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 900825483422728216) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 918836590779252790) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 12349259798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 819750800901554310) (lf 10470015028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 1035940076964331578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963152) (lf 108864402407486) (lf 24696963152) (lf 24696963152)) (lf 13691486219)))) (node (node (node (node (lf 1597579) (lf 837764098019508268) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 105563585953856) (lf 12550791339) (lf 12550791339)) (node (lf 128107132035271) (lf 918844288031850560) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108019663920054450) (lf 122060286967896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 123158188318784) (lf 1695903) (lf 1695903)) (node (lf 532529) (lf 9150422824656682041388) (lf 532529) (lf 532529)) (node (lf 1008921229322191048) (lf 15034171596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3383707) (lf 127555698081814) (lf 3383707) (lf 3383707))) (node (node (lf 1270046982769172490) (lf 15033663512) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 103916399583387) (lf 105558888153140) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490649) (lf 1103503964429336596) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522881) (lf 1071961177267748926) (lf 3522881) (lf 3522881))) (node (node (lf 864779649745649808) (lf 126457528238104) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 8412616117599299239990) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 118757993938976) (lf 135805726941351) (lf 135805726941351)) (lf 13691314187))) (node (node (node (lf 13221798021) (lf 100064618266676) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 15034056860) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 1026926274868330560) (lf 14698520779) (lf 14698520779)) (node (lf 16577781943) (lf 1044925282898968588) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845490254913676) (lf 1035937874518523976) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 136354475212886) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408153) (lf 7969759141945038684196) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 94566456066072) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 14631403572) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 108861046964236) (lf 6778806307) (lf 6778806307)) (node (lf 3539285) (lf 8781623065464292442182) (lf 3539285) (lf 3539285))) (node (node (lf 12013854883) (lf 15033417752) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 119858982273078) (lf 15235326147) (lf 15235326147)) (node (lf 136355080077512) (lf 108862791794726) (lf 136355080077512) (lf 136355080077512)) (lf 102263909990424))) (node (node (node (lf 1663115) (lf 126452897726516) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 136354475507832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 9150620994035402981440) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835801273) (lf 7969714097152671875092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 125353386082390) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1117012565899018284) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 136354072608888) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 7969786164642314584102) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 100061329932312) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 14630764596) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425541) (lf 111060607123476) (lf 128108474425541) (lf 128108474425541)) (lf 3359079)) (node (node (lf 125355869642914) (lf 94568470003756) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026932878649893058) (lf 9150449853951027707962) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676909) (lf 118759067680816) (lf 15906676909) (lf 15906676909)) (lf 10470088756))) (node (node (node (lf 7527046280383705464964) (lf 100064618856502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1035922479140732972) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1026940575230492744) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 1044943975133790228) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 1035953265466703883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 123157516566580) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 16443031590) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 891813893100847152) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 123158187737112) (lf 12819095703) (lf 12819095703)) (node (lf 175926222913568) (lf 8412553067204515938358) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 111060741341206) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 112162401124406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 1035930175722405946) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 114362363281476) (lf 974947) (lf 974947)) (lf 14631010315))))) (node (node (node (node (node (lf 1106053) (lf 136349911933048) (lf 1106053) (lf 1106053)) (node (lf 19864616996) (lf 100066028142646) (lf 19864616996) (lf 19864616996)) (node (lf 44535120453701) (lf 119859250708538) (lf 44535120453701) (lf 44535120453701)) (node (lf 1666396739890462770) (lf 114362497499206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 123157785665594) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 7379517379178834346028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1117015866312949832) (lf 1712209) (lf 1712209)) (node (lf 141303889002688) (lf 828752501456273430) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 100066162565254) (lf 126452293746699) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644571321) (lf 900822184887795764) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 16443277380) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 1044939578966261808) (lf 3391803) (lf 3391803))) (node (node (lf 1297054836638023696) (lf 112163608395800) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691389089) (lf 918839889314185270) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012120989734) (lf 91269800181786) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847))) (node (node (node (lf 1089541) (lf 94567060389932) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1116998271174115392) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 9150485886046581620800) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 981890283426283564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 126458871251046) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 1044957169407737878) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 94561490010136) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 1116998268757737524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345441489) (lf 134704671424600) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342663) (lf 972891881070067792) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453062800) (lf 125351037157400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933327044768) (lf 119860459126838) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 96768029491236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10469179403))) (node (node (node (lf 1237127) (lf 105562176487476) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 14631010390) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1026940574693621824) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 7969786150348663422988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 109960223506504) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 1026932876770050092) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 1117019159478976598) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 8191147092427720228900) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 5771788312) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211759) (lf 13691240500) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892579) (lf 82473304375316) (lf 1892579) (lf 1892579)) (lf 3490135)) (node (node (lf 1351717) (lf 136347898544152) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1026920779055136822) (lf 15235375299) (lf 15235375299)) (node (lf 16040681643) (lf 96768432144426) (lf 16040681643) (lf 16040681643)) (lf 13691314200))) (node (node (node (lf 86321394720901) (lf 8456142855) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468903) (lf 126454307209318) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 123158994157640) (lf 6376005711) (lf 6376005711)) (node (lf 9445854496202495295672) (lf 1044925283435839508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 8456421387) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 123156846067756) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426767385) (lf 136354475262072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375405) (lf 1071957877524906022) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 112162668757016) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 1035953265466703924) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307766132933) (lf 130851816718356) (lf 130307766132933) (lf 130307766132933)) (lf 3375473)) (node (node (lf 1368103) (lf 13691486260) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 8412616119798322495546) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927727) (lf 13289062470) (lf 7449927727) (lf 7449927727)) (lf 100066028249142)))) (node (node (node (node (lf 1597573) (lf 10470014987) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 119859250954298) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101460473106039095364) (lf 123157785591866) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007219) (lf 130855172161606) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 102263037575179) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 8412535047308448284716) (lf 401455) (lf 401455)) (node (lf 114912858317001) (lf 1026930674659786824) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 7010555464011580047382) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233367) (lf 100066027552792) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 123157785034804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 16443441240) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 8781541988576371720240) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910173) (lf 1026930672914726936) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 8412580088802280210486) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 90170691190816) (lf 135805726957799) (lf 135805726957799)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1026915279751708679) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458404) (lf 119860190478408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044953874766045382) (lf 123158994092096) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 112163608395787) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 9150449846254446313516) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 125358016807012) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 828752502127362080) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 112161729118232) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 119860189790260) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564909264) (lf 82472767504396) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195211) (lf 127558248497246) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 15034171416) (lf 3422871587) (lf 3422871587)) (node (lf 6644342851) (lf 1026920777310191670) (lf 6644342851) (lf 6644342851)) (node (lf 128108608659657) (lf 114360215797796) (lf 128108608659657) (lf 128108608659657)) (lf 3489857543))) (node (node (node (lf 106507) (lf 109960223064116) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 15034171548) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1026943873228505152) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956299961) (lf 7453340366678639755276) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 15034056839) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 123156845740076) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 136354476015736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 909828290805055524) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 126450682724376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956063) (lf 126450683002932) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859747) (lf 91269397528596) (lf 1859747) (lf 1859747)) (lf 3342687)) (node (node (lf 6778363941) (lf 864785696924631084) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342723) (lf 7379562422871689527354) (lf 112713432342723) (lf 112713432342723)) (node (lf 130857723052202) (lf 118758665027626) (lf 130857723052202) (lf 130857723052202)) (lf 125353386082328))) (node (node (node (lf 112711552868493) (lf 864791188308672523) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 112163608838216) (lf 7449731143) (lf 7449731143)) (node (lf 2007277) (lf 855785094202769428) (lf 2007277) (lf 2007277))) (node (node (lf 10470203524) (lf 136354072715384) (lf 10470203524) (lf 10470203524)) (node (lf 7010591510958326464662) (lf 1116987274044571692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644833497) (lf 1117019159881777254) (lf 16644833497) (lf 16644833497)) (node (lf 3522861) (lf 1071984265803972646) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 1035930175722176536) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299262110) (lf 126452293746740) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229124) (lf 91269531746326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3482023)) (node (node (lf 100617059360931) (lf 125354795368500) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687899719) (lf 119860459159610) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 14899675230) (lf 16040911023) (lf 16040911023)) (lf 109961632350215)))) (node (node (node (node (lf 1597575) (lf 819749693805658123) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 102265051398202) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 9150620990736868098106) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 122059750096976) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 105562176667712) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 837764094462738476) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 14631403606) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 891813891356016662) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 13691486232) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 102263037575220) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 1103472078591655956) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 936853188446388286) (lf 3408193) (lf 3408193))) (node (node (lf 123705863938193) (lf 14631403544) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 918844287360761910) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 107762877497376) (lf 135805324288167) (lf 135805324288167)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1117002669220626504) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 112163071967296) (lf 13893214411) (lf 13893214411)) (node (lf 7986667575) (lf 8781343810401557757964) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 109960491614280) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 981894681472860204) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 126458467762262) (lf 5973254165) (lf 5973254165)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539944263818) (lf 1026915279751708696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559197) (lf 1117002666804314164) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214162190496) (lf 93467883945996) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391829) (lf 1071984267414585406) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 14630764568) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1026940574022533174) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 96768163708966) (lf 136355080093924) (lf 136355080093924)) (lf 100064618266648))) (node (node (node (lf 1155211) (lf 14630871092) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 14631010430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 8486529200181396406336) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956185305) (lf 7305586274501646270484) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013756563) (lf 136353133035531) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 94566456410156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 125358956331108) (lf 8120901719) (lf 8120901719)) (node (lf 3326247) (lf 1044942876695887908) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413179532) (lf 864791188308672536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96111964126363120197550110) (lf 125358956118068) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 104463537258516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 125905692565667) (lf 123156846313516) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342661) (lf 1008911882130030650) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941709) (lf 108863462883376) (lf 1941709) (lf 1941709)) (lf 9060728856))) (node (node (node (lf 112711552966797) (lf 1026920777309929483) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 119858310578220) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1035937872303800392) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 1071957876316946452) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 126458870415371) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 112162400288820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 16442933274) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 972878685991010346) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 112163071459352) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 837769592020877366) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041038983332) (lf 104463671476246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375481)) (node (node (lf 1035923583015338118) (lf 837769596718497846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 1117004870257147962) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963120) (lf 118760007204926) (lf 24696963120) (lf 24696963120)) (lf 10470088790)))) (node (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 119859653607488) (lf 12550758563) (lf 12550758563)) (node (lf 128107668906183) (lf 900825484362317888) (lf 128107668906183) (lf 128107668906183)) (node (lf 2040053) (lf 15571026008) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1026926277217255488) (lf 1695919) (lf 1695919)) (node (lf 401425) (lf 837764097147093036) (lf 401425) (lf 401425)) (node (lf 941365585509941392) (lf 125358956970084) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 7969876227838769135638) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845061103626) (lf 125354795368472) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911276699) (lf 119859652853812) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 134705744871444) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 972886383511928902) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505680) (lf 136353133035544) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7121298999747529801888) (lf 8486403093894271664182) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 122056528871456) (lf 131407143297191) (lf 131407143297191)) (lf 9060401163))) (node (node (node (lf 1105927) (lf 100059182432267) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 125358017052772) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 1035933474257289280) (lf 13893198019) (lf 13893198019)) (node (lf 136356019617974) (lf 828755799320117260) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 1035937872303685643) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 900814491930394668) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 15033417814) (lf 52232775720983) (lf 52232775720983)) (node (lf 3424537) (lf 1044928583044513828) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638235) (lf 100059182432280) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 15034056756) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 111060070252556) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 1044957172628963398) (lf 3359063) (lf 3359063))) (node (node (lf 15235080355) (lf 1035953265466703896) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1026943872557416502) (lf 13624729795) (lf 13624729795)) (node (lf 16040960227) (lf 114360350015526) (lf 16040960227) (lf 16040960227)) (lf 105562176487448))) (node (node (node (lf 1155085) (lf 126450682724363) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 15033663614) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 1035933475868033088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445854497302812360920) (lf 6493992585651732906004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3556941843) (lf 126452897726550) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 119858311184428) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 1117018066946818148) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522857) (lf 8781442903887011250214) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 123157516566552) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 125359358771252) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425509) (lf 114359142055956) (lf 128108474425509) (lf 128108474425509)) (lf 3408231)) (node (node (lf 1026915284114751620) (lf 100066027552820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 918844288368394372) (lf 918844287629197370) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906480301) (lf 15570698288) (lf 15906480301) (lf 15906480301)) (lf 10469408779))) (node (node (node (lf 7527046286980976582794) (lf 864793387331960843) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 1116987273641361452) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1035947774485250120) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884026638398) (lf 7969903248337021779988) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279781031942) (lf 1117018060974129252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 16443064362) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408183) (lf 972878686393663536) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 1026926274868150296) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421881) (lf 8486340043499488362550) (lf 106115691421881) (lf 106115691421881)) (node (lf 65427854647335) (lf 114359276273686) (lf 65427854647335) (lf 65427854647335)) (lf 3473785)) (node (node (lf 3288653861) (lf 100066027814966) (lf 3288653861) (lf 3288653861)) (node (lf 1035937878814244998) (lf 102263037804602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 118760409858116) (lf 974899) (lf 974899)) (lf 14631010443))))) (node (node (node (node (node (lf 1138821) (lf 136349911810059) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 864793393506025530) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1026943872825851962) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 118760544075846) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 1026922976333217803) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 918834391084875820) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 123158725115976) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 1044925283570057238) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 136347898544139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 112162668757044) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 16443293766) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 7969876242132420296752) (lf 3440955) (lf 3440955))) (node (node (lf 1297071879269629968) (lf 109956934729752) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 141300197744825) (lf 864791189785149494) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 96767358402586) (lf 131407277777123) (lf 131407277777123)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 119858310512647) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 105563586281536) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 900825487046672448) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1116998268757737483) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 1008911881190506540) (lf 105564995961004) (lf 105564995961004)) (node (lf 712787) (lf 136354475901048) (lf 712787) (lf 712787)) (node (lf 3211535) (lf 1071984264730230806) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 837764092583575576) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 105561572507700) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622460577) (lf 16443572408) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424585) (lf 999913478834339920) (lf 3424585) (lf 3424585))) (node (node (lf 1335331) (lf 126450683002904) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 123158994010166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 12349374500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10470121496))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 125354795368534) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1035947773948379200) (lf 130306155323595) (lf 130306155323595)) (node (lf 25233924184) (lf 1044931879968833548) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 109959619084299) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 1117004869317623852) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907479) (lf 126452293746774) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178785) (lf 1044931881579446308) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 14630158360) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356211743) (lf 14630436916) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 84672327663636) (lf 15504007363) (lf 15504007363)) (lf 3244383)) (node (node (lf 3557072931) (lf 94568469397548) (lf 3557072931) (lf 3557072931)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 15235375275) (lf 12349423658) (lf 15235375275) (lf 15235375275)) (lf 13690404875))) (node (node (node (lf 112709673787525) (lf 8456142859) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 136349911859320) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 1026932878649098312) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 7969741118750436147220) (lf 2105589) (lf 2105589))) (node (node (lf 10470203538) (lf 125358956118027) (lf 10470203538) (lf 10470203538)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 9150621013826612281444) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391789) (lf 1044943976341749798) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 102260353220632) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 1117018059967332404) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307766132901) (lf 84672461881366) (lf 130307766132901) (lf 130307766132901)) (lf 3408241)) (node (node (lf 3691372583) (lf 10469687348) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 8486403096093294919738) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 13557497930) (lf 8523735119) (lf 8523735119)) (lf 102265050841099)))) (node (node (node (node (lf 1138823) (lf 10470121598) (lf 1138823) (lf 1138823)) (node (lf 10994520702001000833034) (lf 123157785837626) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1477229061188665412) (lf 8486529196882861523002) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2023651) (lf 118760812511306) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 900825487650652224) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 819749698637578284) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573325) (lf 9150620998433449492552) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 8781442895090918227990) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233365) (lf 102265050841112) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 1026922976333217844) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 16443490398) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309887) (lf 8781623053369664536624) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 1035937872303685656) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 8486367065097252634678) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 91270202834976) (lf 131407277777095) (lf 131407277777095)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1026915282100977708) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458380) (lf 123158725361736) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1044953874766045380) (lf 1026932878112227392) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8523800631) (lf 7453178237092054122508) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 109956934729735) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 864785694911365164) (lf 105564995944592) (lf 105564995944592)) (node (lf 119860928987282) (lf 1117019165116268646) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326223) (lf 1044925284241145888) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 94563771711512) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 123158724673588) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976446263456) (lf 84671790792716) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260747) (lf 1071978769453793374) (lf 3260747) (lf 3260747))) (node (node (lf 6644097059) (lf 125358956118040) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 1035927976699150390) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 118758262374436) (lf 136904835915977) (lf 136904835915977)) (lf 9060122648))) (node (node (node (lf 221195) (lf 13690634251) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 125358956576868) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1035951072483262528) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775456473) (lf 7969903243938975268876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 15034056715) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1026915279752052780) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 15034171518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 972878685588357156) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 136347495333912) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216705591) (lf 136347495612468) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 93468420816916) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 6778429477) (lf 900814493943660588) (lf 6778429477) (lf 6778429477)) (node (lf 125907571876035) (lf 918839889582620730) (lf 125907571876035) (lf 125907571876035)) (node (lf 129757540335786) (lf 15570649130) (lf 129757540335786) (lf 129757540335786)) (lf 126452897726488))) (node (node (node (lf 95118293049477) (lf 900819990092513334) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 900814488306352172) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 119860189904968) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 882806691967041556) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 125359359058020) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 837769590141796404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776136) (lf 16442818572) (lf 16644776136) (lf 16644776136)) (node (lf 3375413) (lf 828759099868315690) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 1116994970222805016) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 136347898544180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041039229092) (lf 93468555034646) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539313)) (node (node (lf 127005875298467) (lf 126454307012660) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 123158994042938) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 1900728) (lf 131407076245678) (lf 131407076245678)) (lf 109961632866376)))) (node (node (node (node (lf 1204363) (lf 837764092583575559) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 900825489059938368) (lf 12550774955) (lf 12550774955)) (node (lf 119310502125765) (lf 1035930177333149754) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859763) (lf 15570960464) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 105558888153099) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 1008908582655574060) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556881) (lf 126457528238166) (lf 123709085556881) (lf 123709085556881)) (node (lf 3514795) (lf 972878684648833046) (lf 3514795) (lf 3514795))) (node (node (lf 10404224882845061103626) (lf 10469687320) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559963) (lf 900825483422728244) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610177917086) (lf 134702523645972) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 972881985465417790) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454621) (lf 15034056728) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 900819986804178998) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 108862389141536) (lf 128108608413863) (lf 128108608413863)) (lf 9059893259))) (node (node (node (lf 11074183301) (lf 94566456066059) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 109961632792648) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 119859653034048) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130791) (lf 828752500785184780) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 123158725189704) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1008916279237083180) (lf 3959873587) (lf 3959873587)) (node (lf 565269) (lf 14630764630) (lf 565269) (lf 565269)) (node (lf 3277079) (lf 7969741127546529169444) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1035922479140667416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 109959619084340) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 96766418878476) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 1044957172494745668) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 125359358771224) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1035947773277290550) (lf 13624713411) (lf 13624713411)) (node (lf 128108541542600) (lf 12349390886) (lf 128108541542600) (lf 128108541542600)) (lf 102263641554968))) (node (node (node (lf 1269899) (lf 15033491508) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 125359359230052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 9150611986836148224064) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956185273) (lf 7969669061156398088212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 14630838358) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 123159933452332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401625) (lf 1117019166055792742) (lf 5973401625) (lf 5973401625)) (node (lf 3408169) (lf 1044943976207532068) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 900819985864507416) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 126458467762228) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 107762072190996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 125905692565637) (lf 1026915283510263852) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 8412580091001303466042) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941677) (lf 111062486171696) (lf 1941677) (lf 1941677)) (lf 94568470077484))) (node (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 123156845461548) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1117002666804428872) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 7969849205141493235732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447049751) (lf 136354475335800) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 100061329932340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 16442982432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 855785096081817648) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 105558888153112) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 981886985562439734) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 107762206408726) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 1035927981061849222) (lf 864791194482769974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 112162669314106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317522141232) (lf 15570812990) (lf 202317522141232) (lf 202317522141232)) (lf 10469687307)))) (node (node (node (node (lf 1597587) (lf 864785695783780396) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 123158188490816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013061) (lf 981894682815037504) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007269) (lf 130856380121176) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 1035933476472012864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 7379562415175108132908) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322190992) (lf 136354073247864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 7969885235038023893014) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 126454307012632) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 123158187737140) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 1103512760522489876) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 999907981276201030) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453079196) (lf 13691240472) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 9150485880549023481910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 15570567200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 126452897726475))) (node (node (node (lf 188423) (lf 102263641554996) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 126457528680550) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698537163) (lf 1116998268757917760) (lf 14698537163) (lf 14698537163)) (node (lf 2039929) (lf 7969759128750899150860) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 112161729462316) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1035953265466703958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490073) (lf 828759099465662500) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 102258474123288) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 125358016593972) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 114358605185036) (lf 1876195) (lf 1876195)) (node (lf 3408215) (lf 1071984267951456326) (lf 3408215) (lf 3408215))) (node (node (lf 12013887651) (lf 125352782102552) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1117015865104990262) (lf 14161600707) (lf 14161600707)) (node (lf 16040960171) (lf 118758396592166) (lf 16040960171) (lf 16040960171)) (lf 105557411430411))) (node (node (node (lf 9887652990688889487364) (lf 136348502523956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1117018062383415396) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 1116998269160849472) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445854497302812360888) (lf 828752501322055700) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3556974613) (lf 126450683002891) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957911) (lf 1026943871886327852) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 125359358984292) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 100064014286872) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 126458870415412) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497681093) (lf 118757188632596) (lf 130307497681093) (lf 130307497681093)) (lf 3424615)) (node (node (lf 125355399856260) (lf 102265050841140) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412634141899923931268) (lf 900822185827434554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999)) (lf 10470121524))) (node (node (node (lf 7527046286980775231620) (lf 900822189115768890) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 94566456131628) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1117012567778066504) (lf 14966972615) (lf 14966972615)) (node (lf 17249018081) (lf 8191327227616722354196) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 16443113520) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424567) (lf 127555698294832) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 1035933474257109016) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421873) (lf 9150422830154240180278) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 118757322850326) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 162730942447652) (lf 119858982518838) (lf 162730942447652) (lf 162730942447652)) (node (lf 1035941177416278150) (lf 123159933567034) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811091) (lf 15570862148) (lf 811091) (lf 811091)) (lf 125354795368455))))))
set_option maxRecDepth 524288 in
private def p35477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197630e865c87f701241fd4107808a041a03cc05500f101de02a807680fb015403e4101808a04022b6c61f0ad915d630f85748ae3187c2b845738c3e15ca32fc61d0cbd198e30e86628cc318743304f5380ae3d4a099c057026504c602b813087fb01241fe43ff80920ffa7ccc3bd1f313d260238f48a14f17643394117809e02fc08b50a58a96008a851c451093942863428672a13f1bd4375c76d0dd542761cc86730bb2077284dc5dd0666094a84cc16f02093d9634183331ec9425e2ee8456a12b149c0cf50938062038a848c145006203b2847c1730a3a0672200c04908011d2e0b985168e1f02dc24e43a58e961c3a1cec3a50cd60e72846c47708b5422e02680a5045200a402f5089817a042407c508784b2421605882aca107015c0bc906aa10305bc04f507f80420f8a355c0870116145a040c6ab010141ae05c8475013d4016001906b0d41018e8028062940f27d41a48a06a0fb09dc156503da07a0b12072c03901c91cb63c2872ca0f70164138809e9fff02047ff80faa0f302c483bc04704e6027a837c163009e41ba83ac08b013a0aa2839c4750a2d41c62418516a0df03041689014a0db022c15646af8d5e0202835c7730d190d5e33a8356a0d3021c04c82a88d4b1a940405067876a0f72832c03701c51c363b1870ca0c70264156506184420a92081c0450205417e022817d02011b160b1804f0d891c7e3b9871ea0bb077c82dc1b304ad03fe06380fea0b301140b781008e4b1c44392505787060ab2362c355022e1c3c3a586c4a0ab409c829cfdd203d40168028080a0a300cc11e904f83660762353c6a701013fee18480811ff6045a7c2c08109163e143525013806e404a105c30904153fc60238ff0a09b09d41b650438132410a825d02703fe1b6c3be46f18f0e1bc2824c29106f5411e1a18376a08b1e34382c7870e09410e04382aca0830ad47ef503f856a0b1c81ec6f90e3a1e04813503b8cb60c1281cc0b5055940de39987110d450fe60248473076a0fe281ac03701d140ce0588245054940c63bc8716a05f0d0c7fc46e38eee409a347c6e300061d2c347502d84e607ca815c6f50db71db436d5029808a031c08146978d2e1ce27f8c2731fe1409e3118642a04b106c24e502385360dda3bcc77b0ef11ab63568080a0431d143a787928e6b1e1c39a4fd3856a0b1a381c3771fa61c0a80fc2b5058940760bb8370a0370adc1a7830c8f131e2c3c48fe0a03311dc04f50138362076207fc04502f603fa7fcc2b520251b7e10680811ff21b7a368c7730da1405e0bd82e3020b01140825015807e02047ff80fca0270b147e4830ca0231e2c381500f858a3f7432146f18de20b1234fc7850d3d40367ab87508da718143698750a0171b3c804c7850dbd401e0cb83a6a00b1a943c1869c8d531aa404047218ee61c82801c05b200311c404f46b78d6e020235ac7730d693ffe35a87730d511ade35586b701f11ac63c186b09ffb00fc34446c38ec61b0a360c7850d813fee3608ff98f0a1a9a397c6c30ec61cba09ac05702693fde1b88275074d1a2604086a50d123fd636381848da71e2c3b846918d221b4a07fc2e301fd078e13a80b10551076e0ed800b03c53fce043808906e13fc60d881f29fdf011c13f81b103e93fb63c8876b8bea1a5634a876a9fd7188c34d86789fd301241da83fc9eb3003401081d8826f015c09b436b8c463d621b4c36b01320da2380c09b06d91a6634c87009f933f243814fe7837606f430d4fbd866a3ef234bc6970efd3f967e7869b8d361e227f1c06b08bd3f86311867a9f8b3f143814fdf858e3f763bb8fdb8f0e1bc2349c7790d261c5c1bb469b8d361dd43224fd9850e0dda7ebc63107da132a7eac6390c3a1a0417c86609f373e6c0114fd38d361c4a7e8c1b3006607727e7c62f0cf53f361bc82d70e261bee3c586fa8de71bcc1bc86930e2d3f2e3c48fc98f161bba7e3c0f505ad1afe34b86be9f8b1e2c3ba4fc3832e14d239ec78b0e793f063bd86f29f7f01ac0ca81509f7b064c03581509f7718247b64fb984f6087a7dbc5d51f6b10ec22b4fb38cee17cc251c7890f161d9224dc49b0116128a7d8c62f06920b527d7c009003e0f727d6c1b503660ca27d5c1b30476087a7c0c3bd1f01199633f86649f53038c00e81de9f4f0cbc1944fa5866619ca7d1c4091c153e8602483f89f3f1c8c35bc7630d6d164e2c485930c353e76048809700453e6e0da81b70c353e66024847907f13e5e024865d0c6e10027cac65b09e53e4e241809e9f230334257451182e614427c7c6370cc5069600f80ea833f0694043819e9f1b139c3324f8b8c3a19927c4c52108ea12827c3c0b5072a0ab27c2c7830e613e0e13b85ee9f03016c23c84429eff14ac3394f7d8a3e19ca7bdc6830ce53dd602d83b71ee93de62398049082a0ed41fd4f7782e6148423a85129eeb111423884429ee717743058f71866e19ca7b7c60b1edb0cd43394f6b8372087a7b4c6430aa61ddc3a9c7870ea53d9e3058f658bba19ca7b1c0710cd619a424b819508be3d8601c81549ebf033406b814e9ebb124424c809e9eb7188c2d485df1eb3190c33c87751eaf1e2c3c44f558c4e13743224f5381ae04ca7a8c6290c893d3e32285fd05893d3614b85f89e970adc19e830a9e9306e413c81fa9e8f0a5c1164f4583d207fa206c3ed0819) (ReplayFast.packedGroup 6 0x1a1e02081a90d0d46861ca82a4a33f15ec1fa519d8c5619e28cdc0b502e2027a8ccc44b0ce5465e1ca82a6a32b05cc04f51938a4e13aa8c8c48107fd463e13882a8a31b09c411a918b8366087a8c4c395070a3c0a1f7c0c102c200fc35386a9202a1a2c36883ef03d53d3e1bc87150e2e3f6c3bc8f4e8f131e243ba51878076434a8c2c5f523071a543be51818ba21754221517f82c2030408e517d80b209ec04f517b8baa172a8bcc27f03e53ffe01f8ffea2ef00ec01151758a8e455631d861aa2830a8c19985dd00da095a89cc5730bb2176c03f513582ea033c08348e988f223a2157c24b016201ea153c2af01120a9a870cfc10e2d3f961ac82b906453eae1a78fe49dcb01d40aa490584ea0dc247ac8f5074d240e2f085f491eb438429a48898a72154a42ec5e11dc9200e2c087490ea103b6340867281cf03b400480e68f3f200c3cf890310ba187444488f50ce5234e13d836e91131754469485d809e0144198885d11120ad418887090dd6450247dc27d1f5523d633f88f491d30ef41fd48df85920f96300855687b70f6c00683e4917b02cc03d48a1806a113443cc3b707b91e7e3cf877722a91e7e47a88d30f3e23ec2ea88e9087621e41e383c9117921e63cf88fb120a188c02788e911be135432087751eae1c143a980510aa214dc30088030b920c442ef888910f219e23cfd1550eee1b9c38288f50f3e234a419c3c71f6d1e7e2e9861f0f3e19cc401913522711e7e482804f00a21a0c450917310661e7c444914d86860c3a3cfc79f0096013c0268051229a200a8b9c04d00a244fa8b8c07522df04a40a9516b8c4614fc21d84fd22d617228b6c6830a5945ae2ef85050ced45a6159834905ad22f645e916789263eda8aad15509aa237a8b2c7071f823f4a8b1c2171f4d4586036845aa2bf14fc2e44879867624141988129064a183415c867310f21a0c1a488a0a26b013c0289134a2bb065c1d0515b887613f28acc12909fd455e2a18022a2ab24148a9c6230c89454613d836ca29f187c853514d8a7e01d43358669042e173c12c8e270872075c0ea81250045452e2a1854100454526149822ea28f0cbc3395145a0620de28a1c195031e027a8a0c04d00a20cd419b88a1106644fe14b822ea27b0cec1bc513b842e172a89cc331111144de10b8322a26b2174899c2b506210c4e15b834f062544c613d831f203944be02a80af013d44b600481d8a2570ed420b8fa0a25300d403c5127806e077a892c027007e028c02f875f0d631ac434e51238c3e077a890c5450b91447e13083750d5a0e941aa511d82ea033c098511b8bba117288cc4f71ea5445e13a82a8a22b017c86a818481f3059c16880f8a22703240b6813902614446053802b00bd432e2e990ca826b04c409a80d709f9443e154910d813a1272885c03101d144262948672a20f021c154510581720aa2852c54d2149440e23a8514a0c7418c0cd510187820efc30d4ffb80a2099c7fd50ff84ea0e0c87c50fd87760f721c9c39b072619ca87dc47307f541be125906ea1f302e415650f7806e1e143ad50f5871e19ca879c5d50b9d43c629f856ca1cf0db41b7833121cd43be13b82a8a103011484050ed8132066a875c0b9093943a60b8819aa1cf0ae419450e584ea0ab2871c35d013d438613a817f20d53e4e0bf8f92a1bf17bc86ec5450b9d436e1d483f0a1b3040400f8fa0a1af061403090d58d3e1b22869c3bb07c1434624190b0a19f11fc2004f9385063e4a866c47f07fd432e29f85cea19311fc7d050c7803a03a2862c2b50615430e1668366a1830f842ec845aa17f00840ef50bd88e63e8285dc2c51fb642e638a8376a16f140c28b4387870e19ca85ac3b51f4142ce32d84eea1630a0c2f74fad9f5a0762857c3b5080142b600981d8a1570ed41fd50a987520fca844c473080141be229807a84ab175c129425184aa19c41284ffd85060db27d4c033015e09347cbc14900ed3e362ea86728f1715a41f0478782f604123c2c01d01d51e0e2b481da8ef7175c12b43bb87760ee430d424f8066093c22a807a8ee70a0c1b742f58df61bba176c2ed0c260bd23b8c1651ff9069600681a480c70134031420b80a2082a3b6c26b20dd1d8e30e8f968ec300dc7d4475f82b642223adc03703b11d5630e8f8c841b01441064119809e046208ec04f02390fce02183f280bf013402f43f180860fc21fbc04307ed0fd602183f48237013c08d41eb808207aa07ec03f01f903ee01f80fa81f300fc07c443180a610c2030c04d00c1083e028820e8e9f1dec3af47418ef61d02393c77b0e4d1bfe3bd86fe8db31dec36c46bd8ef61af238ec77b0ea91b9e3c386e680071dcc00146a58f061a92343c7830d0d1c6e38e871a8e171c7438546f98e3a1be2376c71d0dd91b7638e86dc8e8b1d3c3a247398e9e1ce2395c74f0e551d5e3b687608e531db4394474d8eda1d5a302c78b0c091d263c5875a8e231c443a647338e221cca366c7630e911a363b186cc8d171e1434546058ee21812001c68d00051a2e34580028d0f1a1c001411782b2045a816c04720593ee602c8fb88ccb18743324f8f8c3a3e3a7d5c0591f553e2605b8f888887016c221407f80aa01fa03dc05500f515be30f856e83e7011c0f941fb808e07ea0fbc04703ed07d602381f483f3011c0fc421f80b2087a7b5c0591ed5)) (q (ReplayFast.packedGroup 6 0x169e7ed82ca8b47169c30785a2a537024c04281a28f170054002878aa53315a491d52978ad209140ee52958c4619da948c43b0b91092612482a4a513177403a845e9fc30d0c7f052438de21dda8f0c1cf203d410682086469e5b074c2ac4ed9812602140d18f268f370134029879b1a7211346f34d9d8f3a3ffa3decd9d23c24a24948865b0f7a48f42018095010a011c00a8005080a36dc6f183e10ad20ab492147bda3c24a249488f2d252a22dc32d8095010a011c2d787bd055a493414d8ed8a52b3cb48f092910c9e196c023804505e60ac445b85b10b5e1ebc3e6927f0f9d3cb68f08f2d25214a4e0748f26a52301146c18093251202140d18d9f0f960044002810901d2358a947c0451b054a36024928b87da382a929c33124a54a2642d87ca9faf129c7eb528787da39c2941c0491ab210146ab485ba3c2216c796c65b012e024c28a8011000a03a442b80df1ce5216e8f791e11e5a194c0228d8310b6011c6e1485b80220014074801310b649040ef8d631b6204240fe8d9f072a377242dc011000a03a442d80df1ac53cb692f8f2ca3df18e417c91eea4db012470551cba396077a8f0d1e124be386a935c29b1bb547869418d9d090a01249359269085a19448f0526b9faa1a0432e926924d649b2941cd9d090a0124002801324d2215c21692870b62077c9415287890a012421685b111dd4a0e0e78085012a0ab46d28049008a35ac9418da8a1770acc85d528585360dea941c4bf24c54a060238dbca4ff073c93c527d853621aa42dc83b03d2216a93dc1fd1bb549e64449277a38a0b1293ac1fd1b5d49ce6a5810b1ad549c66b8810b1aa13ade3d78047000a004c0ef87cd039e3ada937c047008a35b4023810b1a9936860238da0a4db01240238045000a004c93485b103be49b493787af0f9a073c74184bf1d6949be002801303be011c022887310ae23bc07a81cf1d0549b6002801303be011c42888db039e3682935c5af24cd49a63e588d909b622da6ced25f1b3a499446c526790e607a4479524da49a1ed2932c049008a386c6c084bf1c11498e14d8894a4c312fc458487191ba07a4438525f812e024c28a51e1812e024c28a8dec9e8737ac0868d729b3b025c04985151b393c9e6c98d53008a3bae0848d729c2b004400280e89b3b367491c8e149d4b024c04281a3066a06726cec7cb0126025c28a8f27008a3bac6ce925f24c221dc8f088dc9b3b024c04b85151e4e01147528093012e14543e58011000a367417c887301d203d46b08f3d81be21426cec093012e14540428011000a068c6ce810901d23582775c097012a012402385770bde3bac79e857b1e853c9e32d84251e4d3cbe78f857b1e5d498602480470c6e15142d2525f812a024c023804505da18e417991ef05720db292ec5e10ced496e1a48fcf24b30ddc92bc71b0f2949560fe8ddc9dcb0cdc77252538252053a928cfdb058d493e92083e0a49b07a43e7524b812a02141565249865a0e8a923ce510f4520be0e581cf105d20fe41f80df0f6d49163e787c107da1f22921cda703fa3742920c049008e48fe29e85a4a47b01246f2523b800a004c0ef5239812e021425051b58cde46d291bc5c50b8e167a7e6c16102c63f3291ac0d50196053a919c2b924630cbc192522f82ea0402916c3a9080e0fc2915c5eb0a8a167a914c44d244f0edc22144f789ee04da912cfe703e50d5e198867284df05ac1378356a44702bc09d8076878b0f1430d5221810a020c1db80390045487e27c8f80a43b09940f5521b80720f8a90cc199092e14ca90bc33702a248560aa80c9026d42268a185329fcb040417b4fa5865a3f92730c9ed01be2472728c0df0fb5237e7308e63097e394239dc32d0ce51cde3418fa48bff10ac844842e8aaf0f2439b84b90bfe180c2ab91c5058d1cde39b873b0e9a1be446f5213a4261d342a985fb0c02190c7ee82c8a4271bd43be82c9242317f4321520f82e245f2906c7670bf1482e3388151029e00c403d48fb8a7e432c47d85c8a41310ec22e51eb8a7a47aa43cc56f0ada00ec43c52078cd210d422d5205866e177403a8256a4070f3c1eb8022a4030a4411951ff86920de28fec03500fd437602d805921b947ee1cf91f9850e17d28fbc1c50aa547d638e8768a3e707a477151f18c6e47be340865ea3db3a2c76c82d11ded430602d80550036001c8608458a3d716b42b651e9845238f28f3c1cd0ab1479602d80570a01478e13286a4a3c303d474c51df892614d28eecf570cf1475602d80592196015400d80070baa47528edc5ef0ba147662ef8678a3af3f6c7e951d588ba116c24983e0a3a70b1c8e8c6f90f0219128e7c333239b187c8e5c5db0ce5472602a805904ae09442ed91b0a38f154c8e2c74d0de9470e15982c68ffb0cd402a80570ff947060e5900f8566403a8dfc34f06d546f63bc86428ffb065c0a844a5894a0cd43fcc055002e001c02b80e902a512963d384a50fc91e9e3d380df0fbd129602d80570fd21e9c3ef87fd056e0b1c28185010dde12943fc85050e7a18d407a84d7099946ee31a8fc6a3731be439d51b7800e00640ec45878b0e186a8dad12304b146ce0478083055946c6003801903bd46be250845aa35b023c04182a8a35709e40dc81f4a35309cc8d251a7806a01ea0dfc1bf0382186a8d2c1b103e9468e45e833700f1) (q (ReplayFast.packedGroup 6 0x3160d780c50d4701241fbce0b01d737fc2028e16818b031400084031f2900060d780c5000202540248045007a4b9407586a3214e0fdc6fc8d971af23564293910902d2381484884651a7600ac0538f871baa097c03185f1044a38342df8dc887ef429c201804507ee355c6bb8d95098a442496588db1a8e37fa1fbc3f70a4e38546a443f7875210142358097012a00f494188c91b3205a426290911a7e3e1c6ec92ab0e4a0fdc2bb857b0bde3862955c04d04be029435746a381d606bc06280491bca378c6c984050a4e37a2075d2e5035e03140008403009203ac6808d531bca378c20283a91bd24aac3518d392542052c95b46a38d46028c0158060a55701246f280451ae613142358097012a1c941fb85770af617bc6f840eb809203ac70a8d58a54314943398579812e0214169c453093903ae0008505030203140d782d301d6100c0228e151a8a13146b188db0af10b4e00080c5035e03ac85386730a4a232426282d2919301146bb84051af90b4e0d780c5214e000497280eb0ce6149494186830cb211ac0af88e311c22324169845ea5074a0c6ae42d3912a1e742688095010a00f43e481830fea0b4c944813f1fd60aac955876d1b0d429e008800501d233c22bcc6690af214ca46dc61d0cb619fc6ff83c911b6429c4644825880601146798d77080a35f46c185250cb64b8a075c04501d635146c192b70cb64a82075c4c5012a004c41292e125ce358c6a192b7259e03ac1988ddd043e4afa973c66f0ce20014009865b03b21cdc18252e1800a004c12681d8904b1314338840325c219c46b18db10aea03ac412885103a6236a972c0471c2a3532971c5790ce544269659108a5c3196c9524579812e02142bc52df8a4e48e296dc53d0ad94b2639487d125871df432352a3898a1f220d7c403002a00141ee8011000a03a40d750f5808a057c0b48d689cf71c6c1bb41af9ac6000473d80c524ea06bc87a84c5078e134432d84130e521df432388e0a1eb01146a24d5ba5461c4692584c3872e43d20d7c0011cf611ac93a80451a8a358c26284c30e2215a46a58489035d1c4602680531a5611346ad41af808e35340d481af008a35140b4803d0d521abc36887110a164b0c0f581fd05a235449568d54a587025c04a85770bc217bc6b244c3a4ea358c062865b098539ee93a80c51c2a012473d92bd8cb64ae620184eea55b0e0c925457f8bc215fa34bc6970c8d4a762f083492339235e28088d6a4eb001400880e91aa5498e3138644818b0004023801325b6031496392ad25724b5c9318ddb1c2636fc2028dfd253a49d2931d2b925ae141420184bb24c649a295cc0490a0a01147038d791c1612f446c92638a5a195c47084e50f913f7e7ef8642853f0254049868306dd03162018049008a4b7c14f8de51ae637ac68084071bc6415c06292c3002200149648f7e853f031496f92db000214142018097010a012402292e124c6376c7038d7f08d605a426292b9093a1754686879d008e36fc0228d7f0092381c01e867325ba3dfc32b88951b362384471829f06ea0b4c7f552b99c3a498e000850525be4b6c20192b91bba4af48e8905724da12ec96e9262a57314149708403012e02140248045093a4ae46838dd51af212f497252b9810a100c04b849d0a0a4b8425d840725c64ae46e992e59f1a1a0c93152e3890a004c8e89057253a114412d88250ce6195c34188e1112a238c7a69183204d4b8633592cb0a614b7e96d80010a0a100c02480451aa235646a98cf11a8a357c26284071aae415c9318097010a128496ec6830ce60e4429852db8806025c04a8085009238549568d5919e2357c2038d5721f2415c96cc4a10e6e0aa2956c049255a356296bce1d0812385a96ac4c511b103ae008800501d54b4e0e982cb25a347142ac52cf84861d6a82bc097010a415a966c789204d4b2e00880052593051c07152c780924b166f28deb081237a2961d2b31b254b061978130a57f373c1128824a57b012495dce0b080e37fa95cc0491a1a341c2038d04a56f004400280e281d70cdc07552af812a004c110821f255e34c41118d34a55f08941148da2a557225414b8824a3a30054002861f07c1415e227849c9a8f174c2dd48fd82520ae419240019c2a0002348d1d11fa515f600a800507c217641ee4579893a17642dd44c9839e215a261c4030b75000600080491ab10ec620181ad802a00141ee40c5880648e2000cd61080600043de926909e2357a000c0471a9a01146a28d53012e00f49578d4902b64acc6af85191aba4a0c6b18463080a02ac32d800107da130c26481ad035e03140268053009e34ac6ad8d4709f248a20d7c0471a9a0254042826b04be355482b8d50818b056c04086ad0d1a1a4406241ad9abe354c32d80471a9a06a40d780c31a961d443ba85690aaa190447e40c582b607ac16680f506060dcc0c440c3835e06b43024001808e35340228d45007a1e7447082d3255609ac16886a9202a1c8400080c3018a0fdc2be857925690b4e2bd826d0d521c841fb800107660ec480a82d3059e4ad632086050ee94ace08692b1897e1f22957c51d0a424ab66af84091ab94aae1b588e2a5531bd436d8200a54f14f42b75255a4aa370a395c72b0efd4a962dd85b90a7a15ca951c095010a16ec2ed82a8a5430cd4182529f8a72154294ec569224d) (ReplayFast.packedGroup 6 0x13c6a0813b1b150f7e0238dbf007a0e541c28ddb1bea097c05682d102ce1e5c35b43ad81f2000c2018097010a128429092a31c3503e600180010806024c04281091b3603e46fe84051c260eb40d185211c36131479e43ad875a48e207cc0010212366c686805f0126021407c81a31d4a0e64339824f880615f208bc6110c320bda07cc4030002017c0848d9b1a1a03e41cc8391082103e620180030002017c0848d9b01f2384c04980850336045c0f3c57d0006384c23192d71a1a011c6df8001017a017c33987110cae148c6ed8e1b04be02b40b484c50f3a238447185f1202a0b441b5411788c6011c6df80bd012a024c01e8013029204f419b83311a82362c10f804d004e029c0b08dcd04ca06ac7fd83ef218637d207ccd0d012602141ef9057247214847bf8e1b25ba13140cd813d11ad017e000805f01f2045c0858dea822f01146b940f9808a35cc00080db00be3c9c00184030126021408b80f9098a37b428e81a310b613c208bc00101b6017c79380030806378c20292df1bd103e60f3805f0002340406d8f270006100c049808525be37a423180f91db2066c294851d1bda05a43cd8411008e36dc04a803d0026052419b83311a72087c0538061022e371a07cc04700be00046db840301b63c9c96f8de9049e369c0d481e7002a001422580f907b9112e02f8001081f036c79381970fe903e6000879b017a000c01e80f908aa112c69c8de7014e01841d79004849f100c3c58dee81f3011c02f80011b6e340406d8f27008a3a9407c867283cf011c02f80011b6e340406d8f27012602140228027005e00b469c8de31b4e3ea412786730a52068c07cc38d05da3784168887280bf000c0008045000a004c6b980bd0af237a420284631bde378c2078169098a16fc6e8805f004e00b469c92971b4d017e36086a3080600040228d73017a15e46f4800308c610146f1840f02d213142df8dd101f21acc34f81e71bde011c6db8d01012a021401e857d0f16369c0d4868b075e379c22683931a72029c830805e8d83100c2bc8de9000610140d68de28d47000c2bc8de9080a1e6c6f145bf808a35cc0238db704be02b46ce440f83ce15e49638047008a37b428e87bd11ee103c43982ed067616fa207c7bd11ee01146b980471b6e0b442df40f983ce000c2bc92c7000201146b980bd008e36dc07c840f1bda14743de88f70b7f4b3447c41e78af237a40018463000201146b980bd008e36dc04a8093007a364c3cb815b015616fc35a80f90ebe378416681e701021a340c4c18906e60dba0f3c04703ce36da2dfc0451ae6056c36581848af3100c04b8085094215e400185270a4237ac6f684bb0f9115e60228d730006364c95987c91bd6131428c8dec898f025c04290a28983415c8e88097012a021496c90f8881f05a426280fa87bf0054002844507b906760498085000a066c0ce807700f2115439b43ad832e491a18bc39524950b3e04980852536066c2948249829219ca08ec093010a00440028143258201da079c0052159031626182a4800701240008403012a02140228d071bca35e405e800301e6381c08e8d970212056c07d86b50d9603141678e05062e028c0548d3b1baa4a842bc84c304910c5e02480451af2056c0848184859f01240228d7902b602f408480fb0d6a1b2c0558184855701440d5868a84df028c030411d809203cc70380451af202f4201826f023a48e4702411da53601240228d79070a37cc0b380471b760e546ea825f05a204740568487202a1db40268d89027634ea137c04901e6381c29380451af214747048169059e02f408e81970609047602380491b7601146bc8093010a423c0cd819d1c120e541c2852702d237546f98e0504be02b416884650f3a4052079c049008a35e408587c880070124001872a8187024c008813d062e04c2001c049081e38140628001008a35e405e8de51a0e100c00a8005000603d408480f31b2e14a428e8e09059e030c339811d0bba176c1ef85bb0d4504762328047009236ec04a80850982047412f826b1baa4624155411d898e011c0248dbb012a00f400980810d521b0c38686d1075a372410f83070b7e383408e826f1b120c7c6f944c7809201440298dc90b82380a260c095010a012405691a11ba90eb60d58265080607ac2bb85b925190b3e0248e050a3a38242328529008e36ec6838403012a024c042803d0026196c351857d0ce60e440cd814906620cdc69d821f009a009c05380611b92045e8f1869c80071344024840f1c0a03140228d791bca045c28e8e0902d2131c2608465000606be32d8e0a8007000c3e840c387220c12001c797035e01247028001008a35e405e80471b76379404a803d005e19047c387751baa030c12f80ad0d521adc00182cf075a181208bc049081e38140628de50002365c05581170092341c20184ef0cb619fc35184118afa19ca08bc049008a35e40ad80bd008e36ec04a8093007a061436586c90d6a1b043af80f9059a37cc1be8367060e0c5c08b8d88881f49b402480c5081e365c208872b89a6381a208c001009201146bc8109090a3794268865b25921042207c049008a35e429085271c1212f470340c5809203146f241af8c821cac20740c58092100c9348e0709e2196c93640018806025c0428001094206bc02480c511b737946f184051bd1)))) (q (q (ReplayFast.packedGroup 6 0xf4c2b94d958076117a6c4c49507aa117a6c0c6230c5a2d3a6bdc3d903ae15ca6a0ce6d1cea19d47394d1f8ef2409a68dc62f0692350268ccd1b1a3219d468f4d778bc246726adc16d013d355e1ec845e9237037c48d484d800221326a3c27105591fbe00087ee9a8746e41654d4183d203ca69fd0450cf134ee2f091be9a73188c3148b009a5f0bf46924d2d8c5e3eaa47dc5d522d5238e33691b48aff18ac2bf48d78bae03e2466c67111f52326236919e90b7029c030482584ea466a260c33122e1082e133820a84df06ec260418982f20622013c02704dd200e067922e8feb0d247e7479d816641ba3afc03f0ebd1d5633f87548f37174c8af41e782f2079a3ccc17922311e2e13c8f6a8edb04a4280472f82521cae27f861906511c46027805122651c3624186d184fa027a364cdab03fa375a360c1d304611ade0cb85328d4716ac32f865d0b42167c13f82e108fe44ac2b8869b836207ca345c2b905dd16fe0e785528afb17544274579839a2222292c27303f11446100888909ef1d4c36b44f1803a00240ef44c7815e3e5a260c2dd03ed112e0d881f68823110c86543ef8c2e16921f5c53f0ba615ba1efd1810b950ec62fc91830c8d0eb630c82f286cf02cc03e431783564872167c6310c4e18b467642ab817202d4297429f9c2e3e8c70e425f8ab2093e8fa85f483cf035c27b41ad836607720cec0a708ce018a0b4c62302d1047606b84fb026d04662ea854b0872172207dc0fb138e073c4eb40fb839607344f640f9842e094a079c5e10cf21e3c37f874f05aa18042c0405f8a7222242f08802805f00d403b400389aa2362000c001005e000c0228403008e35fc6b68409080e35f46bb8d83098235c494c80c4800300bc02f840300023e5494740c583fa35aa000c0f90a32149c022802f00be000c000840319e6360487a819d01f603cc0628d2c81e711ac0228085000a131c8d1811d1aee11246b383a91af602fc218872f02310316022802f01f233cc001805f033a03ec29385191b0243d46b48001004e028c0628221066e394488a40c5805e01140238d6d19e6017c04a808501e635ac0fe80c51ae10676201867120ae209207cc02f008a4a3c00188c901f24a646b540f9808a00bc201805f000623248e8928f0cb6356c6b8804701d707f46b6402f81f200bc000805f0006067408480eb257106a609d807881d7100c32d81ad01d506760178003080606740d484f0833b03e4017805f000606743e8865b01d61f2428c84c51c41067601784030c7e13ba07cc02f00be4af407c8403005e067470b81ada5be367a0d4d2a30f7906760008109005e017c0018403002a00140ce8653249e49120cec40309de00ba0b4c69b0ced03e6000816902121f14201800102d204243cb80ab02b6000c8e8805f012a011c0d4819d1a86370c22684551c2203e46ee81ad098600b48198db081f3042412f80f8835b000c1d780471b860004084815b015606a46a18797017a017c04a8ddd098640cc6d886871fe906a601390d6833b00bc95e805e82d3100c017805f02d206740d48f951b3d06a600a800525363a940d683dd072a47440238005002619cc22a85dd1a6634dc84e81fd1a6106760b4800308064744017805f0002079c29483b10352350c0ce8455032e0b3a0d4d1d10cb64a640d485650b7506a632d846301260214023867303420e440cd82cf066e0cc409e8d331a6234dc17f92af1a5e00b40d480ad04be0b343cc83ee83cf100c8598d9e82d3000c017800102d2017a0d6c39925350686261830482d3009c20190b3080647442be801500ba068400283dd035a029c0268463012a024c0428047007a004c6cf8dc30a5214748cc8e21072205a40cd83370662018410f869d23c6373a0d6c40309e6196c32c8d9f1d4a19ca0d0c4850806005400283dd0afa116a07cc0ab02b602f401e80f90309062627c813281f7149433940f98d961b1c35a86a507d603ea061c4af0c3500be000802f0006042c958402f800603e401783eb0f9100be07c800101861e5c6cd80471b7e017c001802f059a0b446fa81890f960a7c29a418982b6011c6df803d21fe376c12f80a901021a3404a8093031100be3cb815b008e36fc05e8403012a021401e875f0d66068435b80ab014602a47098d411bb6131c6fe83a9005e0aac6e68239055106860238dbf04be09ac6ed92ad1be9030e07c805f0006000420183ad1c2610142318dfd0b7e093c0d081ad02ce030c6fa41ad817a00f435b804d00a63504707844d0359068604a80ad0af1030e2018003075a384c2028dfd034205846c580c303cd093e00183ad1c26017c00080bd01f2118c1ef80471b7e024c16682d11bea1dcc18b824f1bb50c5e18b805e849f17c470f41a180be000c1d685bf000202f407c8e1308c60f7c2028dfd012e02540498085007a0684208824f1bea112c34582cd06ce0c1c35180811ffe1b0c262926522fe14440948d8a8d471a2c07b88d88d17017c00183ad25ae384c2028dfd000202f407c846307be112c1278093010a068420885bf030234340238dbf080600f435b81690f7a226c47b8d5b10ae376c0fe8f4e8b7f011c6df809504be15e67c38dda8897343405380ad119a35046ed84550e21093e049808507be06842088d0d008e36fc01e826b05a2059c12786b7015a1c446ed4411809a) (ReplayFast.packedGroup 6 0x3bf477a825d041e1b84361868d030e1dcc0ab812102363aa20c3c3271e2e04ec7598375015205740c353ad842e0cdc15c917521620c8a9d5cf9716754e9e31f925f0bae187c3429146a4bf14fc2eb82170b96173c02d861f2752497c9d5861f2752085c29f85d70b9e172c23e93a3274e184c02d833700ea35ec902843904b24bbc7c192410b5a15a4250845ea1c70d6c871525fa7460cdc094872b064e497c7c953ab8c3e326c9d4c5d70e6d4e9e02d83371f4e0c8c090812906b6027c00a844325b60e2c90253a3866e01a41518256a7434e8427084d3135525de9d184e109a625da9d2c4d509c625da4d0c4d509c626829d1c97309ae30729d0cc7909ae264a9cfc2971e9a0dec24281810a694e7623f842c935326a427084d718ed4e6e61f84d713014e6659b84d916a14e5e1a4836aa72b1394497539389aa138c497539189be13545594447888e19ca9c7c1210a2d26a64c884d313514e3656984d712714b4696882c4a71704a42814f259dfa3c942f88f2aa7130224043836ea70f2bac0e98b6aa70b0734563538384ea0dba9c0c34906ed4dfe2538c36a6fb46148a9537b839a3d1a9bcc65b1da94dde24984eea6eb0a5c9725373a4ae19e29b8c6370cfe139c9b7c5af0cb94db633f84e723bd4dae3698888a6d30f246355367892e123c04f46c580ba055205fc0bf0d8949de93b8552a6cb04a419247898c461e22961d2c30aa54d8e2828500a6c31b9c38a535f8526081281bd03709154b0e3a692c2a52f18a494b535d840e08b24d1c4e309aa268a7a2c7590dba3d128eed1dd0ec9020604086cd0a114d6e03881549d3f03d426d83ed1d3d4276159909ca6b304540a75357839e29fa9aac7f51f973f2c90e53538c5a18bc57b4e2183a63884118535183a63cb411886ed0eb14d3e99d85f8a69b0a5c7a6934ba6760dda9a4d1f50bf14d1e87082c6a14707a42c0448d891a428a9a2c1cf056649e29a1d10108014d060a7910b02a14cfe1409224a67b15b401d81d8a65b4cb463884d713154cee34a87188d4714f4351533985360ec299bc0d302054cd614d8a9ea66717849855331852617d2997c29307614cb626984e11345431e00590c6a6574c4c994c03502a54c9e170832296932d2428148d38652234c19253258c5631d2991c6e7039608c2990c29b0be94c7e14b85f4a63b007401084aea637022c28a4d1f9a3e4a5298cc28103e54c5e3348574a62b14f42b85313829e054c057807aa623002c01083dca2ab187c29e91548d270a5c349530f87a215ca6abc5d900e2355a986c62f0cf14c2e14992e0a55f0a4c9575309852608b2079c62f01e51a5e34b84b8a60f0acc31482d4a35f015402d8083012246ba982c0010f81003e02b800f25e94c0e30191d2a6030494074525da5de0c8a642d25d19094bfe7d085a2a5fb02dc7f14c85990a134c65d52fb8c4618a43128bc8a5f304041764b4988f6145226ec94909ba2d2297bc171029d4bd6192832700b24bba979c05700b20c9a978c08b234d4bbe15f82c100454bb622e80b309414bae14b8376a5d316ac33152e783260e8a972d2590cf13f961ac82b91fc94b8e0e582c4a5c3461481352df8b4a168496ec4811f413eae2ec8faaa5b7187c2ec83569c43388437452d99e8e1bac38c8376a5af072c90e52cf83a64b2631192c8a5970a5c0e990baa593409c378cf690eee180437852778bfa49da963c03100ed47168e28888a583169c3c652bf8c46189c65b52bd8c4a189c66352b9813604ca95bc61706454ad606d91c2a38f471c16552b385720d8c19152b18c3a0ae431c861aa55f072c11646938d26190a956c1d325570d2485d5243850e490a951c74d0af14a860e790baa537037c707529980760f8294bc2b325694a3e26a8cbca51b18e417c82eea5071d243ba513d830244f2936c5390c4a3da28abc5750ade0f648ab4fd986763f62934d1c50595499615c863b05e5497626a84df18e1493e27d861aa48b037c48943e585960b1425b83e4a2e345c47a8524383020dea91cc6250c8548be0e9921d85660b12397c3310e5d0f161e183c4a4270cb407651e3865a0ae41ac8324a3a3000443751b9806601e28cfc2b3233d46d61438252a34711c429651a1816601e28cfc1c50589466e256812f09fd46660e78888a3130ae48ba5181813a0dba8bfcfa7064605dc09951718566490a8b5c07304ad457e31b85a89c1f383c322511981360dba88ac33301d9442600088c4917f000445f50ff8002223a87ad2a50ae9430e0bb836ca167045489950ad803e003407450a7803a04da851c495013d427606f82c6a0df0cec33d50618c3a19fc33950578c5e0d2433c503381b604540a95015824205423c9c7930ced401624285f29f933f248624fff8686409c7e290c49ff73cf468fcd1f0f1d3fd67e586789f570f4c8f54fa98bc23faa0bac175019e04ca7d1c0b709413e5e92186469f2b16ac29e8e509ed716ac96d4f4f8cb6364a79ec62b24b93a9644485f51ceb07f42c04e6d86ca0bc2728c6370b3d38867e082ca9c332c5c1a48af29c23037c4914e0f8b4e1dda706c33b2599382606f89109c0700ec0ef4de7801a077a6ebc6070ce5373e0b683a29b93073c9094dc78546096a076c61d01d936ae8998fc9203d1e263c4864498230d0c6084d9d8b5216842d78fa09b33124c273852c9b2f)) (q (ReplayFast.packedGroup 6 0x151c7d054159f5e45d29a7c29b269e0ddaa09c5df0be5504601c83dca81f02dc80c5347a68e4f3a6e3c0691b8d50362e5878b0b51502e9ed82a8a8130d0c972540780aa016c22e540580ae016c28150fb91d243ec22b50e785ca186a007c33100ae0164046808f21ce003aa01c343160950060848d70a7ff185c30782f08b37166c30d53fd866a065c0aa53fb8686254a9fcc63b0b494fde2a181d50add4fd60b68136a7e705540a893f1819240d25e5cbcb18bd2686011812525e90b3e16789a0a7df30949f6c4d3187d3fd61a18ff5203d4fae26a84df18393bae6c98eeb1aa54f8615a93e0a7d3045418753cd83964f329f3c22321894f9602b805906514f4e1a193cca3d3072c5ac50a78cd60552778c34325d53bbe77791e91d713aee853821e9c8b016c9e94e3f82fe0c9271cce391de239141138ec29c7338e411182291c7d38e671c82251d754f8e1a4834315014f861a1830ca7bf0cf458052bd824e4af29eec5150a014f6e13882770b954f666ab904ea77714fc2b793bb27af00ec2b6485b85220812015c02b10b54cf630b81b526794f560bb8136a25b007489653d3876e008a9e8cd5f1afe1bce0848d9a87870f0c221411b8a7e046a133c6f3058902fe13380be87f709fc0fa40bf861202fa08fc47f07f5036608f814f02de03625e5cc19067a2f2a9e7c34306f14f3697590e1203d45a621b845685eb487417a9168a797048c27f53c98c224b7a960d2c10cf12e4631d93b70c352dfe5bf8b90a78f0d0c5b853a5a74a369a9e2c501095d4f0e0e581fea783072c80f53bf85e64ef6069861aa77714fc2e7904f0add4ede15d93b690ff011c04a887ea77313f409b4fc59f8a191a9d2d3a51ba1046e08d85caa76f0af401153b59baa13146b853b3850207d25c8cbdb069e2e429d2c1fd1b6d4e6e9d2939aa763141468f4c87990e33929d7c07508b54eb630c82eea7570d0c69f830e96eb0d0c1a48b74990f137c64353a789be2f7a9ccc3430615497e19e8970a4b70b0c1dd5175807203a25bfc34906862dfa850c1230a0540f637f878e9f9718e439540cb8196033430d4ef585f6197a61ac5290d092316045809b0345223e2d586370b491cae15e82ee8d1b05c41b642aba03e0d0c7e4420f9f96415a08dc5d70a7e0aac2b781d50ada00ec2e783b7023611f402d83370c3e1a3410786730d0a1cac29f861f0c6e17b4920861b0046032c91a80d502a613fc0b9912e8e57046c2eb853f0b9e0aac2b6856f0076075434683b7041e11f402d85ef012a026401181270e551dae14d925a8d1b0edc23e805b066e110c914920504ee0ab404280b500463b9406481508557175c155811b0bae0cdc30f85690d1a3dac850468d8a7e175c2e7847d0bde075c0ea811b0a7e175c2e7847d00b6025404c82770d1a11040118127095a1cae28a84fe8d1b481464d451f868635da08dc53f0bae173c23e805b002a0cdc30f8673055607540eb868d02361cac2b683b70886147c31d85ed248240f228fc56d076e11f4221820f00b617bc04a8023024e13fc28d851f080210b443c472b8bae14fc2e7847d0c3e0aac00a868d0236075c0ea81c50bbe15a439585ef23d61daa43fc04501260db4176476b8bae0cdc830805b1dea21fc45f876b088240f23b5c443078645d4158876b053630ca43fc05b186a497c220903d0002231444786c310fd40f619b9143004640f4093937d80d2054292fc443078645d4158876b858a1dac37a5217a286027c0349216986b175c19b805b050e095c0348c35088240f4000829b111d40f69be809e986b110c1e1917505620a6c81e8c349deb175c19b90611686213402d83370bae497c8c2828704ae01a404f8ef508824df6091850f00464af625684fea4bf191c81393989deb0a6c58e472b8bae14fc2e7847d0c3e0cdc33982ab0ad20054346811b03ae07548308095013217b414082830b721cac77a45a78b4e1d9a77ac443003e3ace18292f89d53190c81392bc93431894663472b80b611040118127095a13fc28d851f0dc3100421346c386860daa346c075240a10ec13b82ad010e065490b42ab866e0964129806920f9097619e90ba841f11f402d8611095a008c04a92410bdd046e19b85d70a7e173c00a90610c3e19cc0ea81d702360bf46f7418795e20d3c581411b88fa016c29f811b0882061c30884ad0046011c0248095000217bc2d688bf118a21bc43f834f1eb5061e220847d00b614fc30f81870bda163430d82c3246a00448a1418788fa016c2f780950046049c27f85230c7a48d430d411b88fa14fc30f8443003e0f0c161861b0b1a18f200ac3370a7e175c10b85cb24be0054094872b064e0a0c0bf90e6802b005408d8c9a802b046c00a85d7066e418464f415785362c9208dd25f0a7e175c10b85cf00b6172c19b80751af6481421c825904ee07541568085016a008c0928150802b497c29f85d7042e172c2e7847d0bbe187c22183b7078615cc0e293ad274e083c1588015050e09dc156811b09a24df40ab411b8556141468f8ca0802b085c29f85d70b96497c30f85cf08fa110c1e183b7275a0cdc2b9863f05fa071400a805b0442095c03481870235083e19b8fa7064604843b9418789a2177c10b8337030e027c0908fa7064e0ac419d836b02ad061e268828306460ac49d541579f2e2d6a08dc9a1060e) (q (ReplayFast.packedGroup 6 0xc9a6d1cd351b4608a46e254ab855a09428abc5d922ad52a695482c8a94f008400f82c2a94b17642b654a3803e12aca19c503286613f28c0c6850a2a18e48c054a1865e08e413a832902ee027a109c32f293e084c92e549f804604bc97a44338866143427e549d8bba0a84a0c93670866116aa4dc53f003e085c1608edd21963e9c23e812f0885526602c805b2195525e10b832f11ae0964a4ac0b100f14dce1a19373279d522e30f948aa9270a0c2e5549188fa42c2807c629201d523e5ae81cd14ed4d2614d9348a17f00ec85f83e0a91b073c0e58adea91709140ed54898c3e18742dd54878252478aa1cc449016650e2a42c1970a61520e10b8fa48da71b4c2a843e3889a0f8aa3ec42b085a51f42289128a903037c4f8547f89c626924e0c9c101be2daaa3ec0b3085951ee2eb94798a8a172a851c1cf20a93c6631990a29d373b8c74d82d11e3151de81593c2a36b0cf47a58377040e46d2a3ac2ef05e605ec9df8100a8e7074c378547184263e9aa37c27f05c24892a36c1cf0de151ae2ed856ea6934d242ac476d88761db2a34c48308f6448271fc1791c7d495692a8db0a8cf2abc6bb8aaaa8cb00fc0218d789b8707f46e154638ce20542a30c0210032004c005833124b9517e0d89126a8bb00cc45e545b9532073c5355459869e0adc185524fa49e0ca2a2bc5451299515631486428aeb17642ba54538bc218ac7d9540f80b209f4a075451998a135c4e053ad8c224eb25c7cc5d17b20d3c5c7544f82ba02ac357544d88e60ffaa25cf4b067a1c0aa24ced11dfe07f477151ffa4ae47fa86ac52d016e14c25b3c1cb039a2d9a44dc89b0bf1062e0c58afd03962a320c5c1cf039a29a2013c0a3004e43540c554479ae204346ed54459b5e04346b542e783f207d41738fe6843317b410c85caa8870cd40a841bf837e087aa20c47b09f2489aa1fc177063e04d27eec4d90c4e19047ee92e2a87b15a4a12543b837e3ee2a1cc47109390fe620a83f8875f0ebc23483f2a86f021c04d849c861b0adc1865435a0f63e94180543382f204c20bec17d02095006a008d50a4b7008400f925aa863176c2b6542f866e175c830542d8cfe14d213cc53d0b5615ba0f9c1b904f207caa15c1f9013204121dec479077a100292ccd7705364962a14c27720da3e0a81ec5d32079509e21d8502a4ef0a040fc51a381be494283fc50d234613f2378c6f10bf649da378c6f10c85078601d907f03c1509601d81e0a84707bc0ec5421840e1732a0fc47b088550762718932a71b4e4c9c6541b8baa03b28fdc5e111124d0c3a9833b0ece47ea8fac5f323ea15429fbc63b0a8a16829dac44109f94d0e6bb900d11114b5601d8e44a59319fc273865c85eb18bc17a4f218af63c82961c331064a1834933c5d506ad40060b68057016e4002920c16d026148b67f381f6a30709bc200934300420b9c0fb513b88d648b289bc05904f2027a1c6c469075e0fc20e0c21f038217221c0c38d070219ca358c0270d621d7a81ec53f0b9523be47787149e073b841688f169daf03a49e84ec58a8a3b72752c2cd06013a8609486190649396678d857b1e2523e609488f786620c92479c001116123be38288d9856a0c3245bc09300221cec33983350261226e8c18642910b415c81e8fb090e704246cf4857808e0114415c6170c1e0bca3e5cdb70af637923dec5e11d4113260228e5885ab0adc19e82d48007215c3e58001116e132400185ad11de073c3de88f7259223e2264c7bd11ee1f2c26485df0c2618ec43988f9237e0dac9858885067620ac447c32f226d000e3de88f710ae1f2c02480470b4a490429b88ef039e000c96147bd800222dc42b87cb0092011400280130f7a223c2d788ef03be073c74392d51dad223e29e8049008e223a3e5c4c9012e02542f744c991361f2c47b87bd11f2000445b88d911e617840248045099223bc2d88ea725aa3cfa264c8f9000222dc46c88f30c5617847468d7706763a9493384c900bd3a96023804505f20bb2746c5390f1a1e3c3c887530e9e1a5475248d98092011c2d785a28f97226c46c88f311f2189432187751eae1ddc7ed85e11aee0cec9858e8d10ae1f2c06f8fd29d1b20ac442832d1be73b7410b92b691b3000445b8097012a024c0428049008e001400985a30b5a23bc47c90270c461dd47ab86fb0a8a16a446c85150c7621cc74692e11be619d41a788851dba0aa40ee882b039a3b126f9c8f9008e012431190270eea3d5c37d854511b216a431d8e8d012a0214022867b1be6221476e82a927693b762eb913a9be721cc04a809300920c1c15b83711be53a3643988f9012a024c02482931056175c2e5821706e2221415b834f0cf637ce16b84c51be5226e04a808511360ab414d8edd11f2011c02485a3000222dc2d788f7204e1dd47ab8e8d0a8a21cc31d85a89dbb226c0428095055a23cc76e93f711ee1894321877d0d2a3c0a9fbc29b009201143de88f90bc23c3496a8e8e9dbb23cc44d829b010a025415680471dba178447c4f03853601246ea857b0be93a36166889b012a024c024804511b223e41b783490fea3c0c2628e8c80bf18ac02f511b80ea446a35bc6830d6d35ee2ee8d7a91af0cbc46b52098baa48227e6c5db27ed05660ac8fcca23f057488f4771809e1dc2351c6370d45506615182a1013d505e01c90fc8a8f) (ReplayFast.packedGroup 6 0x4672ac4cf151dee17c478d552fa7660bdaa89c34324b1539616d8368a05f071481754e3a9c65392a51c6290c462ec2a42c43729454b9e19a92e69b8f0cd46e351298c2a44a29e4c6092b113f463419484847b08f47e8507980aa41e210cc549043144de0239136801f006c00742cf8c7e0b3a6ccc67f1b314efe09c952ea1e3174c87849a18662268290cc2bd277d367631b8d9ca23f02a488f512989564f22379c10b0de5003e003800e859f188c16749a9930e26a26c4c6832431019e0338d888da317242e784810da13e6e0579128835302bc0d44e05806e3e6a6fcc17722f90e2e1bf838b0ce50eb630883ac982f37e460b8409080e37ea6fcd5131bf2102c70255898c1e185ca95558784fe07e22f2c28f0bca17d2ac2c287090a17e2ac1c14308b555ce19e9572ab03153c2da516b8bba0c848b592eeaaff18dc7ca923f254e0a0434d50af885e42bc216557da3560c8aabdc1ef038555e607a8d82aaef0be48ae55758bc23a3479e5573856e46eaab8c62d0686411c92b867a91eb1a0c19a88f522b955be2498456aadb4614321535981b64d62ab5c5e106d5559e31186432ace1e02ab4c5e123b9559e38d9380aacb17748a347938a723c623a2c62d094e132c3a28792aac716ac8f75561836e1574893555f80765092aaec3db07c200d422d555b83a649e2a92c2932a49556627189aaaaaf173c2e4827d0bdd47768ee85f2a277178489d498789be138c26a89868dbf014436f555580720f82aa9c0b503454406a539100a4d349a444451c7839e471aaa8c2f105e609fc7f3554f85363bfa366c5d30d9955360e991d98ea63f6c1f250538a6e17ec8ec85ca9d5f53fc743c615284d38ee82991528d6339947578e3b0d623a1a33ecfed0cf9552e28b812906e1552622f8442a5a30ad496854fd8a7e53fc2ec86cd241200cc11e94fcaa8f164493b5545807242b41f0422580ba08947775543a2023e823c2c00b0f0943b604490ecaa830074010931122ae0f82a9fc0af00f954f6341873aaa733e04a9c8426aa770cf41a78c26aa7311c4221553782a200c40a75535806e00cc0a9517f865e085ca4d801522fd54ce2eb9114aa63032409951a180624682a97c0c902da04caa96c03100f154ae88083fc82d316a42ef8168970f2dd45c352298b9e096423e9228a797143c9e552918baa4a427b2c6071ec954a6010821f04fa0462a93c54d29fd36466c68d9103fa363aa92c5e1049e15e2a91c5d7042e0cbc12c4e6d857239b2a90c337029d4d2e2499288a32b4d2c2fa4ebd8d2a4c82723c0df13d132ee2718cba88f7016c23d91949c833af47238e3b0446390272ac03f00863952a8fc6690ce20e7a65dc4d719755476249845e93730cb41d049a3934626e2a8dc179026d54666f58d730216354aa8bc6110c320bc2a8ad3b30b954576341833522b9544e60b8e06aa2318e4a87c80305e147d62ee849ca27714e48fa4f43808e44ea6c9cf431b25427e84f82c4aa1b176c2b9550b8bbe40f2a84c3492a0f409c3c08e7b853639eaa82c5d3043a480c878550386924baa8fcc5d728f6094c2ef91f8aa03175c10b85cea9ff10ec87954fd80ee02cc7db52d5810a4bf405b92d508b553ee334845708ba53e60598076a75f17749d754f78c2e183c17754f588ca05ac352501981ce3baa5e5c0a9203125564aa8bcb06920d3c4b04ef3866a0e8a75ecebd1de6089c7634ebd8452089475e54f38bde11f42e754f180aa0cc4a78518f816208e48c74449889201f2a78c071134153be21a94ed8baa448289dc1b122ed42a624e8f6509413fc60f98ff104b142062a785b69fcf3f9c0fa501984c61aa27cfc463080a42a2366c53f0ae5166e05c86cc871b03f47cf838c8b3316642cd4723883642f2366c2772031142e399848a88c312ec89d850b0d9a1c8a218c0b521010eae23083ab08614ef606893bca2ef0eec8bb54eb819e0402a74d16511b1161e2c68586a9cf0cdc03481549c274bac87092e2982f37f42028e129823304462b4b8f971e305c19e8bc8a9cb2f1462c833d1825538ea718b8d069e2f5aa71c34906862dea5becb8f06920d0c5be53e3a4be2a0c548834f155d497e9f18a8f067a2a725e5c95524be260a4aac95512bd2dfe5bf8bca9f4f2e2c1a78bd49adf0cbc7d34d4f9a9e042c6b754e19212037c4e354df81be2cfa1f1cd0507c63422692c4ed1a4953760058078a127051484943e3806a187c1db83e29a5f187469754d7a9ba1874a6b54dd8c3e187426a81cf19b9536e26a8c72a9b3187417e8d00a9af13545b054d58c3a0c1468054d38c3a0bf46934fa79f4e05dc19153fb923e037c4f74955a7f62552a68ce1113e5533e0e288d6a99b15148af54cb86860d245bc45138a264f7404f54c981aa04c2a63c91309a6245a9e3c349278d2ff65fe8bb1067a3102992c62d2649531619a80e6a98721e41ed542587c20084a124415882a15b2a60c05b00b2015c19586190a0547fe8ff87f4a97f006c00b84aea7bb0244046805b00ae4f72a5ec32d27c952ee2eb90dc9ee317747b854b98c26185c2cf54b7a1be17329a3c2b5268d52d630f94b38bb61cdaa58c5d9235e0f4ca034da385724f9269bc05900ae0ae47d34d319b4652c469882231a6d52c611282271b490fbe30983eea3b70244047805b00b2476aa57c05900ae0cbc19354ad865a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c81c87bd053636920adc15b012a011493790390ebe07f4939475f808a49c23a3c0130d9600140ef82a50e8e0372363c6cb054a056c06e8045002620ec3af95950d8d20ee925815b008e0114075cd91288e043407594448ebf449c3a3c5b106091b2e92580010f7a012402286cb053635c49308dd48d9749ac3de45098ba64182152c013000a14240238085012a0a940ec92548a13025404282ad02b603743de80450536142418286cb1b3e3854a0046cb812602140d18185033514260238095010a0ab491d925482b71d7c98280030a124b2406e93050ebe1f243de865b0b5e492c3e7829b02b61f52284c0dd260a1d7c9b887cf0c72194436544a9866223f21f8c5090e8e1c8486d83f1095212e23cbc049008e37042358dba8ebf0c1406e46cb812a024c1b78577012e17bc3de87d50f6a17841a48f348d8f01146b4810b1a911ad631f83048d0f011c0fe8dbe89970cdc12943b38566568a1d6c33700ea177412d4185866e176c830415b812e025402480450bc217bc43540dd81ba20ec3d740dd90760eb43de927501ba038444e87d10f92129c0ad8049008a35cc2628de482b7134493187810e361dd439e86270f2e011c26584cd113e0de41bb815b0152061436586c70d6a1d7c6db9171252e0ecc343489f808e227c6db489d8fa222743e4489f808e011419d82d105da1ed244ec4d51bd520ee1d687bd00920114008800501d254647758ed90a3a20ec42f88e101be21467298e71098a39ca41dc005002203a4428883b01be354a41dc045000a00440748eeb0302011c41d4851808a001400880e92a3213447a887771fb64274428887f81ea35ca41dc83b10a20bb47aa833b228921ee7818e9690af13bca8c4755808a3bac98243ad808e01143aa83ad10ae4ac443f475590f61d543de889d0002227c82b8ebd0f21227e02480470bbe1784a6688ba913b1d54884487b8eaa474243bc6370cc1211627380028eab025404282ad0f7a024c023804506de21ec3aa85af012a025c2f78085055a211443b85e124fa3c02422c7bd012a024c1b78085055a0d24422487b90f60a6c8f6486b9d1e3c3425f8f0e908b0a6c77b47558eaa0254049836f0002227443747bda1fe1ef404a8085008e00140098845114a1d542d882ad03be4e923aac75500052116751889f0f7a02540428047008a0ab491c93a50eee1dd40e28fdb1eae211443582ed067635dc4544845a43a2112751cea30f7a37ba751c095010a001400985ad055a077c3de80472749227602380451d351ef63de88a8912b4a4430a915a8f7b000c3de830521fe025c04a8049008a4dc4273889f0bde18ac2f088951e763a8c262889d1e811ef687f8097012a012402288951e7e22949b88ea7113e17bc25d84bd0f793cfe26a88949d4f225487f8097012a4dc444f85ef0bc218b40248045113a3cfc25f8ea6913b16c4aba889ca6fb064c9be54b98c3256f499fc21d06514ca601c93288643085c8b183270c2e0ae40bf87731db906fe30d8321037d169630b86130c32169499f94b8ab933afc32d8ec2ab8f3e643cd531787a652922b8c5b1262e16c432e860f0ae1523e2a181b10add5236a46948e9ab7015c6ad4e37844638daae2c3e107ba176495353eda7d64fb2717c04d00a638baae1c32f0645528e31394a2934732ec4d155c189763a52adfc61b2b7b12b42558022ab771774a8e511f80a6447a745cefb097e3a2aadcc5b12b4156de29a81730a5956d629f95b1ab26555a072d06501ca15caad6d0cf084d5636a80847d1db9533e01981dea72b0a1ca67420d8356099410650ef8bae153410a85caa1530cbc10b877a8e1b0164386431d82ee0c74a64507d817243bc23b90a920f94d5e043809b0941281e503958d142947761968322a38b417c17b50e7839a4d5a790c4d927293b8e7988f211dc520ce21f8832a0570da497788d294974edc8734a25812210fc28085031f2618542e848338a1a1402404c3cd22d1201681582048da7085c81e46058c26185c2d0402f88b600bc22b424d839e47148f04241866e292cad8833714b60cdc5298337106628d452584a713e20cbc50982b5066628941268a5f079256b43698337148219c429b843b29fe4a4412085df08b6299c24291dc849b0cdc4198a41100a202430285371af60cdc19794850ce2093421d94ff08b60854108802326ce12b409594268c0b0cdc5258333144a129c4f8832f14260ad430287130536411c5334833866e296c4198a52ab670f4ca7e4833866e292c1978a131482124c25389f12902248426b8fd30dee1ce441984b8ab6318b453355af839e4b42ad6c34314cd56ae282862d0cf556a621d94ecab4f550c2d448ef822a23ba0e1c2150a9a070aad2c3eb07a616e2187c207061d44e69ed90f8849b35ec19b8241049a44e445090f2a5430a6c95055a38c523f7aad0c3d321e149462fe9250ab3f4f1c5f5559d8b5a4a9aacdc343206123be4778378ab330f4c36651ff8a5a14d428291feab2f11f422151ff830247faacac10f1a8b04346a251d780aa0942818c3792062409a86ad1d70e2905be298816f21a9564e2f69120882b106c20a5591aa2e09fc1d64a07940e5636ac68a27069e27da86ad0d5033614c2a40d48112414f7e9ef8b14ab1f2c0c80d8af0861b0cf4186558d86860cf4502558b943e0d0c507519d9eae) (ReplayFast.packedGroup 6 0x54a729c13728853916ac292889c2b48748e181c51bf3036c6fc4e0d83a64b42702d5c91d8d37e6772924307591d5619b87549bbf421c1294dc5a94e550a6e0cb3524da2cca47ec6150c32569a3e0c08d0132026c0bb81710f8223f422994629b6b05dc97b407d816201f26d0c0f51d39000600094b88e1b00043864d5b8002356a6c3c0012b7d361600095bc9a8f00047024a2580022892525c001149534ce000902a8da300043684d2d800237e247ac00111e92e46000916a93730004a82447b800211ea4d0c0012a8123f6000908891e70004a7848e18002400a46ec00122ed166e000859a91930004a5048bf80025272109c001042522ee0008b90916f0004a4f48b18002452a289c0010a2522a60009434914b0004a07489f8002497244ec001283121fe000900090e300044d0486f80023912435c00121c5217e000936690bb00049db48518002485a246c0010919213600092ee908b000497a483f8002455a41dc001240520be000920e904b000483d4811800245f23f7c00110491f8e000912e8fb700048a147d780023e4a3eac00121051f46000906a813f000404f47cf80023d72011c00100451f36a3989e28f933e642d447c5890a3d32318c5390c624daa09ac1350a011f06000809b286e42223dec00100ea3b94944911b2002054a3dbc377040e0a1c90247b589de3f423d7c6fd23751ea62a2940c8f470cd4a0d4797840e172a3bfc5dd22291d7e7ed82972171131e01a84c68eab177403a82588e8f0ccc1d34321865e0c82365c217256e5402364c5c706511b1e1988ea127151afeaae8fb6863f1ae418f94268d73175421d94ff0b9a151486846b3a2b61db430a86908d4b135463c45158906145218cc0010ba60d5ca4c853f1f1a0c64a7e469d8ece4c7a348c43b29fe50fc2804319a9fe0f6410e83192b7d1a1e9b48c8a89930004ade93b50045118e198916e881f186c071c0012149031626a8b2a81830a6c8ca4097a092025699d931e810b081ca854049887617548ad85011ede12b4098404786620cdc5494045a7ea055201ec16d0272066a009c2e103e5004605a8d46800b02e483b4003a77a0402000c0030026021401e8047008a025417c80010f5e1f249829371249a001400884bf1d06073c3e685b11d11004601e8085012a0be40008003260a4dc49268097008e3adc2d88ee8800b004c0428049008e3ad40e787cd0b623b9a000c095000200f404282f90022001407480c124de135c001808511624dc443840c1800a00f400880e9012e000c009804527a2103c0cb924701c5025e04a8001007a021417c8011000a211432d87c1109a23cc43780e901be03d42644095818a02540608002812b021401e86810cc218dc04a80970bde3f5402387d50f9e493442e40c58002021442280c50f81004e01e80850d02004a207c03d008a54641ca93d087e3141470642f39e3a3b842bd8f2a85a31a0c19a9006810b021445f82d1010a0bca1c6c0df0d210bce271803d09de1fbc179819700050bce0228011000a3b5a168c08526090a962828fd0853307f467d415b86020e720a2c1e901e5004e002801302b60762088c5d70b950216042800281c7011c06ecd4b1a9a07f46a84085812a02140028013028a0aa40ec80dd0f521ebc14981cb1b49037606e814501c6044406f885e8223038c92380db008e004c00281d9012a0214154803d0d060cd40cb8ef3029e3644088833b06b20454087883f1f8a2362071c013000a076404a8085055200f400880e3032e03a40888047007a065c6c883350d06021400293fd1a96053c14c807b105e176445b40e3802600140ec80110fae038c3ed81cb1a95051606e803d028a1a0c0248047008a056c2eb87370c1a181c304861f1c2a0bdc19d83850706364492a85b505321f447ad87d485330114679810919e1056e01e8333000a004c89191ca828b037401e8683028a056c145c33302c3175c339415b812a0214023800500260aa40ec93a4828b011c022860d0c0e0bca06ec0dd0fc600f40cb83010f6a38547934111812a02141548047008a001400987af03b20444a008d9082230a4c40840f1850e226a06ecea5008a03740a2811101e221fc47041118022001428e929281e313447a88403008a21fc3bf86bf0eee1cd4022816101e2056c91e40f181e23a640af811082c3103c01e415b9bda11ac1f84145828a00f40ad81970f45056e01e86830a66124c3e2414581ba1f44268803d0d06141428e87d5259a34b419d89b90f6d03760a280c128aa1dd47ab86290092011c02287c901ba3a5c7708f1d05a2131433d87d4828b1f44060c03d000a0114a8c80110182364a07ec4e71fa9037627184d50f91031600088b1007a0214024804500220014074884d00061d54a8c80df032e423c42840c1832e038a01ec0dd054a40ec3a3803d1b5e1a1c9258dda807b025436387472072011c022803d1ae2024e0628d6c807b025436380930e8e056c81c80850336051409c80030f7a0124023803d018236d46dd8d851a66368414c828b009e0584845869d0d4a118c3cb85212501030604a86c701261d1c0ad9039010a066c0a281390d960a9406e80490ebe07f46ea8d87097e030416681e9060616bc46e40c1818205840248dd5000203f41c686b30d721b2480487251192377c2e28d31041a37123afc0950d8e)) (q (ReplayFast.packedGroup 6 0x9d48834d9b9b3e3d3c6cd5273a506190a937c4d5187549ae3ed9536a4c70ae4a42885ca4c318943118ce2a4bb0a6c970524da03e2dda925d4a30c85491e02c805504b1491626a8cc2a3db21c48f68022a1b70cf481140c589be03121a3c63f0b710b5e26f94da81ef0d1c07b82d688b3436c22c5243877a109a2bac5d9254a15d28e0c629238148f63bb8fdb25ad48ee14d9046a457081ca2c5229839e487290bc4852671230e461850b289d483e1498aa2a4073b948fec3ad00221d528f6c1251b6a34ca8e8c1cf039a29b2722ce450759472e1e484b8a38749144f15181a1da1f8a06cc103020a034406c517d86664df28bbc62b2ae9268600c89a0907f41ec41f4fc38d063f0a365c32f0d9541ee2a0907a9c5f013c717516fa452172a8b5c2f92a21456603592d49deb19fc77a48c980aa23228abc5ab2afd26e602c89b8844b0a1c11249a180162682230c46b08c1454e0bf9180916f530445b514b8bae525a8a2cf3b28a1450e2e993ba8237175c08d4213a95e084a44fd2f3113d44f62ec856e92cf1354271896691fb184447e46a589be1a92897c19727fa0324a215109869e2c22787c0871e1d43fe334866b04a5438e313862917591dce0bb87728c0b186430992250c0943860928022971f04b45c785010c3238fa5c7c12d0a052df65be8b8e8b4b18342d250df89c625724dbc4e3136d436e00680769dd30cb4774442fa2a631021b3c367085d3d467a8825281e318fc07850d18d5614ca85cc30122b942963118678a11f045402e9442a11736140958502a1133a742975087866e4732841c0c928c541ee1e894a4a00746ac801506b81a60bc281dc033006e0552815c53d247e0ed496f50098d063db2803cd8509f93f16a79903c819b03348ba417b8c1e185c30a861f2aa2031c080809902f63f12801c1f504e6094a1c3c089013a127a1bec37d070d40061c985329ffb46aca8a4fdf811642ba7e2c54303ea53da7c9c66b2af93d7626a8c389eab05dc7fe4f51a372095a7a2c617267a15ba7a0c27305cd38ee8a987810e361ddc38283431c764f9c8234f3f89aa51fa217d1fd085d3cee27184d5134d2e465c884a89e6b008400681dc9e57002403d4f27aa2e3f9a787c18d066a048c786d53700f6510a781c18d074107060e085cc9d6f0cd40aa45a3810e4c6a1b2c36306ca027a2a3c5a30b4211fc2a34eb584a6533c12b4df389aa138c4a24dc189aa55625cec4732a852e4689e9252945f0f3422b48d3a03e438482343f18a1a10fc27e430b90060bda152c1ef27f106a61b0809e82e30cbc6f940f191a606a45ce8171061603c44f192cf139d03c615280f108761db41f886c681e3319427780f0854b2cb49678ab481e3065c3418623054a14d419d848501e22e620d4cdc111a63ad45ce830b02e21df434a8f0303522e4451941a98bae28bc341873703523ada5c8c2172282175c1968ec52976177c2f585ed21be17d44358439050e47745c894ac8353085c1968ec523f2177c2fa836b050e0cec85494ad074600cc0d44f038efa1a543bb87530bc222249ca85f49d6f085c196860d0c120c8cac68edd06b617ba6e0c30b02e22e747818eb718ca085c3aa81c50de23702781c7fd065a175c10b953d2746183430483232b1a21aa75bd4bb1d6d3ba6435889e9d6f175c10b8ec527463ada5cecb9b11a60c2c0b88eb50eee3f6c5988b9d25ae2ae25ceceb5146222e42eb821727462e746448ec51d6f17ac2f6886b013e0484a564b9d8eea3d5c79e85050e5e31ea469ceb7191905c61858b9d02e228dc50b90270f021c6c3ba86fb1eae0d2482b929d06ee177c469900f03fa4c1a773cec5052e2ae20b8cee91dce2e741858171183e409c3ba8f5720ae177c3c0871b253a51b4469cf032a0629ba0b8c1290662409c0b88b17259e2a7c469833b042e0c9a469d0270eea3d5c1b58d770bbe3b1461141718eea3d5c094800f06621fd428291590c324d9446981712a6e0002781cec516653ba67738b9d061630841a48c6718f631cc26a87890a0a1db2773cb9d0616323475a87771fb62cdca3991c3157a036c63684c119012e764fc8b9b17420c2c5ce8a85259e2bca5cecba10c462e7457986f12ada071414383ad17292e762ef85e11d8a2e72770d0a316553b6622085c89daf0cdc75ec07502a10e36271838c9d6f51b459b4c6381b60454a904b998d06065c779430b86162fa45cf8c93069e18bc63f8c630e162e62185ceb71dae3b641858ebd056e3b8426a862309663f7c5954ee1a2a61ddc382901b28b2045410390a31d5e2ca2185ceb71d7a3b6415b8623061612cc7ef8b2c9db33b5c75b8ebd21462bca76bceb71d7a2cc481f80df13193af65d08b370c520adc7ef80df13253ade5b88b0517d618bc1598fdf01be258a631c7950cf235dc2ef8c8f2b5231aa5ccd01b28b204541038eaf18d50c2e5cc8be106160d3c640430b856e18a432087770e0a0c2c1038c81237e177c6318d3b18fa15148bd48f5832e1ff447a8fd0854b0a949664eb58c86409c3148ba09d4f17ac2f6809e9d4b3a945c18ea52a762f3223cc5eb245611e48904ea5ab3e0cf49e38ba08f931f248904ea39e8a15e2750c08922193a76045809b03353a6601a82ae9d2f048444e4e8f839607345984d8da88a3632744d11707413a0e29c91c69ce717c46e84045808a) (q (ReplayFast.packedGroup 6 0xf5c1f585d32b3a108c1c5853f2932000478788b70f520f5c41d8d85024e2d2245bc32d06b23e9410e88b68f5349ec3c581ed83da4ada279cfaf22ea05520dfc1bf071618fc36683eb2b4a37aa0dfc00107d618fc0df85b90c760ccc366838b09e6174c30f84c304b600d487e82dd24f506fe3668faf000245d4988853f0ba6187c1a3863b0c7a0cd49958673073205548d3803501120f7497783b9037d18f651d838b8c7e0e2c36683eb0c7a16b44d4463d8d0618fc2dc839b0a0a37047fd8f3a8717174c30f87370c7a1b341f5838b084637aa1c5c5d30c3e40241c5832d0c7a1a0c29f83eb000218fc2dc863b2a821ea42c893a5221e40042828169148518f634186cd07d6000431f838b065a0e3c1c8863d16ff108ca28463d87d616e431d92a48717174c30f8f7a80030e2c5d3838b174a18fc2e9863d0c3e402417e91a929321b34000959f282e1e3c5bf87792b3a4bec32151a98c7a18fcac24d33856e0c42631c08528b121ee103903c908b2c54588929d16050e6e21084230a590006804833102525064994884500024f2c699438bab7e18a431e8337239a190c3ba8f572b3e56f431f83eb23520e2c34280150c520cdc8e686430eee1c141cd928f17f240fc631901a87171b3431e95bf07d646a43148337239a190c3ba8f572b3e1ddc7ed85db2b7a187c31f868507360e2c95a95208717569489a927b072e0e2c43d439b87360e649d2559f8c7a176c30f863f0e6e0bf4a0b801516fe5674acf55bf8c7e18f4ac295bd0c52190c3bb8fdb25ae2b0aac2c5d30c3e4024ac255bdab9e2cf431f82fd0a7e0fac8d486cd0ba618f4a0b84d12b7a0cdc00a811b16fe567421093a5285200448c785c90a5e51040a84b7f86d22dfc6f0541785fa14fc1f591a90d9a174c30f9585066e56fc00a85b91f5e4c4416193a502364f6c008918f055a0554a0b92210b1a4482ac2d58507d5573e2e9863d0c3e402459e463d93f628ec31486430eee3f6c4f282b30c7a187c97194b313a118f61f5863f0d9a57441e8853f2b7a35eca4c861f2b9e10ec94894ff042a008c6c2850301aa361c2c3863cab9f18fc36695bd05fa174c29f95d306d2573a09ac43b25225404aab8483013604d2ae9c32f042e45baae8c6cd2b7a452c1b4863f05fa573e5038de0ab9b2dd475283ed16f9452e8a595cb806a548aadfc3eb0d9a108cad14347868e0faa76fcec91dbe07f477b55bd87d618fcac2c2fd23525612ad3c43b2522555c5c38477005d569621184e8ab470bf46f54ed980d201bc7538ed896ff2dfc752559f8c7e259c79d939b0a3e3702acacfd1084a1ada952c5d307d613bc952927b0b221ea2993d1ab264d3f1629f83eb0ba6108c153927b23563ff40f68fc4ab0b0a9c9d2557f891a117aabec8b11b0d55d6041808f055a4722a55c05900aa020c04794aaa017217ca7d87e30a690836805820c9b7736ec0fe8dd48f9315143e4555185365542ab7c435013d55a66cb85b8aabb0f442ba55598a4a3bca362c6c5046555461498aacaa834a942dd553b8b5a4a92a96c7cf0a6954a630a85c8aa2b569436652f586064bd2a88c5d303ee46a4a47550b85360a4c54848cd88762332a82c2932ad953ee42f845aa88f19a4a7d9407288d503e1ec8572a73b430c3468150a15f4e748574687a81e1a1a8d0c5cb0b9a152c22146e1aa5a468404586e0a60b4c141924ed9a50201640718ed90045128e31f8dc112ce4e6c9c691450a3e178425154f78906555aa78c5e1263d490e9218456a9b70c34a668f4aa997081c7574bf989aa2fe27d3c42508463eda5fecbfd29963e9aa66c207022a3abaa60c3d10045128e251931ea973178451f54af8a0a52862ef8894a81b00e4018940ca93f4f2c04f436f8a8a45ec3c585a082ef0c8c1b7832302ee0ca2a4ec6850fb6054275dc5d5010e01ac7df845b08763aeaa4bc09d03f551fe2a2878b0b32172a439c8731ac5514621085348b7b15342de5447878a008aa22c5452b26462c2e7543fa87e0d3c1a48bcea87f2dcc1a18b848b7b038c2de8059250150d68f28d8509fd50961e685d5087255baa0cc129095611042815119813a44627cec54b2a524eda5fecc0d18a60cf45e04b878112022c2f745bd81c6170c2de808f1f392dd65fe8b87069e2dd45e853bd803e4ef25bfc4df16fd4a4e2ea90f325261722a07c3c91955503624985d508bd502e33f8660a80316442e553f58e3a18042a953e78136555a9e3c21f256d4ef62209432a77718acab44f9d8a964a047ce85eea76f10e48794b49969213fa9dac39b28854e562eb825aa6fb175495b536b8b764bd29b4c43921954bd627992f4a6cf021c1b852d5a5aa36fa9b2c5350a6202e423a849ca67b0d3c49152bba576387248fc1e9123d489e9139556a67738746ff840b1c2d4c6e00f83e08f8305fc3e0417b8a7a05ea983c06b094121ce4398d82a60b200c17652f79f3246443cd52f5990a3ca28d4c1f32a8e40f27f7cfef23520e7a43bc68110ed36e66dd84071b714bbe366886f21954b566de840b1b714adea7985caa54b3e642c7879aa52f02d4a05529384fa087a941d2811f0653cc2a58f9ca503172c2e6805b01c549f62a2915f1f321742816d02d22f20e8a93dcdbf24f636ba93ac569284947c623a8530a21f02e488751078b5647c27a7c6d70409367e1d383a1120a) (ReplayFast.packedGroup 6 0x446446447e1a8e618a432187810e361dd437d92fb13990b5631486430f021c6c3ba8f5713c227cc9c09057253a0a5c2ef89ef1d8a271a0e4c1ab03922772147c2b104cb07147ec41c9a4ba51cc41c89f7139228143f28217204e1bc48b78781038a1c6cac241ab83563c340d58a8f044207243bb924a8393492c3c0871b0e0a3f6c132925d140e27d450287e106f20ddc966836b218a407c054828f02be179c0e486de84cb49744fb41ab951e088492e88391a72190c3bb87750f021c147ab86fb0e362774577884516163d2c186833d05aa0adc0ac837906ee01040d5826501521b7c4f985e720ad211621d94db162a4e5ca0e884495df2c9c581958f163a505c08a8e86951f497441c8a8f0c861dd43c08f570df61c6c577947327c62724a3392fba5f6276aa33caaf1522519c2a2941695df497454786430f021c6c3bb883915de564c58e925d140e1a4c4e355938e0a2784a6d8a6b2a062c52577caf116022bbc7788a68ab0b548c7ec8073109955ee03983e0aa83415ca5787f4aa1b087444f4a8f8c4618a45478d38a2c315142ea93ed28a210eca42959329da53fc10a80230f823a9c2469160a4bb51b492e549f8bba475439b860d0c12450292ed25d13e50c4608a820706212a3ea398a8ea4533f6c914545180e60f54904541d8bbe53b2a0cc5df1d894fb621d95010d96185418f5141842e223cac6914110d5497692e90270eee3f6c500922913d54ee630493b0a4bb20e42ea925d0e6e182434183331ece4ec481387771fb627fc91489e8a4bb20e49dc854524ba20e49f69417283149762ea953d0c1649749d8d29122b6177c9d8541993964b3c4ef5417a04e1ddc38291bf28b2177c103917aa77320e49dc85d52a7a1824ad3925da4ba27a29dcd3ed0a9e505ca3993b8a82f27bc69d89dea7db272496789dca77327244e380fb201d05de10b8ec50bda05da8cec889233a1d429dbc20727354e9e15c8fd8a6f7081c9bd4fd9911e3f6446b539b8bbe51ea9c9c54511751e4e2f08792a6cf081c9cc52fba01e0acc9c092f183fa3ec2977d47315c94a9679e84bb0afd49861e48984a4bb51cc4e95227a7263cfca398df28f8300243e047bd866e1ef28e0c5d3238118f62a4863ca2df152c9db50018d06400218cc61f0631422e2eb916e8f83023484546b38cd21f02264d1e509910c7e18f86b2a3e3100c9f651c1813a56d2512c08b1449232605888c89e833d0417b4fc58716092c8044f6986025122795c5b51bdd3c360e7900e947b28f44f242cf9f8a0b3c0008cac859f3caca3682cf0002328a74bc5d711ae548c6e3805500de3a5c435958d0c2e038c0929162859f3caca368f69059e00042eb93a91b8e182c78682a1193a46a63fe83f1293d3c3678693a8a00f5404ac68442947b0004a368a3c9ed33da47e2d46d1e553da60008a3c9e573cac5a24f3b81124d9c1d14f2b9e562cf274bc2170d9652b40b8847d1d2d3cae16789e50ffa065c31183330002175c9d486091e1a0a1cab6889b0bbe178424285cb16821adc11c946902a205e444e4f0d8c7e2e6419d92cd1a221414aca85ba859f3c3479d82ce9e1b0b3c78692cf1e553c365389027039a1df459fc6db26bd0b3e00082cf19592b162fe87671fb64b8a167c2cf00022b1451e90270eee3f6c64e948717e24f0459f42cf800206fc16780011e1a3cee564947316893c365b48bc523822ba2167c001204e1dd437d86230d0618fc7868335032e3cec16792cf039a3da43008af50602250c1d0833b23762ce27aec29304650b3e81387771fb60b3a79dcac51e5751b45384f0d947a20e6a3689e4859f2cfc96b8ba8837f328ca368b3c800300041678f250bb656740df8f0d0d4a4fac81387810e3648ec26ac4d5274d0006167853d1e4a54342ed959d000218ec30f82b92b9643f240dc83910360d0c40f4f25859e06fc31f85d32b3a0a9c1828f0d27224fac14b8dd09e1b06fc31f82cf0ba60c14ace8bf989de37aa1a3c86f200d0b3e78681bf068e0cdc31f82cf0d0a47321a3c6cd059e06fc1a392610c861e0438d8f25251e3d74a0e8ef117f13c9631f82cf037e174c3428f0d0c3e0d5a6e0c011214d0c2e15c830b0649128e18282a71e49118e8f88534859f18fc78681bf08c60b3c251811b040e4e6c4b38dc11ffe37ca167c4630c7e3c340df8015059e4e6c6e0914527260a5c2f0956c88c706fc31f8f0d08c63cac843852923513cae3668347837e00047e2834688c7118c31f8f0d0d9a0fac0df8f2b1e76108c8d4c3051bd53cee7d791751e753cae00081bf1e1a1b3431f853f08c6174c7e293111f5e13bc9e39175011202748d3849d214e14d2231c1bf1e1a1b3400080151e5606040ca91a71f8a191c3c0871b1f5e45d42318c2b20922b02795c5d30c3e3c341988673002a06fc29f86cd00023f147d78f2b22ea489c97890a69e773ebc19b853f0ba605540a7806f11420f743cd95570772026c24193b89e575064a0892529e1f0c147944701813a1c02786c1bf1432290ca5c925c9ca736ec6d448b783de0bda3d4cf2b07151cae0cb83351e19039606580e48c7b0aecabd43d78e56417c176438b832e44bc72941bf8c7e0e2c4d1863d07ae0ccc36681bf07d6174cace842304a646ac93d43d787ae18f61f581bf0ba61b34211861f098637aa1ebc38b193618f436681bf079e)))) (q (q (ReplayFast.packedGroup 6 0x4a44a7f94270b4605e438650d78baa456c21d841ea17310ec7db92092526002ca7c50a19d4e16827fbcea722f53fae2ee824714793dce10a8d389ec301cc1ea95ba9e97108422e4f2b800e006c1f094069c7f0db4a8b475d8eba1e349524db5a80a10cc04f4d9586b21a2a697c05923ad28be21c8a2e9a5b038c948454b87c255549ad42459fb61c144fa4219809217540d5863f0a9e091410c833700ea55d46a38d2d092616eca698f7f1dca054481d80c901c644e42a54d2d9a8e0cdcaba85d525124ebc5fe8435087213c40718075066e175494c93f3031e1f6c9ed8d2c97fb01c46ca42198432153c91340a38146435a10cc245009217540d5863f0a9e086419b80752aea351c71f8d2f1ee20c0c6da84932a3a4ebc90383d509e210ec9f9903517f938fe0d580490432351c19b957500ea09142a78e3f0a52149c28e8f7309e2281c94493af206a456c94c83d5086a2ff65fe80449c7f01d424ac33727e5086610c84949b6b18fc2a785bb1e51125631f80492b450866122804923aa18fc15381ab0a9e125410c81db060637bc0ca818f060616d42a28ea722f607cc9d244958c7e4ddc12242198c7e13bc31f8049060609140d582190cd614cc0be8def06620c0c2ea84232a3a0da40a58f60843318fc0248303048a17540d58def08460864038951c843338fc12281ab009250948ea82a70baa3e9c211951d092a115c21a8f2b1e961f847f591ed1b6a086404f4feb8a9e076c31f80490606442c00e8fd9a2f24e927a5c63f00920c0c0d583691e96053c89a8f619dd625546f04f4b809218fc2a78245035614cc33381db06060a9c2ea910b1f2248d4a3f93a49e57146ca6c8f8c9c7f153c31f804906063caa6f3c2150ea9372675394ee9b3f175422d85c921e601ac3864aef824a0ca235fc43b0baa1afa20fd4f70b910bfe21c8022848b01240d5863f0a9e09146a381c515de0bfc26e900f21bd0bfe03a82ff1b3e10ec904841f275d367e6a384f100ea0cdc9f9903502a6011409095532151351e03a83370baa47f43aa83ad1dca0544108821521f20324156845b2442117a20fc41f08423ca25fec217215245bc3f7889e95df16ec97a4839824a4a02122c24515de01240d5851510722ff416a451586623a1c30a85149a734af42644495892a3f8a20ec5a9083a16820e0c5d5013a10d40e087f98baa10d423b8456891b3fdc1d0431f9f4242f423f86b6848b153c86f84dd291a403a033c155019245d2024c1ab048a019c024831f0c7e153c19a87f9031a0c049b58d2d054222742468435275d34b62ee8075240a0eb410a821103be0f54abf45c7940e351a033c1ab048a012477280db063e18fc2a780671b9213722a5d205075a06cc89343818846109494440679dca01d4a2180c922ea0c049b592891bde10946f54049863e06ac12283350c7e153c2ea804900ce0c043fc936b1a5a18242a5854d070221c41ea85c69a5b18fc1808193031a076c2ea92971c7e2a3c93b85b52891019e024854f048a17540d5863f00ce18242a28f4b06fa3caa033c2450baa019c86e91da87cb04648bd821d0045019e024863f063e09142ea81ab066a153c180936b07ca37bc2da8a8f00d63ef4033930102a92a3e7538e3e87cb41a41ae839c80930c7c12281ab094a0f940c680491bce2bba1f2c4a5048a17540d58d2d094a0c7c12281ab066a18fc1808d39151e367c1ce94ff20d2463c1f24f4b866a185c9f2854d0a9623cc4388f610b8f15342a586170baa477447985c708b93a1e21d938a9c7f17548bd85c9043655ba28ac43b25221db45c785149bcf18542ea843b22b6509c09d910308b501260d58193031a0c7c1228a8f0baa10ec94894ff25263a9c38688a50016555c02485012446481a69cc2450baa0c7c0d58d391a5b34b47dd4d3986e22a3c21d94ff22621402693c5d508764a446938ea72aad34b618f81ab048a2bbc30a843b284e428409383e500e2038a547ca8f161a333ca0b8bb29a4f10ec091850095df2d4c547d47315ad0f968539443019245d49048136863f06ac122863f07ca0c7a45fc19700ea510c0bc85dd0ffa22fc27c9205173209eca7d43e580ea17743418fbb032e510c8978f730ffa527c1f2817906e204dc45f8b9887cb456c9ea90b8863f09140d5854f063e13447e1849309be03c218fc3e50c8e1ddcaa681ab0d06091419a863f0a9e17547c68f6f15de2a3c282831f1a592a3e34183351f1a1adc24985bb0602349a1f2cd390c821df434a81ab0d06091419a863f0baa3e341f28f6f0a0a2bbc696833b151d34b630683351c7e2e6447c90750a2d2bbe3418335032e0c046cf431f86760c7c9668adc951f4b3418f8b5a86e305fc1b8827b050645ea1f2c1ab0d0609142ea8fbb032e0cd435b8d89090a124c247889b0be60a1c2ef8b9922f61724696943902a1091616781c5048a0f9437884dc87cb191c3bb8fdb059e0714547875307c92a3e59e82458356153c2aa82cf0c7e0912503c0211bcd27de9d1886a848b065c19a830127e60914168499789c6265a4facfd326b22362464c1c506762116829855290734bbc5b147e1aa1a21c23d4d135020e0b0447b47898e561ea409b455583b60b3a16acfeb295e1e220e4c3c70aa906ae92e81ab03920b5492e8839201e07143f087e5865e085c46b952322de0154039884d113e) (ReplayFast.packedGroup 6 0x3e463c44cb8d2a4c7a07cc35518ea17841aa8c7501f20cec92c40f981f2083c5cb84cb17be0ae44478ab3263e1d9c3738f47040e0c8c1988a2a8d3b0ae4993830a81f3132c5ef8355264a017c63981c50d3a4b9414382971566176c19780f88d3b0d245cb833b09962f7c0e591271565132e1aa932500be31cc15a83430d3a3fd433c81c50f1a1e54382871b2732411c5158207050e088c55985db09951a761aa85e118e9017e02f8bdf056a0d5493f8c7480bf017c60e8c7906aa31d40e792592a4a44f419d8ab3224e2e5a056c33b224d017e0e7854f18f20d5463a80ad00be16dc0f491ef172d0fd6503900686ab0d5460e869d2a660fd21aac35518f231cc3548bdf16561ab60e78d9e8d531aa45cb835518f231cc91e85df1656415c914878c8d531aa419d923d0bbe0302354c2b9111e0fd234ec355015917de9d186f487eb2acc595835518e648f42ef954d0ece4cc21d2d54d0d390d5645a85ab18ee0d543b4877918c10d5691e85df0bee22d42d58c77165631bc6a285910c760b3429e8577116622bc2fa85f3050e0a6c146829d18f23d6c68f816b08ca1ab435483a50e420d541fa8dbb203d31be37c878118c3409c63c4ac5aa0a2b1499848b58bee18ec29e861f116a41f455985db28d63f342b681d718c24c046c38c6ea0fb17dc1108c611f0b18ec29e907b294a0f6496f94232b8917de91e85df116622bc5cb907d15660a4c59581cb25ae1bd437786eb0d2a3d5c1198c790c5e19e433b85f706a605ac23280a71f0941f65cb93190b5631dca2a87771fb641f40e2921d165541f698c85ab18ee176c30f923d000228ac1d6875500ea41f42e2845aa633176c5cb853d247a51ac2b68fcd038a2cac8078c770c6e4c64815523da7fe31dc5959403156648f4a398c72a47b2caca018ab30ba640f4103923d0c761f240f281cb05264c249e186d90dd148f6595940315662e5c91e93ff18ee51545cb5403a7fe31dca018ec517be2cacabf81c520aa31e2abfd3ff18ee1514000929118dd500e05693ff9656412c63c8c73039e4ffc5598ec517be367ca998c1ca7ff2cac8258c730e3a081c9ff471d839e4c243748fc10e3a4b8c30085bea7ff15148bd8c60a27b0a6c95550e5a27a0002825d5c71f293b869c490e4815b31e463b8c7301e216ec16690270efa1a5405685df0bc231d42a2863b0b42167c0f28f992242175c5598293039a412a056c8b3115e0dac68f85f30bea05ac23280ad04c20a6c35683a51dc20d529e8c29b27a122de30c8611116d35e62048d59021635e29e8c29315514d9e0a3833897d72cdc80f8beaa5733d6489692b908854746a018b169e83075c0ea80228e3f0bec31c83048d43183c30b8f4127fd0cae426832a8b4b381c25e8d788b3302bc8dc42e785020b9c2cc859105ba16921e5c405079515762ae84f087971a8438f872107523e7c1e585772b01117e334845e8f5f468c3d7500da3a22c840e58aa89de71a047794f398b5651aa1f0c45b08ae01c41f04f3780aa016c22d4f339e6e3ccc33a8f389ffb1db428a4ec1a01a3cf209ac5d5026a569a743d1630c2e54026cfc29b11a52e3e300936720a51db619885d508763a1c3b68b8f0c1618547be8d9e9b8b432c8e0918a9b530f4c29f8fab0bb2555c3fc879a9b2f17646cb4d71866a35a6341914e9a9337147d045838a72160a11ac23503b535162c7919083db46ac0f68ffc93770a4c14d892892f735c44bd81fd1b7612fc6b6497b9b5212fc6b546f3a7a225ec379810f1ad125ee6a28d4892bb26ec4ae834912f535c676084bf1ae103ae075927aaadf084412c4247848e0a9aa69c29b13992e76aa18b9d29a5483e14d920ea5b30a4496c5553854e43e405c9552a0db0274836491f923e2432844d0cd07fe51348444d759bea35540858d749b07358c70e810b1b05554e04e91f4aa1f07cc2928250a637002498d550d8bc2025a7d1c3c5088523164628fa29d8336ec760540b8c72502aa7cc4770bdd35067c18d40a263184489854f7a9a217849fd54d98b56197aa69c47f0a655326141903ca8ff134447a89a280230964008825aa00746ac1fd83229fdf0ccc7f79002907f3f3401181d7107d150e2ed854303aa15ca71fd5911c7d41ae835861aa8cf10ec8a154498c7219fc32f5425a19a0ef41fe83bf09f950761de944d1fd2115aa0bc5d90a7e569aa03c5d32011501629f92b6a80310eca1953ad85aa437ca7f833b0f164eb29eac5df279314fc94853a38d2a4cc29cbcc43052e2b5a9bbd3c91fd215b29b5c2b92a1e0c92983c5450f165002980c3d107b22172941d3db25054bee2eb8441083e34e297ac1cf039a29ba977c755075a0f1c13890f925114a966299525189d4a5e0e78a7aa4bb07340e78a76a497073c0e68a74a44f177cad4482b8b1620aa793c6390c3a3c9c1765223839a073c492508f8dea1bbc37590110466423c46c51eda84e456c88e817929920bc2348c43b22b6140430886150c32200c34882f0a2d70ae41ac916b23c5476e3348671074d475e2ea808b086a123c017517987aa01c4904454b9f3a0cd42ea843b001601c4949920908b618542a58f8922b53c0e19a83611e0544e631c861d2263185430c9474a25f10e488d463183a618c2893c2b9111d070690481c1260e3eda885c03329f1440e39c84b8a01b403494f50dfa2b6)) (q (ReplayFast.packedGroup 6 0x37e2155c2ab01b63f4c3778fdb20221c543db90c4855701d419b8ee502a6060447741dd99da2dac0ee8c5b05920a1c1ad82ab040e32bc531920511b10d6e16481dd18b6298c1ad88d9852e2baa1adc2c9038a0a1c1d68cae8593077462d834306ee1c5438290c511b204541038caf1d5e335a150c34300ea0a8438a8fdb0e0a3f4c81988d885434f3c8238181050e3af41d68115205d0776531835b03ba0b241508b9919c10b261ad82c9182a07742eb888f042e185c95b435b859230541ad81dd0bae085c95b860914c6402467042c983ba0b242ed861f06663dec67042c999ae2dac6768ae7178e18bc1a78c6113820b22630c7950cf219ec2ef8505112a32ba164cce715ce2f1c15b86f9039e0b22559d2d703961bd43758f5c83bb298c5b58ce10d062bac6578d7119ce318437a86eb03ba17549fe8fbb00ba1b0455982070b9e52448bd4c619ae2339c573922f178d307630f940696cf0ad40e592e30526423a573cb6b15ce1a0c6704ae799c227040998c151fa61bdc39c8a63066a335c6629145094e12e465783c7229e339c1e49167191d07760cb8683066a17548a78fbb16d6339c0ee8075293e510c60a8115039e3fe46d5833b040e2e649ed92b683bb0cd4341914f19ce3e349c38ae7281a03a400e81dd19f12b9e19a8683229e339c9c38ae71f3a3e3464795550792076c6904ae78eda335a559cb6b17320a1c0cb8683066a0554772805d15d6453c673938704661ba47e089c105952a3e9b28ab31e7612722abc0df0aad25ee86e8ea6914b15a41ed487f8cfe14b23f1c591050246923ccce19166d1aa64bd927a88f713e4a0f418989ce366424990ae82eb064c04f413388f63e9410e818929061e6430f853f0ba61aa4308813321ae0b3c0ec803702ea107c27e4175a90e3e942e2953d22d6268c2768e1f29ee357a099c7990ba614fc0c4916b026605d4ab483ea82eb04cc7d2821d03121e6419685d30c3e19cca9e82b92006086ca4191e322d641440ec803700761f8c22e90f108be05d42dc842510fe1bcc4d641339f4a08740c4847b0f3214fc19685d30c3e19cc15c90032906478c167912d0fc604cc95c93e68fc70d6419682b90b3a0e6498246a9865a0ae480183590d5236523ccc47b065a0624a41835922d616d40ed82cf0baa1e646918ed12a7a1a74308860f0c42435c32187770ea6332c4448cc88f3311eca4181db059e17548b581890b6a3444a9e948c88f70624a41916b08f6187c2da81db0d56348a23dd16b08f654f452d94871999167681d81d889f7318460e447b8312520c8b585d303b616d43558db083133e9410d82b9297a520c8f18359065a45ac23d84fb031219b4333861f224231cc0ed85eb1d4e0b3c2ce83a325ce1f8a2ced18f0172116a0c4d4830c76151427d847b03123e9410e82b9297a478c1ac832d0c36035c2ce81db059e1754a768f8d2a7a0c2c401936b0b220e643cc8133010e00bc9ab88a507aa117496388731359229601183bb288d1e66a7685d501ae04843cc8ea7004601ac3e8d0ad02a91e669ad8071019a11722ced4830c760d64196879b2286164418544fb89f61a0c8b58189199913ee196835923c6520c639847b0312151431d82b922d613ec0ba95311ea60bdc30d866d290244842c88d1c89f70d64a4181891f4a086c27d8b99032e0aa405c90d089f70cb41ac91e3290631cc23d8545057252f427d85d529da2a3c973806b0b36116a27dc189193511ee0c48fa504360ae4a5e948323c60d64196916b0b8217142ce82a90f3219cc63983a30c3e027c9df847b03b6372416784fb1732326a3ccd1e30572151431d86670c36035c1e28189095d1aae5738b67039e29f22cecfa50b8206242a2863b043a0ae48f18359065a021c045859d0cce186c1e283c31ea623cc0c98f9102a916767d291e306b21e64355859c8f33022c196812525ce064c8c780b902aa42b48ba95488b3b022c0438133003e110c6c48a4c89f7187c0ed94810f3106262a2863b1f4a0ae4a4191e306b245aca43812f0b3a10ec2e2818909f6455430d81db147a520407387999a2a34648738ae68b3b18ec8f1812f025a1f447f294870f32182c2a2948306b20cb48b58307059a039c001936b114a19a434183970732448427689a30bbe167463b948129a24c2ca704c779cfe39f472d8e771cd2395473c846b223d22963398f8d0ba6076c51e8a408fa3478c096863b05721514a438fa5043652f4a418359065a45ac27e91550c3619b433381db224251a407387e30746463c3e8845b147a520468a938515cd1f8e073866d114a1f8c22d8a3d18eb52046784c73a0d2373a573cb6715cd31c631f955d000120460bf881098df18dc9744c6187b21b3260ec5d911624c3c4384bdf8bbe0daa5cbcfc91fa52cae29f8d7b0c3e0cbc9f682171dba54049b4889f109a52448b191411ade05dc7a993929567065c33f8fc31fa24d9423a943720e63bcc43581290166510a515c66125d23e4a45ac63729b122ce2ed853f002a085c36695d329fe452a34dc53d0b5618dc96f869b013a0a047d08f9480bf017c59548af8bee4f02354c32d0d390d560e282ce81f30a4c0f4947725ad017e07c8c1d14560d5402f87a318c9017e07c8c1d066a017c2848c7286ab28ac63c8c7706aa31d42f0836b06764c9407c8c1d2ada0a1c5cc8c7081f3) (q (ReplayFast.packedGroup 6 0x4bc6548a011946176c32a8ba70a863dac65281e901e600544ea45438caa2e9c5008ca30a8604bc8438ca927ba18744378a0f1076287c00683b907760edc1a386490c6e19348a98503226a07dc74d4a0f941e04ba437cca90caa2e9c097886f141f4af42828a0e90df19545008ca30a8604bc84393dd107621bc50fca2b07b921be30986190c3a0edc9c5925a8cab28046518543025e421c9ee801517de287c30c8617057a28ac011886f0caa2cf2437c543025e176c7b592fa8cab4f742a18023025e421c437883b076a140c632849b022a19540e28dab040e432a32ac5db0ade195c32a92c49457176c19b806f03ae28ea50fc61d0c72150c84385db066e287c0938a2b2afa01bc51dc6cd04b2096c01c8dc08a87150c7e685b1262128ae0ea81d72af9287e31c83370c3a287c0ea95350a7e361a50fc61d0c72287c36690fd0b620faa50fc33726521b32500ca01195204bc19b8b3d039e30b46cf8bef02520ae410b8328940332a45d38a011679283e3b58c2c9403073c89e8c2c93ab0d3c1a48bd4908b175c19b825b04aa01bc7b9425f95ae310c667825f108a0cec1a4912717652116667812f1936192c66480750bba548c10b90a9038a0a1c1bb87150e261d4c7ab884484bf310c56b8bff025e326c66783430c3a0cdc2ee867300ea351c14d925913aa332c9cd825e93ab0cdc108939d231a3bdc32b8f0484bf2b5c621812f1936333c5ff83430c96332419b80750bba096490281c52686332c2a293db050e04bc64d864b199243e494483c704bd132603883d908b904be09785df14ba28ec52685e12b522962097c12f0992295c0d58a5b14ba29345008a3b0baa23ec50793ed13aa484c50f90570f2a1c6c52e812f2a06280247dc62f069e2f1a264c12f140229743178a4d1476187c2ec88fb0992296c340873b141e0d3c5158bc78cf21e343829459299a406a515ca3b27aa2932264ca3b149a4f5451d8a5d025e28045e3834f141e28ac52692950a0a466ca7e853f29fe08741ec84c8978f04bc5008a5d0c5e28ec5268a2b1f9e52bc33c4a2b825e28043c7877928a923ee52e812f140228ec5268a1f069223ec52d8bdf279123ee47d8a1e93d70a5c95548fb825e28044f58a5d069228ec2ec913d24b2071413c8a58863353f429f94ff042a23ec1ec8d84825f04bc5158c7314ad04be0978a5b178e0c6452b4bc78c7604bc52d8a3b149a187c2ec94b11f5614f452e8bc7050e0a4c4ea8d7b24c6361c2a181d503de3f34ad28c8524f531ce51d8a4d0a7e04d25e3ca3b149a4b842ef843b224128ae0978a5b063351b44f5412f863247bc0978a5d149a287c14d8a57147627ac0e78d9f141e4fb448dc1db054e3b1a18cc61d063228ec48d86571f19246e515812f14ae2f1c8b5891b13d52f1e4ea8293025e295c0e682a703b63afa515ca4d14764fb451d8a5d0efe287c0978a57141e1ab44f5412f949a0c6451d85d914ba03b450f94b1145641ec5958a5924b20cecac589eb05720c945e3812f107e2752595c5d90c7218747b58fab0a7a0f64980861b1b0e523c8944a2b8c3a0c6451d85d90ce629740768a1f0c7216ac32a865714b2496419d958b057228ac345431993d60c6414d8b2a86330c644ea832f141e2cac639871b208e2972639cc73039e295c51d8a4d0ede4f542fa4c73863227541978a0f1656234c52e4319863229645e38b2a98c30a4436e8204982b072c1488c60978f072c1488c1514ae2f1c630c76918b71b641024c15aa4a29725e3ca3b149a4f5498f4b2b8632287c199832d1656283c15a89d514b228ec52692e30dea1d342bc941714ad0c6618c8a1f06660cb45958a5d141e275448d8a572ac6296c5b5c1cb20a9246e50789d5147629340e9901f0dea1d348f38553078e14dc85c43198ce2293451d831913aa0cbc4f58a0f1236437452e8b6b0d5a295a5b5c63b0cde19c429e8f6b04f24c046bd81d51b0d246e338831913aa0cbc1b98a5b1476293421d91210bbe2974ac5836a8633088418c81db13d6072c148822106e6039c48d82a71cb90c661108373067219ac31d8a3b06322932595c33513d52bae56b8cc918862d4c5d992ad199d2b9e31b84ee94c718dc32e49c189a63f5a4d1c435211a1e6a325c3370c963b9475e80c9138125ee9d787d509f9192e32589c112f6187c29f80cb11b20cdc7c6871f14c64a2487888c50c920e044d18dea94c7187c325853f1382032c46c8a630e3e15a46f749c1938214fc6bd94991e82379c01149c187a244ba325c97b13820cdc4bd861f1f1a2364325868492f7526430f83371f1a236403a85db1efe046c90382110fb5192e19b807502a6526430f8f8d0a7e50bc4bd80cf01ae049c06a861b0c9a192ca8c89ac94c723648fe49c191b2176c00f800d07a24bf40d1809901d21ef24bdc8d91e8247f2477cee527e23af246cc61f00ea0cdc2ed853f1f1a5264477946b11b24fcc1c98193031a4814108809f086a481ca7c879a91df14fc6bd9499066e23bc7728ebd019225ec3aa86cd042a53024bdd4990ad244bc7a048ef8bb6187c1c98193031a0eb490285690422446c470928891b33eaca4c853f00ea0cdc2ed861f20f651ac9f9839303260634902897b1b9244dc97f47b7802a2caa397d3db1ea107760ee8a6286b70c8439741dd99c232bc66b81dd0eda3052164c1c50e36) (ReplayFast.packedGroup 6 0x70457d81c1025e0d540df8bb30a2a2de438c93cd06862f0238cc1c104be2e2a274c43b0baa4a4486b841f2aae182c28084772b063e321f0c25f189d070612f81bf0382310c66783e109d233321f0c1bf0442097c15383e117fe310c1488355025e18749338b5303961c640ed8ebf0cae246a38cc1bf16a6072c09783550c3a499c1988da304be310c14882210a7e56e438c865720f643c48a183eb114200ec89693f307ca1f840c085df0676275413347198a7e4ac40df8b530396097c621829104423afc7ac912d095d13261488c150be90f8612f8c43037e0d0c9e68b528383097c1aa843b0baa06fc0e083e118a62d8c0e5901f182a1bd498f86eb0bbe50847a343e1838204bc1aa81bf044214547ce825f09920f8462681cd254a56a42a285df29fe4cc410387670dce4c221f0c6550876175477883430e324d3434a8485263e3ed41f085df07aa56a42de9290899304bc1aa81bf044214547ce93dd0baa10ec264885d21961e2c10393c90bbe470429f854304be0a4c98585f50ece1dbc373871b045e3bc402e886f18a107061aa843b025e06fc110851504be0a9c60688af180e4f2429f8da90bbe4a4c98581c1181522be0df825f025e0d5428a8bd52a4a22bcad485df074a2c32500c54307d527562fe92e489d313a45a9499783964f4a360c5ab1655050e7c6920900ba050ca6586c0915f04bc1aa8ccb0a2a3022274c1cb052213a432185fd0a97201497144e9839631843c04355837e0d540e58b3c86ab2cf40df825f185a0a4464d812f06aa2e9c2748bef11a632a2274c331057204a425483290676081c96c4355837e097c6168291193604bc96b825d21761bd45f7833b0dd60cc4094935d064d0b2631983490bc24b9212fc2c906aa06fc11084e900922e9c651825f1e4913a616481bf06aa18fc099899717de1ddc7ed93c116790b2627483550a960b240df88af1267489c98544e986aa0b242a5812f037e145431f8fab09d22d8c64386470eee3f6c9e08c0c8fab0e640a744e989d21f5416448d98bbe4cc23eac1bf044204bc28a854388763712274c12f066a0b248a7854b0a7a3eac2ec861f0a8618ec9ee81bf044214541aa863f0ae60f649808d8709d232140f793ad072e49ea2a1c2c90a960d5431f95a90bbe528c3ea8fab190a19043bb8fdb11b2150c5e048d9837e4b5c46c47d58592152cad485df06aa01245de87d519bd2366097851516c6275458647d5825e0b2428a88fb180d152e3ea812f059206fc110851506aa236498593dd0bbe19542a58d2c91b31f541aa8cdf037e51b40e6926d16bd22be66f946d16c51f5616493d506aa06fc99887690ef2150c91c8ce28a870d5498581be86ab0d545b083550a862cf22e1c293039a3a8a1aac2c9025e0cd41aa87d50b8604bc653851518151f561648355037e1f5465393c90bbe22ba3eac12f066a170e2e980ec86ab0d5466e812f0f46328a2a5d1790a950d560df81d32a9a1b5c9af42c9993604bc16487a319990b265a981bf0396333c82a900f17fe04cc5d941bf86aa170c66681bf025e0b2449988d9143e33222e1c12f037e0b2449980750bba236419a843b0caa48249d793dd12f611dc50786730b8653fc50087d4941f182c30490de9403085470147d58bba10ecad893af00ea0eb46e393b50faa349a2e1c6170c1e15342e188dd0ea925ee03a92090caa10ec2ee929121de173430a86170c12183c108942712f623749ca49d5a792177c47d493394ee04bc1aa8ae515c6188c56b82c90a2a2a5c1c689328a871e8c0974355825e0b243d181be859306fc5619533194e265c3bb8fdb05922fbc59e8355203d0b2664d812f290e01245d38ca30002097e0e2900f167906fe09785430592326c1ad82c917de097c1648997037e1dda4cbcca7132e191a260c153040e42ca0dfcfdb194e2cf480f81c5000206fa1adc129042e0d6a164c25f0a8627541648219025e31445df8a01199a145409742c984be150c4ea82c918a2283c60584c116c1283e6728c51025e0cdc1508b608593097c2a18a0f059204bc4ea8c43163e1bc40e283ad050e314c34292e11ee2177c3049290941f275415c8217141d287ea368b52941f04bc19b87550652071409486f116a50b2612f854313aa0b24a368b0c8593150c097830f251e0b245b1430f866e409cacd83430eee1e040c087050e363af4187837693ab04bc3258c4d19ba275450f8c07141e2d72187c287022a0c3c9024a1f825e192c6648337025212a475e8cdf067606048184a0f825e192c4db82c9856a191c8208f9705921e024eac12f0c9631346648bbd0a2a301c4ea8b5c8983329c666812f066e04a426084a91d7a036c19d818106f21c547ed81cf059528066058b6113ab0cf4155454384be2b8c0978ad71586145454b8aa715ca0d0c2a1850529420daa2a1c25f15c604bc56b8ac30a2a2a5c55383432599097e2a18aa704be29dc0978ac30a2a2a5c4ea81c524ba2b7c2ec827915c2544c57249d5825e2b0c28a8a971b3e2b920e0d527036614543c581c113424e9432d932d24f521be30e92910baa10ec31c920908b60fe4a7c93f904f216bc8694655824e12b4a13454384be04bc2a193dd0bba192c19b8d47140e13c432a80232a6a2ff481d8123016e068a32ac12f0a86351c0d995268c9b073c89e46498aa615440e292ee8a87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166e19a80ec870b2e845ca810d13f2192c54281cb0bb20e145c18d9f16e20cc42cd8b9f1173418401f459b8c4625321c2c64b150a072c2ec861f0f462e7c82a803f2a7a2dc2086ca5d1842166c5cd88b9191645ac5f2803f021a0e1455c48b9991a188c59888b917ca0e344c648b98b3625445cd459b8b362cc4159898d0f5f1ebc02f459b94c6141416680f1191629746108c8d11720cec33a8a31190645745cc8a771fa21adc834865b0b36388a531ca31190629746108197059a2cc46468a63069e2f9453b8ab91566017463d8129288529de52e8c2101e2322c30e93a894c7320c52e8c21032e0cd45988c8d1f9e1e347ed824517ca4ad49298c7a94bb320c5188a5d0662298c0788c8b0cfe18746468b9b069229dc1588b311c26058455c4a7794c629741988c8d17360d245988a77191235dc164878d0f2a0a5c7ed871b18ce385455c4a7794c62e6c1598c8d069229741b98e1302ee2ae2531ca631462297401f867f0c3a0cc47c68c6694c729744a88c8a94bb2f945188c8d06862974a838c8a94bb323401f942f15723a3c6cf8b3092a3323431186430f021c6c3ba8f57057228c44a8833b06b20dac6bb8c210bbe3224773837692a323e463d4385a85e28c2086cb31191a04345b58c8a821b3234086833b069e2e6cabb8a30821b2cc4518819716cd03fe1c295871b1e36fc087810d1a9a03fc6b6494fab0e36da2b6d069020911e632d86370ba611e42b6494d8c861ddc3be86e70d2a252e7a38085263d25261e791ea8887027422149478e3222ca4a2c53f29fe06cca33943d20a2482241fd07b107d250683690ea900b201480f454b8526072c2a5493f9ba2196c6ee4925839e0a6c10291d90dad242e0e782912a9a3d3a3d9c5e125c1029e053802a8f63350c25c4641a90206ac73045158276460226ece0913c10ec6807895a82bf250c28a894f1be6057c4a584dd0762242a28ac951007e251430e867f0c82252c485894724ce24fc7b885151249190601f867f0c82251c3d6c53f09d313a409a46419292250c2d593710f66176483d82790d361b044a345c78b56298a28ac15f129e18b428a87a3128114561a193750bbe1784a2b929082bf25444a4863f0f621eb428a90270f021c6c4a689410c82171c2f385e9259a40c41bb815f01521a224a6c63f0a2a175c4a3868312860ccc39b8f6727711c0e273803e8d274dc401f4515929e14544a090270eee1d4c49286930af22532349c5451286175401f890b0d061c0c4a34515929e409c3ba8f57124a250c4a386230a2a1a4a52dc133009119064a789410b8e0daa251d3db21090ec631f864b124a0a4c1d884851292191c3be86952662177c2778fc3094513764a18fab129a189426e86410efa1a543aa8a5b0c962494998932f0bbe12149ec903c94b7250c1e994fd128d137626883d31f56176426e84932485296684c87870745295e8e193fb07da245a526d08703b128ee9eb856e94574fac352834309a9090e12191cc943f18ac97245418a8215ca208cf59209e1042507c50f0a010d761ae924893ab2a6c5768343155924f68738ae903962da21aad22306a923ee43591dc915f33c42598d0c8f2f15143cb40d9a0524cdc06c48a19d4e3b12437c1512a6e097e059825e8f9705fcaa547718c7e54540004755ab32000238cc53f2a0207540eb949b0882008a381cf6f27611b1e24b8fe28d2307a46db45c786760d241a1893d224e24fa2b6c53d0ada44ac8ab45158676145421d86c71215145619d893f06860d3c4a0893d0b8e253c3d1863905f214543489517095a417a2e3c9450c5a10ec2ea85c70c161854a7f92910bbe347c4a485050e6e4024280878b223a045a2e3c43b0baa456ca1393b10a0a200c30b860f0a8a19dc17b85df2356173228ac7a305f247b2260c33700ea13043aa44cb8c4a49cc2c0442d80de095a20cc29327c5105e3e58df087c309e42d5907b0d350cf62ed8f6b04f2455c01d9066861b0d24972420fa26a05f410742f588323fa215bc2a703b60c3417a8293056d0bd6186833d05ea076c15386f114da0a6c15b430da01a0a6c18643dd839a29ca1aac9350396252a19ed3d1061b0a9c1828dd085eb55440ed86ab054e0ade1828ebe852b22ec91242678ce219a474491da84bf114c8fa88bc841f4cdc27f41e1807607841ee85690859082620b8f98838311cc81241bf89ba2d820acd1b10b8d00ae81b802a825f15a485f403f86aa17540e0825f037e0884097803f0a2a310c66783490c5e0564664939705920ddc9728ccb0e2a177c2a286e726f6172a0acc1c1025e0d540df8221007e1454667862f04be310c1a492db0d0a4e5c16495b925ca332c2ef904a807f0d540e0825f037e00fc0ac82090e32314c66f94db27921c242ef84ca84131c0c0acc03f0382097c0df8c43199e2ffc664833d0c5e0a44a25808525c900fe12f81c1059a06fc110854f07c2310c6678bff067a18bc15b886f28b20c34028820902b22d4c575922f03a6099c14a86ef26aa0bd410786fb08de00fc3b89573010121be12f8c43038206fc38287152a051c6621d85d5069e23ec2ef88950b9a14141038fcf208a51621f0c3e10e0707041aa825f037e2f54606950324ae55021f0c1c106aa097c0df83e118a60a5c19e870329b50f860e0835511f6177c2f088952b520f84282876a8383) (ReplayFast.packedGroup 6 0xe6e1cd814c8b4b256c07c892e83131a0432e860f0b8615dc7ea86210e8216940c4856e8b4b15dc2e190751f06169465e4741a4aa561c779456fa15a17fc90d9175210615ba310d12d2069129697984a48b87175c2cd45a58bc2388a1cdd1350de503ce0798b510d0219743098fd515ee07a42bb85e1028a0cec1a78b0923ba23dc47c8f4902423bb48388fd116a503ce1078fd515ee07a42bb839b1e9209bcac38b5123ba4424079439b9faa2bdc0f48577073616c45a58fd515ee170c53986810c3a3dc459c439b8b6e017c2cd856512e6513496a420f873625843408f8b1faa25a457b8b010c422bf42d88af3041e3cf43c787411381083e1cd8fd515ee258457983ed10ee2be4a12820f0b4918861cd8969007e23d47ea8b0112c2178434089570cc2188430888770c3a54948bb8e8d14d2141457c867906663dec83f833b01ce3504a8f439f89e240d21cdc969073e25842f0896312ae1a047c586610c1e184c43b8fd512b216c43ae839b1e7a1e343c88fdb0d2a3f4c9988b7b12de2a321cdc50507362ef23aecfd50d0225841cf89591f1616c44c58963078e14e494f87530eba37aa4acc39f12c60f1c4b0803f12b23b044b5913a92b33f54340866112ae25844b188771fd200fc1c2839f11ea178407389591eca4a1c54481cb0b4d25667d781032a3225621cfc9610d023e2c7ea88770cc2183c1cf86811f163f545d889890a9e16c41c284d312c21a047ea8bb11f1616c42a7838507da21dc4c249899faa2f144b089571d05258e7ea896912c62f0447a8a04930b4bdc78e496392d225844ab86810cc2183c43b8f8b1faa26242a785b1070a263c4b183ed130a19c419a857321ee3d641fe8e70931f1a044c489610bc225a44ab86611faa2e8c30786810bb215cc0e285a7239e2a222d3c5a7266126264b48fd512c2263c2f0895713220b2c37a86952662262454649919faa25a44c8498f92d225844ab86811faa263c8fd89919312062a4c7c333031649a24c5cbad2a4a073c544833323f526267ea877f007e23d44fd49859faa00fc47a8d6913f5258e7ea868112d2258c8e78bbd11ea280a4b1c40312c525a64b48960873f07a46db95471e920e7c33885ca92e736e46df497187fa0ffc010949692df563476e90b1111d258601f88f50d0219843078877147e04d4528495792c221dc4ab93fa92db0ccc1cf496b8a0a12148b6439fab0e14941cf496192c225a63408f8b10ee3f540f48db72a8e3d24ac381f70a4a002c00e951f2501258e43b868121023e2a4b0cfd512ae258406f890c92c33f544ee895791ea00fa4a9cd7f1c36131470349518c761f22496c1cb159d24aea368b3a924f024c93d4913a9c20372487c29b12f9024e06e92710216024a3e2c29326691cbe29f8111280a2e1c3974779a0f6281a3b9c12522de038c2ea889f0ee6172a0b6c16d02763a722dfc63726dd093e01f80fd8e921de412780fd12a64dc44b6861d02be0acc07c927f124e52cc4b5424f8e921de49b8896d0f8a25ac29c815f12c225c42f085bf0536093a3e2c74909ce19fc2d8865d0e3e3e2a3bcc9650ef225ac487864b124e1d2433f822112d21eee29f8a010b5613a23bcc15f12ca1eec05683c90ef11eee2c187488ef3153c4b2815f0e9208847968f9d0ea61d9c48789690f461afc3e289608ea30cdc0b0474992de1d443a4896a8ea325944b787510eea3d5c3be869512e21eec4b493c90bbe1de43e1c64b06311de699889268ea325c4813896e8e9351b40af45838b06187433f95331ee224944884583a44602b42c183c90ab1160e91187590df2407c493867f0c3a24b4933890885931d443a48582815b057c1648991015a1c5ea36810c815b174c30f82c9132202b40e28001007e26244898ffd0c9640244c98963135224ac71d8972815b0b244c8900f12ae18bc38b89930c4641544b1813312e6253414d8377015a24aa317cfc10ef2484416242c9859218bc2e980ed066a244a317c61d05921a04145892b0c5e255c8b5896302be0ad408681d32ab65534162898f0ece1bd42a286eb0f864c22317c15f0c5e24ac07c81cb25ae0a4c4c786f50a8a1bac34a822d0f87081c99885df22f62612317d53305910cf619e8278859325cc0af87c30566264c1a4829b1c2624ac2eb83490c5e0b241868377131e177c38a85451d8a172c382922b12c51f0e4c587c302be25444b183311225262e4b987c31256255c31c815f132625444b182b9121604344c5898f15cb1784264498b8ba614fc30e85ab04f228ec8a1904f249e26224a8c95113251f0e4ab89930bae057c4b987c3021a1ab44c5832f12c51f0e4c987c315ca07146cf89630f6e1c62572c5d704f222cc4c7951312c5262e830898a95c70cf44634ae1839e057a56fc34f26192b5e1e48e60958716c40c449478c1e4c5a008c6690022429a47ec60b11f91456a4c894682db05b428a48fba97a23ea216c3370859268e2e989a2957318a4a824189a6e20622553c5d72add2a5e225950e950b12ac9de4549859a0862224c0b308910a962a482a4918f14f479c47c1803a1f022f5c5eb29dd230e46388c294ef175c76c4a63892e3aea1a3d1e5068d16f62a285bc94bb00ec93a40f78c6a03da518c5ab262926361a18b8e8e330ae438c917e867b16ac34d907b067a3d624a8c92b132e25ca461c0ab1185)) (q (ReplayFast.packedGroup 6 0x130c3ce824b006241a403e86f320e6057c06e925305932014127426f83121e140fb410b8d0201e4a5a85b104de14d424c8fd5041e082c9b881310c3a17fc8d382c9225a40d42b586f327fa484c1be824f021637da164c1310d0201e429a8499296a16c413793710bfe469c32e860f1faa082c164856f01cd0b2609886f327fa2452137c09304de16c41e7842a84df003434080790a6a083c03f8fd50416024c9b8802103ee281c354861d09861e7485680f38d0214c42828535090a3f5410586f327fa01fc340861d01ba166446f40938d0201e429a849908c63f5410793710262187437085110382007c00680e90126281c92a84c31f061e7471193fd29ee358a049c68100f214d41fc86e1296a3d642b840798d02083c03c83910b6219742e98dd680f306640cb820f1faa4dc4098841501e6057c04981e504de07dc127800b00f22a5c1aa92a9203d0376145835481273f54107807f0d02082c1ca80dd01261aa206ec20f082a03cc0af8197072a4dc403f8fd50c3a0f9c28886e1140e037411193fb1cc218d40f481cf05922222370d3710d0221ba20ac197041e0e547ea868100fe082c9b881a50f0a1d840fb86a924aa1054391916c81e7083c7ea868104164dc430e80f30a221b84437c415080212448b646e1841e281c075451183f202748c140f3aa66065c7ea868100fe082c9b881db01e6237c11193fb1cc207a428840f388b2135c0794459a9c2073473041318efe1a04107803f0c3a04c49b683911f1904c601f820f08b21e8c37081311faa1a0403f820b01ce03ec46f94e1052636941c7941a8ec74b4412744598f4600fc3408f990ec645b429a847f2192066485a84588ec73f54340861d289a42f431b9101065a3e32370cfd50d0200fc370820ba132082a370c20f007e04c42ec8681158601fc2e3941d1faa187426195110d5104c630e81db225a1764804820f20ca3f5408186e10ad2176456186810b8e50742258d6907221bcc056813112e51b8656185d90d02171ca0e861d07364024347ce0b1ac6360c52b4599a9a2514c9fd456d83e61494129441588fe433c2d787628737039c81a8f7122590d9e07a8d7e841705f429840f383b6395c73180bd81ea062a03fc0bd041624bc03f86810c6e19742d580f31faa54cc0ed81cf1a96088c43794e0841701fc34086370cba16ac0798a46817b03cc4f34093aa66076a03fc0f3149201fc59c8fd501e6024c4fe9345148d024e05e85b107d63f54049912d020603cc05e85b101ce360c48b40938d02473a03fc0bd0d0201fc2d889470cb901fe03f877f03b501fe3bf8fd500fe024c105856d0d1d082e7ea807f01261b841b390292132082a1b3cfd500fe1a3c049cf490896149454b8d3115a20e6c539407f817a03cc3408fd5012601fc7a481f7089607e4292800b011201e484d8076812716c432e947d0c1e4c5c1b385db28d610547ef91b880ff03cc7ea807f0ec2076c27881030efe166447a407f81e601fc049868f81e6083c073891701d71bcc1ca892681273f5408181050012021c3bf807680ff03cc3408fd50126040c43b8009066601fa049c0f31faa024c7cd8035292a03ac3704093841e02f40798fd50d1e247c1ca927b01261b8248fc68f11eb1bcc37048778206296400494948dc3057c4ad89a7268a2692347c1a50dc10fa60af81cf133109be7a4826f2b0e4772184c34f0289088e48680df13b9082e43b8d90834f159c2db41318de6247a085d33d121902f605e80f3122d03fe1a7824e817b23d40798fd5125a27f40f480db00be083c7ea80ff12ae3d2413781f7089607e4292897123ba00740d380890132027409881030de635d4a32839101da042c7038d7f1bb637346d78d8b07d202f40288223005a1a3c105410b81b6017c0858d4f24e235e46b38d6b044635f418491f51529255e6df810f0216363c84c8d6c925f03cc073492d80be03cc07384e11abd23d60798a4890ef49ec08780dc8b4b36cc6d685f11b490d76834835c81e703cc34085a510ee16fc5a64877aa6603cc3408fd510ee197431b8baf15a20a4c96b86f50d2a17e42428fc3007d21de2d280f30b5e1e8c64b486f8566152a3d4c54b15a11d763a083dd16951d060e7892c8b4b1e8c19a86811faa00fc0cb8fd11f86118c09dd06126ca21bc24e8ef301121f2a079c61d0aee04ec02f80f30b4a16dc2ed8651a01200fa2d2c3350d023f5430e8f71053e126c0cb87fd08c62a3a14fc29f1fd24cea079c13b01e615dc19a86811faa16943288611266e19742db914f0e82065c83093650312159c07547418ca20cd4340813b0aee184432e85b7229e3f540798acd03962e8c0f492a925ad194609d8fd5041e03cc2d287410ca2037c2e1465180be15dc30e8a8903d2138406f8e811cce194491647419faa03cc19a868101b6170c54482b303d252a40e78acf229e2afa2e1c1cb05962cfc37a4189ab0e556209dc0f31faa170c09d85b1073603e45d69525176104ee2e180f30d023f5432e86130b4a06243a08ad51512051419d834f152a23dc09087a9027604fc439474180ba072c07c8293176208cc2f086ed0ede4cc21efc197007d0e6e5449345159d06267ea820f0b861a0432e860f0c2215dc1cd862103120e540c68197027249545a492771e9207dc0fc8021013a0f7a1cdcfd501e616941cd90991b05) (q (ReplayFast.packedGroup 6 0xc4e321803d0c46189c472422b90b21c44443413d8e0a214c388888280a7014c09e822a84e31c140278051079e20f4699884084571ddc115803d00921dd47ab870504e221d448086290626221c10b8463067610ac47844638cf235dc2314313809e014418944638bbe51ec3cf43cf8e0a1c443f343c5842e1edc397427186ae08ae01e80490eee1c141388831102a08ac00088130e2220643ec8ffd105108ae3bb8fdb038a4874409413d8eee1b9c026805122921ddc029813d0e0a08ac0998777078a00fc3828711110600f49d4860b0c1222349d88880878b00f4429803f2752182c30488672762213a115c03d14b620643888812827b1ddc09e86e7009a014411583572292204a1abd4b5007d08ae3bb813d026608aa138c77704831b9c0268051229108ae2e987050e221f9c30f8650827b1c1442c87110266221a029c84700a62074026805104564c8c3bb405380a600f411587751eae22ac09e912706760dac6bb8240827b08ac3bb8705027908ae01e86430c4e225a029c84710da00f41d980df0f7d00f6029803d009a01443ec87dd04e2072c11586e91f820b2c06f87a484e300f423187eb00a60a443ec405380a600f43fd405380a600f44064249910214544684053807a118c3f585d700a6092419793ed20c2233a124c03d0fce092401f804f00a2453438587950a3e1e7c029803d26e21fdc31693ab0bbe412c3568800849300f43ee4053900e00f601e88eb00a61b948088463007a229c01f804f00a2241c8a6888b0eda2352029c03d00a620d42319173114d014e231805306b600f44754241a8321e7a029c03d0482118c453804b00a6013444588eb120e0d0c46a8075087625ec7268f551c5d00f601e803e8283186c19283c501ae12ba09fc6390d3904f643e8711108d042e034806f00ea0d6c0908125042e235c450810b0b7a4a0a01ed42f08c6013c0268051079e139c1ab813d027e50b40ca8141007a424471385c11c5d0506273942d032a19fc296867126e209240a09313001a56b20a0c04d02da34ac0a0921f084d0506029804d0281092633884e700a6013499591a7288234ac0a0c4b31c9d04fe09e83cf06ae04fc0c08510827f12649058141027e092402680510b8234d2124c053009a34f20a0c04b0cfe139c2988499241605e43e7867100a601440aa88bd0012003423d81412a36086c6e541418cfe14c40bc8129020209c209ec357079e4dc4273867f20c20cc4284813d0a6209240a0817929d609c2124c67f09ce14c419893710492052c45e800920be09c6379856f02bd09263cf804f009a01447138e2f0f1617147128e350af638b420d8e32827b124402590610cfe1874027804d00a21484124813d0fb638c47138e2f04f609c42e28e2b1c5238d433a8837052e22aa284d06106621e7c33f861d009e0134028942d0a5a56dc0ca8249027a389c717870d0f1638d4712857b077a38b21abc5d50a1219fc1e784e723be1874026906106ae09249b3856f01be34aa1e7c3cf0a13211c2be881320c20cc42b843cf879e19fc30e85091f1a013402888d1104622b41e49350879f0cc41e7459983b6072cae443cf879e211c40985719082013c0268051227e1b94808856ba29a219a1e7c67f0ade037c1e78883103215ac3dd88808adf013402887bf0f561ee438887090dd644fa2b5c04d00a2037c71083cf110d144602680511126208c89f93612091118e01f868308c61874288856b285e204c3d580df079e206493388228ad700fc23185110fb21dfc3f945118c3a14442be90090fb9144628887a5066a41842ea87c68a23013402880df1c42037c1e785110fce20043f9832d1ad1144619a9061183a17544684463900e118c01f93a90c16235447588bf22b512962eb821713ed118e41a803f183a23fc028871d10c110ae9d4860d111d10562758030879f459438843918b224eca1b3c54f05ff18fc15b42c9866e211481d8d388517175c15b426f8cea4c7a12dc54f056d083e26b8b4e83530d7c0d441a7841e139c16886b70f46443a0ccc05900b6023c04894b68313042c0ef413ba0b6096a098c34927bd042e01085d70a9a085406e40f380462134a3840eb80b60bfa06ec5cb2b2e173a049c8db1dd602b203fc03b084d01f668b867280f306c4a674031807e00c403c8681032e118c7ea83351f863f44098813a80f300c40988fd500f2041484c817d010e026c24e852e80f300c4098807f0d023f5403c85c707b6245403e91c304462b5c26d8da080fb04c4018891501ce28a403e807e80f300c403c90cd289a45b203cc13100f228fa03ec4db1abd01e60988915041e00c403c80e70c3a1bcc1c88f7f00fa069c347407d841e039c01880790de606640988fd501d644340fc4079841e039c018813100fe1a047ea8079262207dc03e80ad053e0fb44528e53072a4d9203ec20f026203ac4528d8280f300c40988c17145100c6340861d021600c414581da8063042c049868100f214c429a807f08c63f54107820b26e200c403e86a9071e0e0c25280f301ba22740bc944301cd0376107838f050e41a483980e702a204a406e8d8d0592057a06ec07f1faa0d540c584d706cd01f63408fd504de03ca018c68100f214d424c937102623f54018818929ba07da018c20f0216024c34080790a6214d403f8fd5041604c430e86a9050e) (ReplayFast.packedGroup 6 0x50459d42138a7a075c0a0861f0c7618943c0871b042652d408d8849108648ec434411ba96a00040ea853d03ae187c31d86250eee1c146c38d850562217458389e50882046c188850282830504313864b0a7a075c30f863b0fbe498c6c394b50c7618fc0f7830505dd084e15c8d37042600846c346278282189c15c88f913e624cc4e346278bb2187c31287810e36189c53f8a6b138e402491d8a6c8c4f0504312877d0d2a489c99843138c4a1e0438d829b208e449c585426fa0a211720a0cfab018a176429e861f0c7618943c0871b0efa1a544f4864b1f0a0c4c60e953b04de347c0b485df260e1e6c15c8331028109be58e8a7504de4baa312c6430c4e409c5a890270c86189c3448647204e1a9432186250c4e331c7d58c988d1351b466141d783ae35ec00040fd807e407c16580df01f918be0e28571958a18bc2ef86e90ae1039630f80e4807b00f4344468f807a2f2a304c03d29e9020601e80808bff00f4a27457d807a1aba2b6c03d0d4d13ee2d68dee84b718ec29e825a87cb0a4c14d8aae84b70ae430f9474817713ec2dd825b07ca00042ec8575078e02ec02a805b08b6121426f86470efa1ca420940bb8b760f94000857507b2162c63882b90c7652242c8825b0b2e07bc01180bb20d50c564e992eb143902ee0008133054e176481e879b0bd60c54222844d06ca19cc9628c35017513eea44863b057244b48db90131e86354c25b8de287cb04ccaa882a71ba1096e12d8b35157618ec09982a70f8a072c75f856d0b5630941f285df10f6072c7a392d90dd20cec36c868b03ca4f0a1f2d1951e020cec3f1868a84b704cc15c825b021a45541f284fb13c50f9612d810d026615b415387c507ca2af46138ac503963afc31785690dd21da477c92011e9a119c05343e58266409c3bb877d0f021b9c36d871b07ca0cec811836b153e177c2b8c3cf20790f9629e861f057218ec345906b03ca16440ff93c3038a208400086cd07b20f9227dc3311b462cdc58b8a6f204e188c14b878125c21c6c2ef837b06ee40f44a68181067608740e28f5f09f6000212dc63f0266096a2b7ca6f17d64154549456d854e1f1477f444b889615b22b5d47903b9155e1e48b288a2b196c46d45119bba11542038da50ad2374a0d7c1af1c0d142627085568933487492644918112022c42843f1a13e3d1a1e7c207255d0eb692586f086b333449b88cc8867b1c0c018422785260a6c5524201846e336c1008c81044e33542d895a119410c4e1f8823719b618e41008c81061716c4964803e846f2d6c185823703962b72185d2bf0c861ddc7ed82cb01be26d211bd46d19aa0cf46504201846e336c100831319a9080611b8cdb075a191c3bb8fdb04020c2c0e2921d16b50c2e100823719b60eb432387771fb600045ad92d70921080611b8cdb061608043b8430b96b62eec11b8cdb075a191c3bb8fdb038a407c6028133046e336c1d686470efa1b6c0e283cf040908065dd8b5b136a18ec11b8cdb075a191c3be86db0eee3f6c24c81c5040a407c1008c0503ca0a6c6258359065a0c2a24cc23719b60eb43238777080600042ba83c701be1a5c928930289232b7419ec64b14a908de24882370a121264ab18b5b17760acc19e85db0a962b7219ec4030a12126424882372ac60cf2284c237092216ac6f74499846e12445ad89b5075a0bec06f8cb7094e126446385db038a3dac1e387b0893308dc24885ab08063e14650449199aa26d41d68b5b08c7073c2ab43f1844e335211bc23719aa336420185b707e233548f78c4b124a2d6a1f8cbbb268a2d6a11bc5d3046e1a041f880310cb6100c5ad8cd908c645ac60282b50a962b742488499232237941f68cb68933105c474879a89232d6c2318fef08f706f40f6446399b22eec07c869112da2b7211bcc4b053618741d68ccf0cfe19cc22a82a7285208dc81e4455927e376a215c33120c10fc62e98cd9080632dc9bb928a879f0a6c62543ad89a632da113c22719b60c4ea368b5a844f2d6c18981cf044e00fc25b937124d23362189cc810792089e30e95af180a00fc52a8ca10cfe499a112ceef044a089c75f4271892600fa124cd9700010906199819711dd04f6490899d027a260419a85d50fa600fc34189b31ede3eec3b6843b22b60fc49e594ff2b6222fc531809e8457407c127413d936604f44e241c981b6130209ec921027a1d247fe899c827b0d0c0af82b51c2624e44ce82ab1241019e2a294fe80a7131402f40518ce21154033946280970104101403d807a012c3bb83128097012c189803c809f175421a87f90b91013628a917e80971dd47ab82410f021c6c7ed803d009a01440258249038a014c02788e710a604f41658217065e08643fd80db256601d49028ee51f0e38f2027c1c527da013c9f6843b0e0a3f6c3a982c5079e08ac30081c92235014e382805306e6232c427871111020d6c3f942498e0a014c1b9803d049228f4465835b11021c4442742498492239c01e8053027a4e9c10c424980a60dcc21d93ed009e0f3c03a83ad066e4ebc55390f8809f1c14029804f00a215ac420404b84821c1401e804b0492192c13888b3027a0f3c3e188668493153c42788cb0e220922138c64b03aa075c29f804b0f6e04f41388d8529fa4c048aa90d684830904411881310521c1438888191ffa1f62029c03d00a6)))) (q (q (ReplayFast.packedGroup 6 0x14567ed93c089f7274c4f49473149d13562778f0e89973cac2498f3689131edc02644878a2a0fda112ceef044a38dc7214479866a064c7de806b242911de27882ce879f47248d88feb248d0e1623b870e868f19143bb8fdb01f6407c8b88b7a868335946aa86751ac10c561c28af28623325c1888cbf062a192c524431186220774a368b4c86232d3418a8c970bba331c188821317f50c461888c3d062a0d0c1558a48841b083418b433f86920acc38d86f90d320ddc978921c862b2d345688315197e51cc0ee833f0cfe32e219fc315197e2b440e98311187a0a5c66388d317f62924a3981dd0c3a499c64b431595a22d340e58314865716c49644315862230f414882050dae1b74373876f12950c4618a8b4d007e1ea4188942f14910c565a6831105660ad45d7916b17f50c465a68311197e073c0ee8311197e012431287771fb60c52188c1dd169a0c4456894b519710c5680f813317f50c460e586250eee3f6c80f8bfb196a325c7fe8a4885d700fc8308a4084b7195c32c8e1c8493178429c84cb0f6607f49364213865e22e20f7c3310fc1075e2d586371de9075633f803e82d311e445a4141838a0faa08dca3b209d03f6a07800081cb3f6c50689d3278227a2062c63f018604cc15b40c3818a02ec061862f0001030e31d80fd0176088409980e5054e176408d861f0a7a0ae430d80c30ae631c41ec81410c7a05a42568d87235e3cdc1a380550a3238e20b4c221057218943c0871b297e12bc06b832906560cc419d83148283031405d86250eee1b9c1e740c381fa02ec110863b05723d6489680c2817705040b480e51f0a03f4099863f060a02ea0b4c141018a03f409986250f021c6c3bb8fdb0002071455082cb01b627445c88ac0817718fc05d825a828318ec29e80fd1a6e0ae4197861f0281046e07e82b901ca14f430f863b2932046c9c8832f0283085cac695010f6e493c7d1411b81ca031407e81330c4a1df434a87770dce4fac0e5894a81fb039406286250eee3f6c31f811b01fa13546428c1d203e07140008d4703964e4207ec0c50c4a1ddc7ed80fd203e072c08d81410c96039401f8d7102d2430490b881e82d3046c0a0803f1ae205042ec853d018a18943bb8fdb01fa407c0e2857326021c1408d80e50c960f647c2861f0c761e0438d81d524762a946c381ef0c7a081c899953b087604549b1816883ab05042ec8625023603943258f850c761df434a93070f92177c1f285f481fb05042ec853d01fa07142b983c701ca031408d864b0c3e18943c0871b0eee1cd401f81d5152a2a4c40b84a720122a7425c8a9101be4ce481192850912121c1a6834b0079075607e81cb018903f606286250eee3f6c07e40c38a7a187c4a280c28283031431287771fb60504000411b818a18943bb8fdb023600040e281c3a03e282a08dc0e5018a18943c0871b0c7e046c0e18c8503964e44a5a93eb1456408a0e1c1d5101e189407280c503aa070c0eb87771fb63f4c06f87810e36289c4058a3720460a6c942933906820cfc8c2848908ce00f20ead4990236071431281c30f021c6c0ea81d78bb214f408d81c50ae60f640728c710c3e031445d93010c4a1ddc382821303ae2912109c5d90a7a046c0e28573260200fc06282b507b20394638861f0c4a1ddc38288bb296a075c4e98fdd1459075e31d8d87095a07bc31e8207218a44cc21d833b022a471428041d583aa48ec50e41d58bb214f42b983d90c3e4c0406286250eee3f6c7e9863b1b0e18f41038fff1c11070e2ec853d023607142b980c507b2187c31d87e9141a4c040e58d870386272a08dc0c50c4a1ddc7ed901f0c7614f408d81d7058a0ac430f821303aa1fa46c38a0c8427046c29e81d7018a18943bb8fdb203e187c50686250eee3f6c80f863b058a0ac43f48d87038707bc0e1411b818a18943bb8fdb203e0b14158811b141a1fa42ec853d0ae60f640728f8509aa187c31d8d870c3607bca9d843b142a05a47ad85050676140488e88b6823703947c2853d0ad242e406286250eee3f6c80f8a0c81cb046c29e82490b5a031431d8213057245547ac912d095e039430f91431372493a072c0c50a7a09247d580e5042604cc1988a18842718943bb8fdb0283071480f89670c4a1ddc7ed81c5203e18fc16287490bfa4a6a08dc5ad0bb614f44a4824903aa075c07280c50c4a1ddc7ed81c5203e3eac30f863f29321c649c98d851856259c70e94b509d9039627d83730d69031601f853d0c7618943be86950c7e050419d80c50b5a039400085672a76046c17582e10425046e072800129321c6408d8b3a81cb0504062833b0c3e18ec31287810e36176407283110e6e14f4a9d8f5b20462c9a188c141067603142d680e50bb214f431d86250efa1a54a9d82eb92a23d6c2ef933114fd03960a082e10bb203142d6863f0a7a18ec072821381764c1a072c2e105d6176431f864b01ca215c0af40c5828214f431d863f21ca084c06283110ef24b7c17084ef1e510c460a082130a7a187c31d85d321e228ec81582e921f9084e0a0833b0a7a18ec7d584fb05c216842ef836b168905060a08b450282084c000863f0a7a2cec4f284a90ba6371460e831121e2530c18284fa8623050431282131676279460e85d3095214f431d877d0d2a16b4983953b160e25447ad83430bbe4cc453642138426) (ReplayFast.packedGroup 6 0x9061098053184609041a18be700a60314078803f085628ca120c05303aa00fc07880c5015a037c519842b17ce53a45cb8115040e014c63e8eaf18d100f61a482b3058e3f6c38a803d06f1084e0298c9100be0754109810d039e017c062803f015a19fc30e93a101be129c16587b118da1bd41e38a3704021bac7b881431579084e062803f015a075433f80f104f23dac2e381c5078e134406f84a70f61075659b81d5162e031401f80f10c3a40244f141d58536278c062803f00be18b41b980f10856474497285df165a014c59995a9165103de08692f50f8a246a01ec3490dfa1c543c68fb1237603dc1bb87f520ae09b405485070079060e0cc832f0789020632d8e5e80a7014c04080c50d0203c430e8f6d146d0206029808101e2031401f9061066e28da040c053184e014c55e8b37182a072c148890b021a252c62d86e880a7020402980f1018a29bc88a808103062bcc0298a6f162e496419d912723a1060e0c1810d010217840a2879322ee0d4c3a787690bea17cc14e846509161cc4425860883070c240408053018a29bc58281d5030a2cba040c0810612014c07880c503062a4c4e7833120c22ada0c1c08101e20314109818283ab03c406292131a36285a0c1c2cd01e203140a291151d490206029818301022a7c4e780f10b360312040c0530102060ca898a928307031430e81830ea228b451491c303aa3a0c08641d58aee1eb20c1c1d50189020602980f1018a18749098081153e07548a340818bc2014c31580c524b20a6c2fa833b069a0d2c3b387690eca1dbc3a98fdb0d7a1b643a78f570e3646640258f3d250a0c5431c82b904820b1c300857f0b0211ac0f282f7015a03bc0c1811309760202120c203018a18e40f2868b015a043c8e1830701e2031430e804704b619ca029c5e10482132407880c505b2484c12085e100a62e0c15c93310ece1d943738f57255e35dc103833b06460cc450b42d98482014c16c85e1018a5494998829303960c543b387690eca3f6c36c8f5727820b149e18d77179a0ac40f2833b25190b66572824184821784029862b018a2bcc58282ab162e0be416c8d77067600fc8ae89e285b34e8c3c842ab852e5022120c0f1018a00fc830833113c5014e31581e90bc24cc43b487650dfe1d3c7ab8f190b0a3cf4300805305b103c62ea8b29048203c415585d518350aae2eb890b0baa2ac2078c5d701e209062e9810c81e31754558824101e20aacaa686fd061e2e84159805f237602b2187c1cf0526553436b81ff03ca1d9c38e8207018a549499885df24fa31a2155c33b0482153c0ed81cf018a00c4514803f22ba099632d8db084830314018867114de506c2e98e8f021a076c1ed8557034f4de476540f1818a19c4a0d8c6d0ba604342eb80c50ce2506c51481a71f821b6407880c50ba604342eb916b17c62cbc97a901e834f0314338941b1452175c3c7803f018a0be4abb805f067656ac0d340f1818a0be4168828725ea0812071c06900de449c15c836522c6563409280e2818b00fc12082ab01e218943be8695021a031452d85bb28da2cdc1248b330c7615141328a6f0aaa4cc42ef836e84cb175c39b860b165a4ec459440c5848218943c0871b018a09941ab8b37162e474458292eb14de0c3c594435784820aac38b4345ab3606041a24265818a0904155810d04ca28dc4f18a17141209247ff86c3276e28ca132c2410556099408640c58556043412080c5145228b49f682658f9a273a062c2ab048203c415c86250f021c6c086826506b63ff447c80c5130e31b419d8fa918d109965968c1f28e61bc41328ab4868b0d0c4fa42ab84820aac312877d0d2a1ddc3738319068a0714042d331010a4c221a2c53f000200fc596929113c6177c60e931f162d0c660e58570855709041558319038a030c3b8431984820c6415586250efa1b6c3bb8fdb0ade04cc3e2820486330aac18c8241293214fc31287771fb602ec3b885b9038a50c480f83451f5e1edc3258a08868b526441f871917b90c665378b370c4e0c641ab8b1686330dcc12086250f021c6c8e8902285570aac1d9824106320a5c31486432ada226c3c084670e3641249759381068a230a1d9c24105560c6431486430eee1dd43c087051eae18f41d9833f15790ece12082ab06320ecc31486430f021c6c1b988b31d4a408a1d9c373038a515480787810f3239ea18cc54f06290aae120854f062a51541558319162e2a7c80783b3038a036c0009203142d0c663ba8f570eee1c1412085d30c7a403c0e282cf21ea0c644e78687983a00fa18cc2410a7e1dd47ab87770e0a526419988b30c9628dc18c908b040e5164504463d94de2cdc3138b050c5f318c56f4627802a278a155cab928aa177c3bb903d0f361b9c7ed820725ae4c2458b81c5059e10ec5964241966a31ac51a824117d23ff463f4241992628d41208c2506860aac9e68aba848328d401f8b350c4e2fa460e810d192616ecad781cf203e1bd4375869504822aec14980a7a66208cc2fc85e7014d090660e86830ea21a1c1208d228c4f04cc5cf862719260cec460862f157605140ee84a50a8a5632317c133173e065c19a8b35156601740a8812918fd189e8ae8133060117f619b82a08acf0a9c75f411b8ba614fc31f87710b72046a08bcfb90f16045a29cc05900b643ca15fc2bf267d)) (q (ReplayFast.packedGroup 6 0x1e0438d87771fb6042c95f80df071a0b2c163828f1419050e2d883592a1a2b62031c14314a6274c03e8201008e00fc9b88a510c56018c50e89e90bc20a5c1d2830d149e27fc0b1c5b10c724b220a1c07d008e00fc529937109ce08040318a1d14a218ac2f08143141a0d0c9b993bb03021214a16414394a600fc33f80f11471042e0318a1c80fb01f420189e914a64afc27286450eee1cd406f8e0f23a6071451c860309720f1c1e48575149d01f60858a5100c601f4201803f148a136c84483ed035e3c72085c063143a01f44f4803f0cfe171c4928a4e80fb27a406f80e71aa6196c6b14063807e27a403e8a530402018c0858a3d038a41540998a0c8217004c08585d92a7a03bc03e8a53021b189407287768217018c09989e901de01f452986250eee3f6c0858ad927823002085c9e901de01f41d68a5281ef04cc31d86830baa43741b785df1a3e14146c48ea7032213bc29840f180265592077c013275200fa067c1cf23b102fe061951480fb018c17c891901ce391c6a9406380c601f452940a78bbe1e5a03ec01300fa0804311803f13fe28e42ec91bd2a7a1c1c3c7862f141901f60d58a4e80c700c419e804709a227a4522806313fe246406f84a7213a1bdc52787392395018e009820113d21a044ff8a391232427415985d90dde1cec37d81431419010e5c48793188d01060e6885a805b0b340d58a212a120b340d58a608053085c2eb832f064e1f94a91810b14790096399857c8033102c0234013804a02fc01680130032187c337861d0cda01040ed82570052342c67d8d0119fa34442dd84030aee187418082cd062e1b5439285f11a26163c0214025803233fc009806320a206cc891803b004a187c0ed8221017e18746858cef1a0a17c48888d111a260f2c2c78d0680c700b402040439a0e0ebc7cf83e2808300a414c8cf8805b187c30e802d0b6a3442016c0290026344468585910be2344a014c01919fd004e03e8013084a3442009c0a719f2006467f829900fa029c67c80290032187c337861d0cda01042498d0100260b84129802d05f901060538cf900823432014c0291a221094a444029814e33e4014840301de02fc2bb80191a1a33fc6888d031a0e10840218d05075207f467d85911a2611b41f9872100c6343c0b5867508c1018e00c8cff00c61a3c67b85210081018e23a866d02ba059c0b18cf719e633d405b8f770a42033c27c849f115e424c22e402981de029c30f861d19f200a42dd8d288053011c00c861f19fe340c68382610086101c68283db088a11446848cef08d200a4052822900c605740b58cf71f12343a077cd110c3e187420d85ba817f344430f861d0b6902b6290803e814f01f468884251a1a187c259839f19e101f6a448d10805b15543554019805a006430e89a909de34a2016d489003300b400380590032015447191ac8083187c30e81bf29ae073c4db8cc0805b187c303860d0cde199c30e866d005a02d402080e7015a03dc1ca8389014e01f417782f1290209cc83b8101003a11dc2f581f4815b02d48314041805a535430e8395021900b6016804119f23444016861d0082340418280ad01de02fc078819d039e083a05fcd11005a187430f80ef0d5602fc30e819d039e2d0a0cec61f0c3a32aa078c6670c3a13448ef8cba81df18740208d01060218943ba873d060a0b3c05683830c3e181c30686670cda182c0788df3017e24f431181d5039a0f74253803f16fe56543638505099a03bc0ce8a7483ab188c31287750e7a187c303860d0cce19b43058b4b094e00fc5bf95950d8e141426680ef16aa067617b8273235103c630f81cf03963cfc05f893d01be40fc56c948701e102fe1c08d0c815b187c30e813d02be0d5416781cf07023cfc68640418cde522c9f9402d8406039c143861f0c0e183430e81d51a020b34182837307060bdc4018cf129021894a68877d0d2a33dc6818cfb19ea05741358041017e33f40568cf901f600b4110823919de4b840ce85f88407039c30e8c7503ca0a1c312877d0db6080a0eac61d0602029a086c19728fe349207bc09b0132181c3068395071210c40c682f1014f187c33786670c3a19b407380a681e3187c54c81cb161d03162f08bc4815b187c11a40a78c8201f202fc21127b61dea029c5dd00ea10dc1e6845c808f031401f80f10c3a011c80480531466011c06280ad03aa029c8e18fd30426017c15a86ef0df6050c4fc956301ee04320a1c62d069e3f1a07bc0c5008e075405391c3060e56bc8e383c7145228b429b877f2171029e01f80c5008e03c430e953d141200fc06280470cfe03c430e8f6c808f00fc07880c5014e011c50b842b1799011e056805f014e090410981d5018a00fc33f80f10c3a037c26b804714121fb43f8803d13f2096c14d8a29145a451c36080f703b60a9cae4404789ae129c0ea80df014e0904062803f0cfe03c430e842b04b60b2c3d886f5078e1bac5ee8be11ed641840868143008d029e12080a70426075412d8d9e814f285c44881d50482031401f867f0c3a02b416c825b203e1bd437580a700be25dc06f84a70f62307c60d83c716563dc40868143153d029e12081d504b6407c37a86950dd6285c10980c5007e19fc30e85ab021a4b443a88a9f0f8a029a16cc0ad03aa0ad41838ea50f5e2e0a12dc0f1018a07140e782790219) (q (ReplayFast.packedGroup 6 0x8044138a8b01be00f456540a98402265405489310052018c2ea803f0856265c12740a98052018c19b8201132a1774150824f085626b2038c373005218e4038803f01520cac02380bb044e24c415384e108a902ee0318029007e0614054c03f00e22b641008c9d00c60cdc014867f054203c46004071807e00a4100822106e601c415380a90b5602ec14b81cb040a1b5c7ed80df059502ee14b80631362072c2f094f11b3e025c2d38767049e060406d86e706621b12054c0290cfe18e432e84d1052e1152038c29700520804110863906e626bc1538071008e139c1ac92c903b617840a181cb1d86043c2d34071935e08840148cb309b6076c0e58e048087409c3c0871b0eea3d5c3bb870527c23ffcacd8fe1208e1b0c0b28269015211bc36f402980e200a405d819d00862e24a2a87771fb606740388063163a4b5c552864b002a00040e281ee808701c411b829b00e200a405d8063204e1ddc3be87810dce1a5438d904700862ddc00a8a8b1296072c57c40438536559c0384029817602fc031819d037e089c19b957500e202ec10c92bf0c8608043be875705362e243c98043041e15142ef836b237e0cec5e983f5005106fe03880bb037e4afcab685df040608043d9820f00e208043d992bf2ada177ca3682131d8a2d5a109c071257e190c3c0871b208e08645f6420f80e208040ce8c471d8a2f4c8518b1c8407067415b41bf817602fe5da807128aa1e045da819d188a080419f8b548177067405d81bf00e218943c0871b017e311414d83770676449c6008343040102fe03180bb00e218943bb8fdb0c96005400081c5017e07be0ce8b1d203e2f4a05fc29b00e218943c0871b06ee0cec031864b017e0c4c10040bf80e200040e286250eee3f6c80f8bec817701c4312877d0db6067411382b7017e07bc10281c5017654520f7c0710c4a1df436d8001038a081205fc19d056e01c4312877d0d2a1ddc37381ef017e00040e2894a817f01c40ce80bf03df067415b807106322c7205fc2b70c4a1df434a87770dce252c0e280be837f06742a782b7037e07140ce80631a8e073c59d41bf8a9e01c4312877d0d2a1b6c3bb8753033a018c15b85d7037e07bc58e8b570c76151414d93210bf207fc2ef8559090a07942e485a9078e4a247c041ef8de201c20dfd26d00e10676077801300e206742a780630aaa175432840dd9eb214fc2e980dd2316110c6e2419d80c61a1c0ce41ad8d3e15b20cec013033a4ea40098063033a065c34180710402188c19a8ad926160a4c2ef85e1113633447c684850a8a0b3c35b8f352076507c0d685d0833b067460081bf02662ed456c80710402188c32187771fb64b5c5aa41bf833a30040998bb516aa01c410086230c861ddc7ed8063233e3a5a0cecb5500e208040ce8b6b15b10676100807100c6409c81f90550eee036c0e287050982328a053d0270eee1c148df80a728b1042e0e2849880e301c464f40eb8a7e174c86580dd076e10f400684110d9901c60388cd30a7e018c3258adb0bb20804476819d0ae6013c0e280eb1806042c0df8c490d0a1b1c0ea8bb913d62d620eac33105720d9419188f70436048404f41bf80c603ac601833100e206fc66940eb80e2334c03180eb066a06fe6b48ccc81d7018c0388cd30c96176429f819d0ae6071456d80eb04010676009806300e2334c3258adb0bb208040ce8c03007e40245ac81cb01d703ac5ac419d80e2334c031810b11da0f441ec81ef067608040388cd300c6192c56d91e90bb20a4c01f86831892465496c820703a901c60ce807081d74f4c624407180261d9c100806300e206fc19b85dd223639149448485088e17cc2ef81d521de08443de803701d6032476b852b007d06fe00987670402018c56d81bf0baa075498f8c49201233320dfcadb040e1c745ac4071878e01c460195af16b1064e009863b2726032c06b815280e31d9c47680630662042c33481bf0406064c02e807100ea113456d820f22de43cc4268aef0b79083e1e3820726a22d620c9c203041e042c3348063066223b422d8193240e084c10d809f024208a4a4e42138402042c33480630406083c903845b0326548c56d84390a9e23b40ea931f0bea3124143822911f63ba4720809f0c2e0f542d985ed0b95064ea918adb0872042c334820111da018c0c9821d03aa4cc20c9c33103261a147b190e11f7d064e1988fbd032604949108154841f0f1c10084851eea17cc89d85df29da0772101c0630402391456d8203043a083c2ef85e1023207742f58213090a0a4c2fc42298662063480a4213821619a4476806308be3f8c4798365067621ac5dc8c4925962d62107c10b0cd223b403185f3263e1214624845f1fc6115c0388439086a21ac0f74203821619a410088ed00c645bc0ea85f3263e1214624845f1fc6115c03884351dd107562ef85e10ad506fe085866900c60cc43b38201037e002c0048bfd207601c4a9a803b090a4564090845d0be623842ef85e1043615aa0dfc10b0cd2018c19887670a9e23b40df8adb035a45bc4268329024a236494041bf821619a4476806300ea085c854916f050e21342fa91630bbe20e20cec0cf16b1059e1e48e0c8217004c933806380c6246203ec3c9008d018e4f480df021601f403192bf008e293c2718e0f038a1d52085c9e900c6080496789d30c4a) (ReplayFast.packedGroup 6 0x160c49a412b807e050c61d8b1b1852073c06786d70256483c102412b825619fc078837c8287286c09585d3028610ac61c4143825630a429f85d3007e418433f8029119a09e4274412b94362c6c0a187771fb630a40958c3b0c962a8c0148ffd27822f42095cc3f188230a40a187770e0a3f6c58d92cf154607240958bd08287050c0238c3f23e210ba0a1ca1b187e0e0461d8b1b11323104967902715461ddc3ba87531fb61c147ab8c29043207240a18bd08393407c7e981c503910e066208381154630a43258a1a870330fc614838118763eac999831087030e04371437d839e31045e890a3203e30fc37a874d2b5e0df401f4389895200a21c0c0cf16350df61e49199008e4dc4188401380260e6a1bcc0132201068600981a086cb004c3a8429580260a52173c01305cd0d6600986a086af004c5ce43538026111a1a7c0131a910d36009906a8697004c898432b8026461a191c0131fcd056600981588633004c9c941618026058218bc0131ed90c560098f7a8627004c207430f802654aa186c0130b250c2e00986048613004c1be430780264022182c0132001000e009800285e3004c7c642ef8026361a16cc01314950b5600992668543004caa14299802654f2147c01311b909ae00988ba84d3004c927425b802650ea12bc01328dd09060098f708473004c869423780264862065c013019508d600991888453004c261422780261cda109c0130725083e00983ba8417004c7be4203802619ca100c0130c3507be06f89de837f0c04246410d85ba0fba026c2b90099039631f80e506022fe207ec0df24a2383a072c0e5008e139426c815f038a0ec2072c0292946190c07a853f000203943258ffd2522177c02384df007e30743be86950bea0f9420c82d481cb011c07a80e509be0004a4c853f07d6176407e86cd07a221340ce87b70c8e04344e9419d802604d40339291043a36142c3410d802614fc00085d901fa526401f953d021a2874513813500ce4ec410e8d84821b1e0438d877d0d2a000498f92eb0bbe4f244ff834914a9039607a819d021a191c3bb80e50a7e00042ec8135294606fc4ed89c9014e272a0dfd2910bbe5412086c19d01ea14fc0008047021a4a442ef94a32a0a3c82086c10d033b03d429f80010d9a0f442ec80fd07d652640148013026a019c94882150b1a008c6c28d8701aa509a0b3c02d140504ee0099009032e0142095cffd0051044e00993a8821734ec0538b6481eb18fc2dd80cd8c7e0c046f740bb8276008a038c50f025650d2031c683007d00a603881131886044c038802902ce033405d8c2b0bb2018c1f08c4680c7044c03880bb008e018c0668b8912f230dc07a863526fe13441f684cf0e7e3f6c84e8b1c80c7018c014867f00e2044c4bc8167019a2e2405d80470a5a171c6238c37219a042a031c48500c6044c038819d188e00a433f8979019a2e2405d8047186e5134085c20b1d3d018e05d8047022601c40148167033a311c0668b890c6619fc4bc806309a230dc9bf80f507da133c39f87431fb61ca42068c2b078e4b6c366810b16390676014811302ce03340eb4167802602ec023811300e2311401480631856310c33f926717a61d445528167163905a617d8d72822700a401884d1019a05a45d28b3b192a265415980df01ea468c35d811282d300a43d1806282cb236c02340cd80c600a4066868102ca45ac17c8f03007e0cd4340914f05a20e2c0c2816882cb018c0668165033a065c664419d80c600a406682f90d023c0c8b5833507420e9c0ce877f08f2445a0cecc9d02cb004c0318029019a0be43408f0322d60cd40b2819d074e3f1401f419d819a0f7c031416583b605920b4c0b10f1105969258029019a0be46d340cd82ca03340388c47005202ec0238979163a138410085e101be30dc1f681af23220ff48568d6482cb01c405d804712f203346238b1d186e037c1f68d53215a0ff46f240cd802600a403880cd188a14f42d58b1d0c7225e406f8d63019640d48ba8a30819b02ec0388b1d008e25e40e78508817700a419e8071005202ec2d895a1185502ee01f80bb0052139c018807126e2311c10080632a4a50bc55240bb80e200a419e8c4480e301c401480bb16aa03341b9803f03ae01c45a384a702ca011c0af84db019a2be407a863516ae0fb410084cf20424a720b2c03f019a01c457c8201069200a49b8925916ad033605d807106e600a40318b550ba6059402380cd057205a43668f6b038a0a6c59d864b1f3a43ec15385111ba905a603880cd01762d5442a93011675033603880bb16aa018c06686cd038a0a6c10286d70dba1b9c3b7894b14ea192c59d40cd802601c405d8b550a7e00a431c861b02ca03341b9807102be011c14d80bb16aa174c29f88550052018c2708455054e410c9ed90852072192c244814d1f5e04da0b2c07101762d5401486390615050e19885d7042e449c07188c904b102ee009829b0052153c1b98063007e19fc3a882a703b6492c6d240a9819e0a6c9064071805200fc33f892500e205940548169028502a605480bb04020d243af909c82d305a42e34165924a02ec0e580a901be01c405d820105961bd434a89eb29e22eda0a1c071176902fe0719522817700fc05d80bf124a2b6205fc013005219fc3a88062817700a4031803f0cfe421c054854f00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x37c4b2411d8342175c0cc83b300e2282c014807104922fcc2a2863b0402068419b8bcf0bae0664312877d0d2a18fc1018685023a20cc99085df21de04446c2821124d504762a2863b04022f3c091811d2242177c99043b38342175c31287751eae1ddc3a98071224e085c19d905300520e548fb8a3c870306842eb8199067e01c45fb8a4306cf0e54014435981de068219fc1a10bae0cfc1a7c227007d0cfe31287771fb601c419f834e804b0094245434fa3c22d1219fc1a10bae066431287751eae1df434a87770e0a3f6c038803f00520cfc50c8337049230c41ac91f9069e081c10892950bbe448421f87db16323f4c9ac913286b3071480f8b18869f14140d083370c4a1df434a87770e0a47e44228207042208541438d390bea40e4a9b867527d10cfe0d085d70c4a1e0438d87751eae1ddc382875300e23f849e790470d8626342828181050e177c2a990ef038a0b2451e426b9b0a09aa18cc08709210bbe01f8299069d0a361d5920900e6077a10cc5dd08b655ec22b405380a6085432a802280e351b4038420d892628ba0f5d45105dd01c601f8381043206842a781eb065e08348d8823b00e2549c014420d86ce06840f5832f07020864a558071075600a2038c071034217741468009057a27a4256806d0876509c8ad83190422447435c833f2a5e17320f5c38106ce0864312877d0d2a06842a781eb0052083403983ab03be0d621d5c2152a4d0d660d086250efa1a542a783cf03d60834039843b150a17741468d850f8201b4a13843306320ecc10895b1223a0d6475a420d8a9e06841e785dd041a00742788aa700d90e061b386250eee1d4c0d085dd0a9e0cdc03a8d47038a19242ac8537078e017c94487bd21f200dc82e436784da068219fc60f02690a3631280710efa1a542ee802300e627a4106c43b2802116c30a848528264a42038d48513d101b600485dd0876361403894fb00da36d20f5c1a127da27a20f2c33505e106861b386250eee1d4c0d08559078e154c29b854f0aaa1df434a802925223edc2ef90048343153c1b380490aaa0cfc873824902664a5c0d0878b00cd068619f83670092439c12492970a9e15542ea81e52446076c31f81eb0b76138c0148fa7034249ea0ffc307007d07ae312877d0d2a4fdc2ef8dc30be9079619f81e521ce092494b81eb1b6e0cfc1b390e704924a5c2a785550c4a1df434a81fd0bea177cad4924a83d70d9c02481330f16153c2aa806780ce00a20f2c54f06ce01242aa81db0c4a1ddc3a9863f0aa63b4429b85b5026607946db878b0b2245ea0f2c3670092153c31f81db1da216d431d85bb0c4a1ddc3a985530a7614dc2ac8889067e1df434a82cd03ca08340f58eb90d9e1cb40ff85df0b8a17cc1d58ecc83ff076c31f841d271a3b3a0f5c6250eee1d4c444877d0d2a1b6c16681eb051a07fc2fa437389fa00a219fc33f0bbe0d9c31287770dce1d4c2a78555039a154c29b917b040e4c2219fc62527461df20c3c50b0bfd029e2a782cd009206ac31f8381059a0124314863f056e190c2eb87770f021d4c38d833f1e1a061c0e2888921b62c8c0538b26830f0b3431f80491e1a18a432187810e361ddc38285d705fa0da48da8b27030e378219fc629059a012432187770262033c58141318a920b3431f837305fa18a43218781078204c41e2833f039e304a1e2c2cd06e60bf41b48b1506923782098c2cd06e60da4764900f02610f060e2900f160d0eee86d8bf6876f2f0c5b28c55067e33a21d9d04d22a209521d8c92b193906960d5802d171904ee0188047032e1ff409d915d05a21acc0d2827510bd0ebe3fe81a906010eb627380308753134c02343938052297c67583a90726315a1d4ccdd0d060cd41788caa8737494c01443958252085c1ad94ad22fa2894435439387260dcc15b8a5f06e60d6a1c9c37318220e4c1b98c1120450e4e3898f57198218b433d86790a0a177c44a8caa87030cdc15b434f865e4acc6ef426d807e098e2ee822683ff098c13681fe863b073c6d842358b1616541004229928200c42dd41d989ce19fc0ec807d133e32b406f8a43210e170c56441d9933e134411480df0c061ec411482b503960762114c4d1168a037c64c82c7094e440c37b41d989ce011c2688463195a2b245218bf70bb610aa0d2c67f0a66100c33f8381034a37bc1fb8653219a3e64864847f077e42b4010800d1ac621cc0af823506ae0d3c1c994d104460c746fb83491c12492411485d703b10c760bf831d216d08d62018381034a37bc1fb90c9215a21cc0af800d003600841e083bf08fe3e6486683e70ca61414268867f23de08d41278395073637dc1ab82dd0a8e177c1d483ad140e26fc0e783c91da90eb633f8a4d07d50ea61a1874502550e6ea72817f05de145a1cac40307ee43248568d63003e0efc23f94d11c1250cc1a1851702fe37da1c0c40320be007c1c041a58cb6100c1ca8487219a43242d581a51dd6354c503815f1cc2073c6d343958c9e196c201867f090e43347cc90c908fe16ac2cb801b077e0d5c1c994a707ae42b4503833b02fe3bac28b815f049e140c9d28115209a3fe444e835487270cc49c590ad271e053a0ecc39303b228c21c9c1db01ce358c22c8db084b71e2c89c825a871b305c21380468717139c023800d07034324243437d82be139c2c18e608287) (ReplayFast.packedGroup 6 0xd6c10b80bf01c64acc27890a901834adca14906d21f216f45fe91a08177012c07a80a182660bfa025c0430662004431f85d30a7e0054072811b0b72501481e8a3b0506227a021c04b0bae00440218183017628f40e280a11d521ddc7ed81c28177010c29f8011026a00a2021c04301de012a021c049008602ec53040438092298451086250eee3f6c050804b044201243ff8a11203e071c02140bb8176012c893833b065e085c31287810e36012400885d706d6177c8778eb5050e0ddcab58c54817701240b340a1809227b402580a10666175c05d83151679028629f86250eea3d5c02585d70022060c050807196822d14583851f163101a690e901f1501012e008804900d2012c0388a7926662d92038c04b00e202ee008853f014304d44f4404b80d2012c05080fb0022012482a900f01764ccc5468133153102ee5e18133181d02860088ea90efa1a543bb8fdb0dce1dc40e2808529c20b2a038c069002206aa034c0111d521df434a87770dce01a43b881c5010a276a034c04914c1012e0088ea90eee1b9c31f82b70efa1a543b881c5010a2744a0b89d2805b02648a894c880570a4c14d8aaa804b0a6c5414011802200940254011807e0124061801121c600ac2ea80250c7e00b4a71830703b60c0432080e71e7e397c1a3893d0316042c587402d8186004407a8493005617ac2ea80250a8a18fc01685cb00d20c04038958906d23fcc41786830a6501c618282a680d3009401585450baa00b42e5878b2b5200442f5863f06e2145c04c906923160c0476f402d8186012400880f5092600ac2ea8545004a177c016843b29fe3edc22d944525261e2c8c7801d00d21414287810724aa347c2c784230d52330a034c545005a53fc061801101ea1754249843b08b6463c012802b0f1651142f6863f0a0201a480e83031dbd00b60618049002203d4249802b004a18fc016806906d20a9c9e883031ded01a62a285390d06362429981911d4d00b60618011005617ac01285450c7e1d2c1b8907120d2056c15b402b804a030c31f82b70baa0a6401f402581860124012802b27da00b4a4f8cc8805b151400894bb004a00aca80843927da0cbc061804901ea05dc4268f61199100ae01280110a8a0cbc10b802b0092030ca5d8a07200e0e5401694bb0a8a281c80382171d8a563419785d700d242a475a8033036a227c12483090b1a37ba034c32f05462274435812d064d00ae1678070804b00941368258804b00ac01280c30761014e2eb854504224f6c2f682848057009400880c301ea18fc0d082410d0a0cdc03a80cd0bd652ec2eb8f610fb6083418c8ee51dae0ab406480ba804b52ec061801101ea151401294ff28a2014c8b040258186004402494e3004a177c1b5804901823162012c0110186009430883690092538c015802d805a2ea2015c5450bae172421f8441022208ec10894bb0186004407a84030c7e080c34287db27961f3c04f80a100d2539c90d82fd1e223c5478d8e4908ce00aa012c5450bae172421f8011022207cc11d821121de030c02494e3297603d42d085a9083a106c87186430f021c6c01281310fb614bc27a830d246a0b0a098d0230349009611d863f0d0a080a008c0c3026203dc06181310762030c01f8025057252ec2eb8131057a0aec15886190c4a1e0438d87771fb6089c0ac82c5038a28f41b293cb14ee00420acc04916d22c8491d8b0e80230cdc16282c7038a036c0084131807e009415e82b90c32030c2a2816b04c605649d8813128010566012803f02d6098c15c82bd0c3218ec061818700ea0cdc6a381590089061e06181a082d7030c01282b9057600fc2ea85450c7e4a4c15b843b060e13ea025c0c301ed0096061804b004a03de31f8555056d009607b85d50096151431d82010c4a1dd47ab877d0d2a030c024863f007e08340b585df030e009494a416b8a8a45ecad4931d095e034c06b8193022d009607b80c30092100c02586250efa1a540c3836b02d618943be869500924c2c4168acf0bea17cc283829d04c200920c9d1e3056d03de01f804b0c4a1df434a863b0186012431f82b70b7604cc1b780f70bbe061e9988ae88097012c01f825304c6030c31f81870b7613520c3c0492976175c2a2863b040208347b08187095e293ca5d8545066e01d40c94187875607aa025c0c3007e094c13180490c4a1e0438d877d0d2a1b6c16b926f248a100c14d86230096226c2fa837b204617a42f380ab030d094e2a2863b04a6096601f85d70c4a1e0438d80c30092089c5f88cad247630ba129c2012b1a540412483c2847708ec19b8a3c84930cbca80821704d103362a28539011202641088ff68187030c06640e59eb231c2066c0e50b5a03320e4c63f0e92407c4a141ab93a252e498541a18092293a098c6250f021c6c3bb87051fb6012462c8b692046072419d84a91825047609480a7866254d47d640718bae094c2518258809304740d581a10bae06641b38071023a012409880a7170904c608e81ab0342175c0cc807102622eac31486430f021c6c1dd8395194104c608e81ab0342175c0cc8367204e1e0438d87751eae04740d581a1009201c4a1f90a5259a177c28290ef02622dcc9e7904703020a1c1648ba482631c6c2a790db026104760d085d703320d6419f86250eee3f6c0388381076604741588b07058e)) (q (ReplayFast.packedGroup 6 0xce06d8197066a053c9fe86830066022404580b125ce0e9c03282f90f95019619a81970d06036c9fe803301620e9c18080db032e0cd40a7868327fa00cc05892e7074e01943fe813305ca0b6c0f38127062500ce09680db032e0cd40a781290066200c09e83af1dd500ce19a819727fa1a0c0da83ad0372065c3fe87d702264ff4341838305f2196c329830700664954ac3825704fe0c2c30a83571ca100ce0ed80330bb201ea094c0db0372065c19a814f02261ff4341915d0746200c1548277060e05e432d8127025206fc0e388730385071e2b081da8387196c28c8db106aa22c42af838a837f036c9fe918f0ba105e608981970d060cd41d182a901b6053c0bc907504ee09cc9fe918f22ba200c4548129037e183c2e841bf81b60cd40a78179074604a48c781bf05ee185c2e841b9832e0cd40a78031027a200c37941b5874e080c058824b04cd06ae2778ae70cbd06a603885df0bc204dc0d2c16b29d906860b58028833b100c24540478826011a0c9c405008d06462048046831313840234187880e011a0c1c3ed008d00a6280802882ef140c014416b887600a20b3c43f0051048e0918028826b1104014412d8a1a00a2094c4f9005104960948028824312ac014411b895a00a208cd4bb11410446089872a820f0a5419140e58d3a4daa039c2bd069901b6a4c87b680d700a40388111005e01ac2ef839501ba00fc08980e3020e0d0c316811b25c901ae0178337005204444bd80f480d3081c879404983a60e942ef9479040e3d1c1f893f50dd100be01f8125024200bc00085d9026a14f4a4c94fd087647041ec83d100d225149538049109a0672024c03f024a04840178001293210ec8e094fd07b20f44034816701ca01ac99887670a2a0122034c3ab00da008a017c54f024a01a4090803f23aa175421d802f04c64fb4a42811900e63d84904845b0b764a6418e848501c6277c1a1934e82330eac21d80231b0a01b427e80cd0a0a45dc09b402f8a9e04842ea803f005e0c5415b402f824200fc8eb854f024a10ec0348177008e16ec0178485092e04649048077001600347d092bb0a3213f4280861529fe0c6c9494119887647542a783c72abe44ec4d081372b5215147539293025a283a017d1d7087617547db845b005e05ac35f955f016237bc1dc811905ce49520bbc66b024200fc8eb854f024a10ec2ea91d500d2124c4048fb708b600bc1ea84c7011202c45bf8533296e141411e917724aa04dc0f981b90a8a09aa0b5cfa1216a45a20b3d3d5024904d609295b3024a16e4a7e83eb0ac604d20adc29f008d049e0938028800300041c9415980020baa09ec0010279055e00089d4826f00040ee413180024fba092c00114a504860008a40823b0004a40411b8002055a088c00110c5042e00088a2820f00045a740fd80022f6a07bc001158d03d60008b4281d7000461940e580022762071c001164903760008b128193000455640c580022bb2061c00118bd03060008cb0817f000460c40bb80022fd2050c001153501c60008b6e80d7000450940698002299a02fc00115a5013e0008a7c809300044f840438bb20f442a0403b89fe00a2016d2bd0051005615c82008023036c1cd4001807e18943ba8f57007600b4021864b002a004460e80710c4a1ddc7ed803b008600b43258001038a00540e484e301f9011614d8b92807700540248043005a004475487770f023f6c382871b00be056401b8029195a005400880490076303c5eb829b0f6500ee021802d066e0044024901f068a071462a8ffb0f6614141438844806f0cdc03a8d47009e13c40ef803b006e0a34022405f81de00b2027c5d70a9a43bc10a805f29e500b6021863f005a0adc07b804b8baa07fa016c0430d0e18fc01680111d521df434a87771fb61b9c3b881c52a22005417e8db7010a01a453d81e914d100b601680f70baa00b4021863f03fe0ada016c01500860044a4c85d30a7e1dc40f68dc5005a150c21a912d00960cd40f29035008a01ac82881a926fa026409b87d525f1012e008802d008614fc2e9863f009628ec6ab82710b71012e0088771225a00b42e9853f03da18fc827903d26fa0a0c04c8eb2805b0054008877101ba005400887711b8a00b422083bd0086174c31f81c50c4a1df434a87770dce413c81e94050bbe012c2fa80852a160f9414d905514d9012e60e838709da07841c6402d80221dc42e9853f03da0054021800b001200dc01993c7013200b475b835f062e0e6497c402d8ba618fc00880150a7e002c9e3802d013200240f68eb2802b010c02580a10eaa00fc2e983310406005429f9499023a3d6489680a70242013c075821d0436413c2ce883b0f9e0654294807f2a721b42027c015014e307429f85d329320cc41e9804f0d8e124ca8e81d51aae41443b940a1802218fc05d85b501420a9c0ed8043059e0b541cb8dee8143004402180a1017e18fc2da80bb03b63da205fc1f303ee561ca3040bb842e175c021801103320e54754877d0db602ec74b80bf240a10b40c440bf838a0a1c10240bb8c7e00440248ea90f0216d42eb80a100860cc422582fd076e47cc0628b8d1e6250a4aa740a180860cc400881330572368c05f80bb014102fe31f8133051502ee1ad8217017e038c8b192b321520494060404b80860cc4008804b01ea04cc6d180bb0bae) (q (ReplayFast.packedGroup 6 0x1460058d52808700040af803109d6010c34083350226065c04682d122ba4184887853302fe023c0b2941500a1023e23f90c921b242b4775408d800200c4275833505f2036432d81970226057c021868110e642b486394110eb60c7c8168069221e4952021c00100621a04021833501de01ec0af84eb0102196c17c80d9229e076c6d8875d2af2062a040c001066a04ec830407b867a0002021c001067a0004040807b011a27b42ec956304f2010c34d408d810201ec4f680012ac62b8a040c9e713de000401884eb0016039c03d818313da1764a0e8d5880f7000419e8001006213ac00580e70a9e098c0ed80fb010201ea01cc0392b8901ee2a781db00eb03ec7324071a5da126a034ce171bfe064c705406387fe0592028c15500a23a62030c12511ed017e065917480bb36dc1798f2f097a5702027cd731bca105c025c4bf062100be00085790ea61d9c3ac871b0cfe4e7a011c00103b600c415386a9241e1d746d2400f88020e32000c02f0002003c19a803f0d060bc407a4001805e0004077800e8003008c0078001006f002c01f4001801e012c0078063001e0cd401b803f0176080c0cb8c1d02223f4ca31953700021bbc058808f0182471c7ab8b990a0a17ec8374037801e0454343800f000200fc05d94e9019e0cec36b8b99050e0242007c02f001e03040278037011a003c07a80bb01ee0d0c19b805d0302091438a902280bb04b49a34037806e013e00780ea806f003c01b8023132e02ea01bc0f5001f00dc02e800f01c601c402781a91b020aaa007c05d006e01ec15a806900ea003c064815702d6432c3cd805f040e177c3168d3f2731003e03a806900ba175401b81cb203e1bd43778fdb0dd63d5c80887151de2042c0b58127001e432c3cd812b02620f1c10385df094e18b43d88231045a431433b80e1014a018414483510a0e06b203ac069006e0ad402e80c3018a0a5c0b590cb0f36081c2ef809507e241241bb81d10bea05743b386e72346028c89f406b80fa1542034c2b700bb17540cc803700d6192c03a8365056a0004342805d038a49e409b85eb019a1f6c24a405d80ea192c19b85d5154e05ac9d794fb0926048c0634037806e01ec05080dd017e03f409a805d01e604dc2f083a5000214fc14b94f10ece1b9c0b58069045d03ce09a805d00f603f4050829701ba072c11986ed0ede03ca09ac07b01fa028414b80dd026a3054079c0f30be904d62ea80bf026e17841d280010a7e268c0b59556806f01ec32580370c96000403d80dd01fa04d48ec876701e64c8209ac64b000201ec0e780dc826705ac22d412d81be04f2079c5df0349019e1038066818f05ac0d080f304160862007c16b0f3614fc2e7827d0ae6031c22e918b001e442a093c53f02d6173c1e9826f1b2d04760ca94e682333ad40d890fe82130f6c7cc83f9076a086207fcde303263792076c21702e21b2c23e832f0bae04647c1816b1ea1031e0b584568123073c10240238046174c0074023804600fa047c197288622f435b402386620494007802327ca0c94194827b0b8201940bb812d02361f6c9a040238662049415f80f301da1864160817700b6008ca9b8197056d023607680f700f7175400740439eb2010a007c12500f6016c041808d011e02440078065060e144a03dc331040603fc1838109057e03cc03d861902360c94194802304f649aa03dc331023a03cc15f80ed007605dc28d852302d605440a7953700f621c40119389018e0b646c9813c823b185430b86c902ed0426096816700c903fe1988203021203fc0b3806502ee120ca9441098662086c19483270c2e524a07fc0f306620afc07f953710e221340118329005a168c40840ff8d0a06340ba40f3824204d40bb40ed824a0cc4076815301fe00b481a952281db03b4089800f00de03fc016803b024203ca07fc0ed02260c82076c1250662085c7438365064e016c0b384a50d0901960928028806749844cc400b8066002c032812729c20474018829301da084c49f40ed8ce2174c005811d024e00c422c81db2836398408e83db00fa069a032c00b023a1a0c032832d22d603b4a70835d05260414a0d80ff0ba6056207fc11d1cc211640ed83db01fe04cc7568e851d96042493041338062196c1c18ec681ff00c413283a081db002c08e8065065a175c0764065824e0192049c1ef049d019600580930446019408e94d1006241d48348105120a03fc0999107025104ce005811d0062036c32d838f10e635a448a40ff823a036c22c81db0266196c43980ff1da504ce80c80ff1d91024e0058065023a1a0c17c809307420ccc83a8129116a11640ed8da6825353dc7c18df08127024c093c00b2a660472049c35f06c2002c032837f0676047431c82f9050e534406d8683220a096c07685330a0a19f42ef94f70d4617542a283db0ba2000c7cc809280cb002c08e868300ca0be43a394e105263742032c00b023a00c426894d10d06088c032839d0e8e0cec3c394e1028a406414993fb02be3bfc45a859880cb002c08e803101b61a0c32d8065202e21cc0af824f056a152ca708263122901961d1833329c20a4c6ee4033875a0474005c0db0066044c3418197066a4ff429980b31fa20c1c0da845300f651740058065075a0be432d910f205a4952032c1970066036c19a814f0f6a565440188730279) (ReplayFast.packedGroup 6 0x16dc1ff908705e62992061c00b007e06c413080c31bd20744146812b04ea03c41518de0818700fc0e480a50321002e00580a5834e01fe13981128017002c07b807b85363742038c1810415002e0058021839200fa005c07f00e2049c05280211b6e07a4005809901124e9420b81c5050600fc130820d16022f14076807b24f101fe03881270042002c04e80e1274901c6010800b013a02242db8deb274a035c2b48de91ba2061c75084a1053223a488d82648043002c13f8281235602741678071004240f42db40219dee3bf40fb81bb004246ac09380a52b861004a158e8b04a501c600582cf03ee0a0487782988017002c16781f8801737bc9d28deb001653e40618de903fa01fc09381df014a06cc0db85d7256d002e6f78db703d237c420b8dd1001606a413081130cd217c46f4841b1ef201c2052c1db127a02920e3c135038d056e0c8815a85cb49dc23d93b2807744d401d41bda356551c1c88281035206f4a798669022501c623988e900e10b6e0d8853083230b6c0c882f51bc90b6e6f580191bc50b6679186751e2506460c88dea830f37940c38de281af00640c88de32156379206ac0d701aa080216bc1b10a590b460d38137247d0b3e130803e85470ea41294273836200fa08fcdd3023e0ada0fec1911bc9047e0c38dd481d70b7411a400f801e00fa01cd0ad282a004c01c400f9bd2003c0918e16801f003c6ae80eb1bd20a1c0fe838d036242b408f852c83fb06c40dc805faa8a156c02f40eb83620a8caa2838d0a5a42b486440d980fa08b2065c07d033501160659034801f01146ae8dbd01d637a41cf80e7215a36b470b81fd036a37640958241243637a413881350246003a022cd5d01b2011409a8e16808b09cc86381f48017002c022414380161372000c1430001058e0b1800085930df4000402580160092015c00b00550b0e00594d283b307640004169801605a2160c00b2b990afe215800083af000400581d6856f115400041af835e000209fc13f00010abe0058700855b002c87442ab8016483a154c00b23650a9e00590948547171c000429f8016243a14ec5bf00010a6600583e482db002c0b642958b060002146c00b12810a2e00589ba8513002c9c1428780161c7a142c00b27a109f600588c484f7412c00042798016246a13bc00b2aa5091e005824684e3002c836426f80162572136c00b208509ae0058e3e84d331bc00042678016480a132c00b2111098ea24800084c3502c000425b916a000212ccf270001095e005881a84ab002c88c425380162dd2124c00b1c1109160058e9c847b002c346423bab920002118c00b209905be005816e845f002c876422d8016538a113c00b16f908760058ef50001086e0058954842b002c9f1421380164032108c00b28510836a178000841750b40004207a5920002101c00b218507fe005938883df3f2c00041eba6e200020f3cd9d000107968af800083c73dac00041e1a0c200020eecd9900010756005903883a3002c87c41c98cca00020e3cf8f0001070e0058338837f139c00041b98cba00020dac657000106c633f8000835b193c00041a98c7200020d3c637000106960058a228347002c5e741a1801628620cfc00b1861066e0058c2e8333002c5104197801627320c9c00b06d906360058368830b002c156417f8016068a0bcc00b033505de005819e82eb002c4ba4167801625f20aec00b1221055e005898282a7002c591415180162c820a7c00b164d04f6005897e8277002c62a41378b56000209ac5af000104c60058a82825b002c578412b80160a9a093c5b10001048e32d8000822b198c00041138cc20002088c00b14d9042e0058aa881fb002c49440fb80162a8207bc00b18b903d632c800081e7002c54840ef80162f6206cc00101d6517c6d68dd91c2e16bc06c945f2356094412a814b01cd03ae00085b11c2d038e0058ee081c3281c20040dd8d26000206cc00b05364032037c33704820554101806f055d033e0c28000819b002c17d40c9801604aa023c29b0bf21da4393818900fa011a063c00b13c10316000867f23fd030e24085ee818345d4aa280010c9e156c06540bf800208842758ee506fa16ac09440bb83b63b1a058c00109a2366a052c00b07ca159a051c00b03b624f41f282a71b490286000853f0ba619fc2e3879b2382107ca7c887e812b002c00082a71df2196c78340919f323e841df8372810705cc000800b1d3a43b433f819b010605ac805407582d64482021c0f1049d00de0008d631aa6196c6af403181ce358a005c037000200c4021865b007e024404a800b069e418418381db298a01d204ac0010062010c32d80ef03b60d546d8400b800219c402180310016024432d82f901de076c050874101f602540c540a1800200c41328042812300fc2e98090812b0364abc4091800200c4021865b20c253146b1405181ce354a021c04301ce014401f408f8a4e00fa046c07d2b5d010e1ef8042810318ac316831080f70ad41598b8080c718c44df404381de000403d804300c60f6c19a8681074e443c83a83a103c605943e88fa080c70004340833507420e9c021807b03c613cc000910700020cd434083a720ea010c03d910f00c5010e000833d0002020420a400b80020cf40008031011a196c02180e709d6002c6b1408d8002010c073803109d6)))) (q (q (ReplayFast.packedGroup 6 0x6c13180030b6e022406d81b1000a4994027801f01e2369c16a8458803f002c0df83db02ca378c8c98eeb0065001600a800b007e06fc00d8263000616dc04480db035209ac100801f03e20ba40278055055204ac00281d502ca3bac05f83da809f002c0df801b04c616dc0f891b103b642fc03c822102ca464c42f8eeb0066013a02acde100ba016402a8d2f044a095a02ec0030112036c01f809f00a21f6c08e8eeb00410146044804ba9a2024c1a18142803f006c0f282ed0506064a00ac00b007e06fc00d8263000616dc0d485970b12163c02e8015003a079c50393a504da08c403f401d803606a402e801501360abc03f4003803600fc00581bf036206a412d853f003a0ffc187809b0572000c025401d807e06c412d801b0112098c00e85690aca007c84394f700a209c40944051a74a0b946f8401f803600fc131801d0aca15a429f81b104b604ac0f693a4803b00fc0d8825b0112036c00581bf02ca464c00e8eeb003e033c095828b1ba1007e005803f0112036c0df816523260074775815f29ee295c1248df10536084477d401d807e002c0df81652326146400b808901b6200c0808029013250e4a7c814d0161005e044803f0362005c12d801f003a006c0d4823707f601ca00fc03f011214fc00bc01b001606fc15e82630b6e13c498d801700ba4e940f7830d04ea07440b240178036002c0df931b09e2098c2db8009003e005c06d81a903e2162c2cb810702ca369c06991931bc63bac0288032811300fc0448d53041a039a044c01b007e098c00581bf036204ac05a808904b6354c06090c7215a05ec3ad83fd0ae64e940b285d91d4207d205ac12b0a9e01ee0ed8da700f6084a059c03300fa537a058d4f71be1029616a92d303a6037c3b1409d80fa32b2045c24107b5022609582851ba101fe00182ec80df0d0c109405d8696006a028cae106aa099c730404f80360b347498e6f1c964494758404b8036027415782588037006c99b81050206026400e80d11bde012c11a81fa8097006c08281031bde002c00d933701a206b4100826d0aba4e92022c0df15fd00ee037812a8043076c1aa828b1d7d006e01f801b01ce354c01d81b104b6006ca68822300423984022804f02bd01163268248807700ec00581bf009601141ff404b8016006c025822327f600ec0df804f14ae3c4c0f4894e809f006c80c8de103fe0ab2025c01b00a100ee00d80e71aa60086a6882230692050a00dc021003637bc15f800b037e06c42b282d507b5006e010800b037e00ec6f4816500363e641cd851d00c9011612a8de08077008419882bf001606fc28c852704ee011401d8de104aa012c0ff91f5218e1d6c7ec404b84aa002c2938331057e06fc0aa80b305a5011685e8473001a42b412f81548077002c0588d731bda37446f28375098a0322010c00b037e008428c85270076094c10d8eeb1bda35cc85684c5217a379201dc18d1bc100860c6800b037e37a400d80211bde04bc01d81d71bc20f6c129821b04ce05a405e8da68077063400581bf1fd237941608de0804337bc00581bf1bd203fc0c681ad06f20ff40eb8de101b2378a00dc00b037e06c4856801b01fe0ff47d081a70356165c04e808b030a162402293a48037002c0df80c11bdd002e01d804b007e072400d812703b6106c130805d014a002c6f5804f274a00840de958709760b6201dc03b007d017600d812a80770b3c00d812b007605f46b98deb00fe374425f805c80ff012c01d8521059e05f46c9801b02560294a26828b1df500ee00d812b014a00ec6e8805d030600aa02ec01b055500ee00d804b02560294a26803b05563bea01dc04b014a513478f8f1d0362044c30882cf097a00ec74a404b814a37a407082cf007e0724093804b0041013e00d81db02561d741558ebe809706c4282852c8043006c0ed812b001600841428ebf03161dac1094021803604ac005917700563afc0e6929680370b3c00d802101360412010c021003644d406b80a50206041400f80d10132100491885ef1bc2105c11340218f0e006e01080a501ae006c12a90b101c637ac0448401009d006e01f801b0042029410880d7036207241068113024e184c447804b2a321d849d2404b8436378200dc021014a035c025807f0802006c00f800d007e07240938a0701d254646f0821b00ba4e92044cdef274a049c503407f8096022c04d807f02fe364c1378de080ff11fc23982d6809701fc06b80a50042012c197803f0362044c30995c303c208fc9d2407f81ae0294010804b065e4bcc02ec26d04e201741368089016a00fc0d8952c80bb2094ae1861300fd012e6db800b0096094c1138ee300ba049c28291770459012e7488e591e26012c78b4021814a03846f4803f03620084136828d051203c46f08253075237aa010c0a501c237a4a2680c3004216dc2b480d727490386242815a81af035c16781f301c203b40d38269022601e487f40ed859e07dc93b90ee81c309b4138907881af0b3c0f98a97034e09a408986690cd63fc408c40c3830e37aa005c0c30016071c06b8115039206a42928db719c607a45e040d7807e030c0938deb0016071c108812b04da098414485251b6e035c0f48b01178a073c259926881af2db407b8ce917924a840b882268187030c005803f036207241308113034e1494138812b0422) (q (ReplayFast.packedGroup 6 0x31200dc01f003601de0d4812b007e06c40dc84d100be06a401f81b103721344039c12b00b1017e0888293056d006e01f81b1003e06a4103801b00be01a4024803100df37fc12080ca80d3358c032c0cf01cd017e01f801f0352081c00d80c909ae129c02f821305961ec437a807d0db60a14102405f803e00fc02dc1a9040e450c2e980510a7e21e200dc03f0036016c00f405d83620b5202dc1a9040e04ac0c4805985360ada00dc20d01ce0064103801a80af081c01f40539bba358c095824101cd01460b59142809f06c40784007a1de175c00491270da63b741b1832f042e013c00395611d6a0754379404f8bae085c177404b865e0392024d5451ac500b6166801e8053020433b4003835e000a011c13f000500661438002801b06d400140098246000a003c2e30005000600180010046001c09a813702460f6c1c68597001200640068dd2803300240038135004604dc00083db009e37ec2f88e00801f0f6c6fe40098006001c0918135004604dc00083db071a165c01480091bb600360958f87055209c43f780528013001c09a8023003212d40074001800600040048007026a048c0738017005a00340af4001800600fc0048007026a04dc09180e7002e00b4a70800b000100b600180070246002401f81b5004614b42ee80828013007c0018007026a04dc016931b036a090452e8123034e017c024905900110126095828b06aa3692016c003000e048c09a8023071a163c7cc94ec8047000c0038137026a008c09180b7038208a41ed811f00521c3c2388f890092000c09a8123005a37f40c48ae102be4b44032824e805b000c09a813702460a7c0c48dfc80530a6c06540238046001c09a8f890b1e11cc2cb8f9911fa0dca011c003000e04d47c481b50092008c0a3813906a600a2011c003000e04d413e80490096465c0c780cd1f12048c011811f051600b408080088047000c003813504fa123c024804b031e033409b8123089e4c6c26581010fb607c4011404b8006001c0da82408093000c003813504fa03347c48485026e06d4091816f01ce00240af891d01520572003c049011e001a01ac4290009001e01f80510092069c103851d000e3e6401a8109212e00a4025911300b2000c0d382071f3208741b9861502424b7c96e82e1040e015c799405983b22d1202bc0b306820272025c049034e081c28e80071f3200a410e82b90542049412240358092069c10380071f32147410e8057005200d415c82a100ca091201ac545034e03549208545031e06540258ea70f161742003c003034e081c10e804900a203d4086800504720f6c0038035031e065404580588073044406f80fc806b000c0d38207009203d4002803900a20874086832b1ac608e401a83db041e08bc00b94e1043248dc0ea825080af015c02d802880b33a9c16a836e80a300fc02881a7040e063c0ca94991d4e09ea02ac22b02bd0146001853d0092069c0bb82a7048a0874103851d0122043415282d10b3e0014173949907d6046c147404b834e15148504049834e0052004c1350092002400b800da9c2002e0c48d5e8013002c0018009009604dc02481db025606d40d48619001a028c0288d7505ee22dc2c882d5022e34c42d2806f28b501460018049026e076c0958050801b000c024813703b604ac006805185c2249a006c003009604d413e848f031e02dc00481370092076c09581b5035235d417b81f1226e1f6c6ad92c31a62095a005c003009204dc0ed812b01d6249a004c003036a0124025800902920bc2004c003015e05b409b81db025606d40d4817700ee002c15681790012003417b81732b6e03ac22493c4809704d409b83db0092012c01f819503b604ac02880ad0382062408f89530555014609a813707b600142cb8926809704dc0ed812b026a06a4122870f00160f6c15080048093000c09a81b5026e015402882450e1e06a41ed8005009208bc0254055848208bc078804b847a35d40c4804b1abd014600181b506c9013e09a858f070a0012024c2b905410086178814b0baa05ac7a58132803f0334001401d839604c200bc221002e007414880e70256354200ec15d007e000c0738017018e088406681cb05961bd43a6801b03d6058c09581db1cba00ac2bc82848037062401b40178286005c9fd82210256006c14894f7012e043c15b401b82be0a44a688c151205005e00187a704420a1c066801b002e057c00e8e610092175448a401b85260884095801b003a116413c823b026a062200ec13707d5006e00187a704420a1c066801783b644b42e9813703c6450c7a2828f054a082400ac2730371002e00180e70572070c16e82df05761bcc0bb822f043e002c2ea81e08017039c379953f1a62244a002c003071a048c0344003802e022406d801b007e098c00581bf000616dc00a8021009e0014138801d0b2237c400f848f1ce637a2027c82b003500864019059020209b403d80db2a42374414d8142800b000c04480db007e002c0df80050132021c027802104420144101823d2a423bac730809302be0b24570926125a1014611080150006022406d801b007e002c0df82ed00a242fc03c81652326127477584950591014601f8003002a022406d801f1bc2099c028402184da036c01081db1dd6369c0c78458809f006c0d48e6c800b0054005803f037e) (ReplayFast.packedGroup 6 0x37c00682990256000c0098156803b1bac34a8084803717842bb801d0042000c019800900360a6c50f833b0686008c1c4824e80470624018401b803a006c01182910049008e1398021003a003400d85e1143e008c0e5925f25b62a1a011c01d000604ac009800c80430074006801b0bc218ac00a802103162a347fa829116f6287c19d8023058a0ac403040238bc217da010c01d002a0034010833b06860a1409581db001a36940e5838928b500862f0862b143e19e4148878d0f1e24d47ed874f01be0b1c16586011ce900762f0862b002a003400e833b0042084c0b380df2581008600e833b0bc2003401180df05163fb46bb401d803617840068021000604ac0178131003a0a4c2d384b7096602542b4823a805f00842f0800d0046037c01c828b039617d43b383891fb60152011c003001204ac0198577001a008c0e281cb01fa06240058e1f24f6431c9d94023801a008c2d380fc8047000c00480330312002c3108dae8043178400a800d0216084c0b380df0b4d006e2f08015001a0acc0f48885003603e4085401b801a03e4139800d028a178415981e9110a0b3410a92db01f50056006801501be006c7088273049a093c16a899e803709cc006801501be178400d802105aa46643a98767264205d2010c0210bc218ac006801501be073c12780551fea1bd495180fc804309cc00d82410bc218ac006801501be073c010824f1fea05d2010c01b0bc2007c00681cf0572467419d806080371784315800d002a037c0e7815d00923fd40498915065e177400d40159d06003600a802f001a00cc06e8b64801b00bc01180030012003401a81370536008401f82d716da14145a085d9062255c458880f1057e005c53d40218046000c01a81370536008415b827104da084405c8825207900d601f802f002a2d9400080030012082c00180090042008c00a829b001a0adc0958229048227b2018c2b70422387a017c0230536008415b802f0aee008410880030012387a017c0030012008c14d803f036215dc01080150bbe17845b481270ba614fc050903d11d246ac01793db03a2075429a402f9db615ec78540298b6e000a010c003002a00840af84d716950086093818902bd00560118003001200540108029026a29fc5b6802f007d00a603e8023004200540188a7e80430054095854f03b6008c14d8003001a002401485b7007e00d40e695251d862d042598e5d004227ba01ac54f000616dc00a8a7b14e245dc28281dc805300fc0018009001a0a74000802302be082c2428046802b008c00a8003001a002401a93210ece1d943b7803f0ea63d5c38d92850302082c16d84850a0a3ecc01485fb053a01aa01ac003001a00d41b289e4806b00542eb85e10bbe000c006824100ea27ba00ac03b000600d409a8023002a21945b6929f0eb21d4c38d8767264217942fc85e320464a1405585ff0e66067201dc035078e2d1401f934b13e500d603e815f00060034004854f031227cc0458dfc8063479c27b8040804700c406e815300460444018803302a254940a74033824e000a018c0230256057c0c4805e805b00240014023800600340b08337018d005614d814e8027002400282cb096612dc76187831e0d001601f80090dea3f6c34a87150bf20dec24280708007000c0af8005002a00fc0d88023006200b44af81a90372076414d864b07d6004ca6882431cd500c60af893b052e016c4af814103620974127892325b6267a011c003000a0054011828b025605040af8d9f1d8e093c89690351cd6012409280a68047000c00f8015000a057c1f581c51b3e093c036804c802b00540018005007e033c0ae4015800600140288174800b00fc00a80050006057c0d88033004626fc4d582d50062129c127893b056a018c0e989c300ce0fc2019c1b102ce0b5412782b5006203f4aad813d03d601f405240318362088419b85dd052a375c103402383620054002800302be008c2fe80428047000c0af8005002a06c401182d50d5a093a011c003126a0a5c0958355017500560018175053600fc00f82cd00060064002820707b600cc784827104da04ac1468337006a07841ff8fa121b2091c1258001215a0fa43584005800a000c0af87a102ba248c48e803f122e00544868349007a4b2c1648079052900560af81a9040e005c14a4005922a000e00280df007e007c0d48207002a06c400280030286008c12080cf07b601ba011c12b00bd000e0d881a9002a000c018833b000a0d0c01d8001008a008c583829b0482014e09582b6808b06c4024809301e2279201dc00300620d0c0d480150676001406d8873100600ec0249233012500eea908072800700b40d8800501b62c040a794d1008a06a4103829b0006000401d82b68007053c14d8b5116da060c6ee827107fe000a011c331004500c60168030808b135c5a84031807e0014018807714d22c04096822326a60a5c97285df0bc22bd4022805d034e0dba024c01729c100c600280db00a600c4064804913cd014e00280db029e5344024c11d053637746fb8275030900c631680050bae08340a1925905364fec97285450bbe17240b589e48037078401f40058032015c00d8005007e00c40d88069009201ba00ac4d10029001600c803f036206e4268801b053600dc02c8053215a09c403483db051a3e8400240798926))) (q (ReplayFast.packedGroup 4 0x12140e7807d2691003e1398003001e002c00681cf002201f409a801506ca04ac0ed802b096208ea00ac003001e004403e813500160692008c273001a003c0018011001656bc00a813501de0b540d24015801a003c00881cf0ab21d6437c8029000200540e782cb01b63b94124401584e600a4000800f001a073c2ac87590df21bb4ad780110256076c16580df002a03cc16a8196802b0a4c11980271d550046007801500fa003400b81cf011a00040d181a10ab21d6437c80110595005e01480158006002c09a819e801f059c005813b0006002409a8189002a032c0074015801604ec09a800904e6062400680df006e039c1cf8241042636ba005c2730032006c00a8017001609040cd401b84e6005c843800b8016005400c81988017000c0048033003205740a180e70015006601f801b003e006400b8015041a29842bb925906760d0c0258a108037005c00d801d007e00cc06794c6803b006c01981888037000c0048017001a006c01f80cf01ce037c6af401b807e09cc2ed80cf124649641a1824f065e03c40ac40178036005c00e803300360b0c00180090256039c0248909031239a200ec01b002a275a00dc01b002a04ac14c801d15d224ec0198189056d007600d8299025600340e5801d03b6369200ec00d0036072c00e86f50596) (q (ReplayFast.packedGroup 3 0x2c4928c0f068633a2002c033000300fc0008003026e00340058009027a270c14d80111336013c325824f27f60012008c00b001a04f414d8003025624dc0e5801280130004001813700160024015818900a600260c4800d01be00fc0008065006d00060088000800b435482340018052000c0048001002a003c006803f0416121400d800d001e0a6c9a780050bf20cec7e982c705963054158806128b6005c5f8401b8006002401f820b090a036c06f839b053617e43b7871b049e411c4df401984e60a7200bc2730481005600880151cc2039c01b40158022062448e4011805209cc01f80030012003c00680010a6a) (ReplayFast.packedGroup 2 0x300020014007800d0016134400c800709ae0c42003c005124a26f2001c02d000a003c0008005001237d400180190536376c09580e304da0844118800d0016249400389bc80130034005892500020014004833b003233a414d83491bb62f0c893812a801300040028019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35477 : (runProg 6 (evenMask 217) (s35477,get4 s35477 0) p35477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h42 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35477 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4099 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R Z4959 u14 14) u48 48),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1817 u107 107),(R Z5560 u45 45),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),(R (R Z6862 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4379 u38 38),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5208,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R (R Z5686 u45 45) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),(R Z7168 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4691 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5326 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5990 u4 4) u28 28) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3579,(R Z7696 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z4836 u76 76),Z758,Z758⟩,⟨Z1635,(R Z5430 u127 127),Z1635,Z1635⟩,⟨(R Z2635 u52 52),(R (R Z6761 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4208,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z4985 u14 14),Z1076,Z1076⟩,⟨Z1856,Z5592,Z1856,Z1856⟩,⟨Z3018,(R (R (R Z6881 u4 4) u52 52) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z334,Z4451,Z334,Z334⟩,⟨Z1210,(R Z5236 u38 38),Z1210,Z1210⟩,⟨(R Z2081 u120 120),(R (R (R Z5731 u38 38) u45 45) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,Z7277,Z3375,Z3375⟩⟩,⟨⟨Z628,(R (R Z4749 u14 14) u76 76),Z628,Z628⟩,⟨Z1490,(R Z5346 u90 90),Z1490,Z1490⟩,⟨Z2489,Z6370,Z2489,Z2489⟩,⟨Z3645,(R (R Z7752 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨Z808,(R (R (R Z4868 u45 45) u76 76) u107 107),Z808,Z808⟩,⟨Z1655,(R Z5453 u127 127),Z1655,Z1655⟩,⟨Z2661,(R (R Z6793 u4 4) u68 68),Z2661,Z2661⟩,(R (R Z3973 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R (R Z5010 u14 14) u38 38),Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R (R Z5624 u107 107) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6980 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5260 u38 38) u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R Z5805 u107 107),Z2202,Z2202⟩,⟨Z3443,Z7515,Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R Z4786 u76 76) u90 90),Z684,Z684⟩,⟨Z1556,(R (R Z5368 u38 38) u90 90),Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R (R Z6727 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z7851 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R Z5493 u48 48) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2755 117),(R (R Z6815 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4307 u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5046 u14 14) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R Z5654 u38 38) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3120,Z7088,Z3120,Z3120⟩⟩,⟨⟨(R u42 Z460 42),(R Z4614 u107 107),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1372,(R Z5293 u48 48),Z1372,Z1372⟩,⟨(R u42 Z2257 42),(R Z5845 u48 48),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3522,(R Z7593 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R Z4813 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R (R Z5401 u48 48) u90 90),Z1585,Z1585⟩,⟨Z2593,(R (R Z6745 u4 4) u68 68),Z2593,Z2593⟩,Z3789⟩,⟨⟨(R Z915 u90 90),(R (R Z4939 u14 14) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1762 u106 106),(R Z5524 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2830 56),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4061 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z4967 u14 14),Z1025,Z1025⟩,⟨Z1823,(R Z5567 u48 48),Z1823,Z1823⟩,⟨(R u121 Z2951 121),(R (R Z6866 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1186 56),(R Z5213 u107 107),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u56 Z2049 56),Z5693,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3318,(R Z7225 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z547,(R (R Z4734 u14 14) u76 76),Z547,Z547⟩,⟨Z1461,(R (R Z5331 u90 90) u107 107),Z1461,Z1461⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6006 u4 4) u68 68),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3594,(R Z7710 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4841 u45 45) u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1640,(R Z5435 u45 45),Z1640,Z1640⟩,⟨Z2642,(R (R Z6772 u4 4) u68 68),Z2642,Z2642⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4223 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z4991 u14 14) u38 38),Z1088,Z1088⟩,⟨(R Z1867 u68 68),(R (R Z5599 u38 38) u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u57 Z3022 57),Z6921,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4466 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5241,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R (R Z5737 u38 38) u48 48) u127 127),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3385,(R Z7358 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z635,(R Z4771 u76 76),Z635,Z635⟩,⟨(R Z1498 u125 125),(R (R Z5352 u38 38) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2499,(R Z6694 u52 52),Z2499,Z2499⟩,⟨Z3656,(R (R Z7764 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4874 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5458 u38 38),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z6799 u4 4) u68 68),Z2665,Z2665⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R (R Z5024 u14 14) u107 107),Z1116,Z1116⟩,⟨Z1954,(R Z5630 u45 45),Z1954,Z1954⟩,⟨Z3102,(R Z6992 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4518 u38 38) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5267 u38 38) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R (R Z5817 u45 45) u48 48),Z2209,Z2209⟩,⟨Z3470,(R Z7522 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z692,(R (R (R Z4792 u48 48) u76 76) u90 90),Z692,Z692⟩,⟨Z1560,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R (R Z6733 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨Z873,(R Z4922 u14 14),Z873,Z873⟩,⟨(R u42 Z1726 42),(R Z5502 u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6822 u4 4) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z287,(R (R Z4312 u90 90) u127 127),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5193 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z5658 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),Z7124,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4631 u45 45),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1378,(R Z5302 u127 127),Z1378,Z1378⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5856 u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3530,(R Z7628 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4818 u45 45) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),(R (R Z5407 u90 90) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2602,(R (R Z6749 u4 4) u68 68),Z2602,Z2602⟩,Z3828⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1768,Z5530,Z1768,Z1768⟩,⟨(R u56 Z2834 56),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4068 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4190 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4973 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5575,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u121 Z2956 121),(R (R (R Z6872 u4 4) u52 52) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4424,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),Z5222,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2061,(R Z5701 u127 127),Z2061,Z2061⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4738 u14 14) u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5335 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R (R (R Z6022 u4 4) u52 52) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,(R Z7733 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z794,(R Z4847 u76 76),Z794,Z794⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨Z2646,(R (R Z6782 u4 4) u68 68),Z2646,Z2646⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4996 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5603 u38 38),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3032 57),Z6929,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5247 u38 38),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5752 u38 38) u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3422,(R Z7445 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z646,(R (R Z4776 u45 45) u76 76),Z646,Z646⟩,⟨(R u126 Z1536 126),(R Z5357 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2503 u110 110),(R (R Z6717 u4 4) u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3689,(R (R Z7768 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4878 u45 45) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R (R Z5480 u107 107) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2706,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2706,Z2706⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R Z5031 u14 14) u45 45),Z1123,Z1123⟩,⟨Z1963,(R Z5636 u48 48),Z1963,Z1963⟩,⟨Z3106,Z7039,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),(R Z4531 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5280 u107 107),Z1358,Z1358⟩,⟨Z2242,(R Z5823 u45 45),Z2242,Z2242⟩,⟨Z3501,(R (R Z7529 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1569,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1569,Z1569⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6737 u4 4) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨Z881,(R (R Z4926 u14 14) u38 38),Z881,Z881⟩,⟨Z1744,(R Z5512 u107 107),Z1744,Z1744⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z291,(R Z4334 u107 107),Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5197 u38 38) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R (R Z5673 u48 48) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R Z7130 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z499,(R Z4651 u48 48),Z499,Z499⟩,⟨Z1390,(R Z5314 u90 90),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5958 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3564,Z7639,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4825 u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),Z5419,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2610,(R (R Z6753 u4 4) u68 68),Z2610,Z2610⟩,Z3833⟩,⟨⟨Z961,(R (R Z4950 u14 14) u90 90),Z961,Z961⟩,⟨Z1787,(R Z5536 u38 38),Z1787,Z1787⟩,⟨(R u56 Z2888 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4199,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z4980 u14 14) u38 38),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1847,(R Z5586 u127 127),Z1847,Z1847⟩,⟨(R u121 Z2963 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4436 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1199 20),Z5229,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2074,(R (R (R Z5724 u38 38) u107 107) u127 127),Z2074,Z2074⟩,⟨Z3339,(R Z7254 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z4743 u14 14) u45 45) u76 76),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1478,(R (R Z5341 u38 38) u90 90),Z1478,Z1478⟩,⟨Z2485,Z6134,Z2485,Z2485⟩,⟨Z3617,(R (R Z7739 u28 28) u52 52),Z3617,Z3617⟩⟩,⟨⟨Z804,(R (R Z4853 u38 38) u76 76),Z804,Z804⟩,⟨Z1651,(R Z5446 u45 45),Z1651,Z1651⟩,⟨Z2652,(R (R Z6788 u4 4) u68 68),Z2652,Z2652⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z5004 u14 14) u38 38) u45 45),Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R (R Z5618 u48 48) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3048 121),Z6955,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4492,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5797 u48 48) u107 107),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3430,(R Z7502 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z679,(R Z4782 u76 76),Z679,Z679⟩,⟨(R Z1547 u90 90),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2509 57),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7817 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4887 u48 48) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5486 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6810 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5037 u14 14) u48 48),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z5642 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3116,(R Z7051 u52 52),Z3116,Z3116⟩⟩,⟨⟨Z436,(R (R Z4594 u48 48) u107 107),Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z5286 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R (R Z5831 u45 45) u127 127),Z2250,Z2250⟩,⟨Z3510,(R Z7578 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4802 u38 38) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R (R Z5395 u45 45) u90 90),Z1580,Z1580⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6741 u4 4) u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4935 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1757,Z5516,Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R (R Z6834 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨Z295,Z4351,Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z5202 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R (R Z5679 u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7154,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4670 u48 48) u127 127),Z514,Z514⟩,⟨Z1427,(R (R Z5319 u45 45) u90 90),Z1427,Z1427⟩,⟨Z2336,(R (R Z5974 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3570,(R Z7689 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4830 u45 45) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5424 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R (R Z6757 u4 4) u68 68),Z2629,Z2629⟩,Z3860⟩,⟨⟨(R Z968 u84 84),(R Z4954 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1813 u107 107),(R (R Z5552 u48 48) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z6856 u4 4) u68 68),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4088 u14 14) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4103 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z4960 u14 14),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1818,(R Z5564 u45 45),Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4391 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5687 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),Z7202,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4703,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5327 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5994 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3589,Z7698,Z3589,Z3589⟩⟩,⟨⟨Z775,(R (R Z4837 u76 76) u127 127),Z775,Z775⟩,⟨Z1637,Z5431,Z1637,Z1637⟩,⟨(R Z2637 u52 52),(R (R (R Z6762 u4 4) u52 52) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4211 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z4986 u14 14),Z1077,Z1077⟩,⟨Z1858,Z5593,Z1858,Z1858⟩,⟨(R u57 Z3019 57),(R (R (R Z6883 u4 4) u52 52) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4461,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5238 u107 107),Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R (R Z5732 u38 38) u48 48),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3380,Z7289,Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R (R Z4750 u14 14) u76 76) u127 127),Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z5347 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2490,(R Z6394 u52 52),Z2490,Z2490⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4869 u48 48) u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1656,(R (R Z5455 u38 38) u107 107),Z1656,Z1656⟩,⟨Z2662,(R (R Z6794 u4 4) u68 68),Z2662,Z2662⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R (R Z5011 u14 14) u38 38) u127 127),Z1113,Z1113⟩,⟨Z1919,(R (R Z5625 u45 45) u48 48),Z1919,Z1919⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6982 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4509 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1282 u90 90),(R (R Z5261 u38 38) u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R (R Z5806 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨Z686,(R (R (R Z4788 u38 38) u76 76) u90 90),Z686,Z686⟩,⟨Z1557,(R (R Z5371 u38 38) u90 90),Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R (R (R Z6729 u4 4) u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3721,(R Z7852 u52 52),Z3721,Z3721⟩⟩,⟨⟨Z859,(R (R Z4897 u76 76) u127 127),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2758 117),(R (R (R Z6816 u4 4) u52 52) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4308 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5049 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R (R Z5655 u38 38) u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3121,Z7091,Z3121,Z3121⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4618 u107 107) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R Z5296 u48 48),Z1373,Z1373⟩,⟨(R u42 Z2258 42),(R (R Z5846 u48 48) u127 127),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3524,(R (R Z7595 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4814 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1590,Z1590⟩,⟨Z2596,(R (R (R Z6746 u4 4) u52 52) u68 68),Z2596,Z2596⟩,Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4940 u14 14) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),(R Z5525 u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2831 56),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4117 u14 14) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z4968 u14 14) u38 38),Z1044,Z1044⟩,⟨Z1829,(R Z5570 u48 48),Z1829,Z1829⟩,⟨(R u121 Z2952 121),(R (R (R Z6867 u4 4) u52 52) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4415,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R Z5214 u45 45),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5696,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3319,(R Z7238 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z550,(R (R (R Z4735 u14 14) u76 76) u90 90),Z550,Z550⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5332 u45 45) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2426 u48 48),(R (R Z6010 u4 4) u68 68),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3596,Z7714,Z3596,Z3596⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4842 u48 48) u76 76),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1641,(R Z5436 u48 48),Z1641,Z1641⟩,⟨Z2643,(R (R Z6775 u4 4) u68 68),Z2643,Z2643⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4226 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R (R Z4993 u14 14) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1868 u68 68),(R (R Z5600 u38 38) u45 45),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z3029 57),Z6923,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4467 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),Z5242,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),(R Z5741 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7400,Z3386,Z3386⟩⟩,⟨⟨Z638,(R Z4772 u76 76),Z638,Z638⟩,⟨(R Z1499 u125 125),(R (R Z5354 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2500,(R (R Z6713 u4 4) u68 68),Z2500,Z2500⟩,⟨Z3658,(R Z7765 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5463 u38 38) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,(R (R Z6800 u4 4) u68 68),Z2694,Z2694⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4265 u90 90),Z194,Z194⟩,⟨Z1118,(R (R Z5027 u14 14) u107 107),Z1118,Z1118⟩,⟨Z1956,(R (R Z5631 u45 45) u127 127),Z1956,Z1956⟩,⟨Z3103,(R Z6993 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4523 u38 38) u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5277 u45 45) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z5818 u45 45) u48 48),Z2210,Z2210⟩,⟨Z3471,(R Z7523 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z695,(R (R Z4793 u76 76) u90 90),Z695,Z695⟩,⟨Z1562,(R (R Z5384 u90 90) u107 107),Z1562,Z1562⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6734 u4 4) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3756⟩,⟨⟨(R u20 Z875 20),(R Z4923 u14 14),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1735 u38 38),(R Z5508 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6823 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4022 u48 48) u76 76)⟩⟩,⟨⟨⟨Z288,Z4318,Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5194 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5661 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z7126 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4643 u45 45),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5862 u127 127),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3531,(R Z7630 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R Z4820 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),(R Z5410 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2605,(R (R Z6750 u4 4) u68 68),Z2605,Z2605⟩,Z3829⟩,⟨⟨Z943,(R (R (R Z4945 u14 14) u48 48) u90 90),Z943,Z943⟩,⟨Z1770,(R Z5531 u127 127),Z1770,Z1770⟩,⟨(R u117 Z2863 117),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4191 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z4977 u14 14),Z1054,Z1054⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5576 u127 127),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u121 Z2957 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4427 u38 38),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5223,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2067,(R Z5707 u127 127),Z2067,Z2067⟩,⟨Z3333,(R Z7249 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4739 u14 14) u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1473 u61 61),(R Z5338 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2451 u127 127),(R (R Z6026 u4 4) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3614,(R Z7734 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z798,(R (R Z4848 u76 76) u127 127),Z798,Z798⟩,⟨Z1646,(R Z5442 u127 127),Z1646,Z1646⟩,⟨Z2647,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4997 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,(R Z5606 u38 38),Z1899,Z1899⟩,⟨(R u57 Z3033 57),(R Z6930 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4479 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5249 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5790 u45 45) u107 107),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3424,(R Z7449 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z647,(R (R Z4777 u48 48) u76 76),Z647,Z647⟩,⟨(R u126 Z1541 126),(R Z5358 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2504 u110 110),(R (R Z6718 u4 4) u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3696,(R Z7774 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4881 u45 45) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R (R Z5481 u45 45) u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2713 u120 120),(R (R Z6805 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4283 u45 45) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5034 u14 14) u45 45),Z1124,Z1124⟩,⟨Z1966,(R (R Z5637 u48 48) u127 127),Z1966,Z1966⟩,⟨Z3107,(R Z7043 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),(R Z4535 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5283 u107 107),Z1361,Z1361⟩,⟨(R u42 Z2244 42),(R Z5826 u45 45),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3505,(R Z7537 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u110 110),(R Z4799 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1571,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1571,Z1571⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z6738 u4 4) u28 28) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z882,(R (R Z4929 u14 14) u45 45),Z882,Z882⟩,⟨Z1750,(R Z5513 u45 45),Z1750,Z1750⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6831 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4342 u48 48),Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5674 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7134 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z500,(R Z4654 u48 48),Z500,Z500⟩,⟨Z1391,(R Z5315 u90 90),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5962 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3566,(R Z7641 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R Z4826 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R Z5420 u38 38),Z1606,Z1606⟩,⟨Z2611,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2611,Z2611⟩,Z3854⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4951 u14 14) u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,(R Z5537 u38 38),Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6849 u4 4) u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4079 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4982 u14 14) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1850,(R Z5587 u38 38),Z1850,Z1850⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6878 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4442 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5233,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2077 u120 120),(R (R (R Z5725 u38 38) u45 45) u48 48),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3341,(R (R Z7255 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z4744 u14 14) u48 48) u76 76),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1481,(R (R Z5343 u90 90) u107 107),Z1481,Z1481⟩,⟨Z2486,Z6158,Z2486,Z2486⟩,⟨Z3619,(R Z7740 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4854 u38 38) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,Z5448,Z1652,Z1652⟩,⟨Z2657,(R (R Z6789 u4 4) u68 68),Z2657,Z2657⟩,(R Z3931 u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4254 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z5005 u14 14) u38 38) u48 48),Z1107,Z1107⟩,⟨(R u117 Z1905 117),(R Z5619 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3059 121),(R Z6957 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4494,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R (R Z5800 u48 48) u107 107),Z2194,Z2194⟩,⟨Z3433,Z7508,Z3433,Z3433⟩⟩,⟨⟨Z680,(R (R Z4783 u76 76) u127 127),Z680,Z680⟩,⟨Z1553,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R (R Z6724 u4 4) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3715,Z7829,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4888 u48 48) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5487 u45 45) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6811 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R (R Z5040 u14 14) u48 48),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z5645,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3117,Z7078,Z3117,Z3117⟩⟩,⟨⟨Z440,(R Z4598 u107 107),Z440,Z440⟩,⟨Z1368,(R Z5290 u45 45),Z1368,Z1368⟩,⟨Z2251,(R (R Z5837 u45 45) u127 127),Z2251,Z2251⟩,⟨Z3512,Z7584,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4804 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R (R (R Z5396 u45 45) u90 90) u127 127),Z1581,Z1581⟩,⟨Z2589,(R (R Z6742 u4 4) u68 68),Z2589,Z2589⟩,Z3784⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4936 u14 14) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1759 u106 106),Z5519,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2816 126),(R (R Z6835 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4058 u14 14) u90 90)⟩⟩,⟨⟨⟨Z296,(R Z4366 u127 127),Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5203 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5681 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7156 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4675,Z515,Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5320 u48 48) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R (R Z5978 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3572,(R Z7690 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4831 u48 48) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R Z6758 u4 4) u68 68),Z2632,Z2632⟩,Z3861⟩,⟨⟨Z969,(R (R Z4955 u14 14) u38 38),Z969,Z969⟩,⟨Z1814,(R Z5554 u107 107),Z1814,Z1814⟩,⟨(R u57 Z2939 57),(R (R Z6858 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4091 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4114 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z4965 u14 14) u127 127),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1819,(R (R Z5565 u45 45) u127 127),Z1819,Z1819⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6864 u4 4) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4394 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,Z5210,Z1177,Z1177⟩,⟨Z2030,(R Z5691 u48 48),Z2030,Z2030⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7205 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4707 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5328 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R Z5998 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3591,(R Z7703 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4838 u38 38) u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1638,(R Z5432 u38 38),Z1638,Z1638⟩,⟨(R Z2638 u52 52),(R (R Z6766 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4218 u107 107),Z35,Z35⟩,⟨Z1079,(R Z4989 u14 14),Z1079,Z1079⟩,⟨Z1861,Z5596,Z1861,Z1861⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z5239 u45 45),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,(R (R Z5733 u38 38) u48 48),Z2083,Z2083⟩,⟨Z3382,(R Z7290 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z631,(R (R Z4768 u76 76) u90 90),Z631,Z631⟩,⟨(R Z1496 u125 125),(R Z5350 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2497,(R Z6554 u28 28),Z2497,Z2497⟩,⟨Z3651,(R Z7759 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4870 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1657,(R (R Z5456 u38 38) u45 45),Z1657,Z1657⟩,⟨Z2663,(R (R Z6795 u4 4) u68 68),Z2663,Z2663⟩,(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R (R Z5021 u14 14) u45 45) u107 107),Z1114,Z1114⟩,⟨Z1951,(R Z5626 u45 45),Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6988,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4510 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5262 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5809 u107 107),Z2207,Z2207⟩,⟨Z3447,Z7519,Z3447,Z3447⟩⟩,⟨⟨Z689,(R (R (R Z4790 u76 76) u90 90) u107 107),Z689,Z689⟩,⟨Z1558,(R (R (R Z5372 u38 38) u90 90) u127 127),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6731 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3722⟩,⟨⟨Z864,(R (R Z4903 u76 76) u127 127),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5498 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2761 117),(R (R Z6818 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4006 u38 38) u76 76)⟩⟩,⟨⟨⟨Z284,(R (R Z4309 u90 90) u127 127),Z284,Z284⟩,⟨(R u7 Z1141 7),(R (R Z5050 u14 14) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R (R Z5656 u38 38) u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3123,(R Z7093 u52 52),Z3123,Z3123⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4619 u107 107) u127 127),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1374,(R (R Z5297 u48 48) u127 127),Z1374,Z1374⟩,⟨Z2262,(R (R Z5852 u48 48) u127 127),Z2262,Z2262⟩,⟨Z3527,(R Z7596 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4815 u38 38) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R Z5403 u90 90),Z1591,Z1591⟩,⟨Z2598,(R (R Z6747 u4 4) u68 68),Z2598,Z2598⟩,Z3826⟩,⟨⟨Z917,(R (R (R Z4941 u14 14) u38 38) u90 90),Z917,Z917⟩,⟨(R Z1764 u106 106),Z5526,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2832 56),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4119 u14 14) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u53 53),(R (R Z4971 u14 14) u45 45),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1839 u52 52),(R (R Z5571 u48 48) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2953 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4419 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5216,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2057,(R Z5697 u127 127),Z2057,Z2057⟩,⟨Z3321,Z7239,Z3321,Z3321⟩⟩,⟨⟨Z553,(R (R Z4736 u14 14) u76 76),Z553,Z553⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5333 u48 48) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R (R Z6014 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3610,Z7717,Z3610,Z3610⟩⟩,⟨⟨Z787,(R Z4843 u76 76),Z787,Z787⟩,⟨Z1642,Z5437,Z1642,Z1642⟩,⟨Z2644,(R (R Z6779 u4 4) u68 68),Z2644,Z2644⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4229,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4994 u14 14) u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1869 u68 68),(R (R Z5601 u38 38) u48 48),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z3030 57),Z6925,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4471 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5245,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z5742 u38 38) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7401 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R Z4773 u38 38) u76 76),Z641,Z641⟩,⟨(R u126 Z1530 126),(R (R Z5355 u45 45) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u110 110),(R (R Z6714 u4 4) u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3663,(R (R Z7766 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4876 u45 45) u48 48) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1669 1),(R Z5475 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2695,(R (R Z6801 u4 4) u68 68),Z2695,Z2695⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1119,Z1119⟩,⟨Z1957,(R Z5632 u48 48),Z1957,Z1957⟩,⟨Z3104,Z7003,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4526 u38 38) u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5278 u48 48) u107 107),Z1341,Z1341⟩,⟨Z2212,(R (R Z5821 u45 45) u48 48),Z2212,Z2212⟩,⟨Z3472,(R Z7525 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4794 u76 76) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1563,(R (R Z5385 u90 90) u107 107),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6735 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3757⟩,⟨⟨(R u20 Z877 20),(R Z4924 u14 14),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1739,Z5509,Z1739,Z1739⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6825 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z289,Z4319,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z5662 u38 38) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3204 126),(R Z7128 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4644 u45 45),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1388,(R Z5312 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5868 u127 127),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3534,(R Z7632 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z4821 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1603 u127 127),(R (R Z5411 u90 90) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2607,(R (R Z6751 u4 4) u68 68),Z2607,Z2607⟩,Z3830⟩,⟨⟨Z954,(R (R Z4946 u14 14) u90 90),Z954,Z954⟩,⟨Z1773,(R (R Z5534 u38 38) u45 45),Z1773,Z1773⟩,⟨(R u117 Z2864 117),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4073 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z4978 u14 14) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,Z5579,Z1845,Z1845⟩,⟨(R u121 Z2961 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4434 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,(R Z5226 u107 107),Z1196,Z1196⟩,⟨Z2069,(R (R (R Z5717 u38 38) u45 45) u107 107),Z2069,Z2069⟩,⟨Z3335,(R Z7250 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z599,(R (R (R Z4740 u14 14) u38 38) u76 76),Z599,Z599⟩,⟨Z1475,(R (R Z5339 u90 90) u127 127),Z1475,Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),Z6114,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3615,(R Z7736 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z799,(R (R (R Z4851 u38 38) u45 45) u76 76),Z799,Z799⟩,⟨Z1649,(R Z5443 u38 38),Z1649,Z1649⟩,⟨Z2648,(R (R Z6785 u4 4) u68 68),Z2648,Z2648⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5000 u14 14),Z1103,Z1103⟩,⟨(R u117 Z1900 117),(R (R Z5607 u38 38) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3034 57),Z6931,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4480 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5250 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),(R (R Z5791 u45 45) u107 107),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩,⟨⟨Z649,(R Z4778 u76 76),Z649,Z649⟩,⟨(R u126 Z1542 126),(R Z5361 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2506 u110 110),(R (R Z6719 u4 4) u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3708,(R Z7796 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4882 u45 45) u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5482 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6807 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u45 45) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R (R Z5035 u14 14) u45 45) u127 127),Z1125,Z1125⟩,⟨Z1969,Z5638,Z1969,Z1969⟩,⟨Z3114,Z7046,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z430 65),(R Z4547 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R (R Z5284 u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2245 42),(R (R Z5827 u45 45) u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3506,(R Z7544 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z704 u110 110),(R Z4800 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1574,(R (R Z5391 u45 45) u90 90),Z1574,Z1574⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6739 u4 4) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3778⟩,⟨⟨Z897,(R (R Z4930 u14 14) u48 48),Z897,Z897⟩,⟨Z1751,(R Z5514 u48 48),Z1751,Z1751⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6832 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨Z293,Z4347,Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R Z5200 u45 45) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z5675 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R Z7136 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z503,(R Z4655 u48 48),Z503,Z503⟩,⟨Z1392,(R (R Z5316 u38 38) u90 90),Z1392,Z1392⟩,⟨Z2332,(R (R Z5966 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3568,(R Z7648 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4827 u38 38) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5422 u107 107),Z1614,Z1614⟩,⟨Z2612,(R (R Z6755 u4 4) u68 68),Z2612,Z2612⟩,Z3858⟩,⟨⟨(R Z966 u84 84),(R Z4952 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,(R Z5540 u38 38),Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z6852 u4 4) u68 68),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z4983 u14 14) u45 45),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1852,(R Z5589 u107 107),Z1852,Z1852⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6879 u4 4) u52 52) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4446,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5234 u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2079 u120 120),(R (R Z5726 u38 38) u45 45),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7268,Z3372,Z3372⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4745 u14 14) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1485,(R (R Z5344 u45 45) u90 90),Z1485,Z1485⟩,⟨Z2487,(R Z6162 u52 52),Z2487,Z2487⟩,⟨Z3620,(R Z7750 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4857 u38 38) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1653,Z5449,Z1653,Z1653⟩,⟨Z2658,(R (R Z6790 u4 4) u68 68),Z2658,Z2658⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4255 u90 90),Z88,Z88⟩,⟨Z1108,(R (R Z5006 u14 14) u38 38),Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R Z5620 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6972 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4495,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5257 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R (R (R Z5801 u48 48) u107 107) u127 127),Z2196,Z2196⟩,⟨Z3434,(R Z7510 u52 52),Z3434,Z3434⟩⟩,⟨⟨Z681,(R (R Z4784 u76 76) u90 90),Z681,Z681⟩,⟨Z1554,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7830 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z853 65),(R Z4889 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5488 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2746 117),(R (R Z6813 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4295 u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5041 u14 14) u48 48) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),(R Z5646 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3118,Z7084,Z3118,Z3118⟩⟩,⟨⟨(R u42 Z450 42),(R Z4602 u107 107),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1369,(R (R Z5291 u45 45) u127 127),Z1369,Z1369⟩,⟨Z2252,(R Z5841 u48 48),Z2252,Z2252⟩,⟨Z3515,Z7587,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4806 u48 48) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R (R Z5397 u48 48) u90 90),Z1582,Z1582⟩,⟨Z2590,(R (R Z6743 u4 4) u68 68),Z2590,Z2590⟩,Z3786⟩,⟨⟨(R Z913 u84 84),(R (R Z4937 u14 14) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u106 106),(R Z5521 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2818 126),(R (R (R Z6837 u4 4) u52 52) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨⟨Z297,Z4371,Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z5206 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z5682 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7159,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4686,Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5982 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3574,(R Z7693 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R Z4832 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1633,Z5426,Z1633,Z1633⟩,⟨Z2633,(R (R Z6759 u4 4) u68 68),Z2633,Z2633⟩,Z3862⟩,⟨⟨(R u20 Z971 20),(R (R Z4957 u14 14) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1815 u107 107),(R (R Z5558 u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2941 57),(R (R Z6859 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4092 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4115 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z4966 u14 14),Z1023,Z1023⟩,⟨Z1820,(R Z5566 u48 48),Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R (R Z6865 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4399,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5211 u38 38),Z1182,Z1182⟩,⟨(R u56 Z2036 56),(R (R Z5692 u48 48) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3317,(R Z7213 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),(R Z4731 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R Z5329 u38 38) u90 90),Z1447,Z1447⟩,⟨Z2418,(R (R Z6002 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3593,Z7708,Z3593,Z3593⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4840 u76 76) u107 107),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1639,(R Z5434 u107 107),Z1639,Z1639⟩,⟨Z2640,(R (R Z6768 u4 4) u68 68),Z2640,Z2640⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4221 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z4990 u14 14) u127 127),Z1082,Z1082⟩,⟨(R Z1866 u68 68),(R Z5597 u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4463,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5240 u48 48),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5736 u38 38) u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3384,(R Z7292 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4770 u76 76),Z632,Z632⟩,⟨(R Z1497 u125 125),(R (R Z5351 u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2498,(R (R Z6562 u28 28) u52 52),Z2498,Z2498⟩,⟨Z3654,(R Z7760 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z811,(R (R Z4871 u76 76) u107 107),Z811,Z811⟩,⟨Z1658,(R (R Z5457 u38 38) u48 48),Z1658,Z1658⟩,⟨Z2664,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2664,Z2664⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5023 u14 14) u107 107),Z1115,Z1115⟩,⟨Z1953,(R Z5627 u45 45),Z1953,Z1953⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6990 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4511 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5266 u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2208,(R (R Z5810 u107 107) u127 127),Z2208,Z2208⟩,⟨Z3469,(R Z7520 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z690,(R (R (R Z4791 u45 45) u76 76) u90 90),Z690,Z690⟩,⟨Z1559,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3753⟩,⟨⟨(R u20 Z866 20),(R (R Z4921 u14 14) u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u117 Z2764 117),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4007 u38 38) u76 76)⟩⟩,⟨⟨⟨Z286,(R (R Z4311 u90 90) u127 127),Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R Z5056 u14 14) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z5657 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),Z7103,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4627 u45 45),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2285,Z5855,Z2285,Z2285⟩,⟨Z3528,(R Z7616 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4817 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R Z5406 u90 90),Z1600,Z1600⟩,⟨Z2599,(R (R Z6748 u4 4) u68 68),Z2599,Z2599⟩,Z3827⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u56 Z2833 56),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4067 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4120 u14 14) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1047 u53 53),(R (R Z4972 u14 14) u48 48),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5572,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u121 Z2955 121),(R (R Z6870 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1191 56),(R Z5221 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2058,Z5700,Z2058,Z2058⟩,⟨Z3325,Z7247,Z3325,Z3325⟩⟩,⟨⟨Z559,(R (R Z4737 u14 14) u76 76),Z559,Z559⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5334 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,(R (R Z6018 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3611,Z7729,Z3611,Z3611⟩⟩,⟨⟨Z788,(R Z4844 u76 76),Z788,Z788⟩,⟨Z1643,Z5438,Z1643,Z1643⟩,⟨Z2645,(R (R Z6780 u4 4) u68 68),Z2645,Z2645⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4995 u14 14) u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1870 u68 68),(R Z5602 u38 38),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u57 Z3031 57),Z6926,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4477 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5246 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5745 u38 38),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3390,(R Z7409 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z644,(R (R Z4775 u76 76) u107 107),Z644,Z644⟩,⟨(R u126 Z1535 126),(R (R Z5356 u48 48) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2502 u110 110),(R (R Z6715 u4 4) u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3666,(R Z7767 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4877 u45 45) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R Z5476 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,(R (R Z6802 u4 4) u68 68),Z2700,Z2700⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4271 u38 38) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5030 u14 14) u45 45),Z1121,Z1121⟩,⟨Z1962,(R Z5633 u48 48),Z1962,Z1962⟩,⟨Z3105,Z7023,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4527 u38 38) u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5279 u107 107),Z1355,Z1355⟩,⟨Z2213,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2213,Z2213⟩,⟨Z3500,(R Z7527 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4797 u76 76) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1566,(R (R Z5388 u90 90) u107 107),Z1566,Z1566⟩,⟨Z2560,(R (R Z6736 u4 4) u68 68),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u20 Z879 20),(R Z4925 u14 14),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1741,(R Z5510 u38 38),Z1741,Z1741⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R (R Z6827 u4 4) u52 52) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z290,Z4322,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5196 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R (R Z5672 u45 45) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),(R Z7129 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R Z4650 u48 48),Z493,Z493⟩,⟨Z1389,(R Z5313 u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5954 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3563,(R Z7633 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R Z4824 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),(R (R Z5417 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2608,(R (R Z6752 u4 4) u68 68),Z2608,Z2608⟩,Z3832⟩,⟨⟨Z958,(R (R Z4947 u14 14) u90 90),Z958,Z958⟩,⟨Z1779,(R (R Z5535 u38 38) u48 48),Z1779,Z1779⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4197,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z4979 u14 14),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1846,(R Z5580 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2962 121),(R (R (R Z6876 u4 4) u52 52) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4435 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R Z5228 u48 48),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2071,(R (R Z5720 u38 38) u107 107),Z2071,Z2071⟩,⟨Z3337,(R Z7253 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1476,(R Z5340 u90 90),Z1476,Z1476⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6130 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3616,(R Z7737 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z800,(R (R (R Z4852 u38 38) u48 48) u76 76),Z800,Z800⟩,⟨Z1650,(R Z5445 u107 107),Z1650,Z1650⟩,⟨Z2649,(R (R Z6786 u4 4) u68 68),Z2649,Z2649⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4251 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5001 u14 14) u127 127),Z1104,Z1104⟩,⟨Z1902,(R (R Z5617 u45 45) u107 107),Z1902,Z1902⟩,⟨(R u121 Z3046 121),(R Z6949 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4486 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5251 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3427,Z7497,Z3427,Z3427⟩⟩,⟨⟨Z651,(R Z4779 u76 76),Z651,Z651⟩,⟨(R u126 Z1546 126),(R (R Z5362 u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R (R Z6720 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3712,(R Z7815 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4883 u48 48) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5483 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4286 u48 48) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5036 u14 14) u48 48),Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z5641,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3115,Z7049,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4590 u45 45) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5285 u45 45) u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u42 Z2246 42),(R Z5830 u45 45),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3509,(R Z7550 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z705,(R Z4801 u76 76),Z705,Z705⟩,⟨Z1579,(R (R Z5392 u45 45) u90 90),Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6740 u4 4) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z909,(R Z4931 u14 14),Z909,Z909⟩,⟨Z1754,Z5515,Z1754,Z1754⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6833 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4054 u14 14)⟩⟩,⟨⟨⟨Z294,Z4350,Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R Z5201 u48 48) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5678 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7141,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z4666 u48 48),Z512,Z512⟩,⟨Z1393,(R (R Z5318 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2334,(R (R Z5970 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3569,(R Z7688 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4829 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5423 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6756 u4 4) u68 68),Z2613,Z2613⟩,Z3859⟩,⟨⟨(R Z967 u84 84),(R Z4953 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,(R (R Z5541 u38 38) u127 127),Z1791,Z1791⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z6854 u4 4) u52 52) u68 68),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R (R Z4087 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z4984 u14 14) u48 48),Z1070,Z1070⟩,⟨Z1855,(R Z5590 u45 45),Z1855,Z1855⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6880 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4450,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),Z5235,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2080 u120 120),(R (R Z5730 u38 38) u45 45),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z7274,Z3373,Z3373⟩⟩,⟨⟨Z626,(R (R Z4746 u14 14) u76 76),Z626,Z626⟩,⟨Z1487,(R (R Z5345 u48 48) u90 90),Z1487,Z1487⟩,⟨Z2488,Z6166,Z2488,Z2488⟩,⟨Z3635,(R Z7751 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4858 u38 38) u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,⟨Z2660,(R (R (R Z6791 u4 4) u52 52) u68 68),Z2660,Z2660⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4258 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z5007 u14 14) u38 38),Z1109,Z1109⟩,⟨(R u117 Z1911 117),(R Z5623 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5259 u38 38) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z5802 u107 107),Z2198,Z2198⟩,⟨Z3437,(R Z7512 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z683,(R (R Z4785 u76 76) u90 90),Z683,Z683⟩,⟨Z1555,(R (R Z5367 u38 38) u90 90),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6726 u4 4) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3718,(R Z7832 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4893 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5492 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R (R Z6814 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4306 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5045 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),(R Z5652 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3119,(R Z7085 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u42 Z456 42),(R Z4603 u107 107),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1370,(R Z5292 u48 48),Z1370,Z1370⟩,⟨(R u42 Z2256 42),(R (R Z5842 u48 48) u127 127),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4812 u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R (R Z5398 u48 48) u90 90),Z1584,Z1584⟩,⟨Z2592,(R (R Z6744 u4 4) u68 68),Z2592,Z2592⟩,Z3787⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4938 u14 14) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1761,(R Z5523 u107 107),Z1761,Z1761⟩,⟨Z2825,(R (R Z6838 u4 4) u68 68),Z2825,Z2825⟩,(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨⟨Z298,Z4374,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5685 u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3302 126),Z7167,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4687,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5322 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5986 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3575,(R (R Z7695 u28 28) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R Z4833 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨(R Z2634 u52 52),(R (R Z6760 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4958 u14 14) u45 45),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1816 u107 107),(R (R Z5559 u45 45) u48 48),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2945 57),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4097 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35477 ok35477)
