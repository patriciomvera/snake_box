import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102259413696523) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 126456722931776) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 5682263784414951669772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445854497302812360888) (lf 828759099465662500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1400971) (lf 11544002588) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 15302606938) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332287348821) (lf 999900281742016524) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 8560172052492199690288) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 1008911881190768704) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 1103509466550960216) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025212065) (lf 7305793440084505690132) (lf 123710025212065) (lf 123710025212065)) (node (lf 3539285) (lf 8560289168072744091736) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236565) (lf 12482723894) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595480224) (lf 828752500516749320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274569) (lf 828750302701420570) (lf 7047274569) (lf 7047274569)) (lf 85770967367708))) (node (node (node (lf 1204363) (lf 123151745351691) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 15435874376) (lf 11476967587) (lf 11476967587)) (node (lf 990904631520952460) (lf 5682272791614206427148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577716415) (lf 1044949473765949476) (lf 16577716415) (lf 16577716415))) (node (node (lf 7527046280383705464964) (lf 918836589034422300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 1103469878763061256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232909905995) (lf 6493929535256949604372) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044682629126) (lf 136350985551956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 5534689829625983565832) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 8560289130689348747284) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 103914654638221) (lf 119852807913526) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 8560036922513145774088) (lf 15235375299) (lf 15235375299)) (node (lf 16040911023) (lf 891813891624452122) (lf 16040911023) (lf 16040911023)) (lf 105564659515403))) (node (node (node (lf 4630814725) (lf 688139) (lf 4630814725) (lf 4630814725)) (node (lf 3154436131) (lf 123151745466452) (lf 3154436131) (lf 3154436131)) (node (lf 14966972615) (lf 7969687071156861091852) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 1035913683047972892) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1103490770289606676) (lf 11745452199) (lf 11745452199)) (node (lf 999919527894007962) (lf 6272613642368306118676) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 1044953873154637912) (lf 3424567) (lf 3424567))) (node (node (lf 14563942549) (lf 119852807667764) (lf 14563942549) (lf 14563942549)) (node (lf 35738356244527) (lf 6124994647185017716744) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 828752501456273430) (lf 61029942616135) (lf 61029942616135)) (lf 3473779)) (node (node (lf 4228112411) (lf 1035951066443415606) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 891813890416492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 7305658338692754096160) (lf 2023651) (lf 2023651)) (lf 3624304651))) (node (node (node (lf 1122439) (lf 1117015861950873696) (lf 1122439) (lf 1122439)) (node (lf 3288653833) (lf 1008926169741606998) (lf 3288653833) (lf 3288653833)) (node (lf 14698569923) (lf 828753600296828940) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 8560289140584953397286) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 15302098972) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 134702523875376) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025195727) (lf 7305658332095684329492) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 8191327254005001420868) (lf 3195205) (lf 3195205))) (node (node (lf 85231410240267290920763402) (lf 123151745466420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 7969687068957837836296) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 972878684648833046) (lf 131407143526599) (lf 131407143526599)) (lf 9060139019)) (node (node (lf 53328528777233) (lf 1117018064396681274) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745223) (lf 8560172030501967134728) (lf 57730333745223) (lf 57730333745223)) (node (lf 2040055) (lf 7305793446681575456800) (lf 2040055) (lf 2040055)) (lf 136347495333899)))) (node (node (node (node (lf 286739) (lf 981886979388424203) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 123151745450056) (lf 15101075617) (lf 15101075617)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105565) (lf 7969786163542802956324) (lf 2105565) (lf 2105565))) (node (node (lf 1206973497100812292) (lf 837755296490635292) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 1035953273654001760) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 936856484028383244) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 8560181059691454447664) (lf 3326235) (lf 3326235))) (node (node (lf 14161207443) (lf 1116998272247857216) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 8560172037099036901396) (lf 123710025113761) (lf 123710025113761)) (lf 3227993)) (node (node (lf 1279039888305635348) (lf 981890277923356726) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 936838891573641224) (lf 5033730115) (lf 5033730115)) (node (lf 8121032777) (lf 7453205266386399789082) (lf 8121032777) (lf 8121032777)) (lf 125354794778635))) (node (node (node (lf 1597587) (lf 1138760) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1671252) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 7231799293808627335180) (lf 6375989323) (lf 6375989323)) (node (lf 140753998954686) (lf 7305703377987562766374) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 647185) (lf 8486367050803601473564) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 134702523547656) (lf 4228259887) (lf 4228259887)) (node (lf 1558295504352788506) (lf 6051225691885624573972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411))) (node (node (lf 10805764245) (lf 1035947772606201946) (lf 10805764245) (lf 10805764245)) (node (lf 855787295844155546) (lf 6493920521460625080328) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007363) (lf 936833394954944534) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 136347495596086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 7453250292487068925960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 860209) (lf 1044936278955327514) (lf 860209) (lf 860209)) (lf 11543830614))) (node (node (node (lf 13221568645) (lf 123154362794070) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 136347495612500) (lf 6912663591) (lf 6912663591)) (node (lf 123709085573325) (lf 6272613637970259607564) (lf 123709085573325) (lf 123709085573325)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 125354795253788) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1103490770692259866) (lf 16040452263) (lf 16040452263)) (node (lf 15101305037) (lf 7305631310497920057364) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 8191237178713918963774) (lf 3506491) (lf 3506491))) (node (node (lf 12416458889) (lf 12482723892) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 7305586267904576503816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 108203214782563847118798886) (lf 7231871356900223533078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633)) (node (node (lf 6375858207) (lf 136354743648310) (lf 6375858207) (lf 6375858207)) (node (lf 56630687948871) (lf 999900281473581064) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859763) (lf 7305676353091263610912) (lf 1859763) (lf 1859763)) (lf 105557411659787))) (node (node (node (lf 1122313) (lf 136354743648267) (lf 1122313) (lf 1122313)) (node (lf 7046832165) (lf 1117012562409111638) (lf 7046832165) (lf 7046832165)) (node (lf 1531272257522516036) (lf 936839991353720844) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 1044936280029069354) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 1409076) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 134703329247300) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 8560036929110215540756) (lf 15101321375) (lf 15101321375)) (node (lf 3260743) (lf 999913479773864006) (lf 3260743) (lf 3260743))) (node (node (lf 120407194837147) (lf 14630469684) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 6272613635771236352008) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 7453367393773962166294) (lf 131407143297191) (lf 131407143297191)) (lf 9060401163)) (node (node (lf 10625756950164884652048) (lf 1008918479602712640) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 8560181037701221892104) (lf 48933166948361) (lf 48933166948361)) (node (lf 1693419988264484952) (lf 8560181050895361425440) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 9060384822)))) (node (node (node (node (lf 1138821) (lf 1116994970222805003) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 119852807929928) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 1044936279626416164) (lf 1810621) (lf 1810621))) (node (node (lf 112710479126669) (lf 85767678771228) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 9150621011627589025888) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426865737) (lf 8781559983183671934988) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 8560262124484747264048) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 136350985551944) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 6493884492663606050824) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709622460577) (lf 8191246162823429537812) (lf 123709622460577) (lf 123709622460577)) (lf 3440987)) (node (node (lf 88521223397517) (lf 12885426230) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 6494001586253917896712) (lf 13356277955) (lf 13356277955)) (node (lf 15638249700) (lf 7305649328194964455450) (lf 15638249700) (lf 15638249700)) (lf 1116978477548142603))) (node (node (node (lf 872488965) (lf 1671179) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 14631403610) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 6125012663782550487052) (lf 7449862223) (lf 7449862223)) (node (lf 2105569) (lf 855785095410728998) (lf 2105569) (lf 2105569))) (node (node (lf 81605370723245044590002182) (lf 10469572636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 134704134160392) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 7010456383720266088468) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 972888582535184458) (lf 3326251) (lf 3326251))) (node (node (lf 10805764233) (lf 15033794656) (lf 10805764233) (lf 10805764233)) (node (lf 12685107373) (lf 7453151213295266594824) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 7010483406417541988374) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 704566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 7231916385199915925512) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 7969885237237047148570) (lf 811091) (lf 811091)) (lf 123156845821963))) (node (node (node (lf 11074183301) (lf 1138774) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 125359358738516) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912791199888) (lf 7305631306099873546252) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 1026940572277620764) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 1103478676735262756) (lf 532529) (lf 532529)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 7969885260326791331908) (lf 3375425) (lf 3375425))) (node (node (lf 828750302433935496) (lf 12885426228) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 8191029983444245594120) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 828759098526138390) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 14966595743) (lf 13691732026) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 7453340364479616499720) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007269) (lf 8560081971703559094304) (lf 2007269) (lf 2007269)) (lf 9060401204))) (node (node (node (lf 79174032212100) (lf 16644137080) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333122667527847944) (lf 1117015860944044118) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 52232775721031) (lf 828759097855049740) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 114361558761520) (lf 3227925) (lf 3227925))) (node (node (lf 14027202705) (lf 123156845822006) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 134704134651972) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 7969786154746709934100) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 8560289158177139441734) (lf 3162443) (lf 3162443))) (node (node (lf 120409073901723) (lf 15435874356) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171361) (lf 7231844327605877866504) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 936857584211116054) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85765531074571)) (node (node (lf 123705863954589) (lf 981890277923520576) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101532535098123534344) (lf 999913475613114376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 141303956300009) (lf 8781695102167609573408) (lf 141303956300009) (lf 141303956300009)) (lf 119852807667723)))) (node (node (node (node (lf 1138823) (lf 1035933476472012864) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 14630469704) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 7969660049559096819724) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249001663) (lf 7969885242734605287460) (lf 17249001663) (lf 17249001663))) (node (node (lf 112711552835717) (lf 1035913683047727132) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12691900407449987498056) (lf 8781695091172493295628) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244321) (lf 891820490707484740) (lf 3244321) (lf 3244321))) (node (node (lf 10537312403) (lf 11543429204) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 936825697433911304) (lf 103916399648923) (lf 103916399648923)) (node (lf 9445746397716005191840) (lf 972891878654148628) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277151)) (node (node (lf 121506572230805) (lf 589878) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 7305658325498614562824) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 11543863350))) (node (node (node (lf 1409392645) (lf 5772050443) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 1867980) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 7231817308207136849932) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 114361558679590) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433745) (lf 13691486236) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1103463281961631756) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867210) (lf 7969687075554907602964) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473717) (lf 122059750834270) (lf 3473717) (lf 3473717))) (node (node (lf 14563860617) (lf 15436447846) (lf 14563860617) (lf 14563860617)) (node (lf 12684992669) (lf 8559955857719852957704) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 8191075027137100775446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3482023)) (node (node (lf 2214846487) (lf 1035947767908483126) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 7969786148149640167432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023669) (lf 936838893184253984) (lf 2023669) (lf 2023669)) (lf 1409159))) (node (node (node (lf 73735) (lf 125358956036107) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 1867860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 6125057699778824273932) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 999913477626380326) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 1026943870812553244) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 134702523793446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913153249393756520478) (lf 8191093040436098662420) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3506497) (lf 972891881875374148) (lf 3506497) (lf 3506497))) (node (node (lf 972878685320429704) (lf 5772050484) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 828747002958528520) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 7969786155846221561878) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 12819095703) (lf 12482953274) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 7453367386077380771848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 972878685319921696) (lf 8121147447) (lf 8121147447)) (lf 126452897726516))) (node (node (node (lf 352267) (lf 94568469659676) (lf 352267) (lf 352267)) (node (lf 1342104577880973322) (lf 16643981398) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 103367511432038939215151174) (lf 8560081960708442816524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 12483657786) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1103500669249847366) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556818464) (lf 972878684514615316) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375445) (lf 999917878491463768) (lf 3375445) (lf 3375445))) (node (node (lf 8043618172539944263818) (lf 102260353220662) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695649) (lf 8191075019440519381000) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032807) (lf 1044949472826425366) (lf 8121032807) (lf 8121032807)) (lf 112160656121884)) (node (node (lf 10805813393) (lf 8486484164185122619456) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 8560262102494514708488) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956185273) (lf 936839992964333604) (lf 141303956185273) (lf 141303956185273)) (lf 126453166161974))))) (node (node (node (node (node (lf 155655) (lf 102260219002891) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (node (lf 927853687049044106) (lf 5903624713299868942348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9445854497302812229816) (lf 7231916400593078714404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1663115) (lf 1116987276057837596) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 1117018066544164954) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106603593) (lf 1044936278015803404) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 936857585955946544) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 125357211877440) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1103509466953613406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179345) (lf 936856484565254164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359063) (lf 8781695136252470034526) (lf 3359063) (lf 3359063))) (node (node (lf 18143888236557) (lf 1116994970222805046) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 7231862342004387381256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121032777) (lf 7010483408616565243930) (lf 8121032777) (lf 8121032777)) (lf 85767678558219))) (node (node (node (lf 1335435) (lf 126452897726536) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 16643981384) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989720716) (lf 5903633720499123699724) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040845503) (lf 8781695104366632828964) (lf 16040845503) (lf 16040845503))) (node (node (lf 7527046286980775231620) (lf 102265050841116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1103472077786349576) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 7231799298206673846292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 909835988728627270) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291965446) (lf 123156845822038) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 102816351084699) (lf 5682263782215928414216) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 5903651740395191353366) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 121506840682637) (lf 123151745450038) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 8781397851398063046664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407076245678) (lf 114361558581274) (lf 131407076245678) (lf 131407076245678)) (lf 11543863368))) (node (node (node (lf 9463472261) (lf 136348502523988) (lf 9463472261) (lf 9463472261)) (node (lf 3691307043) (lf 15301525588) (lf 3691307043) (lf 3691307043)) (node (lf 16040714439) (lf 8559982881516640485388) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 7969849215037097885734) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 10469670940) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1103500665894404116) (lf 12819226795) (lf 12819226795)) (node (lf 15101305051) (lf 828750302298767380) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 1071975470918910040) (lf 3359035) (lf 3359035))) (node (node (lf 12416360585) (lf 15301263412) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211759) (lf 6493929528659879837704) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616103) (lf 936838892513165334) (lf 61029942616103) (lf 61029942616103)) (lf 3252619)) (node (node (lf 6375596059) (lf 15033172022) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 909828288926007304) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 936839992695898144) (lf 2023635) (lf 2023635)) (lf 9328574516))) (node (node (node (lf 1237127) (lf 1117015860944044043) (lf 1237127) (lf 1237127)) (node (lf 7046832167) (lf 125358956036182) (lf 7046832167) (lf 7046832167)) (node (lf 14698569875) (lf 7231871351402665394188) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 8781650069469870669862) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 1117018062383415324) (lf 11879456909) (lf 11879456909)) (node (lf 105564995944592) (lf 1103489672657010736) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101321435) (lf 936839991890591764) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 8560262135479863541828) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 15301525556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421881) (lf 8559982879317617229832) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526567) (lf 999900282413105174) (lf 131407143526567) (lf 131407143526567)) (lf 102263641554955)) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 936857583271591944) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 936856485370560544) (lf 16712130791) (lf 16712130791)) (lf 102263909990454)))) (node (node (node (node (lf 548883) (lf 1008908580441292858) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 15301509192) (lf 123708011454609) (lf 123708011454609)) (node (lf 121510062301387) (lf 6493920523659648335884) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105533) (lf 8560081973902582349860) (lf 2105533) (lf 2105533))) (node (node (lf 1206980094170578948) (lf 85766739247132) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318390292621) (lf 15302656096) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 7453376395475658784780) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 972891880533196848) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 11543412808) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 5903588682303826657288) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961617) (lf 7453376399873705295892) (lf 123709890961617) (lf 123709890961617)) (lf 3277145)) (node (node (lf 1279039888305635340) (lf 1008911876090232886) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 7969732104954111623176) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 936836693758312474) (lf 136904835916005) (lf 136904835916005)) (lf 10469212171))) (node (node (node (lf 1597603) (lf 13690896395) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 119860458373206) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 936831195260567564) (lf 7449731147) (lf 7449731147)) (node (lf 140753462083774) (lf 936845490656772134) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 385031) (lf 105563585773596) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 1103489669972656136) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350219) (lf 6125012668180596998164) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 1044943977549987910) (lf 3195179) (lf 3195179))) (node (node (lf 10134659209) (lf 14631141466) (lf 10134659209) (lf 10134659209)) (node (lf 846779546229620890) (lf 828743704423596040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007331) (lf 8191048005539336503318) (lf 15504007331) (lf 15504007331)) (lf 3539297)) (node (node (lf 8117288054694580748428) (lf 119852807929910) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459205866317692932) (lf 936842190108573704) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 202317522337840) (lf 7305793443383040573466) (lf 202317522337840) (lf 202317522337840)) (lf 11543863382))) (node (node (node (lf 10000375941) (lf 123151745466379) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199971) (lf 1035947767908483156) (lf 30239724199971) (lf 30239724199971)) (node (lf 123709085556881) (lf 828750301761896460) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 8191237165519779430438) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 10469687324) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1103500666297057306) (lf 16040583343) (lf 16040583343)) (node (lf 15101304989) (lf 936836693355659284) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 936857586895470654) (lf 3522875) (lf 3522875))) (node (node (lf 14563942537) (lf 105557948629044) (lf 14563942537) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 7453160220494521352200) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214755541699262988326) (lf 7305658333195195957270) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251)) (node (node (lf 10805829787) (lf 15435874358) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1044936277747367944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691)) (lf 4832264203))) (node (node (node (lf 4899020805) (lf 15435874315) (lf 4899020805) (lf 4899020805)) (node (lf 7046733833) (lf 125359358738518) (lf 7046733833) (lf 7046733833)) (node (lf 1531272257522515988) (lf 8191102043237306908684) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 8560262121186212380714) (lf 3326223) (lf 3326223))) (node (node (lf 14026940553) (lf 136350985551924) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 134703463465030) (lf 3557187619) (lf 3557187619)) (node (lf 14967070927) (lf 7231916391796985692180) (lf 14967070927) (lf 14967070927)) (node (lf 3342663) (lf 1044949476047650886) (lf 3342663) (lf 3342663))) (node (node (lf 102814874558611) (lf 1117012562409111604) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744825) (lf 6493974564656153624584) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266394310) (lf 936856484699471894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 136348502523915)) (node (node (lf 10625756967207516225552) (lf 125358017347648) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 936859782294880264) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307161192) (lf 972891879459455008) (lf 206716307161192) (lf 206716307161192)) (lf 5637586955)))) (node (node (node (node (lf 1204357) (lf 105562176553024) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 15301525576) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 7305577262904345001996) (lf 121510062301381) (lf 121510062301381)) (node (lf 140753864720572) (lf 7305793448880598712356) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 112711552868493) (lf 981870486713974812) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 972891878117277708) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 114361961480254) (lf 3522845) (lf 3522845))) (node (node (lf 46732801187861) (lf 123158993928288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 828739306377019400) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345375905) (lf 8560181044298291658772) (lf 141302345375905) (lf 141302345375905)) (lf 3490139)) (node (node (lf 103914654638235) (lf 13690798134) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 828753600028393480) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 828753601236353050) (lf 136355080093924) (lf 136355080093924)) (lf 11543150603))) (node (node (node (lf 1409359877) (lf 1671307) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1117012568046501978) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (node (lf 2105537) (lf 882806693175001126) (lf 2105537) (lf 2105537))) (node (node (lf 1187979) (lf 112160655704092) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1103500665089097736) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 7231817312605183361044) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 999910180299456586) (lf 3375413) (lf 3375413))) (node (node (lf 12416458903) (lf 1117015864433901664) (lf 12416458903) (lf 12416458903)) (node (lf 12685107357) (lf 936830095480487944) (lf 12685107357) (lf 12685107357)) (node (lf 128108474179749) (lf 7231844335302459260950) (lf 128108474179749) (lf 128108474179749)) (lf 3309935)) (node (node (lf 8117414157133615890572) (lf 136347495612470) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358017388738) (lf 7305703361494888349704) (lf 125358017388738) (lf 125358017388738)) (node (lf 811059) (lf 6125057710773940551712) (lf 811059) (lf 811059)) (lf 123156846174304))) (node (node (node (lf 13221666949) (lf 136348502523990) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1035951066443415636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322190992) (lf 936836692818788364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 8191246172719034187814) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 1103490771363348516) (lf 4362477585) (lf 4362477585)) (node (lf 53332690034775) (lf 6493992585651732906004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 8191246189211708604484) (lf 3408193) (lf 3408193))) (node (node (lf 972865490509791368) (lf 589876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325103) (lf 8559964864919107715080) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643239) (lf 7231916392896497319958) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 10671579287) (lf 1035930175722389562) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 936853185225015304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543)) (lf 5771788299))) (node (node (node (lf 1138699) (lf 94568469413916) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 126459138850902) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 7231916387398939181068) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 972878686393663536) (lf 3162391) (lf 3162391))) (node (node (lf 7674638256168252833928) (lf 15302230070) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266595197074) (lf 1103500669115629636) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690018337) (lf 8560081965106489327636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 8781650087062056714310) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 16643981364) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557105825) (lf 7305631303900850290696) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 8191246163922941165590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 837755296490422283)) (node (node (lf 12953329823) (lf 12885590080) (lf 12953329823) (lf 12953329823)) (node (lf 12101532535098123517960) (lf 1044949471886901256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905775456473) (lf 6494001601647080685604) (lf 136905775456473) (lf 136905775456473)) (lf 123154362794038)))) (node (node (node (node (lf 1204359) (lf 5637734407) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 1117015860944044104) (lf 3422871587) (lf 3422871587)) (node (lf 990906280989769924) (lf 8191020978444014092300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17248805055) (lf 8560181053094384680996) (lf 17248805055) (lf 17248805055))) (node (node (lf 112711552966797) (lf 10469425180) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1103458883646619656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950553) (lf 5682272796012252938260) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 114362364133444) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 123156845822036) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 7969624018563054534664) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397716005126304) (lf 1044949472692207636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3318163)) (node (node (lf 103914386186381) (lf 126457528238134) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 7453232278088559411208) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 936842191316533274) (lf 7449927727) (lf 7449927727)) (lf 102266124582923))) (node (node (node (lf 2483134469) (lf 119852807913483) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136354744336504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 85767679016988) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1103490769752735756) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253867162) (lf 8559982885914686996500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506485) (lf 127557308973160) (lf 3506485) (lf 3506485))) (node (node (lf 14564139159) (lf 16644407416) (lf 14564139159) (lf 14564139159)) (node (lf 864795044787617948) (lf 5682272789415183171592) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099004218327990436) (lf 8560009908611962896406) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 4228128799) (lf 14630469686) (lf 4228128799) (lf 4228128799)) (node (lf 125358017388676) (lf 8560081958509419560968) (lf 125358017388676) (lf 125358017388676)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267)) (lf 1409163))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 3288653861) (lf 136354743648340) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 6493992581253686394892) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 1044949473900167206) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 8486511165991677591580) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 1103489671985922086) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913153249393756454942) (lf 6494001592850987663380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522881) (lf 999913479639646276) (lf 3522881) (lf 3522881))) (node (node (lf 972878685320413320) (lf 123151745450036) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356162593) (lf 7305604282303086018568) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288199) (lf 882806692101259286) (lf 135805324288199) (lf 135805324288199)) (lf 85771235328007)) (node (node (lf 14966579351) (lf 1116994970223034426) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 936856483759947784) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798679) (lf 999900283084193824) (lf 7986798679) (lf 7986798679)) (lf 126453166161972))) (node (node (node (lf 614411) (lf 94568469676060) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 8486511200076538052698) (lf 102816082665643) (lf 102816082665643)) (node (lf 103367511432038939215151126) (lf 891813890684928012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 936856486444302384) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 112163072344128) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 1103509465343000646) (lf 169328347742228) (lf 169328347742228)) (node (lf 193520556769312) (lf 1044936278552674324) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391829) (lf 1044953874765250648) (lf 3391829) (lf 3391829))) (node (node (lf 8043618171440365453450) (lf 981886979388424246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197630113) (lf 8560009900915381501960) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274569) (lf 6051252716781923729434) (lf 7047274569) (lf 7047274569)) (lf 112160655245323)) (node (node (lf 12953329821) (lf 123158187999296) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 8560289124092278980616) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956054201) (lf 7969741127546529169444) (lf 141303956054201) (lf 141303956054201)) (lf 1105974))))) (node (node (node (node (node (lf 155659) (lf 102260353220619) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 1671240) (lf 12953329809) (lf 12953329809)) (node (lf 981897982156300426) (lf 6051198665889813790732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9187586568371679461560) (lf 7305703376888051138596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1155085) (lf 112160655441948) (lf 1155085) (lf 1155085)) (node (lf 837765199746654346) (lf 9150621008329054142554) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 66526426882133) (lf 7305766414088694906892) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 7969885249331675054128) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 1035933478955040832) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 5460866824533992112136) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 7969876226739257507860) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 15944730714125) (lf 105557948629046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 7305649318299359805448) (lf 1597507) (lf 1597507)) (node (lf 991337) (lf 7231844337501482516506) (lf 991337) (lf 991337)) (lf 981870486713761803))) (node (node (node (lf 1597579) (lf 126453166161992) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 13690912852) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 6124994649384040972300) (lf 1695823) (lf 1695823)) (node (lf 140753999085790) (lf 828755801064947750) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 253969) (lf 864776895194464284) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1103473177297993736) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 7305586274501646270484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408169) (lf 114362498351174) (lf 3408169) (lf 3408169))) (node (node (lf 84023517546408279781031942) (lf 1409110) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 5903624711100845686792) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 828747003898052630) (lf 15369789635) (lf 15369789635)) (lf 3473761)) (node (node (lf 103914386137229) (lf 15301509174) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 909361) (lf 972878684917268506) (lf 909361) (lf 909361)) (lf 11543412747))) (node (node (node (lf 10000343173) (lf 136347495596043) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 126450683002964) (lf 3691372583) (lf 3691372583)) (node (lf 16040845519) (lf 6051252709085342334988) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 7305793449980110340134) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 1116978477548601372) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1103509461987557396) (lf 16040452267) (lf 16040452267)) (node (lf 14832853197) (lf 7010483405318030360596) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 1044957171689521246) (lf 3391803) (lf 3391803))) (node (node (lf 14563844233) (lf 442420) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211743) (lf 828744803935240200) (lf 35738356211743) (lf 35738356211743)) (node (lf 57731273252903) (lf 6494001593950499291158) (lf 57731273252903) (lf 57731273252903)) (lf 3375481)) (node (node (lf 4228112407) (lf 1117015860944044086) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 114361558433800) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 7969741125347505913888) (lf 2023603) (lf 2023603)) (lf 102258474123275))) (node (node (node (lf 1368199) (lf 1867787) (lf 1368199) (lf 1368199)) (node (lf 7046750217) (lf 1035947767908483158) (lf 7046750217) (lf 7046750217)) (node (lf 119860928987282) (lf 7305658327697637818380) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244303) (lf 8781695105466144456742) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 134704134488112) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 7969741118750436147220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 936859786455629894) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957989897410068490) (lf 704564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421857) (lf 6051252706886319079432) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941383) (lf 1044936278686892054) (lf 135805726941383) (lf 135805726941383)) (lf 105562176487435)) (node (node (lf 53330676293649) (lf 1008911876090298432) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 7969885227341442498568) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655)) (lf 105557411676171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356808290315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 688200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 828743704692031500) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007261) (lf 891813892295540772) (lf 2007261) (lf 2007261))) (node (node (lf 95117487743109) (lf 112160655458332) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059301) (lf 1117018066946818144) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287332425) (lf 936857583540027404) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 1044949474571255856) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 11543429192) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 6124949611188743929864) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709890896033) (lf 936857584076898324) (lf 123709890896033) (lf 123709890896033)) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 125357210992694) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570617411) (lf 8560027915313891016712) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 7969714100451206758426) (lf 136355080093924) (lf 136355080093924)) (lf 10470121500))) (node (node (node (lf 7158066364012550996100) (lf 119860458373131) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 123158993305686) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 8559964867118130970636) (lf 6375989319) (lf 6375989319)) (node (lf 135255903944894) (lf 7969786164642314584102) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 647199) (lf 85767544700956) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1103490769484300296) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350171) (lf 6272586620770541846548) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 1071965575314260038) (lf 3260715) (lf 3260715))) (node (node (lf 12416376981) (lf 1117012565899018330) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 7231790284410349322248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474425541) (lf 6125039690877872898070) (lf 128108474425541) (lf 128108474425541)) (lf 3424615)) (node (node (lf 8117414157133615939732) (lf 123151745466422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459212463387459588) (lf 828759097586614280) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 974931) (lf 936856484967907354) (lf 974931) (lf 974931)) (lf 119858310889483))) (node (node (node (lf 11074117765) (lf 123154631229526) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 14630469716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329751244) (lf 7010483400919983849484) (lf 123159329751244) (lf 123159329751244)) (node (lf 3211529) (lf 8560172046994641551398) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 1116978477548617756) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1103489671583268896) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 7969714097152671875092) (lf 14832738461) (lf 14832738461)) (node (lf 3309887) (lf 8560262132181328658494) (lf 3309887) (lf 3309887))) (node (node (lf 14564139169) (lf 981890277923356724) (lf 14564139169) (lf 14564139169)) (node (lf 12953575611) (lf 936831194992132104) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118569510) (lf 936839992024809494) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473785)) (node (node (lf 10805829783) (lf 16643981366) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 7231979435594699227144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108019663920054450) (lf 7231916398394055458848) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 13690634251))) (node (node (node (lf 4899086345) (lf 15436177510) (lf 4899086345) (lf 4899086345)) (node (lf 7046832137) (lf 1035951066443415638) (lf 7046832137) (lf 7046832137)) (node (lf 1531270608053633044) (lf 8560036924712169029644) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 11879587985) (lf 105564659515446) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 134705745166440) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 7305703368091958116372) (lf 14967070879) (lf 14967070879)) (node (lf 3408201) (lf 8191327255104513048646) (lf 3408201) (lf 3408201))) (node (node (lf 120407060603027) (lf 15033172020) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 828750301493461000) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 7969876227838769135638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94568469200907)) (node (node (lf 10805829789) (lf 1035940077366984768) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745161) (lf 7969903241739952013320) (lf 57730333745161) (lf 57730333745161)) (node (lf 206716307161176) (lf 1044949473497514016) (lf 206716307161176) (lf 206716307161176)) (lf 9060401206)))) (node (node (node (node (lf 1335429) (lf 105558753935371) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 704584) (lf 3422855203) (lf 3422855203)) (node (lf 114912724033677) (lf 7453151215494289850380) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249001711) (lf 936856485638996004) (lf 17249001711) (lf 17249001711))) (node (node (lf 95118293049477) (lf 1008892084880850972) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 1117019166726881382) (lf 103915728511117) (lf 103915728511117)) (node (lf 12691792317210438565960) (lf 1044949472155336716) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 972881985465417790) (lf 3178785) (lf 3178785))) (node (node (lf 10182836931262867980292) (lf 15302492332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559987) (lf 7305541231908302716936) (lf 105016045559987) (lf 105016045559987)) (node (lf 9445746397716005191888) (lf 936859783100186644) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539291)) (node (node (lf 86322065875085) (lf 5637734454) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 7010510420318724866056) (lf 14161584323) (lf 14161584323)) (node (lf 16644907238) (lf 7305658335394219212826) (lf 16644907238) (lf 16644907238)) (lf 11543863348))) (node (node (node (lf 2483101701) (lf 136353133035531) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 15034056800) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 828747003226963980) (lf 14027448519) (lf 14027448519)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187975) (lf 112160655720476) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1103503963624030216) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 7305604288900155785236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 1044946176573243466) (lf 3391797) (lf 3391797))) (node (node (lf 14563942551) (lf 1867948) (lf 14563942551) (lf 14563942551)) (node (lf 12953559213) (lf 7969660047360073564168) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867797004484) (lf 7305631311597431685142) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3441009)) (node (node (lf 1302559) (lf 1008926169741606966) (lf 1302559) (lf 1302559)) (node (lf 112163408068740) (lf 7453277314084833198088) (lf 112163408068740) (lf 112163408068740)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987)) (lf 15302230027))) (node (node (node (lf 13221798021) (lf 136347495612427) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 15033172052) (lf 126455045701766) (lf 126455045701766)) (node (lf 123159329751184) (lf 7969714092754625363980) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178765) (lf 8560181054193896308774) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 134704134389796) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034767) (lf 936838892378947604) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961))) (node (node (lf 972878685320429716) (lf 15302492212) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819325087) (lf 5903651732698609958920) (lf 12819325087) (lf 12819325087)) (node (lf 135805726957799) (lf 7305703369191469744150) (lf 135805726957799) (lf 135805726957799)) (lf 3219847)) (node (node (lf 12819095707) (lf 12482936890) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 8191210127429340741640) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147495) (lf 891813892027105312) (lf 8121147495) (lf 8121147495)) (lf 119852807651339))) (node (node (node (lf 106507) (lf 864785696924631068) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 136354743648342) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106488855) (lf 7305703363693911605260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 999900284157935664) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 126455380754486) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 1103509465208782916) (lf 169328347856932) (lf 169328347856932)) (node (lf 193520556818520) (lf 891813891221798932) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260747) (lf 8781695123058330501190) (lf 3260747) (lf 3260747))) (node (node (lf 6862900449933387776138) (lf 102259413696566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 7453205256490795139080) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 936859783234404374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837755301926486044)) (node (node (lf 15100813471) (lf 981890277923536960) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 1071971069651173384) (lf 1663051) (lf 1663051)) (node (lf 136905775456441) (lf 828753601907441700) (lf 136905775456441) (lf 136905775456441)) (lf 123151745204235)))) (node (node (node (node (lf 1335431) (lf 9060401224) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 1867848) (lf 6644097059) (lf 6644097059)) (node (lf 936861435992506508) (lf 8559955859918876213260) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577847519) (lf 972891879727890468) (lf 16577847519) (lf 16577847519))) (node (node (lf 6346382602072256233604) (lf 1116978477548355612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123788) (lf 1103463281693196296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16644833497) (lf 5903633724897170210836) (lf 16644833497) (lf 16644833497)) (node (lf 3211559) (lf 972885284000301124) (lf 3211559) (lf 3211559))) (node (node (lf 85771907383428) (lf 126455380754516) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 8190984947447971807240) (lf 105015911276715) (lf 105015911276715)) (node (lf 9445746397715736690848) (lf 1071971070456479764) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342687)) (node (node (lf 121506572230797) (lf 1671222) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 936839991085285384) (lf 15235342531) (lf 15235342531)) (node (lf 1648378493358686254) (lf 828759098794573850) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 102266125246522))) (node (node (node (lf 4630618117) (lf 123154362794068) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 15436709990) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 999900283486847014) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 1008892084881096732) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 1103509461450686476) (lf 12819243183) (lf 12819243183)) (node (lf 999920078253801626) (lf 6051252713483388846100) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 130855843856494) (lf 3522869) (lf 3522869))) (node (node (lf 10805747849) (lf 102258474139700) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 5903633718300100444168) (lf 1564735) (lf 1564735)) (node (lf 1099005867796758692) (lf 6125057705276382412822) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391859)) (node (node (lf 6375612447) (lf 1117012562409111606) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 855785093397463048) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251)) (lf 136350985674872))) (node (node (node (lf 319495) (lf 1117012562409111563) (lf 319495) (lf 319495)) (node (lf 2617548809) (lf 15435874388) (lf 2617548809) (lf 2617548809)) (node (lf 6107603027) (lf 936838891842076684) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 8191327237512327004198) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 1103490771497566246) (lf 97318457409680) (lf 97318457409680)) (node (lf 12913153249393488019486) (lf 828753600833699860) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 1044949475913433156) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 15301509172) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 7453178234893030866952) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288167) (lf 891813891356016662) (lf 135805324288167) (lf 135805324288167)) (lf 85770966892555)) (node (node (lf 14966841503) (lf 1026940574290886714) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 7969876220142187741192) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798647) (lf 1044936279357980704) (lf 7986798647) (lf 7986798647)) (lf 1105972))) (node (node (node (lf 1155211) (lf 125355869569052) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 123159932829786) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511405016791359471638) (lf 114361558466572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 7969876242132420296752) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 105564659695680) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 134705745363048) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025212121) (lf 7305766418486741418004) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 1071975472529522776) (lf 3424597) (lf 3424597))) (node (node (lf 8043618172539877081226) (lf 1008908577555300406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545776) (lf 6125057697579801018376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 860263) (lf 6125039693076896153626) (lf 860263) (lf 860263)) (lf 85770967351324)) (node (node (lf 15100813469) (lf 15302393920) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 8781695088973470040072) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835801273) (lf 8560036937906308562980) (lf 136904835801273) (lf 136904835801273)) (lf 1138742))))) (node (node (node (node (node (lf 286731) (lf 102263910219834) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 5772050504) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 6124985642184786214924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105589) (lf 936845490522554404) (lf 2105589) (lf 2105589))) (node (node (lf 9887580933094851559428) (lf 10469408796) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837765199679471754) (lf 136354072559706) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348809) (lf 8191210129628363997196) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293467) (lf 8191246178216592326704) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 12886310976) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 5534653800828964536328) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490641) (lf 8191237155624174780436) (lf 141302345490641) (lf 141302345490641)) (lf 3178841)) (node (node (lf 18143888187405) (lf 112163071459382) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7453223270889304653832) (lf 4765294659) (lf 4765294659)) (node (lf 860233) (lf 7305631313796454940698) (lf 860233) (lf 860233)) (lf 1008892084880637963))) (node (node (node (lf 1335443) (lf 1105992) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 123158993305684) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 6493929530858903093260) (lf 5302214727) (lf 5302214727)) (node (lf 140753999085758) (lf 828759099599880230) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 385041) (lf 8265006121918684200988) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1103478674856214536) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 936831195797438484) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457321) (lf 972886383511928902) (lf 3457321) (lf 3457321))) (node (node (lf 86871553228934) (lf 136350985551958) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221082) (lf 6124985639985762959368) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 7231817313704694988822) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 121506572181645) (lf 688182) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734143692867) (lf 828755799051681800) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449944113) (lf 999900282681540634) (lf 7449944113) (lf 7449944113)) (lf 11543863380))) (node (node (node (lf 11074084997) (lf 119855827861590) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 704596) (lf 6912598055) (lf 6912598055)) (node (lf 8781650092566125297862) (lf 6125039685380314759180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3482023) (lf 936856485773213734) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 1008892084881113116) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 1103489670912180246) (lf 12819226791) (lf 12819226791)) (node (lf 14832853149) (lf 7231844334202947633172) (lf 14832853149) (lf 14832853149)) (node (lf 3440955) (lf 1071984267011932264) (lf 3440955) (lf 3440955))) (node (node (lf 14564139157) (lf 136347495350324) (lf 14564139157) (lf 14564139157)) (node (lf 96111964126363120197550110) (lf 7231799291609604079624) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 6375596055) (lf 1867830) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 972878683709308936) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 8560036935707285307424) (lf 1859795) (lf 1859795)) (lf 102263909990452))) (node (node (node (lf 1630343) (lf 1867915) (lf 1630343) (lf 1630343)) (node (lf 3288637449) (lf 14630469718) (lf 3288637449) (lf 3288637449)) (node (lf 48933972254741) (lf 7453232280287582666764) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 114361558712362) (lf 3260687) (lf 3260687))) (node (node (lf 10805715081) (lf 136349911810076) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1103509463866605616) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 8191102047635353419796) (lf 15101321423) (lf 15101321423)) (node (lf 3227975) (lf 972891882009591878) (lf 3227975) (lf 3227975))) (node (node (lf 102815008792731) (lf 1035947767908483124) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 6125039683181291503624) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 8191210135125922136086) (lf 135805726941351) (lf 135805726941351)) (lf 13691314187)) (node (node (lf 10625612834976808796176) (lf 12885491776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745221) (lf 8191246156226359771144) (lf 57730333745221) (lf 57730333745221)) (node (lf 2039929) (lf 936857584882204704) (lf 2039929) (lf 2039929)) (lf 9060286518)))) (node (node (node (node (lf 1106053) (lf 12483387450) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 136347495596104) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 7010429357724455305228) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007229) (lf 114361558663204) (lf 2007229) (lf 2007229))) (node (node (lf 95118293082253) (lf 85767544553500) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 8560181039900245147660) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 8191327243009885143088) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 1409096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 6272523563778688778248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345441489) (lf 7969885233938512265236) (lf 141302345441489) (lf 141302345441489)) (lf 3391835)) (node (node (lf 88521223397525) (lf 1035933474257109046) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 8781388844198808289288) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093924) (lf 8560009910810986151962) (lf 136355080093924) (lf 136355080093924)) (lf 1116978478555529244))) (node (node (node (lf 1089541) (lf 15302492295) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 1671254) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 6051225687487578062860) (lf 7449731143) (lf 7449731143)) (node (lf 2105593) (lf 8560081975002093977638) (lf 2105593) (lf 2105593))) (node (node (lf 647215) (lf 1008892084880998428) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1103492968507588616) (lf 4228243499) (lf 4228243499)) (node (lf 121510733373595) (lf 828747003763834900) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309867) (lf 114362766786634) (lf 3309867) (lf 3309867))) (node (node (lf 14563860629) (lf 125359359361120) (lf 14563860629) (lf 14563860629)) (node (lf 12953559227) (lf 7305577260705321746440) (lf 12953559227) (lf 12953559227)) (node (lf 128108474425509) (lf 6493974572352735019030) (lf 128108474425509) (lf 128108474425509)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 15301525558) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 7010555456314998652936) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 936857584479551514) (lf 974899) (lf 974899)) (lf 119858311290970))) (node (node (node (lf 13221601413) (lf 126452897726550) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427555) (lf 1117012562409111636) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229322190992) (lf 7231844329804901122060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 936857585284857894) (lf 3227913) (lf 3227913))) (node (node (lf 7600842271574581133446) (lf 8265123215508996046876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 1103509462792863776) (lf 4362477615) (lf 4362477615)) (node (lf 1008927827197264028) (lf 8560009907512451268628) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3350935) (lf 936857587298123844) (lf 3350935) (lf 3350935))) (node (node (lf 14564139145) (lf 1035933474257109044) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 7969669054559328321544) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 7969741119849947774998) (lf 131407277777123) (lf 131407277777123)) (lf 3506553)) (node (node (lf 12819112095) (lf 125358017298490) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 7305766411889671651336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 7305703374689027883040) (lf 2040053) (lf 2040053)) (lf 5637570571))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1333122667527847972) (lf 15033172054) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1531272257522401300) (lf 7453250294686092181516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195157) (lf 891813893100847152) (lf 3195157) (lf 3195157))) (node (node (lf 14027071633) (lf 13691617334) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1103490773510832196) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708908190) (lf 936845489448812564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 8560262136579375169606) (lf 3457353) (lf 3457353))) (node (node (lf 120409073885339) (lf 1867828) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 7010483398720960593928) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 8560172038198548529174) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 94568470110236)) (node (node (lf 106113677910173) (lf 13691781184) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101532535098123534404) (lf 972891877848842248) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 206716307046488) (lf 8560262115688654241824) (lf 206716307046488) (lf 206716307046488)) (lf 5771804683)))) (node (node (node (node (lf 1597573) (lf 105562176667712) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 136347495612488) (lf 6644080675) (lf 6644080675)) (node (lf 121510062301325) (lf 936830095748923404) (lf 121510062301325) (lf 121510062301325)) (node (lf 17249001695) (lf 936857585150640164) (lf 17249001695) (lf 17249001695))) (node (node (lf 112710479093893) (lf 125354794991644) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 16644866168) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900403601495457864) (lf 8560262104693537964044) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211553) (lf 1044939579503476798) (lf 3211553) (lf 3211553))) (node (node (lf 10182981046450943836164) (lf 1671340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 7453115184498247565320) (lf 105016045559963) (lf 105016045559963)) (node (lf 8302034753247350751392) (lf 8560199058696801173524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211615)) (node (node (lf 103914386186389) (lf 123151745351734) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 7231871349203642138632) (lf 15235326147) (lf 15235326147)) (node (lf 16644907236) (lf 8560036932408750424090) (lf 16644907236) (lf 16644907236)) (lf 11543166987))) (node (node (node (lf 4630585349) (lf 9060401236) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 1117015866581385312) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 7010456379322219577356) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302673) (lf 1035940074951065628) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1103509461182251016) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 936833394820726804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 118761215950936) (lf 3424565) (lf 3424565))) (node (node (lf 12416376969) (lf 136354744074360) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 8191020976244990836744) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867797004452) (lf 936836693489877014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457393)) (node (node (lf 2214846491) (lf 125358956036150) (lf 2214846491) (lf 2214846491)) (node (lf 125357547602052) (lf 936845488643506184) (lf 125357547602052) (lf 125357547602052)) (node (lf 1666396739890462770) (lf 7305649331493499338784) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126455381057638))) (node (node (node (lf 1105927) (lf 1008926169741606923) (lf 1105927) (lf 1105927)) (node (lf 126455515504774) (lf 1117015860944044116) (lf 126455515504774) (lf 126455515504774)) (node (lf 123159329734800) (lf 8560009903114404757516) (lf 123159329734800) (lf 123159329734800)) (node (lf 3195149) (lf 972891879862108198) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1103509463061299236) (lf 106114751766673) (lf 106114751766673)) (node (lf 105784551419033653416149022) (lf 7969732111551181389844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473729) (lf 936859786321412164) (lf 3473729) (lf 3473729))) (node (node (lf 972878684649324680) (lf 1671220) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144299262110) (lf 6493947543058389352456) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777095) (lf 936845489583030294) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)) (node (node (lf 14966579355) (lf 1116994970223018042) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 7305793433487435923464) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121147479) (lf 114361558630432) (lf 8121147479) (lf 8121147479)) (lf 15301246987))) (node (node (node (lf 221195) (lf 112161730035740) (lf 221195) (lf 221195)) (node (lf 1342097980609806346) (lf 15435874390) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232641372183) (lf 8191147079233580695564) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 1044936280431722544) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 1409078) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 134704134668358) (lf 169328347856916) (lf 169328347856916)) (node (lf 1585320401457315872) (lf 114361558532116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342667) (lf 999913480042299466) (lf 3342667) (lf 3342667))) (node (node (lf 8043492070650799079562) (lf 102260219002934) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 936836692550352904) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 972891878788366358) (lf 1908841) (lf 1908841)) (lf 864776894657298443)) (node (node (lf 123708011454623) (lf 12885606464) (lf 123708011454623) (lf 123708011454623)) (node (lf 1486230763019452426) (lf 8191327221019652587528) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 141303956185305) (lf 7305658340891777351716) (lf 141303956185305) (lf 141303956185305)) (lf 126452897726518)))) (node (node (node (node (lf 1597575) (lf 123154362794056) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 136354743648328) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769868) (lf 8781316788803793485836) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577847487) (lf 999913477492162596) (lf 16577847487) (lf 16577847487))) (node (node (lf 7526974222789667537028) (lf 837755297430192156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 1103464381204840456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1794139) (lf 6124994653782087483412) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 999906881764573252) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 1409108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 8559919828922833928200) (lf 105015911276699) (lf 105015911276699)) (node (lf 9445746396616225063072) (lf 8560262109091584475156) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375457)) (node (node (lf 88521223348365) (lf 5772050486) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 7969741112153366380552) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 8560081968405024210970) (lf 16040911055) (lf 16040911055)) (lf 105564659515399))) (node (node (node (lf 4630683653) (lf 126452897726548) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642884) (lf 16644669560) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 936833394283855884) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 1044936279760633894) (lf 3227907) (lf 3227907))) (node (node (lf 1433739) (lf 125354795237404) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1103489670777962516) (lf 16040468655) (lf 16040468655)) (node (lf 990912328639266970) (lf 6125039689778361270292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 999917876880851032) (lf 3359031) (lf 3359031))) (node (node (lf 12416458901) (lf 4832280628) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244535) (lf 6051207670890045292552) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 2080595991) (lf 125359358738486) (lf 2080595991) (lf 2080595991)) (node (lf 43435608825923) (lf 882806691161735176) (lf 43435608825923) (lf 43435608825923)) (node (lf 2007219) (lf 7231871362397781671968) (lf 2007219) (lf 2007219)) (lf 136350985551883))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 7046750245) (lf 16643981396) (lf 7046750245) (lf 7046750245)) (node (lf 6107619411) (lf 6494001588452941152268) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 8560262118987189125158) (lf 3326221) (lf 3326221))) (node (node (lf 9731940489) (lf 9150593952646429409308) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1103509463195516966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913148743045081579550) (lf 7231871355800711905300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178821) (lf 1071971073677705284) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 688180) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 936833394015420424) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608413863) (lf 114361558548502) (lf 128108608413863) (lf 128108608413863)) (lf 9060122635)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 7305766425083811184672) (lf 7986667575) (lf 7986667575)) (lf 1138740))) (node (node (node (lf 1269899) (lf 1035922482765021212) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 9150593986731289870426) (lf 102816082649251) (lf 102816082649251)) (node (lf 1777753) (lf 972878683977744396) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 981890283426496576) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 134706148016238) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212113) (lf 8560145015501272629268) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490133) (lf 1044957173300133982) (lf 3490133) (lf 3490133))) (node (node (lf 1286173) (lf 125356808290358) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 6493992579054663139336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032807) (lf 6272613645666841002010) (lf 8121032807) (lf 8121032807)) (lf 85767544340491)) (node (node (lf 106113677893777) (lf 1117018064799334464) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416439491) (lf 5534689831825006821388) (lf 120410416439491) (lf 120410416439491)) (node (lf 9445854497302812360920) (lf 8781397866791225835556) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 136348502523958))))))
set_option maxRecDepth 524288 in
private def p28955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f631e800c8c7718ec0064fab81f6016c7d55051836e4142813c435204d3f8e0328fe29ee702047b94f6b81023daa7b6c0811ed93d9e2e78f669e3f019c78f505b81d63c9a79ac0ef1e6910060418400814701f405140a180fa028229bc5d10a6d100e041840284ab019412a425380ca094a143c081050d0a0604082808507020414145ff8b9e17fa093c063024d027e03e809e813b01f404e45358ba214d229ec5d10a7914e62e885388a77174429d46018b9e1802302c5cf0c09180e2e786029e1f01fc787417780fe05da0bac07f02e905ee03f817a87ab019c1ea43d780ce0f5a7a2c3991e8941660238f30a0af03ac7dd425980ca096282ac6310c25414e1658fd2a0a301dc07c818102c106ae20a8450835306ac30881a89e2318e419a8f10a09f010c06f8f2e9ff3070402e82ff1ff13cfe2848f3e87b3019c1ec504d86620ca2825c0ef08a11b3638d86cc8def1b3c37b467f8ea619fa128c065004e0942824c0f7023d411e07182e0a08b00a41dc504380fe075c81c473780ca1cda820c21f05923eb281fc02b077140f610f823c9e2b020478a4667888215d2058c6670161401602e9004a07703c421a80cea07303c481bc437019d40d6013801d024d3f067e08088a0670afc170503186b6079a817c0791f9940b617f8fb0a0571b8c32550298d021b92813c0650abe0f5a812c38b07f1408e078901ea0431b94379c7550de5407e04082b9019d101604184049f6702c47d98120880f020c203501d80ca0aec067501b8176406606682dca02f019429f825484af019412b501580620222809c0bb05c1404628884548cd719ac058500f80b20482806c0b701920b72805c33f03cd402606480c304a1198633080b08e7b1d5c39e85b6a00f0e441da4fa181623e840f5500581f606fc03c830b05fe05847fc90038cee1a0a7d3c00d01623e9c31e46af8e361aba7d4c0811f51400606684549fff088414e46eb8d9e1baa7e0cfc101613ff6026828f044208da331c66301613fee32786589ff303ec08f4275861609d27fbc45f09a6129a7efc0651fbd3fbe0648fee9feb01e413a4ff381da0dd47f546c58eae1b127f8c05901b206e40f3811f0cee1a627f7c0b705c13f960718fe49fdb03b417043d180ce10d41c883d09fd70aec1704fe9822627ca7e4c07d01c60a4c7e44fe78e921b527f2c29305b93f8e15d82508d4f1ce43534fe18226269a324c6490dfd3f7e15d87369fbb115c27b4fdb9146044c4ea470f8eae1c3a7ecc2d106b91d263a587488cd319a405846fb8eae1bea7ebc2e905ed3f5617482f48cdf19bc3aa864c8d870ba418786c30eb21d142f54fd38872033a7dfc0df1f7d3e061748f808d531d4c3544fd18432151c126469f8e861a7a7e7c6990c9f1d0c3274fcd80b602c47d981249f030bd47c0830e9f971d6436146578eaa195a7e4c04d01391aae3aa86aa9f8f080c1c14fc5836e060c7e1c0b1010e3f0633087530ca93efe03e80430139199633280b08dcf1d0c3734fbd871611dc1e74fbb808e3cba7dcc0831f6f10cc0674fb59f6602c27d8cfb1016119de3a186769f6719dc3a186649f63199c7a5811e8ce71d4c3394f9f81623e7c3254faf858e3eb603282508d0b1cc43424fab837e047a340c7550d013ea611082868dc71d4c3714fa78eaa198a7d2c6850e621bd27d1c69503d13e867cf869482f301fc0bc46a1816e0b6233cc6790e621a82351c6970c871d54337423f810208fa142c6430d4508fe1618284847308e400a823e82fb01fc082817c9f3f1d4c3304f9d80ca0b1c39bc21f04a1191e32387369f37019c1c883d49f33005c01582369f2f01247924f9581d20b727c9c07f02f93e067c086c29f2308a411585cc9ee30cdc2668f708c9319243a74f8f8122108a7c6c7470d6b1d5c35a46458e92191436a835c9f17116c2354f898bb60f1c23c4f87844a00b2368c6d10d7f1d6435f4f8589ea1bec3ab87209f07078c1af4f818eb21aca2d9c2e704920c0a2a5c249078e0c0c2d9854a8e7f1cfc2db4f7f8d1e1bf63a586fc8e1b1c343ac868a9efb17843134f7b8eb21c327bcc70d0eb21d12381c7590e053dde193832905de0a0a7bac68f0d6f1d2c35b4f73845e0b141414f7183fe02440d74f6f866e184a7b6c2c305013dae16082829ed317a427a84578e921d2c391444d889a02ec22b4f678c5e18027b2c4831ec7116c2344f61802600a41da4f5f864e0cac040822105860a0a7aec34d064d3d6e041843b0732101a7accbef17e60f845f14f5786620caa7aac0b7017613ba7a9c6331ea30cd43094f4f80ce0f427a6c6e91e971cc433c4f498aa2156c2e64f478182031c0164225844608942e64f4580ce10ec1e84f43888a033a7a0c10308c93cfe21b8f3d83a213ba79dc02902393ce605a80c304193cde2e785e10c053cd62848f33886e1152798c06101d201c2797c06100e13cb6076837505c1144e289850d0c253cae28384ff0c253c8604183931e413ca621a83d380ce0e441e94f27886a1152792c06101d601c2791c061086a0f4a790c4090866100278fc43507a13c762de8f1b899a0ce43094f198b7a0cdc78bc4cd0c253c5616282849e2716f4788c4c90c253c3e08681769e1b171c2e185710ad60b241284f0b8bb217b2784c2ed067e0c3212cc22705820962783c4d308be1292782c24904dd) (q (ReplayFast.packedGroup 6 0x464e23582f723231af4380518f866e46028c6c011004608da8c0c07d01020a7a610d18105fe326c69181871841462e05e8021024d153e2a785cca30301f403f8d7d1956061c6184d83866a01f4008808100463d4c6bfd0df053d32b603e808100fe30cc6bf81871959331605f80b305c131360088023047930de03e807f186e46046628185189930de61b8d8299631af4658518988aa107a8c3c021002204728c2c64908d530fe0c38181187d460e05f80b305b932c63a885ea986f32c40c38c36a30306040c18c0e98ab061462a517f845a08bc2e6517d8c16181c17785cd045e0caa8bdc079054a19a28bcc21f04a545de8918339013d45d602e82110c7545ce215838b0a8e0f3a8b8c0fb1f6545be03d84290cc145b61368e3ea2d7035c06e8b0aa2d3038c14580a0a2cf07541908174a2cb03b48b1c1cf019d45861ba82daa2bf03b48aec1d1019d456e22183d6a2b30ae416e5157886a11428aac1cf057a0db41ab515388ba129a8a8c6470e99453e25183f8a29b15a4129514b8d0a196c0435149837e03ec0b05147857a0d5a834c03f20d1451604082c3019d19be1f484670cde01ba8a1c0f701f63002337c66f022d140628081a3041945060858f929f67016c7d95003837e05848018120a27f0154299823ca27b18c4312513b85ae0cd4049829ca2730a941098276a26f033405d8253002a3cba89ac1d3020a049a1ddc43b07753ed60dc8fb5024544ce0ea832105860d5a7b6c3211ed90b8e07180a085b70b8c05c82daa2631adc36a512f899a026c0d9512d88a2146a895c45b090211aa894c0ff02e9449e0728452a24b0c1430143bb87320f621d9c3b3002e0eea891c0e501414486027911f88220e4c1da511d8df611a288dc16f03611b1e36386b71fad4466242911108d544562639114a22f1c8427a511582de12ea889c5270059444637f874f0bd9443e3a385eca21b149c292802ca217123c23581110366077c27d51098b8612e2883c3310c2544162f691039fce0d7a0f8c20103e2033a880c113031943fe19e835ea1fb3f2c345431385d20c4a87dc6290c4e0c9416284450b4518863108326a1f301dc03a818b83c6062a87bc45d095143d603e80e1019d43ce00982369ee313347b88337019e01f40d750f1898a12fa2dbc5490e3a16da877d08b03cd43b6027809ea1d7014411e503783a203bc81b50e980b611dc39f8f4d0249439e01c805b01aa438c39c90e58ce61952871c187010d4386154835b068d437e2e8823ca1bb0aa41ad86690d9a0d1a86dc0d7007a022286cc0d7007a1d4a86bc4cb0365435601b83df079a40ac03750d399223a141f48e7899230f7c1f18e7c991732442a38c8aa1a3010c04f50cf857e433621c85a29e1f12cc787451d8a3a182428b50cb81d243260248f2ea18f071417f811ea18b05d40bc810d0971430e16e80cd08a1430607882dc9dcb127c27745659dee10b477245618ac215942e650bf873a0e6c2e650bd857a0d9c85650bb9f820ed21bdc1a321760dce1bd83730c2542ee0d0851305c20b8c066809b08a542e621a83d8a16f0af4076836d05b142d611e90b380560eda858c4d303d142be2788454a15b03c417050ab80c60764067504980a2412439650a986de184a853c06f1ff73fec04350a58da20d727d1c6731f45428e15f82d8a1430afc16e509f8562199284ec0cd089d426e0ee8356a0ef0a5483b5099857a077481c509783ba3d0a84ac3870795424e07e8126a12301541da505383b2018c829508f80523d3a846c1e92117021c32b8696a1133f041db508788820f627a1c2cb1e85421622083d6a10719c432c5081872241fe2208f4e9f8b193c33886771f8a01ba83ec2e9061941ee05c80b706ad41e60908f4b001941de0708756a0eb0a5c30950738a7e1652838c3911e9d3e067c08114a0df11dc092506d8cc23e8a835c50308a941a62338116a0cf04848018162a0c341841ab506580863cba831c30906ad41861658624a0bf03341ab505d89e21272824c027023940ee07d81b70caa196c33f869b02c2079c184835906ad4096072841501414056299900f87220eda7e8c6af04ed3f1608b848302413f061cb83950b993cde3178f369f7b0c0c35f86b29e771c9c27a475981de113a3abc51308a91d5600b8f3a8ea701d47e046c38bb21b0a3a5c0d51f8909d603c82748e8701ec81244df8862137a3a0c05f1fa11cfe2148fbc8e7715dc7ac473983724122038c06700e11cce033903a8e6306e4807472f80ea4052396c051046d01be02c806e82c301dc0b0408980ea0222045c075011509de03c827682c701dc0b1416580ee05921e6c05f07990fde03d83f68797017c1e543cf80be0f3a126c05d0499049602d81248243016c090412380b6048a08fc05b023d021e03a808687f301ec1fc427980f209e2394c74b0e7d1c263a5872c8e0b1d2c38246c18e961b02346c7570d1918fe3a1863e8de31d0c38446718e8619c2330c7530cc118ee3a9863a8dbb1d4c37846db8dba1b6a365c6dd0d951af636e86bc8d271b7434947278e521c9a389c7290e251bfe39486fe8d231ca4348471d8e721cba377c7390ddd19063ac86408d9f1b3c38e471b8e361cca38cc7310e311c2e398870a8d371cc434d463d8eaa18f2370c7550dc116de3a085b68c831cec2db400d8c82003231fc63f0019) (ReplayFast.packedGroup 6 0x477e1ef91a31a06019467191dda352476612e8cd4957f007c00785d1076e2afa8ebc0c7016a475c22a8cf6a3af47640a080c7016a475c23d91caa3b7476c1f683e31d55476e75383e51d814766031806122e205628ebc4551d6d475675291d387be3a6a3f4c7e70fd1474600d800f032e04728d4c5332351473e03a8031010e196432a86770cc2091408f4d87830e420a61dcc3b1b0e06146284c3b830e060461d51cd852a0b627dac2ff05663ed28e5c493090e214a8e4c09b084545c623d849c8df306fc8b843418186006c0bb90451f250c3622e84690df23dec7e584a7030241440f383410619471e3a391c38d6a0bd2591cb55164a2c140c18b2296ab470c585818516a9470e0c381811611420e0439083022d3a061688e809ecf17847b351b9866646e286ac45b1f1137e62c38be899af339412e8cd69bef0c1479b4d3d85a20d8240fc4751a7920761c390d48fdb019c032806117321c8e6fb82671c5111ee23d85e10e4618bc2ff87ed2385204e0328061173a37e41338e2a8fe71fcc40f848310911fce240848d10391fb63ec80c5016a019c032806123462e7472782e107c638ac16888128fb31f643f6858b238d1fb63f984870fd91f663ec91c7801e007411e80c5016a0b848e3825d04c2468c70347d98b161f628e3c0b5018a0b84030800f003a08f48e391a31711471e030825b23462eda8e1c47b0e46470a8e2c25b04ba2ee2781cb9f1e0637ea8e1c0c7018a02d4032806105c211548e0cbef237f395c8dec2611d153c0e1338e2c9de709846ac4e8f84ba382242fd0ad1d1d1c8e18287228fe71fcc124885e9d0f42b47434ef180ce018c0308bf716a211d45f3484f85a2205a3f6c84f04921fb2731c24d0cf204925eac06300c22d4417f8bd49ca73bc47308e530a82398a778cf031de2150c7794f038a8a151c78151bb84b62eea897c339225d46e6263816f035946de033806507ca099472751b596ce098c5b551b3818a02d417051b184ca09b46dd51a7869a469619783809ccf131c309483f99e62ca41328cda904746447eb48199cb6097471047f78492393a3f4c06500c22e4c71382671be91f9e130825d1c011f663f38249104511ee23d87239cce469223dc5e108fe031c06280b500ca01842fe830508f611541708b9d1cb609b4715447b8e4611ec12487e70fe61fb48d387e88e47031c06280b500c2003c00e91b1047a115417087231c42381c1368b888e47097c12e8bf288f7217c41f87f710321f6417384f50e421c8c39586b50e0a1b6c17a825b06ba213c22d85df05fe11ea8d8c06700ca46ae29185709ccf031c06184ef0c5e173c05a91ab08aa01845e280671d4a018c6af80c5016a015c130825d1ce2383c17082dd05120a4c19a8e6718fa184c156803101a612ac2568eaf1b46109c0df8752a35f019c0308bc104ba38328d6c06700c22f041308e6ea357031c05a806508aa38e28d4c00f003a08f28d3c45b1f121c7e27a87030e3d469675c91a3818e02d422a51a1818e007c20584af080135fe3078d7ea1c306ec870519f86620c9a8cec4c70365466e1c383db0795464e22183d8a31f157c8bc518b9ba209846e3518989663e4a8c3cf911f59419e04e80a1208b0ccc78b4f71894605927a8c07900ee2eac1908b5e9e0b06fc07d812487430e842e64cc3855a0932657c109024d32b60df80fb0302419a64dc0510a753126105844b0a3530de19c81af21ae03fc7c94c2383e2203a610c06300c221b61048152906701941298023019d20a61978612904b179431245af8c723d422d6c5ad0b5e464a407c4cb0a351fe60e791448fc70ce404d829c8fb7004c82240a3809e028a3e1c7fd10da0be43dd87c3017e008c7d68335018202cc03e8025010209243ed87f9053e1f8c2998fbb07b220a4405cb931c660f7c71a47db85f21f0c3ed87f98bc21f0a3edc5910fc51f0e405880f0f760cd403e8081053a0a7c166823110e21fe42f587470e9a1ad43538fd50f863c143ed480b9016161c2be8824901717942c282f90aee1f8c43848078bc61f8e31b860089f3134427c47b38bc21e723d7c6370b9e184a3d5c0231f591e9e06080b3010601f48c4479d8936180a3ccc4cd083d1e56277862a8f1b330c657818318191dbe2618cac85f3462c182887105f21e343cc879d05da17643d3876f0f2a12143d547958f2a044c17b86bd0ea217b23cec7990bb20cdc8ca87b30f4e123c2f687470df607ec03e807f035e06a42638111193a1eba3c6c7fd0f3a02fc0118fad06ea0d9c03e807f100e06a43f1878c900f461c06080bf017a006403f8f7110651f8e6248c37061630823cec3350eeb01f4040829c85f31e74403918b060a21c43f182f90eea0cd42ec80bf00fa0204011807f1f5a16148cb874d0d4e202c118829d059a0d9c1ba826f186e308417f8c9b03020614611480b866a4602403c30510e21f8c3ce82f9230d1f1e17382f685f346548c7880b0462466c08887c705ce0be435e8751100d466e19a807d010201fc0d483750539465619b807d00fe4652403cf0b0912201a8ccccbd03063012610c07d00fe308461b47f98bb217543fc4cc18e8e1ad47ea4cad810601fc27184bc989302046568c49030606146604c49995a01f40408c09030231228cbc5850bd546562658203035d327622e846a9937326c5ff81831939))) (q (q (ReplayFast.packedGroup 6 0x18428387a91c362aa474784549c371ea406380b500ce018c03084551c362bac7474e1b8f52018c03083df07c6386c747c51302b11ea603387a91d4a0f8c75b4dfb80ce01841c78f588a0f0c0428383772365339e6738ed107da3b52673c3e907d63bba283c4d1018e02d40338613179204fc74f851908aa141a396c3df07ca0f8c771450795ee0f7c1f18ed8871f0f8c1c7447b80c22fba1c7c3e51df50c06062838f08f60c04396850719ce0f7c1f18e8f1bf63acc75b8f2d0a3d3ace1ef83e31d1e386c283806300c2184c7598159018a3bc2747d1cb1dc213fc76c4dfb86021cb467383e307be01946fd8e49192309846484dfb86021cb467383e307ca01946fd8e879cbe09847484dfb871e0c043968ce707c6019400e8dfb1c5a43ac7474dfb871e0c043968ce707c6019400e8e8721d6099c6fd4eb38a1204fc75f4e8784c21cb270dcbc915e538661f18065237d339e1c783010e5a019c00e8e190c82335c70d83e919ce3b3a70dc0671dcd3866180872d00ce019470d8e511c3209947774e198e5a0c040338e1b08f60e3c7438af900ca394475384ff0a0e031470c826123c5386618080671c360e3c39680651ca20074875825d1c31386e23d838f06021cb4743850900c601840ac872d07da11ec1c783011d0e13fc28380671dda2bec309806700ca395412e8eb31c353bb639683e908f60e3c1808e8709fe141c06280671dda2bbc8ef91e3a1a642a485651df80ce01948eec2611c893bb623d838f06021cb474384ff0a0e00745e490eb1df23bb2421c48b0906210a8e7c01b001e047277cc2cd04c21fb2776c61300ce019477c836f1dd93be6033806523663bb67148ed384ba3812743c50700ce3bb475483e91da63ba472c883c8a0f03140338639239e3be48ee85071d0d477603391b31d053be631c80c507c6217c28391b31d15217e42f8ef8a39f01948e783e304c239742838e56a39f019c8e78ea90a0e3a928e7c6350c720c1a396c30108f60e3c03380610e5a2f8c0308bef0f52019c030873b00ca00741ed8b9d17e62f6c8758b89239e18e48d9825b176d473e8e5813f0a3d472e00f800f09920ed23d4c06117891cb61c7847b06021ea403180610a121cb40ac4ecb96b62f8619881748f732fa41ed8be08e5b11ec1c783010f521ee43968e9f80ce01845598aad07b62aaa396c72d0a0e13fc74f861300c22e2c0328b9f018a3bc412d8bb89d3f1cb4062806700c23a7c5c28f2b1d962ecc778c36f21593b2e032806700c2096c5cc4ec984b62eca74fc06107b60f845f08061170647bc0308065172e031405a830505c2096c5d8472d8036003c00e872d21be3a7c7954eb38036003c00e872d1d3f0ce408e4e7f8bc217fa3dcc38f179211ec18087a91e56006c007811d06721ee25e4c01f001e17441db47a9818e031405a806700c200745fb8bc917ce3bc41f083db17e22fec5ef90eb1cb220f43058639215a114420a82a10f51396600f800f1c3f104c1da483d827e1462180c47b071e0184180883d0a06051c5e44ddb818a02d416e483d860201841c7814717890c0623d838f06020f7c1d280671bb6140c41e4ddb80ce051c8ea430188f60e3c03380650602140c0a38e9b1d4a348671c83e51a3f3aec8d4857286030c040a381411bb50c060338301107b051c754430187ca20f4285850f0601320676490bd1cfd0c0618081471d3d0c0606c806500c6015c00f800f076e0ed42e88409082a184c0a391d11b4e38f46b18eb3190203ec0df8300907b019476d8e591dfe46a412e8e1e88f745c423d457384ba383a23dc57308f6218406380b500c220f424891f50ae611ec430883d0922347c06380b507ca34848f180c7016a01948d4845523d6395a690c3df018e02d422a8ed89a3f15cc23d8861018e02d4033883d092245c48f44d118e8e1ad43e34d0785fe3b2a673d0eb19b3097470b4cd780ce019472746419dce0fb4775438f871e019c3208d0c88df1d1c37d846e966f007c00783b48c830184033838f1a22018c8d185030a12054a1c7c0c7016a2cdc1f283e3071e347c68d906b1a410e3e59b91df166e0f7c1f18065071e190467191dd1a0519062818d0500ca46a466b438f80ca339c68391a904ba33621c6c0c7016a1142180c427043b060c8e7421b843a086c32042fd8a8e0ad433286e7079e002c1c7838d1f9a0c0417e85e90c821d1259bc061166e018c5908b2b0ae6472c592814d166a11d459985091091472e0308b3700c6077c0a991710a062cca324c6490bd115ce06380b500c213c42b991cb23f7115459951f78dd21b9c7a58665000a04828e5c4f108f6472c8fb51f987ba2f6a8fbc573018e02d403091f708aa2f128fbc1470ae6018406380b523eb11545f751f38a4614da8f8c01b001e133408e51bba3762e828f7c5970b2a4796291853aa3af01dc3a545738ae647940a391d6a3cf1bcc34e51e5a3ce0f8c1ef91e50ae6031c05a8065003a11548f6ce571db243ac8f5c25d1c3943ae29990eaa3cf11ec8e580c7016a019c8f451e58ae6475c06380b500ce47948f383ed028e47a622a8ee6a3cf11ec8e58067028e3bba8f2c3e307ca15cc8eb80c7016a051c8f1c4551df515ce06380b523c615cc1f284551a35478635a82fa8ae7031c05a806723c115be2b985c10add478e06380b500ce477c8f0c4551a19) (ReplayFast.packedGroup 6 0x5fc0c1916716b1141e03080671782018c5a28477085a141a3a5c2fd0002019c030874b028e2cba559c50f0c251d2e00082fd0e96142c54e484780c601845a6474b843a0bf400088470e96184c2878a9d828e0dca423c061028e2a723a5c74b00c20f740a38b2c8e9701843a588470c22183c007801d0bfa08dc2d783068e971d2c0308847828e2ce2421cb3521591da617e800100ca01845c98147164d0bf6000806700ca0bf43b48e35028e33823b4c2fd0002019c3b488430a16143c4238cf515d6184c8e7800f003a0ce411b91ae908f142c0628067028e2acc5608b35108d2ace856884784c233b2421d1a30ed30bf400080671d4a051c686474b8bfa47ba26ec511234511be291853486df0a9c3a542fd87ca0f7c180821d0002031c05a806708de0dbc8ea845500ca38cc23b81c7085a11fc02b85111ba6126c06c876904c2214c17e85ef22a216aa1b7c001043a0f7c1b78065028e2afc66f84dd09922f0c1308cea89bb468c681446f80c6356c0a38ca286df000410e83df06de051c10e80c7016a019c22891d486df031c05a84511a05087600f800f076a0dbc000814704390fce0318061037a071c59e421d860211bc216836f1792000426880c5018602d403280571086132442381c708ee0fcc26e83e51a3633a420484150a22143c68b8c1d199e184c03d80d3043a09847da8cbb19e633fc18b8b3505be44bc86244dd88ee071c278842d00ca018402b8b33164e2ce4204854516621cfc374871909b90fce180846f00020dbc421884708ee0e9423f85770bfa2acc1f986ef0e9a17bc4294ab380020dbc55988429923301c590c26118152ace5e484c90bfa2f0c2cb853315660194130826719a12ace0328cdb04ba334a423c4c9179203140318ca70a1e184c4238ef11941211e0318061164201941308c9e90870c04237842d06de2f24000806500c6210c8d18ca719c6071c4238c1708322f0c1308cee908f2f248d1884719de2acc5e1d1b3166b0ddc8544ab380ca338c0318ca70186015c00d84cd098a05340bb8ccb043a32da423c06504c2338a421c061018e02d48fd446f80ce11bc686836f107b051c000446f86de000418091a3028e142c0338bc90a1e184c288801f001e332423783b488f7030c00d8f93066605da237c06100ce2cbc0318ca501b2071c0328ce109e213440618057081210546858c1300f610a4018821d196a11bc862817f211911be0308067165e03640318ca500ca338406280b500ae0c241978331062e0b7c67e8ced05fe437210ec0d904390dbe5e480010602031c05a806700c6007c007836f08f60ed4204841508de33d46ae8ea318f6071c214845500c2019c5e080d300ca38d40318d5d00ae14442878dd50c26474410e8da088df11ec00f800f076a10241b780611792000418084d100c611bc5958b45178611dc8d1850f0c2647445ac84bd0946211a237c30108f6000406380b500c60f9441e8d6508ee11bc22a483d87ca11ec000830100ca018c8d491a308de11dc6a3825d1a8111be1d2847f093620dc429846f0bdd11ee030806508f634845e245178cfa141e36784dc88f7019c752436f803e003c1da84cd0826006c08e8cf68003007c007800106de11ec2838e1f00ce018428b8bc107d23a6228bc3e307b62efa283c47b06de00040338061178e3a9c72c83df1d3911ee000801f0036003c23d84c909960ed4283811d0a2d1ea62eb85ec8a0f006c007811d00ce01842838b2f07d23402283c3e307b62cb223dc36f0002031c05a806300c2113c20984cd0a0e145c23d8153060a3ce228bc06700c22cd468783df1a09141e000836f018e02d48f8844e88f71fcc4218836843b03ec10e436f8602134403387a90a0e0dbc23d8ee700ce018c3f98d7108e620da23dc4d106de11ec3f98471106d11ee6fd8065003a11ec1ef91ec86df04fc28e4001860201841b780010f52141c41e8bef109e134403084710a2e212409f8e1a909f019c0308be28a2f04fc28b483d80ce3864169ccd704c23a0a000c301109e0dbc00082d323460f7c1f18ab3107a0984678483d89a220f47478c90956713440328ce515663922427c30100020b4c8d184d100ce01944278e5119c20fa441e8e8f1c89213e180836f00020b4c8d184d100ce213c67690d3156720f4747484f84c200023a9c5eb1f1a0bda169c00106de01941698e3b06e3098473942d380ce01941f191ad1c6900061b78301018e02d4033806500c601841b88bad17822e4c5a28bc7085a11c41ed82a7038e2efc8d18451082a2c4c0ac876900ae082440b82d30ea600047d94371a3460dc418084d1107a213c0308ab320a9213e180837106de213a74fc3e107ce2f5a427c4d1107a019c03180611d3e2ab45d98b4908e6213a74fc4d1107a018423883db1d1e3a7c5d8884f8c2618e44274e8f9792415241ec60b10790dc61b7830109a2019c031806116522cbc5958a9d164211dc42780c7016a115431c861306e214621b7c0c7018a02d4030836f0a0e3a3c54e90ad1d661152747c36f0a0e031405a8e8f07be2afc8d190ad1d6716bc16e4e8f8a0e0314033806300c233d40a983752159141e03383731a1a0f8c68c437380c22cca1b7c3010a0e0dcc1b787a89c3713cc5bb436f86de46ca1b9c60f0c16134406380c5016a115428c83732159141e06380b500c6)) (q (ReplayFast.packedGroup 6 0x19410e8e9d15d238cc1308e6d05ba42b422a850b0b5d087610e82d923521fa216ccbc9018e031405a90ad08a2115416e84130b5d087604583e5018e02d410e8eb504831024228421d81160f9400080651c7e098473b825d1c22018c6b280f700ce476c019805700f6109c1c5821d0cea13746ee873903720e9c1228664843b018c6b280651c7e031405a80570c7a1da412182411cd23ec414481b9038a0b646ee836d1d2d086e0e384770241022e10e80670116086c06380b520223a9210ec00100c6022c030811102ad022e10d808b00ce19743ae87ed043a3a141f68e8900ce0194714825d2352381210ec7ed0eba086c045806700ca08743be83ed153b098472a4861803e003c41ec4090769087632e821c8fdb1d74045821b0cba13743f6821da35208723f6c65d00ce01948db8e5504c23a223aec08b0eba086a3bec06700ca1df23aec65d00ce01940a690d30eba1df61308e508ebb019c03283e923b91d3676783eb1dd519761ba91b2868f068430942d387d62bba10dc08b0002019c032821b1baa37041698dcf068e376c149874c868f019c0198c5101a60d1c32e8659010d1d3612e8db68cbb019c0318d3501ee01946e08677218e377c85e8de6868f019c62880631a6a03dc0328dc1018a030c05a801b02fe30ec0ba83090e9a377c0e282b305fe431c33d825d0d9a36dc1a3835905b20a2432e474d8036030c0ba830900ce459c32ecdc900ca019c6e08219055a034c7fa86af0cba1cba169c08b0436019403382611b81086e10d874d05a6022a3a6c74d0436022c000806700ca018c7528e4f1ae203dc8d9835906ce341c7f8474d8436022c000806700ca05fc0c38e4f191a0b4c7e48cd885a7019c16946ef818a030c18b83568cd70004088806300c2054223ec0c3016a006c007819b17c2027210dc21b0372018c03381bd1ae6000403081112346140c0a9421b818e02d410d8454874f19dc07b8739048618fa10ecef900ce1fb210dc08b0002044405a8067001e19ac34c821b043a45dc20a82fd074e027424d8295052e161c8f78ef91d110e9e06280b500ce003c00e912f05ba08dc43042fd80c601840a9421d843a0364019806700ca018c17e8d4b15ba03dc7e2834b1ca10bf6030811100c6097417e81530697142c55942fd80ce003c00e90df15a5086e045800100661a5c32b811100ce0194031806100ae0d2c86b82fd0eba054c23f849b0efa1e043c7845b0bae16242f4874d0e8a1bbc38183ef08fa0e9c07b83790c7a086c632434b8116000406c80330d2e195c1a580871079218677c87ed9da61fb2427c0c5016a2cd416c483d8c22183c03380c500ca31ec6328261108631d21a5c0c5018602d40338065003605fc0c38c3b18ca05d4130832f06620d2a335c4f10116000406c80c5018602d4033801b03d207ac0bf818706b2087461d817505fa0cc418b8c8506b60d2e16c8c7485fb030c0bf801b00ce0004045821d187605dc26181870222018c0338abb0cd508760c0817f00ce018408880c3016a018c00d800f013e132420a821d05fa05dc41e8aef069520f605a800f013e1034264806707d220f42de8af90a0612e241ec0b5001e027c264811100c619ae030834b9566054a17ec067159236ac55983e91b61087605a817f001e02740c080c300ce019400d8297066205d46c8825d1b29022e03380610002031405a8aad17820bf40458be506962dcc10e8be30a1619ac06a80dd162a2ecc5598b35239919ae28584f100c2019c556866b15651fce0c08b5a86f3061c1bc476980f2086431e474b80720de606a80868697019c030808b029a2f92045c06100ce030c05a801f001e20dc246846709222f5c1da87f30696022c264820d060a21821a5c06100c611fc0888152811701840338aad0116184c1bc8f390c6a214a045c06100ce018c5a480f700ca2e64061801b0ed2048433d86cd01162d6c0ba874b06122f3c15982ff0695022e030806700c62d2407b81210cea195c00f800f076a022c41e8b14811700e40c2808a8fe720dc00f800f00ce01842338bd7076a1234266884f0fe601840338b1502222dcc0d980d50cd51fce0fe87f2909f007c00783b500ce018441ec41517c50bf6030806705fa2f8a3ffc1170f7b19c4341474b8186006c3a5476980c2019c0318b490186006c0e281bf179e2d6c3a5c193062e05d2335c06100ce018c5a481b901ee01945cc80c5018619ac0f486990d2e19dc34090c7179e0d8c1ab8309062e41445ad466b80ce01840c38b15018602d403380610036003c0bf81811d9602721f8c18721190bf617e806700c237e217ec00100c2018c10e82fd02220fc40a94507807203546c343f18aee01840338bc108fe0fc4377874d0bde018403385fd0a1e02d406384510992018c5a4806517322ab43ff82ff179e184c06280c306c60d5c19887bc85fb01840338063169214242888be708e62f9210ec0c7016a11544274001818e02d4000845505fa01845e282fd04390dce0308b768603019c0308be323f22fca10ec83d06e5000617e8001043a0c040308a9d0a22051c5924301843a0bf4000806116da14445e2421d8ed213c417e821d00020c040338061037a1d2c5548b2b17822efc2168bc50a16141c3358b13156606948e7466b8cbe018402b801b00ea035401e866b05660ab45de8ba7010e) (ReplayFast.packedGroup 6 0x184421080c30036003c00e882f0d8611ec18b84b902ea171c19c8739846e14ea361c11100c22d540d487788cfb022c033824b042a0c0418d82fd029a000421380f700ca01848d1850306962ad45508aa5154e0dce0e3847701ba0a9c7d9431b86e60c6c03d80c7016a01843b3840d155e12861a5845486e70c6c03b807b00ea031c05a806115362c2458b91a11566115218dc07700ea01e406280c300c2006c00e837316122c3c18d8281067205d21b9c07700f602d4030800f08fa45dc2068b5c86d719d433e86628603022c10a806105fa2edc125806700021d7458c878109420a9c0a6837301ba06e407b80c300c2006c18090c705fe19ec33b86cd0d3243840f3830902fe06040ba8b5e860301845ed803f070e0c042fe814d06e606e425091f901ee015c5e9873906d6165c2ca85230eca079c398806117a601dc3b58f510ec21d7c36187628ecb018455880c3016a006c007817f0302027404f853b16be41d426281768e7306e407b806100ae1d9439881e70efa1ce45d587690cc51e06030821505fa0b445db477d80c2006c0bf818122ce2d7a3aec08b042a128403082fd176e0a9c1258067029a0dcc06e81b9000203dc02b8075030e1cc40f3835b17b62f4c1c3811f0e730184217842d17ea188c5f847318d321a5433b86610cfb0f0c09042fd842a092c033814d0116000403082fd06e60c040dc85fd1bb646cc8f7835905262c6401c81870cd7035487744a180ca01845ce42fd80c2091417e82df848a053406380b508aa142c281850f09360b7a17ecab707ba2aaa16fc0c5018602d4030801b166a184c16f8339052a0cc40ba8b550f1e1e0423b858317f5091606380c5016a17f485684550b2e0b7428582178ba216ba10ac215048a022c1f283df0496019c0a68065042e371c6df91a91b660b641338dba842f0854122808b07be092c033814d018e031405a821705fa2b3485684550a162cd217ecbc9166e104c5e14217842a092c033808b042e053413083e51ba209748d48db4842f085404583df0496019c0a682611b990856122824b018e02d410a850b08a90856122808b07ca0f7c000824b00ce031c05a821504c211540dc80d9006603dc06284f10a06143c17e821707e2128410d90c7190e42f463b44a181b2031405a86770d3207ac12e835905c231e48d48c5a842f06e407b82170cee1a640f481eb030e0d648568c7285fb13c40dc80d9018a02d400781ab042e19dc34c81e903d609740bf8359013a0b8457190751c05085e10d90c7190108560dc80d9048a022c1f283df000200cc12580f700ca468c281850f0936085410b821b0356392a10bc4f101b202d4032800f0cee1a640f4817f013e027420a8e4d15b641d48f742158496140c27881b9000203dc0458065042a318c72581871f46086a10ac24b0a0613c40dc847f000203dc045806500ae007c00783b508120bf433591a907e2319c6358c59084e0e2c23b821b10a619d433e85ef0de618f4375874707f2085c10a873f0942175439e466b81ee31b4730837921ca086a17ec07500f6319a122c08b07ca0f7c000824b00ce0534032875d0cd61f443ec824505fa396c7238bc32352204a17ec3df0eba098417e825d0fd10bf613083df0eba0f9417e8e8d0526213a17ec3df0eba46a45e182611cf509161ef83e50efa091464491a9192909161f283df00ca091417e8e5a848b061c03a80d90066015c12286750cae021a122c1b901b200cc07b87390e62091412183c107863e9a3bec3e500ca1df440c47e99786381a3ecc3df07ca01943ec47d18002022c033824b0cd60f941ef814d00ca1f443eccde31b8637b48d4825d1b711f4604583e50496000407b87d1043a1f6410d91708fb300cc03286750cae0de46348c9504ba46a462e47d18496019c04583df07ca3b743bec5fd093919ae1ef814d018e030c00f801b0cd6130c26491cb099613f40bb84011bc63b6c6d68ed708ee128c656466b87be0f9433587d1236601943be47d18eba019459a877d9d1a39ec71591a904ba381a3aecbc915e119ae1f283df059a01941308e5b10260bf68d48e4684970004045811100ca092c1f182fd0cd6395c61091b3237919ae00080610222018c33581528d9f061c0c08c408cd7000408882fd18421424278808b049603dc335808b07c603140328e5d04c2217a335c1c7085a145e23b851704350bf606380b508aa022c12583e307be3b640328e571bf646a48f5424b81160194030824b08ea0bf46fd8b9d0cd62124249806710a60c143ec466b8116092c1ed806105fa2f6c000847500ce044406291cb0cd6214c31a851f1842205c1688f2d176d19ae045824b08ea1b3a17ec0010496022c23a82fd234607f433587808d9f124441b466b88ea1f44089883685fb044417e424b80020444031806102a601845f7808b0002031c05a824b08a919761b084fb0e4e1b62125c0f7018602d4030801b001e13c42848bf7038e10b423b821b0cfa07f4367878109ae127c0bb8b61030a128c58d8bed081a027a033c06100ce2f1406380b50cba115208fc03900ea03dc0dc837901aa196432a86770c7e1984125811e8cbb19ac000811100c601841d3c51102ad06ae06380b50355019e0368066843b007c00784190769019e04583e500ce019410e91d51a3e38e210ec08b07be0f8c06380c5016a)))) (q (q (q (ReplayFast.packedGroup 6 0x9d6157827489bf109c3a141c98392137a3a0c2b10e811cfe02f873e8cfb131c33e430183ae0c021bcc03906f11d8626691c88ebf0afc796475d859245323a5c0e522ed01c607480708e77034c3974731865e3d72140c1d705011c8e3178e7e8ddf075c78746cf8c5e3df233ec16f097919060b784bb0b960caa189c07700f20c4a31fc445058a033a29cc43f0c49137687b884088fb1714192447b8406203a207c58b0ada15ac163844120e21cdc29c43f38576095a1f8c027002608f21c7c21f04a90e36849815a86df10fc16285a286d7086466143638c6218a21a0c05102390c6e3678c551b190b6616c873a861b03a417042df97e60b661c78640851b161c2c28a1e850304348c4424580c2037c7a1423b81be434210ec5cd1f8206ae295802c822b155c8c940c3844e3daa057c53300aa08ec2cb828d0bee0d2c30984130899022e39182611da5019e2ac825680af07ec19b863306fd003e027809c8003018c0008065015e022c00783e31a9e35dc1ef8d6d05b23bca007c06300c201945a78b4107b60f845a68b4716a60b645a191a904b62cfa000c06300c202bc033808b01860004007814d1679003e06380b5003e003c18683df06d6018c02b814d1a6d015e03184dd082634ca000c0c300c602bc033808b0002019416f803307be0f940d5831b043a015c8d1836280af06ac031806500ae18242628341022a104c2058d491ade30a46938d69048a01d4213836f1aa504560328063050235346bc8c2b1a52103c8d4807506f203e46ba81151a85087618d836b043a105c140436b818e02d422a83df0356018c03283639a9a2f0c1308d568637031c05a801f001e0c3622783b505010bf626681b285bf018405780630186468c5a640c3815e019c045800105be0bf41ef80c3069606ae0318bc9158d030e2818511018a030c03181ab063606dc0dd81bd1a560c346b3431b80c603140618d39038607246918d31061b0c5c1b1835683570f94288806300ca06ac6968d3b048a098469741ab87ca0f7c0328063061a06ac6a48d6f048a09846a941ab80c601940d58c2d184a09141308c26861b036401984f107e10bf616f85030a22018c03080af0116000454f8b3d16a20fcc1a5830d05fa2c1a186c42d00c6018405a800f035645dc23e8b47081a2cec1c38b4b01f2060425183f91f4a058a17ec06300c202bc16f85110a062d441f98b3d09e20004175c03901aa0fc216fc063015e01845a6808b015e0a04031806507ca35e46a691a904ba350a140c063108e0f7c6b5424b8322027a10ac45d08d1047e3a3845d223902be125800100ce022c10a8281023e02ba08ac655071645d2057c14d00ca018402b82fd022a2e740578b76822b0bf45e483a5029a0b7c01c807508fe03dc032806100ae0c6c5b38b91173606e40c380d506f2109c1c58d870cb2195432d86710cee18fc33f86dd0cc21a6c08a821b05d60fe4152830c863702140308057015e2dac5ba916b054e109c1c5831b038e2de428191708637015c0578039010a01d407b806100363ec41b582ff0cae1da45b7808716d205fc8b38b54815f00e403a80f703720354057837885fb053407b80c701860194030805705fa06ac58b8b0b161a01ec213838b03720c6c58880dd054e1b0c1b584770de62c741fc83738a063b9218dcbc905bd0bf65e4814d00c22ddc58c821d05fa2f0c5db42fd843a06e40308beb084e01ec0328b9d179203dc02b80dd054e1b0c3988fb108ee0bfc5e9917109e218c40f481eb03020d6430986ef16bd047e140801f001e0ed41408bc900ce103c5e182fc815f196432b867706d6048405783c1023d0bf6140841110c2085403082fd00ea2c6217ec2810496218410a8067029a01845bb82810822218410a806105fa2c62180c4b502ed0bf60dc8215000203dc045806500c2015c0c380d50e96195c1b58b9d054e2eda140c2150496019c000808b05fa0c0414091a3029a0c6c23d80f709e2140c33e8387007e0e340dc8061081a0dcc054842d07e22c721b9c06500c2015c1b98b91023e2c421b9c1b901ee019403080dd07e22c341b98b1c8cfb06e40328061172e2ec45ef82a701ba11dc2168fb288f703dc05a806500c2003c5508b6716d60a9c23d91a30a062de40e3842d08ee3ecc8b5840d22ed11ee06380b509410a06045824b042a0c0418d82fd00ce053400080f700ca018402b828108f6109c1c5867d172e2dc45d88bcd054e06e406e902c8cfb03dc032806100ae00fc33e8b6716d62dbc15381c5218e0bfc7d8867522d618f43b4821116d23ff45b2467d807e03dc032806100ae06e433e8baf1722431c17f82b30cea3ec431e876901aa08445d28b111ffa2dfa33ec1b907ba03dc032806100ae037433e8ba1172a17f41ad82a90e6241740f5467d81ba06e407b80c7016a015c1538fb10d8611dc8358bd488f70194030805716ea2e6c5da8bd103720374153835b0e6207ac27891a28503022c125821506020c6c17e8067029a000407b80c500ca018402b801d08f62dd45cd8bd9176a06e41c3803f01ba0a9c1b586810cae18f43b4821117522e1c33e8f6d05022d741848181229119f614790e3162d11ee033824b042a0c0400080c5018619f41b1847b06ae183c30580b5001e0cc4833447b8c22053406380b50842113c281847a8d8706e406e8fb288f7) (ReplayFast.packedGroup 6 0x126c8924c6b86660d540b3832697a711745e94c2586a630941924c698896112406741ab8a5206aa632c489091e2462620cf7b22a530de36e8654978717645e14c27a32211b24d1c9a30d652f9e5f380ce97db18bc40c8a7109dd025e04b82fc8e530b9c2ef8728960f18bc8224aa98b321b3a550c2c50d9d29c631786cf088a2062520c43d09dd007600e8934945b0b248c3423780aa08da50dc6470dad103e291840e941f033416287949413111427747958c661e52503c6430dc9268e7bd84a6908f3e1410a476381aa195c3b1401d803a18bc5ec89169027009c01584648cfb0b444804649869a309a30dc43d080518662eb86491ec9111e268862887631214516401d803a245a195c5d92222085213fc01500560ed210ec5950a69030e2668097108d02462668017012e0ec459e406385ce1764181401f934612444cb401d97b21334199801f02de007430d83270652172c2e482f1010212fc55080970762326c0d8401d803a19f200fcbd9099a174400f83af0762018c7a087a700020bbc1958091004e08bc10e859480c7018c5ec8633060d024619982ef06560c9430c8a0880c7007c24e809100c2018c0ab409186660ebc1d884cd186e2f641b8849d05de0cac0138a090bca185c30c861507aa030c62c83251552059c13f809105fa0ccc0fc80cf1d6e10cc67c8d611d623a5475f8ea71d8638ec07b8c410a8e1df2048c0912242105422380ce86e30dc44098a07141d2826013846517d9030e03280c30e730bbc19243718e722c1c1b847399482295c2458a08818b3d3c2b7401f899a007c06243719436120c53840b59c760dc45e3401f816a007a062c73901892aa689a812701923dda062cbd9099a0ccc59e8aa900fa025c2e28619018a0c92554c4cd167a319403e809717da0caa507ca49090e283a00fc0c7003e115420d40c59552031413f832a98cb0ccc2e385cb08ca14ec0b58f5e8e7300ac00b85250e712c667fb84d31631318e2028c5d887a10fc3204c5b8b06254a62cc327065202041774c5580fe02041944c51888a3cf2620c33d05fe0c940618e3a86570ccc177802d02d60caa177c2ef05e200b261bc07f00fa06c2613c329064e02042e28c2696b32d645fb4c2d869a0dfa59ecb3d084130ae2108c2981ca1152613c633069a3ddc1948c25858a189a550c16f06662f641fe86170c3645f45508f76984303342774bfb864a3dcc2e646a3822e1a8c0f44bf78c660d343144bf58726100a5f6c5d105de149c2e64beb89a62c6478346058b1618125f3c1ff07012f862b8856d17bf110c7a74bd98ba241125dac225046d08762f2821c8c8318bc320436f865e0dbc3198bb497af012c04e4bd59db63ba41ef8bf095a72b4c2f7432b86560c9c16182829593078c5644aa995520a0a5e9c45f1231191632285ea970f0b345c345d58baa175c53b4bd1899a3e3a5e7c19d053d2aa62938aa8979b3eb42b84bc980aa0eda5e1c2e70e7a443a5dfc0e101392ef62dc85bb0ad52ed61a6847c9757096c6034ba9802a3f8a5d3c17106aa12ec2e1862895d3120c22d8ae8973709242a64b1d83be43fa528c249078e38a2457c53d0a6e0ec488947f9963a2942208c491091e22ba00ec333098a0fec0b783a10976171c2e58f5f064e14ec1618411050606bc5cd801d0ff12186430912a969f2d3c7854b9b812207e40d74b95a2620bea5c3c1df06c119062f0862485eb0b9c17a43a1898e0ccc320439f873e0e82535c485091e29aa5bcc43f019d2dd62e184ba96df123c575c11315d52db6026809e96d7122445d4b69891228925b3c2cd05312d96219851495d716b45754961890a25825b0c0e5013d2d7624e8e3a968b044c2d68b4496b7118c0b984ba96b317143984b558866100a42fc11310bd11f623e862896a712144634b51860e05425a7c2e7238d2d2e7bf912a968f10cc22a4b4595a617b259ec4070866108a22bc4f708ae17a259dc029080d2cde19a87ae904f18bc40c40018002209a598d1ef0a792cbe15c8286965b009c0148287019a101a584c0c901962c2258cc70f222d007e00f8b189657173c31a8612963b12245214b1b83da033a58cc0c7080d2c5e26687470e9e1bec393910a962b18c44124b138c661892587c5e50a4615d2585c43f058a2c22117c22f044214da584c2870056101a583c48514dd2be62c185e895df074c082817695d717b43f4c7470d6a1bec3f44ae9a32211aa571c0ef08a90dbe1a6836e95bb162c2918adc88df162c2374add8bc615aa56dc1f3060a0dfa503c4890926281a569d1e10e8d0b7e0898ad285b30b6416f4ad383c62b363e3913106c12b261b08ac79fce17aa54fc45b153d2b0600b823c957f16e43094a1f88b6287a55ac01d018a0a1a559c2d705410dbe319836e955f115c2f74aa9844214ea550c0c500592a7e0898a1f8bae446250bcd111e152186380885f8d7a1f1a429d1031e15213e1d882350a75212635b87c6908f0ec4211483785720b821b7c62b0c5217941b7482f817202dc143802702e920662f08628902f03fc08e4813891a123c2408a168fdb072c10647e988d616d417b47d9899630da3e8c0d521191e3e8d8918a8f0303640f4477d838e43a2122c07d04891de61f291f88e5b1cb4673476b83863dc23b4c0f122ad14060e885008ecf0af48b2476581f6400a3b1c03921c5)) (q (ReplayFast.packedGroup 6 0xbfc0914df9806201ba5fac0b701961142187c43317e90bb6176830e9bbf01e403b8c32994b00ac0148ca49bb73e5c28f403b830600ec0434dd5808e14d411e4dd381d61154827844d086610826e7c6350a3d225644a824911b53736291858b0a6d372611382c11f59370e0748fea9b830e4c30d4dbf8986138c25d4dbb8592095a5b2c4e116ca12e26dcc2c922f1135e26b81630d021c5a6dbc40d224d36d62518d929b67151c2a18eaa9b63072c03f80ef1f6d0d1e0e581748347068c1a3400d871201040064d23806603e40c080d902c6348c0374dab838e11cc67f4da1885a466a6cac0e70a3d3646213838b0795363607c81b702c5361e1f490a69aeb13cc0de87809ae704141804d6f813e005c201466f806619ba6b6c1c720dd0ea61c383db08ce0ea26b4c0eb0a0633626a7cd4f0da51bb637d86ec9acf3f5c6add1912255111e19e84468c4317142e1816f222a0ccc3104d538ea21b6c69e4d4f8d8a0ba26a0c15f1fed34c608987c6993f0dbc25c42e985d20c3a23cc45b08f132261ef8edc985b11dc71e4adba30a17a2181c2ed067e0c0a565c63715b5272e3198c2c8acb13442b249818136327a23dc63908f509160ee82448a03038428045838c5e160a40cc4c719111ff602e8fb48ff7016c7d8437b81ca0dea3d9c05b23ed103e2f1840e8e0706e467f46d785ae0b5406745a98c62130c6984589869a0e0416b86488b07178431282cb103112962528d5b133a160c2d489cd0d9e1664252858913221ecc31885e10bfe15dc16885ab0e6a1c144d8881909c626ec22f84e909a21ff43fd8c69133216844e58f890906269a2d4c5831362129431887fd0ff6175c2d484d109c613a44dd845f133a31a44cc8d530bda1d143818f891396180e2f285a10c4d16a63d985a90c62180a2c1c7b30b5218c42c186039a8214622c1c58913220cf436b89cd0f66180c25287fd0ff6138c27490991376033c8a28353130226744cc8d530b0623dc3f18d4f113605e4795815f15951b5e3d986310bc217fc2bb85cf094a0b441ae88f70da61b5c38786470b5616643128f2b136213442718331067226ec4c0889b1a97117c0af84a68f67126c6a589cc8c071294225899c8b1326c43018305139a26642c48945094a1ff43fd85d7091617a43a386b50d8a1ecc19e834d1a660d9c4c080e51faa23dc83e823104e60a6a3d9cd67094a16a4318838101e2114426487b29acf0cd447b4d5da19e18aa6adc4491339355e827829a9aa7122c4d846038c0627342c28d410c0627346a588f71a9e18c43d9c7b30c25353e2d486310c220ce419885191136260426884e3136226ec2eb845f02be17ac7bc84a69a971294318847f0a16269c4cc89b10bae2be43a386b5128a23dc3d9834b220e0ce44c0889b1a93044c7eb47b38ba2271a301c6310f6512962d486311362180c6a0851b0a3e138c24d89bb134e27344cc845f0bae1292594c0530769180e4d889a709062662252c4a50e8e2be2252c5a90c621bec3878d410a36134427189bb042a12941d283f5083626722d4c6310ffa1fec6a08d490b5218941b181cf0596180c4e68749093614523a4c0ef1fa5180e6a485a906c6073c3188625059608244c8833d1a82077c3fe87fb040e033c21c859f0a2a11fc6a545a98c0627344d885d709c626ec22f84d11a82077c318820913222ca42d484a702be26044e388f70ba2441a2d4c7110e2a1d2436d85eb0b520d82301c603041226426a6cf751fad2e5631382c5184a0ca40858176965307f444d460389c626ec31885051a92180c2e789b108be139c27484d11a82077c0fe889b16521b3c19e835f0da61c3c253815f11ee441c4c04b29934e1ff43fd8d351652081c0674b299136077c164813f0292251408982d11652336c1b0825d1729352e2ea91049a9317844e685e51396174c2dc8d410c6215e42f587470d6a23dc3098339220e226c4c089451fc23f5a6a1d1030bd53506264899c9a730fec25c4d3786fa34d615f915e9a670d441a780ce9a63138c28d4c2d865e30b2697c1e309ed2ace150829f05aa0a1a047c08f156534b603e8083084133ae03f8083097d2f763968bdd19d62fe2695c3bb2172106a3a1c42909461d0a694c5c30b8a043a06fc0df0141349e29e85370a4a0ed2691c6810c99159e2b385cc9a430cdc10190d688db11742364d1f8a4e08cc29b422f845e0a1a68bc16d023206c2688c1cf0351342e30581b29a03020c680432783ba0c9a644c16d19111a8606486a09a0f07547c94d05804e43ca680c393005933fe07b81208acb10a42b24cfd85860a1a67cc49d02a533d60ec8cae99e70b1c1294cf19d0e2fe237cc4770df133b65db8e7b07be3a0a675c3dd17c9339e183815699bf05a425d4cad806601ba3f3ccad17021f9c6fa4cd7809e4092488c911126612344904cad99ae32b266cc437089d335e133825b1725334e5e58e7704c238fa668c1450351330e04d8798995b389c3f38bac994b0bcc7e04ca389962caa650c10102061732086c10d0b992c6e0fc8b1a990f321c71382651759327e26684209937131c25c497d85d20b9c4be4c8d85a216aa548c24915211f660f880cf011e1f6250dca1b0b55322623184ba990f098c1368b92990b0ce404782d705393206230840298f70afc3134c778a2a147c27381f098eb138c88a4c738c6a) (ReplayFast.packedGroup 6 0x303c7c487fc8243048c58281b502423e262398cde824708a46038123181e303485e8b20869310c42148c1f1f463052091cf89183a08a460381b5019602dc06482b302462ffc0e981db039a300460d8c0300ee03647c68c0b1f1e3e9434a83489f4b08a4603805d036a45bc3308c15086210b460f8c131f470e6408a4f8f86b242b27c6c2290d9b09846034349a15e07aa091c229180e0bfc0da80cb016e032455c83491ff2048c60081d704c2306c6058473181a3bc42508c18869308a460382ff056606d4064867b0d9a098460590ad06b20d227c4c22904ca301a7c2d17f050d3df606e80db18063d5c582422981923eb400a80b71e5e2c1405b80c91f5a087c602826718160b845828c0d04ce302c1ba822918050dde7d68c0684571c6437442299efa307458280d9019602dc0648ab90e6e3eb412b8c0d180a0054015822b045214fc2af855d0ab2099c2e68c13183e302c217881d1822305c8568ef1076a0ddc78984549efb3df45824f7f85120b727bed00904d6087c6024f7983b2049a791cfdf1809398e6668f228e3714fc1608c090576302c1648c1f00b60a8c8bd859d8e36167234fc1c500b60bfc00386651f9a1a7c004824c800f00140038e629eef0a8c15d82bd180e303c10c82ff1e0b093433c8f049eeb30541dd8c129ecb11dc7b24dfb9f2e30440758f2f1f763dd46028c1304b632e46068c0b0dd242f47a58dfb181d3dd600b8f1f182d3dce03080e9019d3dc603c82af0cc93db615382ad1816408c6044f6b87323c7a7b4c623183d089e15182a5054e0aac6048c07044e307a7b2c12717fd3d7e602826918153d767a780bb1e5d3d661ba8c0c9eaf05246064ba997523cba726c5a7183937ce12d8261180a2c146bdd057182d337e60c814f18190c3e204830e99b70ccc17e4cd384ce301265ec137181932e62a38387085e0f3a363c6c705d115561498cd68a9f15542a74c359db20f7c5f7478d986a1e32643c4c719bd31e60c1903a8ad3110c2b4475d8ba240f22b4c75d0ad200ac1ec4c5f8096047261dc05302392e3e0df8f4b0d0a1a6c09090b102c5284e2428a12971b173c1838aec97033ecc3d9800b80160f2a58fcb1f1c2238fc12e8bca963f2c7c132825f17012c7e6fa826b17252c4624d85fe83eb07d428c4b0d963e2e34588826316192e36132826d18bd2c7e63c8e4d163d2dfe6438cd296fb075c25681788f1f1e3c8da8b7a9673053c3d54b2784be09945c7483f907e2c9c59c826119d1042e0858174964f30ec1318b268f572e3465c87ab16fa2e3465c87ab16fd32e65c6826904d6097c5c84b7d84c62df20b0c0fb0cb2195432d86770cfe1a6c7d5900b02c132ae00a90b29953116c242846a865b020c040807f06520cb430885cb097d0c6e18d8cb8988f132c82a40198b0a0062622c0250042119261dc26504da336a00cc019018200947a74bcd804a0f62438c5c50b9215aa3a6c57707ca1d32433d19919511ede6228d7b030a32f23d5c26504da09ac6f940bf830a311a00cc8670aee006405f91830f561f0c1a68f0e8f57331405f47a3987632aa2c0c0b300223cba05fc7ab10e202fc2c0807d01023d5a2c0c7b70b021e8a05fc0bf017a1f0c1ab487190ce02fc01185771f5a3d623d5c87110ce02fc01185770bc21eac2918bcc8f571b3c06080bf0b4500660598019017a030405f87ab1eb3148c2f285709eaf0cc414e4f518de60fe27a1c18303d13ce6040807f1e153c3e040807f20993c2e19783288e7f1cfc814876a9df300ac01482f2956b0a7c1508ab5203d2f9e19c8be69de70cc4779827d0e713bce016817318b13bb61fd84e109713ba619185cc9dc70a2c7df4ee1896a3cf276ac0db15c932c62ec8cb105e93b4e02a90b49da317442e785969d971744023823d044208e4307904f20b20a72761c6e30e0d2f9e36b8be69d7f40ac6c84e07881a03947034eb784061462759c1bd05d53ac627884529d4f10548764d438bb2350a1d4c03f075134de71f8d6505fe3a5a5acc1d103962d624e5c34d14e2209c367832f0c6634dc4e54ea381fe0c025b3c33f1e120d741398b669c2f09f47ab4b8997120f8c70b4e0b802a40fa6fec2c7230d103e367840f0c8134d62228d34864f075c1934b8d9bfa46ec5c64dfd9bfa098412e8e0a9bfb37f41338e2e9693016402d805f16913a7602c80db054a02c274cc64121321b3a74ac5d709a63da2351c0f703721a8a747c4c3099605da667c6110539037e02180de8657123c1954c359d1e333c61a410381fe040c25d474981020b143a44e8f830e30d2618c187030230c2743c5a3088a18a2741c2c5050d0c0e2ee8249060539fe21a83d69c0338047088e7704b638fa700ce0104d2097c7134e019c02098c6fa4d858c6634cc3144c4f8a2a03bc28c4c39987206140c08c4e987330e40c38d84995732ac6094c4b9896301a739cf1f199b005c7974cb9983232e40c18ccc996b32cc0c18cc6995733240c18cb4989732ac0c18cbe986b312c0c08c349cd300a40934d8187b6119c4564ccf830a360265dcccf183a060c65d4e598b0a39626c7c187030a363a72ec047176939662be8a948f571eac0674e4d84c231b201ac03500dd35666ac8b4307c63552725c031010d387e07d81209c3703ec0b14e19866e06ba113c2270ab2094a703c43308a1380e2a985cc9bf7))) (q (q (ReplayFast.packedGroup 6 0x302c3438c1302e6307c2a381e104eb1a1c60981c917fe03d415c82bd1812303c17f855d1ad907860e48bff03c21df460b82ff0456303a0f0c687182605cc60f85471be6302c0e48bff08ee159c34f8c0f181a0d9c7f641739be6302c0e48bff038e1a1c60984770ace03d415f86ad1f66043c6008029004e01e403d8c09182a10fc1438173080d043e3438c1303922ffc2b3807703c2302c7be810f183610b437c410f821e303c1b98f6882cb053c582410f83c2302c0878c0703922ffc17f816483c30dcc60f801b0042001415f81e10ac2033a0f0c37303c2307a0b2c1651efa043c603859d003600840028425019e305c07586f482cb3df41b98c1f021e301c0e48bff037e1a1c60980f50052033416582c5181e302417f830b04ea16740b284271af50dce0878c0703922ffc39f837318163df46488d29160a0bfc5908c0e86e71cfc06686871826043c603854703922ffc0df80f5000a0ae415e8c09181e08647bb830b05fe37ec23a87411836306434e8681182e0dcc0b2473f8d0e304c0878c070a8e07245ff80f5003600840028e0301a23df43be80cf182e302c17f84370866303c6068c1b182a0d9c831873e9c07043c6038acb03922ffc0878c071a52303417f8c0f06ce42b460b4d298d0e304c217859c8efb1a1c60981c917fe03d400d8021000a03440678c17086e10cc60d877d1829043e0878ccd804e09522b5c4370a0613ba087c53f021e30742ac856a8b3b07245ff8077037e03d42b387fa8ad71a1c6098c1f085e07245ff81bf00ee016c2b3828518163df42ce8668821f0724343815d0aee043c1648250821f34a4438856b0b8e043a590c2bd16411dae05d8f4e8d5f07245ff801b0042001484c80f1181e407417f8c068d0f423c33cc435182d157633c836a850b0aec12842758d0e1abc10c8274839307241428c1f057e302c1648c0704c232f458242858ed607240828c0100ee042408385671572157460582bb180e380c6668cbd160a099460e82851e92304a142cc0700ba10bc33180d9182e0a146014ccd9c0607242ae8c0b0576301c02e810518021dac03b85671e0a198c65e8c0d160a03646664e03820a30040e4855d18160af460782b918120c2c15d8c070432159c3558ff49af7127c2038c148abb37cc6038cbd160a009c0838109157209b460e82550aba380a648c25b1af630123b5c1c9019a0414600801b004206dc0e08c03181e3d5c3b382c719222c1238ccc0b0ac303c460b41c98392303c1288c07182e37cc605822ba17a30320e4c1051802041c07a8027067a07242b086850e32111421f822b18351c660e48251180e0424083802115721c642a78c1d000a098c1328c0b1ee62c1238cc5a3039108ae60a876b061608aa2b0c029020e04240e481051802070403b856704a2301c02e86ad0162008400d8005084a033c2b08c1b182e40e40758c0b0deb09845824561957210b4609856123251ab600d8021000a034406781e18872305a0e4c105180207041288c0701ea006c0108005183e1ab406880cf182e10d421b84331826306c60a84a3039211c460c81e10dea137a115c2831811078660b8437183610cc60a84a301521a1438c816309b6078409a8c02839345cc11581c89e0b10bc2158f748d5b307c0828c0103820cf41288c0700ba041c013828318120864185827500ee159c07a86ad0d561a143318165085e10ac24f8c131eb63052141c287233e0a0a2b3c2a3004e3eb478245638ac6159a782cc070036305c778c2b5183e001421c8f6c9bf70ad423b85471e09337e60781c517fe06ec666c13318051606078800500c216045d58c1f1e5e005c6668c0719be3c7c6094cdf9eae300c1148c1b037a32f45ff84771bf533360788ba897570afc7e94b8184b6415c60247fd870e10bc1ed853f079a1bac32980370692300c3fe8c07050a2b2e6f98c0a8ffb00dc1c3842f07b614fc1e686eb0ca61ff460580db00dd1ff61ed803706923fcc601434981b201ba142cf57160a03c455c8c0704ba30346028f2d22c20a44066875684ef0ac413b425f857e168a114ccdf01d610dc03080050452307400c80cf04be0a141648210850b302c60e85a7183d097e21b80eb000a307400c824da03a08461088c06845303ac21b822918263d5c6018061000a09346058581019e407484c82bf180e303c60f81bb197a2ffc23a8dfa849b3e5c82b80eb086e08a46098061000a30441c383db049a305404180cf181a089c7ab8c0301ba301409b8bff037211d412f842f183e0b245d5425f8f660f2a126c229182630441ed82271eae300c06e807b084e303409b8bff037211d45c04229982e41fc0758ccc8423097c1318c0520b2302a091c28506d5001660b8229180e02dc0918b05000a307412f8fbb180904861318c06800b048c5828f57180608a46038ab90242302c15380dd0009048606580b701920b7485684551e222fd2002c229180e0d2460d824d0ffa01dc0028c0103a607545ff8c0f02420bfc10843498692076c5ff434983ae30040ee8c0f0452301c17f8ff9042319e4108424d885a0d2460942118452301c0918b0520ae301410880c9049a096c29f8c0d18163bc48568acb0b291ff60918b050452301c02e81b501623d2c65e8bff0ffa306c0ee81d7181e3fe460047fd82462c147ab8c030452301c090914303aa) (ReplayFast.packedGroup 6 0xf2c05680a903d119a621684f308e20f2c76184948c131794314459da0c218a22c0c6e50c9a0f2c054806e8af303e4337456f8852453a0d6c1af009606b22b3c0ff02ed15860258b608abb012c04f4425a17e0f521e6c4e5190d0dde2dc85ae86e700f406a81832296058a1b5c36b1cca388c12e8bfc86d72c9c5d1826b1bfd0196041806505922de2160c433081a1012148c083087a457213ac1d71481093e19b832f02e909362bc8970848303c4799422b8596458a113c0dd04e9086619b83808423182468541e183aa34420e2c40d2246005c5aa416587120fda090c0e30516456200cc3070bfa054a002c0050e320064582826704c20484602821f180d048e05c8fac8243001405c8019160a09841bb40678a0a078200dc4330481001e2818f32800b00140918c17000e0b2460f80051c9a006c8138c1280370064582801b000a0e3c669401b800e0b2460f82c1181201e41638c0f05460334002824f00ce30541208c11070e006a033cc1f181201e41c5801b8a7e10bc7be8019160a01641338c05181a44fc60883df0ffa0f3460c86e7027619940e28bfe800f001400c801b1609001660b8c0b000a048460e8007086a0594603806708aa049416d8019160a09746028291181a2cac18341658576157c4194067800e10d40b24007800e305c0338165824a089a063c1250b5e1152033c0c7182e001c6098019160a086460a824118220f7c6098121000e305c10c8c15048230441c38067183e10bc1088019160a01641e686e7045609341708c0f18060ae406c8164849b305c0038019160a2ae412e82db180a0a443ab42199826048460b8067183e10bc003821100322c141c5824d01b2300c1b583cd0dca1aac17082b91812086413b436b80322c141f184550a223062126c07b0242305c0338c1f056a304c2178019160a016411582e1181a0ae466f8c090cd208647e840c79fd6301a003cc13019a0934170812106d6301c60b8019160a3d6460180d9084a033406380c100b2001c0028067207210cc7788c1f183630540de807b0cca1b9c7b2917286d740643088dc91fbe0a7a126c0cd05c2089e55c8b35181908461088c070a7e089c8198c1f0a8e304c1dd8c170ed23ca421a81250841089e29f8121183a089c85082dd057a1b3c2ca422785aa04841088c07182e14fc0028067183e151c6098435179a1cca108c53f07e5048600c8b0504ca09ac7918c0680c33e44129401980320dac6054019849a084460f8227183a00640308005182e10e4090436b8422307c1138c1d0032018400280f5182d09360758c168243033c16481208423089c60e82110a7e15046098c1701d6398a108c227183a0934108425185723dfa126c24d044e30741f9838f1ebd09361268c13085e089c60e8c171f2e30441ee8387079a1b9c02f85991eae300c00380050ade09440938bff1fbe37247ce81b9181630246078f7d1ee109462cc8227049a15bc6e4825084eb0aac3324251844e307460b8f97180a0934609842f18220f741c383cd0dca1aac604821304ed093633c8227183a00640308007049a302c1318269180e3014023821f005a0e441ce8dd4849b089c60e8019000a03a412642298abe44dc1eb4227982e089c2c08c0a844f089c0758e72844f089c7be857700ce307c65e8bff1eae300c1148c1b086206e46098f2508ee005402487b3182232e41c38c07202e0f3a0b2cc0903763dc2033c25101d62c140b28c0b183a1b3405c806684a305946058c1d087200141288c0704c22e0458242518592156441941c981de10e48084173872204520b2c439157203c415f812510863032092c45109921152087c1bd22dd03d60788baa80371cdc669400780521a1c609810f1802001c212842d084e0dcc60d4007800e306c07a810f1802006c0928c0b2086305a092c251024737cc60340f582ca09446038687182607245ff856701ea05cc60f85470d3e157460740f5819a05941288c07000e306c3438c1303922ffc07a80a51efa305c60586af057e0ae40928c1f181219ec2a3812282e705941288c0703922ffc2b380f505960b146078c09038a0bfc817416584a2301c0038c1b0d0e304c0e48bff000a11d460c81651efa05cc60b8c0b019a140c35782bf057213bc60f8c090a8e0dac8f3827482cb1a1c60981c917fe11d460c80071836043c600801b004205940dc81c51806303c2b09037182d158628280b9019a3cf41a7816d0fd905961288c070b3a303c0b2855d857a2b2a0b2c55d03922ffc1288c070ac230342ce8c0f0d0e304c23a8c19021e300402d8567000a198c355824302ca302c1b3913306ae30241848ff482cb09840b2459d83922ffc1288c0705fe15860e48bff0ace03d43fd855d800e306c0878c01005201ec60a8285887a0a121b9cc15050b12d42034251999a07245ff82510576302c7be82c7181e071438d4275821e30043438c13093e12d426f8c1483c310f477041738036008400280d1019e10dc60b4007800e301c1428c0b1efa07245ff81c7004e095438d8fac800f07245ff800705fe078460740079be6302c3438c1302e6307c2a3827503922ffc0e384770ace03d43be80071f9907860f08c031be6302c3438c1302e6307c2a38275021e30040e48bff0ace03d460683672266302403c837301b20c345824373838e11dc7d941e19be6)) (q (ReplayFast.packedGroup 6 0x3942284a11894628426aac3332235353e00084e30ede307c6a6c4e322791ff6000834d1e721ff264fcbf70b86130c64f4c5789c618c428c43a180020e8488a827d18ad20de07688369a8b03c480e4d4387be391a69dc2e702221d4a69ac639066e3f1a694c11310c1348e1ef8de688fb12b423e4d1184ba35123c7c78f030e2c32685c49f02c5337e24486c099130ce404d82a098cb0ce465146ad865e0d3462a86ac945b34cc33d487197e6322477545718b9217142e58571145a21c2491c2c31571246e6328923090a246a629c4cd0845219e4708aeb14b11ede3db8866985f30bc0c28183199530be002818118a51ede3db8187030230ba669c4c308c933361468aec998331f406b8e70997b320c0c38ddc99733d7400a8fad019a3d3a64ec43108563bda648d1f3076d31ce58983568ed70e443b54c5b843e011c0914c3d80ea01ec61e432586620c92627cc4f09dd315e23184610059313e31886269893016c02f8d54988737c46f485471b8d310685680cd174530d616888a8983f18c41b185190eae145260ec341187614ea60dc41921d93066026823c81e7081c0794c17816e02e427183570c55305621f84028c7f020431f4c1388e61eca085c1d5063e042a063c0f1214210e406390329823265c4e083c71359303e05b80cb08a9303666085e898170d34604c32f0649301e0de81c71a7530166028dec8247048c7974c0589e63bea601c119035130067638db31c7d2ffe77e85a71d152ff6217881c979b189c69a8628974f2e9c0d44bab835206cc2638d0697530b6c7384ba7a33a05f25d1c0f108a92e6e355891a972b137c8108d90970318cc1a6821896f317142e4856c96cb026c59e4b618672239a59ac6790ae92c160ae8b048313057c0c48d4909e631043594b2ba3223272181c33f214a0c0a593c1d702f12c867cb8dd2963b039c7dd4b179b1e315c0c08c42960b353c1af4adb839e16724d1c07d053506260af8113031125de0af89a31fad24f656d8698911324f4444811312ed2be602a901495b719dc3d94acb9ec230ea411c82319392b1e06a8088831335340c448499fb60932159c8490d1d0abe15982af1c492ae62e28ab38b7e172c7c24aaf820e3de23efc1b70fbd1d5e0778756941f06dc691497380f23a7201dc0d5007525c62618b64811f0cdc04748e9819223a24b7c26122d91c6e2dd871a92db03c437c473f8c721cfa1bbc4c906ed25a60748ba892cb03c4851495f89863bb24abc0d31bf1254e2198db692a311c46d0494983023632429c4c910a51a1e3188686928b01d46ef417d83a605f248cc0e51d4d02be11080ae921b0d4c5ca490b866a2aca474c34f141d19261978648910f13b45d348538c723122421cf4507a2107a419c0e121d9092e070824a84eb12d413a47fb80a23e1a3efc0d51e851ece0df8e1e818b03141ec47358e6a30d41f183db17b51cd67738ecf07d22f8a38dc5c10b92109236ac2c704ad093636a81df04991b563fd87de849b257c474871b0e6a25cc126896d12be123c3d986d50bde1d1c37d89510ff61f7c0f1888708d6044489789568ff71ecc39a8973049a25b44af848f155d1f7e39a8973049a25b44af848f09f51f7622d8b168cbb078c32e47358c5e255c39a85cf1e3623a239ac8870daa2544126896d03c61cd4168865c8e6b2594126896d0902257a36ac9570e6a25cc2e787dd0fbe1b5426684c5110e25a44af87fb12921ff618289ca8ff72594126896d09021fb60af8b188967172c2e18bf709661cc239ac965049a25b42448c5b12ae25bc74a85d111d225a4384c4c51ea51b567a988e88b1318cc19785888cf718cc33d46c19fba1ea22efc2211d05152e2f18add235641048f9424d92a625144b287fb0f6609344b986350bbe126c63985ff12a21cd416885990d9e0cf41ae86d50d821c244b7858b0a9625c239ac7fb0f6609344b9863512a22c4439a89710b1625ba39ac2d10fda1c2439a85aa8fdb177c3f647fb849a17844b947ed878e2e6a3d9c58712a51df62f08c728ed307f4265849b1b9d1d062649054849b23a412684e312d2259422f85d70c6213442c285eb0e8e1c3c253896f12ae174426491071e3625240af8886849b18c4126473f89963ada176c5d10c25093639f824d05da126c4b942ed928a09342ec847f12a6316c4b2895f15f2116c3a386c512ae25bc3a08adb11d217444a891071e362524443833f05da0604429424d8e7e1464126820912a11d064b7821711d1093639f851903be1d0441386290c1225cc2dc824d128a415447483311a860cfc4a447418e7e145428c8c4f0fba1f7c3ab87410c8225ca3a0c7df0fba1cfc62785190a2a1d5c31285d3104a1d041268ac68eaf10e411547418e7e2c7428c473f8992255a38dc45b12c9062608981888e33147c7cb81528e0f13141fe83af08411be621c84548a5714ac14346f5820e0bca378c2a105360cc474146cd80a60eda357cef9217d0c2e712830b1c6119ee33d86288d571aac357848112191abe355890a8d5b0d3433d8bf684df0b9c8e186a504dd1aae246848712311a7e0dc81e88d3b15646dd46878bca139c2cf86248cf718cc1bf837d1a6a189a0bdc17502f6075c25c41658856059233cd0bf1e9d1256163909a8797009c015827f115e0eda056c423098a101c20e40a9892a1c1c37886e30d32) (ReplayFast.packedGroup 6 0x2544408113123d02561268063012a02642ec85850316241c2f587470e8a1ad435f86450c622f620c5c063122d025604a8063049a17642c285eb0e8e1ad43a286bf0c8a241a04ac063049a007404a409980c624d204ac93111022dbc48f406393b202542ec8585049a0b9c4fd832b0ea60264031818b1091018e2ec85eb0e8a1afc3a386b5067e018a0c5c3311eed02662ec8585065617ac3a886db0e8e1a341268cb104620b9c3a989d913f6123c0898a551f062b2419e833f059a275419882a1010a02640c5815d233e31642e483af0a7527ee12682e7012a17642c2875311c2044c52c49ef8986315a4ecc09510a317642c285eb0e8e1ad4428824c8e9f413c150448f812a17642c285eb0e8e09343a78cb104621bec46e88c3091e27ec4654851917234c4514474f812a0cac2ec85850bd61d1c35a824d0e9e1c9c4708d3114aa291c0f1848909f50cae04a88ab0bb2093417385851fd21d4a04ac5d90b0a27bc2f587470ea21ad436d8095170e093204ac0950672392c51c409593de28a451c8a350bb216142f587470d6a3c8c3a886db0e9e1c9c37d86c50672123c1268cb104622d9c19589fb13b2299c428809493f7116c5e18f6293df17642c289f71c3227ec0fe89ef16d644ba725c5d1188d386619c85d90b0a12242f489ef01361f744f9432b891e11741958bc397860e94290853a9a77413c5c9466b806219aa5b4c6311d6d290e2e28e83063a189a513c33f1fb125865b48a26915b22ec46083c71159256e82790cb054125664b089590912256a505ca4314152c562718b1496d734ec12646458b0a2dac031c5d905ea191412d8062906f322441b8d8c965f0a7c59782a09c031d846808cc29abb034c6ae4c238ede308a0fbc4c303ed07d631881f49b0f034c72543cb80460f2a61ec4891d2922be5c788ae8ef317143bc4b8f8a4a3dba491c07718790c7618e8922962318d458841c181f62e3a0b0c1c102c12436064890c9abb00f46c344d78386135a2a5c58b0a950f2e00a83ca96732ce4700400d80f60032488c91b122131567878e4c8e73315439c4b6b867e23e245ec8bd091e2daa59ac5c3166935560ea84bc8ef3172c3bc8dbe9a43115420e4adb95b60d8a27bc34d1de10e8610184cb1a4203fc70c4095898e46e46aa81df012a13dc26883a09847138c3438631162a168461142e385260b8a5bcc15916f23de2654c5e5183d267e319834d0c11007e00f848f0912267a4b0c48f12c1258e6ae838092bb258c654895c9afb10dc21c8c729897175c2ec89ae96f3056c07e815894d7172c2e2918716f115c62df8570817f312c61880bf1af91fe653587f889cb131444341f783ee13927b2cf6505313dfe2f3837097f7038414e477989c6042c1b14649865e18e42f2834d0c9231dc5fb862703ae2fea3a6c74d0ef22f8a7becbc507ca3a925b6c0e516d93dde2e887409d6f3adc0b484e30b393dd665283b49487122c2488a42984303246104f7186720bb27b7c3af0a69082e36b820b066a0e027b6c04d00a206ca7b4c52323560e445f04b53899618e47b74a5386fe03b416e4a4581724272272c4e50a350ec624783b08aff15fc522848914a515fe24784850afe29b2529c57f14a529162bf8a44917b2d4c45e4f6596da0a7258ec157163a0552106c0bb019608327afc4c30c253d7600980a0835b06b40508e1897bf0e445ef4c198532306414e4bab802602545d54f59886a19e27abc1dd019d353e103822a983f130c6a744e18c62307a1ffc4e10972257c23d83ff16a92f9e2228be69e871684796c59f019d3c8e08887c70499284e22e8c271fad282e5098a0a9e23132428f4f0d813613340d74f058c72080c10c4ef789922fd2779cb6d01c20e020fac4e903e91b0624486c09de33a1c3134eed8bca1ab260fcc1f0c4906ae2f281ab0b9907fe000862683df07fc0f78f3d000205bc7854ee18c660db45e647bb8f7634ca767c4e90b4618aa75bcd071f2613a41b14c518c5231443134ea79f2638623ecc4e709d20d3c3ec4b8785ea1f1c1188111170d3a762f08c1f0c812e1e8978b871911363619c8d8c83c308442ce81e10c513a6677c8678966b171c2e58b349ccb308c0f880cf01ca435a6efc305139528261a6863317ee28243134bfb8dde05dc1788bfa993f1cfc31f84e91bbd31de2718c9e8c7f132c63b4001800218fa516c00114591ab600086ac983f000460f47fb80021fea5e6c0011799272e00089ca8eaf00043ab467b800219ea148c00105210f2e00083ca9847000461141ab800206aa731c0011f7103d600080f4845700041154be780022f9a726c0011de5388e000910c9b0b00046c24e1f80023a623a4c0010e911ce600087388daf000436b4d33800234ca6d8c0011b612c6e0008b1a9a0300046804c69800231a23ecc0010fb10bbe00082ee98b3000462c48af800222ba701c001203d37fe00091448ecf00043b34dfb800243d20f8c00103e137e600090369be7000484b4df1800242626efc0012071033e00080ce805b00040164dd580023c3269ec1e31a79374e1998ca28d83134c3604c77800218c463b4c8189c636fc64084bc9b6f044c6b34da1a21235326c7d0c509790d7662e840284e70d7413982cd0fc5208e00085e50d0e36120c4c18910450b0e1438e830586189a6c6c09b053d35ee19a83829adb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c41785a901da0a72666c59719993ee601880d31f713efe1c48fb98ade3ede61b80869eaf10dc7ab4fb580f2427a5b7cb6f1cad350e25184d691d7350c4754e4d8bce39340c54fb1a1fa44027d5c3370ba218cc78b479d8c6a1e72302c5e30c0918062f1860095bb148c2c585e317c21cdc06682c91e9e2b7274cc3050d5938167d1825e9bc316146584b99881e28725c4cb891c39231611a8c54917b08d4119802c8deb22f4462422384461bd254ecde1153a2fa41318b98953b09b454e4de19d122ecc1328e288ccb017c03d84270cc934fe308829f05420ae41864b738d3a1252041c07d0106107a542ca85049226f25b8cb7107ba0fac5b94b859e8a39fc7cd841a96873a647a749a9822626a25a0c04d0e963caa59fc55722b50c7e18f9140801719cc3718477085a002c10d481f90260892205c40b0c25022e5a1808b103e096c74984751681207e5c28475167d022e045826704c2207a688c1cf03a2209a5a1ce0508ea34fc6888b42998714141a38cc28a3719e47ac851a91fb0b4447e44958d9e12543204b719bc20f945b84fa593b238141ed8bb09f4703348094fa1873e2d527c8c24910fd3e3e6e483f3053531660098c589f1b0e7c2004d9581d63652212c7b90e6a17d42124f89857a1b3a7c3c3e3176d38167498e049b1718bc2f08d8b1c113e0e36a8dbb0d9d3df621c8c389b17032c2748c38998f42148ad862497a303c45e84cb788721902333c4450ccd30fe71a842d1c7918062c586008a37110428d4b2f9eba2cba61cccc70c8130be6178d8b185e30fc65b431b98720c6c1ed87a29edf347c0168235115d3d7629382330a752fee5fd8f649e8f131459b4f2d8b9e18bc78d4f2385921b3a030c253102601826b1c8e70226297a6a1c9210226220a69cc0fb06e52d1e5a3844c85d3057c1744cc999922cca692c3b30e99025e19b81fb012d25867a2884308410ec61d8896099d716fc78d4c6b802200941db8d2c92bf1324675895f019d268e04089a2984b05340a3912e87ff170c1ff4b3b89d634e229ccb3b1f250a46148853897cf18cc19b834d18d630945fb8be70c4d327e22084430c552e065c08d431a492e060df81c31ac52096275859f10492b0639f87fa8fb303ac5e840978236025a1d0c3a105aa327a39fc02b15810e8610191950e7e3c144f78b810fb106b60d683a11f253a1e11082c2991f31b42a38c8e8b5b22042d6891e948700a40bb422d845a290a0fbc63903ed07be22281ee841702cc1054bab86722eaa64fd195193d305e3188c1686e706dc1b9448989122d5264dc5a31d0e10fc22285c319352dd65ba8b129e2b1b5c14c4f0f831628e21e6d19509960ffc1e6421983f6086277ccef9073d3a9e03f80830979275619b8e668c33124430c4851819e081c0a9480f8c621894866880e8a3f275428f47e981163a4c5c243a19eba0e820d6c20309960cdc0d647539942307239ec49d0ea517a62ca85368743080c26583a11d4d062e4ce8851031617445a98f7f145216142ec85e90e8e09341738f0f0a76148439e87e908ba28c2787ca29074a1fa42c285d90bd21d1c37d8f63042a28aa3f4c91710a217442638f53031516b608985ad0fd217a2428c8511339309e0898c271a613c0e10483809d9f13a40674ec98c220a82763c1d7019d330e26184ba896f42b425b8cc29d6f204c7c84e9f99fa0ae41414ddb8292376a396ca1d0e5a42e43dc8a1c9d2b10e421b862a86df09d41b74e9381163b245cc490985a22422726c3af16610b8e02682e29c9745fc1614e498c660d3c3014e198986138c31885a9029a1452709c12702a5231646f88c5090223326a0c35102e92d9631980c901960d447674a57899a2d92524ca49149e350452b4cc78b06168a65accc7143930e661c8cb5000902561298cf3012908fe78a823f0c4d38261ab8ef09b4f05e40ea81d70c51321e2768c869a472ddc6918de2879b0f340674d718c22108c2108c0f01d6398a106c20d15c52d1e5a384209a87071c6d34d219f0a0a6a060c07d010602cc0608d209747406c5d14cc78b1a212217fcd5f1d260bfc71c4c81886e1142623c0bf16452f7612e8e568f73320462383ed07ce2f6a396cbdd0e5a3a7c3dc478f8f1e20fa659c7a316460f7c61c8005198e060c6594cc99a060f7c6864cc7998e0f7c6644c81988e3b741f48bf298b300a41db4c578c063cb43134c479db22fbc1f58efa92c7110c58947b79a66258a05fc7b704ba02fa4fdcd6b13f62d325cbc8071439150e5cc83db172d15062a085430a8a3ab22a0ce350a8239025ffcfe31f5e0e025c5cf03238a2e2c1308e0897870ecc39a4b9d8766201a5c3c41d099d2de606a8fa096df2e741f18e4e96cf2d9c5cf4a35946a2e725b5c36d16f12d9e72483df1ca12b2685f8f470cf128d66a18e4e90e303640f5474d8e9a21c24fdc3df1ae11ee639687b893b311fc1f483e321a6099c70949d5886e14624d8c0f1218521267be8eba900f3a948e98bc48ea72ffc77d4751a10a456c32047458986320235fc58b100d19160af8da28bd73ab472085451d8d123e26382ec891300a40ba432b82da00b2031c0630316226c12689a7153e26c20c5c063094a018c4d88063138612242c285d70bd2267447b833901361f744d340998ba20ce462340958592189a031c24d05ce16142ec80630ea6) (ReplayFast.packedGroup 6 0x38ea397c17f07a238d41f189570c9a195c6c3469f8d3e36f40ac8b930062034c01d817f09e2422c3ef469f8a7238cc0bf803b031e364c39781bf1c7214242888e3d1c76304c33a86811c36127c2518f211c6d056629c8e33015e0514095813d02b114e629c80d301aa2c945c94539807614e471d88171a8e00f40bf84f11c7214446de908b0d3d205e40b853992a6351c29c8af916bb364c01d84f107d2255c328869b0fbe04a46de4af982562e4a29cc53912a700ec01e817f09e2021c32d869b0d3e07f46de4911815e1142421c95701a63fea40bc12f1c751d0e07e8c5e8c0b0a8c06740c5888a033a01dc0c5007605046de403b8c0a03140a28b9301b200ec71980370eaa38e478f8e3510160e1c03783ab8c9a1b841d546059c7203140578145172603644218d93102e181432586dd1e6611544a98e3d086a38dc3a18e348c0b00ec71980c5028a2e4c01b860500dd205e01d8e33018a05145c9803702fe205a421c03b1c6603140a28b93006e05fc0ca881798c2021c32c864f12ae181601d80af10163c9c71c403b8076031671d8f3706e100ee01d8e350c0a38e42048e37071610546308413025e351c0a28b93093a03140298ad9102e38f423b8a1507ca38fc2fb8613023a05fc0cb8fb91b25205e71c80af1e6518162268e3883832e4c20a8c61081238dc62783e51c7e109c1c581c120e60f3a0e0cb9301a600c402986e50cae021c0bf8183102e364a062cc5901fa351c01d8e3500a62b640628e3b093a05142f08ca10a5a14c458f40c5815e11d450a83e31a2d00ee0298ad9201e00ec61d8f9b0a4632842f1837116b900ee0298391076a13343d3811900a6403c1c883b5015e00b401d8f2f010603143f38e3b015e0b7406683d30c0a2442062c391015e2be48648b7f05ba033415f80c48077014c8078391076a020c0bf88431b2642040a2812f028238f45c08b931a8e36f406c81c100762be47cd849d0bc63da201dc65b01b2016403b80af1bea0f2c01d826702e631847138e41082a448416e8c9d054602c2421c053201e01fc07f8e23183a014c1c883b5099a06544214159a192056224bcec3092d345e7978b92997f0f8c627cebf12ad2f0e23a8a14965b0f4471a4b25827a36f22cdc59b1c812b066268ac0961314cc3f34b07941e364a582c107024d2b1659f8e3e92df03ec0958d46915f060c24f85671b251cbe0948d46815f02bc71c47078272351a2efc5331da502be0688ad901e2039407780eb1c4e31846de8b9300ea00c402c85df1c821c1c133806f1bea22bc52b896f016a2b1471a880b0e5e14cc05786571c4a2f0c1528e37084e198a562c5df1c8203c471380eb17262cfc4b74ab98aae168a52bc3e907da0f8c7198e3f02e638d2457c1bd037638f43118e308bbf03ac5c980e518c200c406885df115e202c383806e915f22bc71d8a571c7a177c71980f11c4e039463080bb016e3d3c2b58f45070a127c71b842b07f21bdc32f90da94af03bc6de81bd01ca31840758b93086203c471382ab0bbe38cc02c90d8915f03ac0728c6101de36f42ef8e33172600c41f483490e0f193432b80eb17260394630803101a202222f8c3211c49177e1e88e35085e03c471382ab01d62e4c02c80e518c201d406885df0cc6195c39745df81de36f40db81b91b2614e689a8d46896f0de466e439f8c5e1784320909b0c4d0dae56286128657173c58342739f323414232422f8ba23c5a0fcc33f04e507b62fe8e84836332242ef87e28357178c2ff416d86d638143d5416b997e0974592415789064352061cdff0002313a048c2ef1571020e2e88f1b010644bc19c8f0d01fe2c140488d8d0fc608d41198e0118822c1404887e31b1a3e8c19c80831e1a01fc7f78235225e03fc1198e011a8a030c71188bd075e260404d870701ea3d6c2ba8b8f18ca1652048c0c3010644bc19c8f0d01fe01fc04d85d1012222f41d7870713020e7c1918b0922810246041912f06723c3407f807f160a32240ab80911c4614ec1d7802d04fa05aa0abcc8905720ce40418f0d01862c142e8816f096e3e12061c083225e0ce478680ff00fe17442e185c50b82213c0ab88af0be2030a0b5cfef1f25055e041912f06723c3407f807f117a2e3c2f885c1109e17142e185d1018706ac2ca4083960a026c266833903da055c06187610f32020c1d781f9036220dc11988bd02d605b41958b2d019a3fb43f141f982ae1d841d784cd0106046429c41579e5a07e40fe822f02ae1334590422f83fa13343d38b0501360ce409f81b1106e22f452b816b15c63104066822f0fc5055e0fc8d1703fa13343d3809b06723dbc08c81b1020a12740ab4d17960a07f426687a703f220dc52bc09b099a0ce429988bd1a2e295a0fcc1f903fa026c26683af168d36e60318a03139a0cfc4f14539960a22f441b432b8a721c1c1954b05899a1ace2e88f5284e72c140888fd70d661ad47e586d304e641f2582c4cd01360ce489781b103be2c125e1c409076520ce06c906c826718d428a84c90a3a1c8c59f84cb104e3cdc0a483690c2204ca3afcbc3143904ce79b81331b721c8c34e8f370ebe20cc1d9853305423f140458b891d2623f47c38b8a9f8b022c50a4db98e6a28124d4c5591b7122764d4889c8117022c5c54fc189c6132431885bd0c1e16e425d8d4d0c520754165895f18d2)) (q (ReplayFast.packedGroup 6 0x2e4c28780db1c72389c219840d1e8a0b8c71a83e3030605fc75880fc830711c40188cdd12323c3c7198467092e2542052c08518c202940acc40d1c71029605280170c3502966e08e33087a00c466e80a91b2603e40428c611c7602bc04f817f20d219b433f81591b7a101424f8163014a06fc3378d4702622e4a0acc03119ba38ec0548d9301f241a43388e39033e076c0ac412f81f206043ff9050815338e40428c61015e10cc20680a902fe35ba054c0af010a318420684331ade0214630812f1c7a10342198e3b032236f420184f3006233741c28393073238cc71a846707b611c4054412f896a0b02042ce3b006233740578085007210bc6de80d5030e04bc71c8e3d0306364c25a81d71e42398c71984670616351c35184f104e90c2e25a8d73061605f419990d71489060e2178dbd025e38f40188cdd030e38e471d80f9036e05640ed819f0ce241a40c18e330d2e3c843408d0a833f1a640cf442f9c7618f45c98f451c6a0f8c4ab8555085e364a2aac63d07ea155471e84b50cb73cfc71c463d8c7a0e6478f8e388c7b18f40cace33032a38e231ece351c7604c46a3803119ba157471c856b9e6a38f22b3c1311a8d15766d58f4d12a104be1fa85550062337471d80d5037a061c2798e3903d2065434c8e330dce04ba2aacb9301a6143e71b850f1c71145e0188cdd039a074c5838dbc8a1f2e4c057801b1c7600c466e80331c660fa4037864b0dc604be4a8812e89af00c466e8033086610d471b8e3507c611c424ccebf00dd11ce20481c0885f193432b842e88a71444229442f806233740c28d8686172bbc66d817c822f00c466e81870072351c07b81b9052e0c2c338811706f20bac32a84f109021b7458c84df20b638d21adcd4700620f440aa8e351ad230b2185c03119ba19641bc429780623374113c7030ec619d20d2c3f5081210340d28e3318c2196432d865700ea035433b869b052e364c7b58226852f00c466e847f01f21f7c1b98beb0f661c1a113c22703ae12d42b542958e06351a113ce3500be00c466e80af1c7a30fc0de804b0cc633fc1518d4703a6398a0e0c4331221060e0188cdd030203e471d818320d22e4c0ca8e32834b00c466e840d06f231820cfc0af1cc610cc0188cdd0d0641440cf8e271c060af4185419f8062337407c81b70d06058c24f80af1cc6067c72081a51eb638d20d2c1b700ee017c2178226833f0afc1658e27025638c20cac393009220f20c1c03119ba38e406c8d750af238f471990811e4238d424f83e3141d05660ef803108fe0552097cf6b1c6904ae06e9030825303dc28b40fd8062337407c842d08e2135c24f8f211c6603ee4a88a0720d1028607b821a809711c423b87071c7500d60a58b92806338e40188e35086a3d3c01a87548077142471c4037806e0d22018c0350076318401887431a8d00c60188e3b009638cc1ed8bc2807700c471d804b1c660f6c05080fb0076012c04284c901fa108207dc0311c76012c71983db006a02bc2ae8c61025e38dc07d8d4702562e4c6ae8957197e192c23886dd025238f426f8dbd03b622ba07dc12f1c6e109c07d412f815e00d42ae8c611c720ef40188e3b007613c407e8d4708ea03ec61f85091b7a04bc7518d92825f24f43ef40fd806238ec0258e3307b600d40958b9312ae192c37189511c7a35cc5ae40fb806a00c471d804b1c660f6c01d84f108ea42543748f4b0e161ecc24c8d931e1e03fc1a040a19786351a025ce39008238d40188e3b1f2e2e4c1f180311c723e5c5c98035123231840208e3500a638ec4ab864b0ce6047407e80ff1a8e364c23a87b280830f4471c40318076010402580311c660e4459484c912c100c6050803b028a2e4c0258c610062034c2788e390a22140c6de8e3d037a03ec71b8429071204bc6c9815910e2060c37b865f158d060e1ac8e37006a0fe424f856703aa38c41ad86a11c4d056601886970cae2b1a097c1831f7d03ee7a28040814338e401d8035028a2e4c0258c61006201042788ad90a22142c281850f1b7a38f40de87d1220e060c6c98f451e3e03fc1cd817a809702bc01d8035028a2e4c56c8bd7009637d471c834b052a099c713404b807602bc01a8bd715b20a5c1a58e38808338e471a803b006a051428885031b7a38f40208e33025e126c6a3847703822b2a020c03b0a2236f42818e3d028a2e4c06c8e3507be00dc037864b001604bc6a340359c7200d4719815918c2067c6de81951b2606dc0d2803b02fe13c456c8041172600dc06c81e90d32193c03783e9102d01060ac8c61032a364c0d2817f007602bc0a28e3b008210d40958d4708a203ec2788ad9081a38dc7958e3d094611cc21484d68083051471d80351c66056463081951b26069401d84cb15b238d41ed8041081a38dc7958e3d097a11c45084041806a38cc1c381451c76017c0ac8c61033e36f40ca8d93036e01dc0d2804b02fe00ec0578ad90142155414991691e5637d47128e3d0082084c4a886e512de18f22aac4f1015e389c06e81e90d321b9c4a88c811c7900d60ac8c61033e36f40ca8d93036e06940bf803b1c720f4401a85399f2e2e4a01ace3509e22b6406c81e90d321a6c32785391bea00d41f188168a73335c20a8ad90aaa0a3c5a08e271c4a30fc4b941599c721a7c6c9819702b22e4c29c8e3300762b6439788178696) (ReplayFast.packedGroup 6 0x10e07c8181094641a43de8948801b02bc0068043172601fc7398e3480ff012c001404380d2002c7198ad900860fac4058e3f086a0f5c2ab855b1c8219e415b82b11c620c747124043801601a415180311c66000c0ef80af00fe38d421a8f1f004a033c021815080ff029c15180351c6e10a440e853f219a166a021c0351c6e074c6da8516801b029c0188cdd001638cc01f80351c6e010c6a3800d172601fc71a880b093101fe15180af086a3c7c1eb8a15004a0fac8558e3f1c62155c15b8e40801b010c6a380851c4e0a8c0058e330062337400680f91b2601fc0e987331c6a28541ed80fc801b010c6a380851c4e41646fa80ab014e002c7198003037a00d471b803119ba02bc0528e25055e0ac41098e311c820034829896d0d3601fc03e84f1186207a2052c0431a8e021471382a3001638cc001803119ba02040528e41056e38c40ec87331c6a02a407d80fd827238ea054c03119ba05fc0c38ee318c1029601a8e37000610a40188cdd01ea25b40e984f11b2606046a14085815e0aa415282ab1c623894720808120a5010e0188cdd0e06010c5c982970109010e7a586510cee1a6405382a3006233740058e33007e000c0de80af00d201bc405843508aa13c405281ea8017000c0de803119ba010c0058d4701fa1c0c33b8699020a0a8c05380a8820b000c0058d4701fa00c466e80f7006a38dc21481bd00f63ecc36180d91c4e432c5c940fd88ee2cb2005c00b008600d471b8003085206f403d8ad91f2e2e4c02c80d901fa364c03f81d302aa38fc0ac8e3b07a2041471a849f07162bbc0be815b1066199427884d30dce0f3c29f85950bee4114226415b80fe02bc15180cf0872390415b82b10be238c20acc0d900b200d471b8003085206f403d80af09e6135c3028832820b0f4471a8f9701fa364c0ef8105006a38dc7cb8b9301b201640018429037a01ec33186f309bd041608281d300fe00c405782a3019e10e472082ab056e0ac47138e311c4a42b41909167066e04845d3415587ca2cb207ecb9301b200c466e8059008600d471b8003085206f403d84a312921a1433f80b10d2a0a8c054c1e7014b0d6416790ad1c4d002e02180a51c7602a46c9807f0016074c07e811782722e4a07ec0351c6e000c21481bd00623374057805900660364037864b0ca21b8c36e810f0d360a8c0f480cf086a38d41c58d9109a60fe2005c003006233746a380fd172600cc06c806f0c96002c59640fd8152077c01a8e37022e318420a835b142902a60528e3b000600d471b803119ba03e42518a0f12922e4c34186770272351c10d8b2c814b010c00181bd00623374279853900660d247e78780808700c466e817f030e246463040039c7a010c01a8e370006109c71a8e390012076c7348f1e801300c40ef8154800738e40018e41008638ec0048a57172602947cb8e32814b000c72080431c7600241ed83e7158a38d2004c0031c82002471881bb008638ec71e80351c6e01ec0188cdd015e03f45c9803301b20d24052864d05520abc32b8e27000202a40eb8c611b260a2c71c81810af2335c71940fd800639040048e31008638f40ef8031015e056c0b180fd055e05640004163808638f402f8e351c7600c466e90811c66119c40d415b9c7a010c0ef803101aa037471c8c611c4e01f407a815983b6055207ec0091c6206ec01a8e3700f602bc33186570152419463040a9806212da052c05901f9000e0548c610062337406a80031c66002471882b7037638f401a8e3700f6420471a805f014903f67cf83488153000c7198e3d015e2b6471c843719ae246420a83391e56113a001c0091c620adc0dd80431c7600d471b807b006233742338037172602a40018507010902a601a8e3700f6010c71d80091c6206ec15b8037172600c466e904f18c20354052c7630cc500de02c83e901b23e7c01b40098086077c018815b006233740218e3b001238cc2338e3d015e029472082451be6318403f850701f2364a052c03119ba0024719803f1c7a07740578e39086e37fc71281df056202946f8807f00fa364c0d4878d18c21d6c8eb40a5806a38dc7128e331c4e415c6fa91390d621bdc0b240099c7214e471c80431c7600241f18b2c801303640188cdd006638f471c83490c9a195c00490e318c1002632686430c961aa432780d900623374019805903ba02bc21b8dff1c4a0cf403e89191be63d5c6f8817f1c820a8c71382771f6a09e489c8009036e3e02042d04f18c1010e0218e3c80cf035406c8d3b18c1010e0578e39086e11542818e38806b3d140338c61006a36f40188cdd030e38e40428e33007e010c0e081a51726202c421406782b2070471c4035808602bc01a8c611c7210cc2068452806b0214021814b006a3d1440540358062010c0428cdd006a364c0c2814b172638cc01f8842806b01d4021803119ba04d46a380f700ce38f40e38e391b620a8c7a28e35187e11dc7d980d3006902162398e388087021463080fd0086029488f8e32814b06440bf8183073210ec0548d93014a38f40e1803119ba03e40428c611c7641a4336867f02c6127c0ac84008323021463080fd008602bc0c84183810a318407e8043015e060c0c8c159013d060e0528e3d1c7638d407e803119ba02a46c980f902fe03ec0ca40fd814a38f40548d93010a318471d83f5015e))) (q (q (ReplayFast.packedGroup 6 0xd8c31582bf01e202a20cac5a902d202ac3dd89ef0ede0d3c19b863109c60d4473280f1035d02ae0b484e318ee18c426180cd0176032c0ca85a90866112474a84390156363a0cac631104a032c05d80cd02d2138c63b84c30406363c219843f0522145431585c319860da41b6802719e6052c68287e682d3138c63b876f0c62130c19a82ed033e05a40d081a5097206540658433087e05d42d4862b004e004c125836d19fa0fc414d41a38b0a2a620cac1690ede06940d14169833e18c419a84e318ee1dbc1d0847b02d206541a781ab1cca1b5c0d7c1471a6906b66f48de507be2dea0d5c4c307fe35f20d2cc7709863f047a941a38986138c3188c77033e068425c8335080600a40ba8347016e07dc41187b68343170c2318d410c51067e19a84e30c62130c6df84bd16ea11847898c14832b18c47828e950dad064e3048c9b0c5506462208962830f18cc8d3418395ba37320c0c58b035505f6264910682f737247ce829882cb19047be813282c718d42f081630b3a3bdc28c41638a122b6a0adc4892189056651183c714f105563148aaf0b9903f607e8f992171045e44e8946820b175c60640fda1723ca41ce853a81f7149429d40db8a82300206bc87d125e078c48140af860e1f9a055cc73035a02a62e183cc814f035406b8dd0814b1744041801d16a6018a04fc24900050276291853520e2152a047c08f126a250c4d289af153e121450f88970f52044419c809b0fba44bc0fe89be811f018c2ec8935066a282c04784cd013607ec0d985ed02221d1c50b86fb12b9023e5058867049901fe2378dcd0a960154803404b860a000a01dc4c91e1d002e005804b099a00ec24f842100fe13b425a81a905b6018c48483072126023a03fc4cd084600ec00582db009634b424f807f097606bc2e1860b0c5218948298063060e2424047ce6d18e2372c6a88d391b3901fe40c84cd08420ff4211800b009634b401d817f02d2033c151807f00822d1a03fc2db0bca0f640318307024e24247368c711aa2372c73a8e6f189201d406a803d037210b47e1400b80961334696803b0672020c04d89811e5a3c341fe816f02d212d455a80cf1eda08f4110821f0fc60afc15e862d0bca0f642c78e5900c60c1c71f800b1529012e2668d2d0076077c02585c3010a0274047807e813b133469685bd0c5e068c58d84210962160a042c04103e101fe01d807e8097077c01d84cd009617842f280631532021404e8abf032636fc03f409d8bc2077c318807e810b178418385e50b72020c78d8981106e163c72c861507760e3c600404b899a34b464380cf00760104025862f010a023e0318083152d021601d81df00ff24ec48385851236354c2f7404b8076321c2668d2d00960ccc0d0859d1e6a108a025c0cf045e399c2e7804b0c06163c72c8b8c8097173c6ff82bd060e1f8c5708063121101062718d4d05960d8a01dc1fb0c661334696803b00823c6459d89d5066e1ebc7d5804b07021eec3ec828d00cf165c55b8ad704ce2b9a025c4cd1a5a0cdc3198abf17a218cc16e8d3318f5010e12b85e5230d01063198d8d191226043b0808f1e3a0ae46438e6280773eac19b8633099a08e404d89811e3a33ac55f83fb190e2f9c36b8e87053900d66028efe806300ec005cdb30bd5000e0058e3900860104719803b1726000c6de80af07d2404471d400b9c72002c0218f4f002e00c466e803b1726000c6de8ad9006a32b44ab80db18c2389c1bd9077177d00d601a8e37008238cc1c4803119ba00ec5c980330755010e00584351c710106020800a807738e40018dbd02963e5c0018dbd0ace38ec71980351c6e0e240188cdd08ce00fc1d6803119ba000c6de86df0ce636ac2b5400b800636f40058131000636f40058e35172600ec1f181351c7500ee0188cdd1c72010c01d80351c6e38d40018dbd15b2313c6c88c610dd6194c65680db06f6389a021ce390076000c6de800b006a38dc71a838b006233740988b93026a00cc71d8cbf07c631842c089190dc20ea4719403b800636f40058e350086012c71d84711c7a00ec71c8f3f1e6e1bd40018dbd039a00d40188cdd015e32bc09391350026364c8788185013e318201dce35009638ec2388e3d000600ec6de404b800636f409a800a8087000c6de800b026a38d40018dbd0016073401a8caf226a010c26384be808738ec2388e3d0006196c6de400d864233f2005c03119ba351c07b80351c6e38d41c584271c72002c71e821b0cea1bcc1fb400b80063cd46de40098a123362001ce390012003400181bd006a38dc0188cdd013a002c63080d506f20bac32c865509a619dc087870300b2045c6a3400b801200340058003037a00d471b803119ba012c71a80670cca01fc33b804280970214025800880ff00340188cdd001638cc01f8003037a00d471b80670cca1b9c327807e813b021400480351c6e002c7198389006233740018429014a31840258e351ea2027203fc06f1b2201fc5c9404b806a02bc56c804a814b0e241bc8c3707f1012e78f839b002e00a421a9157082e1284305819b0095027600680351c6e000c21481bd00f6017c0338662810b00d471b800b1c660e24001803119ba364c25189490d121bdc2b7404b82f6441c04e4043901604e40258294801338ec0058e33006a38dc0188cdd0006010c6c991350011) (ReplayFast.packedGroup 6 0x24ea062c1d1018909166e483f3053108ae05c900084430edc02782a084370b647cd87b884273b9c77e85471cad082e2418f8a84072d9c2a183e907c6391200dc01b11b5080604f81fd8daa0fcc1be41f78ece2f320f8c1f1090a122c50641f1948e124450a41ef9fae277a0f4c55703cf41fc32041e1857e3e220eccfad1f5e180a0e9c5731789073e12d8b82839b3f544ef41cb86722f3a0e1c2e71f7a1f1a057c0af1b9907062658f70835b2dc40d641b796561f1a0d7c5bd166904ae0dd812a8123020404841ab872a0eda0d2c38f1f1d057e065815e828318e40a0400981de00220d0c4c51675067e19c9180832b075418f418f80ea2de20b4c20303dd057e0668d7c828302dc1054103822611740af8977088e1b1a057c58b15ba2e3c03f40ab95222712054c3051ecd029e31b83050c01022616d8e84810b1bbc774406584c22fe2020c62f1ccd00f667b85fd1a3100c65d685fd1775006e0898a54801702a4031804100362c542d084e30c621824343876f001636fc0ea803c8017019405480410016006c58a84e30c62182434385e50ede130c2de80850062441c7898b611a9e16a42ce81d5097a10343c640318082006c58a85a109c618c430486870ede130c0188887007b31a401e40318b7a00c4054804109c618c400d8609162a1a1c2f2876f09860cec6a785a90b3a102c6aa40858b7a010401887790016019400d8b150b42138c318860919521794054876f0986053470c814f0a3631a444381d5097a1034187840b0676288c6598b608083002c03284e30c62006c3048ca9162a168434385e501521dbc261874503aa033c2ce8b5b1ef2010428881a080831dbc00d8687162a138c3188609007b353c2d440318016006c27186870bca02a43b78819010a46e401885cb16d236fa018c00b003617943b78687010a46e461180a909c600c401e840d03c100f6018801b1846002c58a85a109c618c430486870bca1dbc3a28fa103aa183c73240318036138c3b784c3097a002c2f28687010a46e4054881916d1002e26184e3003618c43048ca90bca02a40a085a9001612f425c81d50b7a167418b834a8017006c65481410b52130c3b780a909c618c40818065162a168434385e51c0e0c3c01885bd0b963e842258c6909ca102c0058341023a0cec00a82e10de100c600d8b150b42138c31886090bca02a43b78dbf03aa16746348c75031d006e00d803109c616a40578c38803700f401885a9015e022401885a9098602ac05484e3014e01042e184b91b7e44d42ca801a80831dbc01885a9098602ac05780a909c618c43148041019e03ac1ab8b5b024e2d42053c0310b5202bc2e0816880370c1c0a880eb0036018c29a8a96811303242d1403d89c618c40548d4d0b86130c25c8641006216a405780ab007a46e460b912d1c0e006c005403d806202ac27186310c5602a46a685c31b7e075489a84c309720eec32085a9093e06941ab8175228e0b1c00981ab143a0654044803d081a1d2a044c5b90b520d2c4f7403d89e2018c54c858d1cb2394c6218c07033e1c5c32b81af014e0de4044803d1a1106be6478c98835702a40d28c170062130c2718d4d0b8612e42e086410b52006c10e41a589c6190405580310c6218ac0548d4d0b8636fc0ea9135098612e42d483531cc606860758b50833f136c26c83c308623bd2057c4e3098610cc21c8da0815702ac01885a913de138c318819f089205a42e185b91b7e0d2c057862b03aa0c5c89440af806216a40cf84c309c6112461c89ef0156051408180a9219e168c1648341015d067e05580310b52067c6a6843902d1067e2d484e30986170c25c818f8eaa2d520b4c0410b463532055c03113de16a405585c30b7236fc0cb834a82b72adc09ecafb07be2bd2055c0310082138c40740318ede138c31884c3006202ac100818f1b7e12f42e1804105220212055c03100ca130c2718103027a18c405585c30b8212e40ad8515061e1d5460e858f0e59056e0a08030815700c40a08c1e80cb130c271876f09363a72018c0ab0152138c31884c30062209c1b1862b0b8612e46df91350396056c03281691cb212942c78d3682d3209c183415b8062138c1b185c30c6218ac26184b9087e02e42d14031840e02ac3b784e30c62130c018822b0eae110c28a849b1c32052c65a4031839e02ac0ad82c706a635342e18dbf226a130c27184b90776190405580a903fa0d1c0b4814900c62a642c6803082d305a42888ce6832b10243ed4169943a163462c874c82b7130c2718d4d0b8612e41dd86410ede18c4067895f1cc625c40a58a1d0b1a3492055c5d10152138c31884c3015612f425c81cb0b8618a42ce83171ebd02ae05484e30c62130c0ad86411a9a18ac1dd85c31b7e44d40b480630c620c1c1d380aa82d307f4318814b0a2a36c41a9834700263c920adc43f0b4602a427186310986160c02085c30b82018c1dd8dbf226a0c1c0558511061e2c7429d40ab8a2a052c5118595109102a610480ab02d2138c63b8631098616a4054819516ea18ac1a887bb10a6056a0cac0a90b5202ac63b84e30986065405b885302b61d120cac19513de02ac0b484e30ede18c441187bb1b0a209c1c085c31b7e067c06482c9049e16546828b38833f138c055876f1046168a0cac5a902d20afc86040a98b52138c31881951e0a)) (q (ReplayFast.packedGroup 6 0x3c3c118816f0bc204d431985e50ba6171472c873f031a467c6048c5502e212b414480470c560e048c98749029a1d7a0c6c955181a273a0b7c5b90c66184a0abc6330b72245c2628612822f0bd408b82fa826b015c31985e503fa000c2dc8613098a26742f085e5026a09240d14135898a17842f2824915323c3c1188cb10499036e089816e80af18cc1bf82090c6617940fe80571386027c54740ab951209244df405782ae17942f0863303fa000c06d80ab06fe0df40ef85b90c263dfc2c280570b1e063409a8ec080af18cc268862b0bca01e40f986d7087e03d402b816705263aec0cec533170d063672c858f1a6e26dc36089ae82af18cc06d837d09a218ac15f8a5281572a6454280ab09a6055a0b7cd5b05f5036e319837f0bca07f406d4157813e26ca06dc6330bca063406d816f02ae29ca0b7c1df0bca174c0b78a6d0b0a07c422b416f8c6617842f2816e8337299404f89aa81b706340ef85e501b6337c4da809f14f5036e0c681df0c66179436080db02ae2a2206dc1df031a1b0412686330bc217942e085950a6e036c1188de1138106362f085e50c662a640ab816f8b2a036e00185e50b8214d40c68c9f01b618740b7418d9e7a0f4c0b7cec50a8a3aa20abc5e10bca39642c781571d8a327c79e41678bc217942e085e882af17842f28e590b1e3b1430e80da814b18cc7248825019d01ee31986271e86165203ccf390f8501de5fb8a09065e0c9a03ac4371d8d01ce19a829e80832b4c126400d878a0f2450a4001800200348cb80010bb2175c3f7400d8e8e003402088650d661c3c039885b098a20c2039c07700f61372020c07700021d1c362868d00ea1ed43cb804103161e4c3d2831322021e6c052876c80831d1c35a823105ea1e4a006c06300030104000800d0f4101060068793031a003402087b121f21a4436c8d3c80830634006800b00e61e92006c24d001a01e4020800100e620ec52a881502de1c3487c407380ee01d488080730d1e1fc435b8d3080e701dc03d807500e5003603c8041001a01dc03d87850f0e1dfc87b87110d6e066a03cc07700f601e4347868b0d6e3dec26e8041001a1e143ea883b02261f1c3f840798082003403b807502ae01e43c287d5220220ea0abc00d000201dc03a877702ae1f2203cc00d0f1601dc03d84dd10821c54365886f0b9e01dc03a807922021f0478487c506621d043e64041849a000403b8075033a071402088152202044c1594041833a0104437862f038a059c2e7800100ee01ec87c81e30d1e1a4435b86d905ea34c41b0835f04620b3419e882710060cc488382a1095a12ac2808d888083002c0e2819d00ee01d40ea86bb0d2201020eac00b1a6229520e2c00b0fea067400087e50fd643e4089868f0dfa44ac3f7419d801a21bc31781670ee6173c88384c50ef5059e0b3818c83371dc417a878304621bf422d84810e523d8c29083a50a761e220c6c00d0f15059e0b3807700ea002c126818d14a9059e0b3886f00ee01e487c868b1f960c4c188833d0f9e43e4349872b104e13443e984811a5d059e006800100ee01d40b38776831b3ec418941678f920c4c364869102af440440a4041a2022952006c86f0002055c006801d00ee01e40b3800d008206344a281c51b35063631785e1047d059e0208275104e160c0ea83568083003431785e100ee01ec03c8041047e3662020c00d008218bc2e7819b033a184a020c62f0bc201ec03a8079047e31ba006c07b00ea01e40c68041001a059c1298c6f1246209c2c18d07004e0a1a129cc5d02ce01040c685cf04a625142f08f2d104e06547c6425382ce00340208b0b0c81059e0068041031a01dc03a807902ce075c0ee892318662c2c3674167808200340c68a410bc2173c4918f9322820a0401385cd09de01d403d807918de033422284410a56094c435400d8656063403a807b052a01e4637827d124600340b3804117d90a560208c6284a7322c1298c6680830ce42e78040831b026c418415798ca055a0b4c00b18c5055e3c98ca3066601dc03d87a50f360c4c364871321ee002c3d6400180021df44374073a1ee1c34880400180ee01ec03a800102d201cc42e884521ee1c4438a86fd0d261f8488087910f7e055c088912b10a9055e000816900e607ec897883480e701cc03b8075060a055c3ea883b1396202418986c90d22440442c882d1f561e120abc3050c6e01cc0b787150d96055c18989cb0529055e0b787110e0a1f4c3e587cf09a6055c0c687d6852b05bc38887051006201440084d302ae20340c6c60110d505be03b807b21ee3c1c41c41698002218c42b884b08be01cc03b807b0952093438a86cb0626377c4ef400180ee01d414a818d0fc2000440883130d921a440b48791220221120b4c869066e18cc24740018c660cbc1a684b310aa0a5c3c8816f0c42445464383290c4e00040b48588852f1f8403b8075108a044c5a59100831b06343c98f470f9906362e7863313aa06343b68f470ef5063603b80750546063414b868e8547044c3d28f4710550a5e37e86b71bee11fc3e382f70b6a11ac3f5429580ee01d4431824d052a1e1c52a81132202212c410868f0dfa082a14ac5cf0c6627520f7c1ef04990a465c48b6f04b609745db42798e72290c19442779ffe0a82127c2fb049900b601682ef1c2d092e54b8a3f0106) (ReplayFast.packedGroup 6 0x3b02032c3351d220a7411d806481ff0cd4319801f1d8218a417c84eb09da1b5c5fd8380817f0cd43198289017e0b0c67e80fe817f020419a8633069a09ec05f91a5003e13dc1028c5684a7094c0c591f3098a2e147778939121e0f1c492426f8b5a0932129c23103fb09345a788f6838f071c0fe410b82160c8c23e424592b6413c597422d8da6289a10bc113036d04ae0dd82a9025602c634d80b08243132410b40c7846a213c0c540898bca18442918537018e02240c5853b219618cc6d38dcd023e048447340c78c660db40768bcd0c4e460485040898bca148c29d84c9074a14dc2bb8dcd0c2239242e8822d0112031a116c5e50a46047c29d8537219618cc6d381218bca18cc3c68c4706ce1564313411f8ba21d4a063c883018e243c208849314a90226044829e818f220c2f7892b023e247a021c1210086031a090c3350b7e3d4c2e4853b0c6617142e587fd02421064725829e82433d8413f82f2818f17242f440439c920cd48c086330b8a16fc2e58043048a094c116831d17ee031c8d282050189031e6e685c90c6614ec129822d1dda0c8c17885c517ee172c2df8e49008609142cf833512b646041ac81211dc21b5c06381db09d209bc61d8cf884df06d40bf81a9028e0dc45f78c930cd637aa129c5c90a76172c2df8e49008609142cf833512b637348c08f530b8a0a640398ee105ae1b5c60d8d8503b613a40d38cf8848b0cd48c086330b921714313857516260c741a884411e2900060009078806f000401b423f800241b2108c0011f4d082e00086c283fb00047d941f3800218ea058c001016107b6000866083ab3a6c2998e0e83a3139c06141cd871e09120e2cf5d19f9064e1908ba6831b17f440341318bc23444274851d0bfa2c42044cf8510260a1a022ca810efa18bc24d81810ea23e0c0988a67031a01140448a1914a224a2044c77d031a0114317849b030228644dc83c7032602220c6c5e1162215dc317849b03021e7450c818d131226e416883c702b2064e24189a0831b286424d862f03023e0c0c689f904920f1c728848313e1063631781c1093606047c18a1902ce06261e3824905a238a2098c62f093606043a885e10efa0b6c7f78fa3038233140fb81851e2228ac0c28f83143204c4241816713420f1c3fb41318bc22c442bb879d09363e0c50c8167078e394450c83c7049225044d088930226082c687870102861af4098825d05f5061607a8e1e82cf28644b389b911a6292c0b0cd3102262ba20acc1ed1d1104c65f285fd17d1035600185fd1ca902fe5ac81868143171460588e90bca0d3431985a30c560c9c3ca404585a223fa018c031177100be01780eb1d7500be8278c831e5e43240228ea119f600bc76280bf1d56028432c80d51d82052c1bc8ddc81ab0e1c23383db0aba19a46b281311bb902fe79780171e3e3aea017cf2f002e00bc83f8eaa805f3eec82790c91e5e004c00b8045017e00bc7508aed1d760354760814b1ad208440d484cd208a075c7c984b5084103561ed853d143902fe67d8ea1190605fc65e8185029604c40e88da91d8235940bb8301093e3ad483f8eab07b611d45ca402f9e5e005c05f802f1e9e3aaa017cf2f008a33ec8648ea1005e004c8278c83070e05646ee80d502c236a40eb81770602127c75a84271f6e0fe20b0c001209e320c797801521923a840228cfb02b2377406a83871f76384401780f902ce3b0409c8d65010e19540b091751d2e3ebc001416788ce141a0acc14b1b023b0205fc4371d750286373867712a23b0409c80a11ac901e62f286d5031101d62f285e1153215f412480790c3a01d412640798b8a302413d8335031218cc2f2862b0b463a542f085e50b2a396a03ac171066a06242f080ff0bca01e43198a99049215f42e2862b031a056416b8193017e467c03a81670b1e396a05fc171066a18cc2f285e1153209240ac80ff026a06241ba82d70afa064c0e6828b059a18ac26885c1164e071435282711216239c54b8027183a02fa0e6c5e10b822a5c359853b183601ca0e2c70f150e239c4f18d4b14f1064e166823104dd0566319833501fe17840c485e5153215f41c0820903e61e5464f859502b239520c6c33505aa3c0c610418981fe18cc2f285b90b860fcc0218dbb0702033431582091e7905c62f285e1153215f42e28307013e1b546e483250b2a36e474b41178bc213c40b888d7119a1bd426988e302ce08c408b8f3b0d7505c62f084f102e2275c5248a5b0e22059c35b8231022d05c60ab811313b6062453441578226359c895898310be1c0207fc5e1001612742e1819309d618cc315843f098244d42dc80cd00863a5405d8157031a05c42f0801f026a1c242e081c5070203fc86485e11476416459840ff82a603fc60e8a3a838b05241ba91c0832716e40ab8709031a05c409a800b0bca01e4319819307022fec0a4814d0eb209648e041938c660b5416b85a3019e13b4315418d8bca01e431985c30432321c16a86d709d6064a0b8c00b02df17841b8401f8b72055c384800b0bca3c3c118816f12b215fc658801e82df16142dc81570e123c3c118816f0ba604d40c68171049a30344e841a3839a09320b8c5b90e123c3c2f286330b8217142e1919f181223140b884af095a161413d82890c560e042d18749029a327c1d185331df506360ab85b90e12)))) (q (q (q (ReplayFast.packedGroup 6 0x1de2f08a5e8083237c10b8a7e8077178452d803b008217842f28a991392092453a8a8d0b7215f42c7893700ee2a0c2698075208a026c30b81a51cc101d60b8834d00e901de2dc80578e1205c2020c5e1147500ee2f08a75151a055c4718a3b0bc227844e485b9099a24dc7a981f913fd008675b80948013178474c8df7029601dc010803b1ece0024842804100f214cc02b40798bc23e0c3e18ee10fcd01de6fb85fd0151017e0c6874c8083287401d80091bee00848428305008100ee32080211872110c4138369007637dc0a581c900af201c502403b904e0da47b38df7029600842c1825722aa2c242c840219a2218cc72480210c82209c2cf836522aa0da401d8f670c02039c0778557173a2872010ce490bc237dc31980211f5a008c6fc80570c4e103c1b48f670abe052c5cc8e0b100d015e72480211f5a008c688805e804337dc2828d1100ae1b3c53887590042017e1028f42804317846fb85cf0c66008c008802105f20bcc7b386012176155c0a58b9680af37dc2828e491a2217841b2915506d2081401d86671ece15443198601143a37dc226804182962e7201dc0cf0eea1eea00fc057011e010429185e50ba201dc2e681050d6618cc01a803b00be39247d4804302421a1c00f8405046a3dd4119833517fe070427883590cf2281462281af00f60e046678f6519ea188c5b680d1169227ec5ea8a3519da348c0dc8565054e02c40f54077820a023c3598633006a00ec02f80411c923ea402181210d0e007c20285d1046a17947ba8233066a2ffc0e08523023e369c278822305e6008403d8ccf16da21b427e8b43140a28d45ea8cc913f633b469188b90aca06f409482610fe5010604781050c6600d435981c10076010402fc105011e1acc01a803b046a18cc0e08335003e0d3405591a516ca0b5c128827880af082401ac03500ae023c082833500be08c4122405f849a16140f88057003e17bc3a386b51faa277c5a78979187a25ea021d04f20b2333a01ac1f100f201dc1a7810500863f941b6836700ae0cd401a805f02222e9c0a8405f8086161402f85ee80e714bc08f4035803e01dc03c86330086015c01a8da7069e3f941b6836706a2179c24e838d18fe36945e38d611bb2034c63c873a8087023c02b8079006a18cc00f818b1f56369c02185e71661010e047818b1f56041416b86b3003e306c0398089008602442938e9e80f301dc02b808f020a1acc19a807903160a641508419038901e60508105066a023c119877500ee015c359801f19fa0a7403c8d330126133a03cc105066a023c03b8057014205ec01a819100f201062c2823103e217542f787470d6a01042c2824d05ea303444440418b0a0102050c5e7011e18cc082833501420e0c119807702f61dd41a8834f006a015c359858519fa0a7464281a7019e064403c80bd027616540f88cf0817b054c2f3849c816b300c8a0810c814301dc1b48105066a05ec2f381f1093a02d203cc59f161d01de01a81050c660cd400f807718a20e0203bc5e7093a041416a80350c66189c31480c500ae023c35985d1003e314427780bd03b6054c03b8ca500f2062c7d584190112168a03cc5d10a62328445e4077806a007c3198c51011e18a406284ef03b6054c08886270b0a07c412f85ef23ca017e3a382310d6a093a01ac08f0bce17942e0821d011e17042f280910a6601dc2f385851f3612747bf803504823bea01ac08f020a18cc2e085e5012201dc82c858505aa3f9416b8251066a01e41ac8e6b192e3bbc72f8f01055a017c21680a10c5603fc766896d006a37bc0dd818e81430d9c5b54077811e04142e085e501220cd435985e700ee0a742ca8535083211340f880a10c3e1cf2050c633020a0cd410c8ef280ef023c2e085e50122015c00f88e91f51015e0478633020a1acc19a801f069a16140f880770b8a17042f280a100ae302c3988e9506de0244144828f030e08640a6819d1df502462f385e880ef023c082834d0c660cd400f8bf718a2282403b8c211eaa46940eb85c90652031c04882511c9904160f88585011e245c7d5826e81ff0dd409a40c58c52111431340bf97920882055c6871c920d344cf8f3902823b3a03dc6d705ae01ea047c08f147102963438e490bca112c634807b89d23612032cef9080d007e032800b003e1fe478782310155007e032800b003e0294625807b066a13b42758633098a09346c18abf0ff21b5c2f687470d6a02fc11882990542024c69981fe817f3f545a7897e815725545a789c6814b093400f807b014a01942c28f0f046232c44e340a58c6613147a98ea70b7a16e40d084bb0c522c4c69982d7227606c4417407b80ca24d200fc065126a0194197834d065a312c00f8bf709da13ac26886330c4e01ec00586d7234a077c102814d018a16140f880a50592164472f8457015501ee00f867a80cb002c2f3849d00ca18cc2e889d50bce02fc197834d065a20a400f862909da12b403d82050b1102fe2bb81f10016174407f8709031608c405f85d10e12062c1188a29168a093207fc1f10bce03fc1188b31074a247c126890f15d6186443d40ff83e207f205fc3b10aee228445a8105110901960f885850c6617444ea8253066a1acc3848d1f031602fc032834d064a042c785406584a618cc68f85d10e12062c05f89d501fe3ebc72f806506ce) (ReplayFast.packedGroup 6 0x66e4d1800b0bc23a7427484e7033a18d40d0819b00650686198890c833b37ec06780e51b9d066e82789a31d3a139c3918df70bc22dcc0b5819b12320a420cdc9a30bc23a74273816b0e4637dc5b9904f031f080c5c587e91f4a27641ed81ce826704cc320418d8c6a3c441d9418b8ea21d540f440658b0e00ca008c01100c902d600880b4830f00445da417d80223be20bdc0110d5d0216008808482ab00440aa417180223d620b7c011084905b6008881e82d700445a14061802201820b3c0111581058600889d482b70044690415780223d220a0c011159104f60088a6a826b0044324412980221d02090c0111ea5045e00887fa821b004433c410b8022158a082c0110a9d03fe0088ca481eb004472e40e7802237f206dc0111e35034e0089088818f004485d40bd80224112058c011220d02be00885ae815300448c340a7802242fa052c01120e9028600882248137004479540938022144a048c0110c25023e00885cc8103258421a8c2880eb131400f4063900e00ca010c44d1d49007e495801f00423cb451840458af600ca00fc063003e28cc0108a83010624b2010c075008a008203dc2d10cb9008653e89bb11aa008403d894d13e6044c43089f480f723544dd8075049a078c03d86b51a62293203dc6d30e420d7c19e84f9104d01d6010806380c62a1a011c01102f9008600f80211506008400f8023125901a601a86ac8047008400f8a330042007c4b588d70046048453f89bd149e218453440238226293a010cdf70936093400883050c6e17840118a630d7e00840cd4023860a1784356802300ea18dc034860111a236dc4ee406982ce004431b85e100420c142f086ad004601d404f88931b6e25ea011c033049a233c4da8a5502c22982003c0eb000d004601180110c1e01ec3a7806880f73b2c01140698046413c01180690286053c03d803b0c1a183c0d980330b9e24844758ac30906249a03dc0690292008a037c0eb0df101a62e885cf1999019e4d480028047008c2e885cf011e019c552807b0b2e2ada033c5d10b9e09b4130859715bd008e00885d10b9e008c2c78e5904b22adc573806900221744307821f00dd008e04080670046157c57e408180462ac40118af700ce008c040855915f90206047853f004602040088ed515fe2ff457840818102099c56a408f8046004457240678022019c0118ae480cf09b4033408180aa1d72033cab1004702040118067002209b41358ad08103019c0088aa7004609a45514067804600442e885cf00cd01a61338ad68047008c034407b802209941318aa680df306411c406980663b4404885d1086a1cfc7a7402380aa00442e8860f04721cfc86f83b9082a09da008c0230ba2173c2cb801100d225a455b401180d216ec2dc80111da22f8455b80171e61004603780110ba216e42e7859315fa03d421c896d1fde01ec806406f80d200cc2e885cf00de164c72c8ab701d2432c7978af5002e0f5457d83db1602053c576406f9da201a42e885bb0b72173c2b68bbd00de0a3455b406f81d23cbc00b8cb880d301a404080f1086a114403480811da2173c01983d10136024c24e8e7f01e20044052806e81033b442e885cf051a2bf2034c06915ee01a401985d10b9e0f942cb8afc80d301a4019860d0ba2183c30385cf1da2023c1d984150102008c57d8aed07c62c0424e85030a2213c40a38b03159e3acc1b5408f80d2023c09e409b87da0fa457a409395e60fac580409182b6023e04782d31559023e1ee83e51555020655e8abb07ca2a6a011c5d10b9e0a32008c0110102008c03e8d7f230501be2dc860705c20af463d403380de00cc51040898da634f2037c089015e2872025c53f040100de6e9801c8067243c50e803301062812019c53f01123e0c025803300de092400185fd13ce022431785e10a7e173c1688303049a01dc01b833d0d9e2834047889f05be277a047d10706623bc402b82c5121a042c1944037801628640448a1d05a209242ee857d0bc214fc1738077067a0d141a186cf0b3228543a8845f0b6e148408f8a0d116209246988c2702261ae46708ce5159a1a9c006803704e101be044862f0bc2173c49f8995111601bc4cb800b1432040c4ba91070992264a037c88b130a024c69e4033809602242be853f1f0617843918f671622053c0a3814d142a0244168808f0066092449f8995132e222c050811303c605aa019c0d1174233a46e38e2f006601bc071864d0ec631b2047c089009617845888f67142a02441688723029e15f429f8f83011e08c404d833d0d9e028412490331c5d028649f8995132e036c445409b9fb2024e36986b5049a22c44cc8d31141902464a5898513e6279469488a4811f1eac0b682e1057a2aa2025c0891bee126c0258089143a3eac29f8f83060a000c12489928097022429f8f83011e24fc124804a811f02243fe853f01123e0c1828075142a027c44589971b6e25d2044c03b144501de2ee8fd90da216ca03ac9a7060a29640538f830006092452e4057866243ea020cbd3094d00be0a7802e806b00ec01a80890bc2129449d837702e100ee00f8062806b00ec01a8062807709342f0816f007601dc03a8933146e17844e285b90106015c020407580ea02262f08a3e80f3273453c8d6310c101d62f0893b007617842dc8083139a05c43848075022d)) (q (ReplayFast.packedGroup 6 0x48c019818d030230bc43d888d10ea062443f4037809a010479b863500aa1da409880371e220ed402480be806f00dc02a80111bee3cdc01987230d3a0b6c026802702920a4202ac0370bc218d421c80550a121434825858309c20214635405580821c8c2f0805509d201840938caf020e316403ec52d011d018601b80550c46010439180111f2e00cc34e8df705b6013401385e102a61b34594852d1eee112c08f8197011a05fc5c587e9011623f41f18d5917222e945ab9005175d01560208f970e463cdc6fb85e10c6a0d8c0b1851906aa13247b08b29018500de32084e90d9e013402080270e463cdc008800b0bc218d401980551f06018403e84cb0ed2376c66b90bd0b2214b401b80b5024e022c492407d80223cdc0138041009a1b3c32084e9006601547c180610e4637dc2f0863500fa024c2c8407d80223cdc0138041009a1b3c320803300aa3e0c03084c909fe0ed4024807c812714b408f80910e320cec18a8caf011d01f632084e9009a02fa030c1490a1242dc14840558c6a00440c08934809b010439181730722079a021ca1b1fb1010602080270e4637dc00880330086013436789650d3a2cfc0c7404d80861c8c008804d00aa155c07e859080ab10d42f0864102e205ac18a809a809b00cc0218f37217a009c020800b0bc201340c78fad1026039a026c0330082010c79b90bd004e0b1c0c7404380821c8c79b85e1026204cc3b4805f09ce41fc0b58b3f004a00a4367818b024e0d4c42840418e463cdc008800b0bc218d4020904f0286052459f8cc70d9e1a1c0f4816b021a009400b8353032a3c9431f8f11185e21da020cf370292010479280eb209e005c00586350086147c59e8450808713fc65b81248083004449a86351e22373c265851d09a201340058043002637dc00880df1e6e007c2f0818102863cbc02a80b902ba3bc419e80410e2a1b6c7ec88fa80ab0c6c019404d9b9e18d47888f3702623a3c265801101be00cc0a1831b0087004444040278e463cdc00885e11a0a3e6411c8533004e018402f814901ea334c6e74027804e00443918239006614cc31a81811f32341400585e120ae42e4021809b0252024c651836317ea05dc8248f9d1966080c7c888728087415c0088f991a0a463400585e10c223a742748f3f024e054c7a08116804f004400585e1009a09cc0c340118c6a009c24d8df71e6e1c8c02a801100fa066c0524011804e126c391801107e202cc32086cf03ba002c02a8f3f0bc2010c7ce84e7024e02840288152814308f405081af0b21004602a80b30c8213fc273849b0e46009c00585e10c6a14cc05880110166015432084ff0c6a02c424d84e70d9e37dc83d845081670154013849b0e46002c31a80b709fe02cc0c08533016210e42f085a301721144008c011084102ce01383f10e7e002c2f080b31e82059a059c02709363cdc39180b709d20fc409380b3008637dc00c40b7893602cc31a851900aa1c8c79b85e106c642f401380b70e7e0fc46678591063a334c08240b7893618d40c081648167126c02a8439004e18d4284850d0b063a7462680858302168a02ac0550936009c39180610e7e41fc08a864080c318d40c0875080ab126c021805f004e015424d87230a6608f400585e102d9017e39a80328087009c24d8f370e4637dc00585e10c6a13c462d8149008e415c7888dcf0a3a132c11d816d047a06042978533198e00cc82c8fbb0086047c09b80b901a202cc1848ef1010a188c0b48c2f00be018407080b7042630d474540e180ba36b476f8ed71bc635ac0df82b5085608fa05bc3db007e119c6d7812f1bcd01860308e56816702e46fb8e83073d018672383db1c9d017e671888d049222da013c49b004e017c07180f101da03a405d80b70166078431f8dcf0c22018414f40c3824e0062030c0bf0ea241c403040bf806618d478887351ec22b2c709405f804e078424d8df705c1009e2f089a3004e0a6c764805f011a126c270408d801613a40e8405f804e3b2431a849b1b2a126c391802701760a6c2f0863500be00cc6e4808d0302030c19880e10d9e06bc18e8157011e14a405f818e81c3155c1d9829b1b92063c01940c380be18d424d808d0302009c14d8dc9006602ec05c85e102d60a1c705818e811b126c6fb80b9004e3b2431a80b11b15017e013844b01e5009e02f87231e6e37dc06186110532268c0cd8131004e06742738132804f017c6fb8f371346030c391819b026213243088299099608ec09e800b01720384046810102de06945778127004e041c14141a59346030c30884c909960a6411d805f027a37dc79b8723033603840468101003105be3918f371bee069400c41019e6e08ec2f08c5f020205ba0d2cf370bc22abc0b7c033018e05ba0cec0cf1bfe2a820cdc4cb099208ec2f0850d01ca158427f83630c82414c00c413d8c6a1a1c0c083b31ada018601986870e46178439a85570aa2157c36781af063a023a02fc0c30996132427e850b0b0604f4019823b0016178431a8cc700c2017c02783b30336349a09ec0c30a16132c264823b001618d43438dcd076604f2061c49b0185066e2fe87e6827b00cc2f0805f027a06840b5413d8066017c3a885e1021a066c09e85fd0abe1f9a0cdc5a30aae15a43d540c39346002c2f08e9d09d2139c0ce80b90186066c6c684510ed1) (ReplayFast.packedGroup 6 0x2a025c009148e004452a89f3006f0b4408b40118022002a004c00b060a0022011cb171975008600585e102be29c2009c52d023d002600489350026002c008844d166e104c060804c8027002c004824d006e3d9c0098df714b2044c67b8755028a16440f486cd00c5002600580690d7e00240108335039a1f0c026800b0d7e00dc03480130006008c025404d8016178419a867b06a201a40088637030a057c5718d7a8097002c35f8f670bc2004c6fb8cf7023e0514296871b00c5008e1268889022609244e94021801201a447c4009804224940058021004600dc35f80690bc218dc19a81cd0f8619ec19e835114ee00246bd81850096027c4ce404b806e01a4009811501561912004c00b049a37dc23f81df001213ec08a87210d8a0ba2010c00b004600dc35f8df708fe1fb4010804b022a28f2025c24d1b6e2472010c00b1bee11fc01180370fda1afc3a88f67002202dc01080750f4e3a946078185164239bc5e085a504ce098475680671c1900860058011004100de01b801311c100de00580130c6e1afc01b88c110f20cd4025888e806f002c35f801311ca002c01180370d7e1d4400880131bee11fc0a980b71d4a113408a8880806f004c464800b0d7e004c31b8a7710f60cd402588908047002c008801311ba002c01b8335002201a44ef824d14aa17846fb847f0c6e044c0818d49022a1aec00486ff06fe0e0c235833d05ae116422d86c700460574051809b109a28b201bc00b002224c2009c1fb012e0554226815500160cdc31b8383002641645e2806b00da016404b82e318fa375c1bf82bd02fe00dc0318e9b1e8a0074757918f167e021c1c480031d7a195415a842b0dba07b408783f9036a3ae42208ee4806f002c04b8013076614cc7b3401d9ece002a009c00b0236025c00e8037089a0cdc31b838305ae067c1bf82bd002602440d38151215601342f0819100c501367b08f788027002c08d8097003a0cdc31b837f026204640098141166e0664026827f1215013600583370c6e0e0c00e804d0236025c01b844d05ae067c1bf82bd1bee018c7b380fd0be62acc0534141803a0cdc14f4013866e007414f800b003a37dc19b863706fe046c09881190026025c01b844d1b920c7413e8b1f0be6031c0a08062826306cc0d481510326072a08dc00b066e18dc1c1801d05ae0dfc6fb8145209e3cbc0b181b317560c840e5401d801618dc19b837f07060af47ca800b012e18dc19b8383203626c400e83b30236178c034816b00c5046e04b83b30261007608d800b012e1df400983b5003a002c2f080fe8237002c35f800b066e18dc1c1901b012e26c409840fd80c605941dd80fc8027002c0098637066e0dfc08d8f7902a1025e0058637066e05841c1900d06fe0af4117901b23063dcc3be8ba3017a025c2f0816b0032018a0b2d0851eae018a026c00b0c6e01320b1d04f19a10586005863701b505563be800a82a7134c2ed80b70e3e11e209ecc2b089904ce09981351db904ce09980d1819e03445f141359dd603a45f9413397b60994135826d1c8e38547ef8e7a82630f5c031412f81c23a92095c00b0bc6162c7b4846e8253095c12a80c9206902be00587371f5a3734655401f80ea007a053c00b0bc6029c0578156824b002c6e980bd089903162ce80c520be3b9201dc1430075048600585ff0bc600ea08bc0b50cb9011605b8ea480673d8c37680b7008a00ca08ac075024103160628ee481033d1420d80810899038675d80e1178904365998d1b01c23432046cf99011903f607e8eae820b07cc32a41019bce37b40708b7681fb3ae42518da281f72c8c07087a281eb10dc77240ab8c66048403a8b7d006a02ac1a8862880670fbc01940f3878200ca078c3c3006503b61df803281d30f7c01940e787c600ca035c06b006501b6036803281c30f9401940df87d200ca06ec3e1006503461ee8032819f0fac01940c387b600ca05fc3e7006502de1e38032816b121c01940b3891a00ca057c49f08c902ae24f8178803f12fc00f40a38982007a050c3fd003d0276276801e813713ac00f4093898e007a02dc5fd0139000602d80008037006c1264079835a00ca01dc21b0065009e0bd9086804717840be835c801700ec126809b00162a4c03c8a5e801700ec0058023140618cc04d8093006a009c05089e2812700ec0058023140618cc04d8035004e278c197834d026a243404940a1834202ac27b4023807602840518a930c6228fc011893a814700ec126809b11ce273452f80899a621ad404440a18076278c05080271525028601d89e3049a026c52f8d631ace29e2013c03b0016007c318824d0136239c0138a5e813700ec12540938c663bc2046c3af01f5021606e812a80c30b44482405585a223b2026c161003d01066cb8d9f04c22d8a01bc4cb015d00ae2418032804f00d40814025a372007a00cc0ff076d004624d85e10c6a37dc79b8723008200dc0148395072e00447cb8025004e132c27f8c3b02aa0062013c025008200447cb80370bc203fc01481f5024e054c6e98c3a804b004401b80250a12143474e40118066010401b80251e6e00441038149026201342f080ff004e1c8c31a813309ce07dc06783530d9e1a741484011806e00a4015804d002e3cdc6fb80410262049c005876902ee1c8c00886351e2230ec05180192196))) (q (q (ReplayFast.packedGroup 6 0x2264308089000502b6464889710c22362045c111000f0134023800102fa054403780070245011e08b804c807700f4023803b209e245c046841d026202b2029c14101960592023d04f008e041401d853b0b8e043c0bd80b1028203240b1815a8077043c0c0803b2191011e08781811f7600ee05d8164805700ac05a8a54806300ec023803101d20562023c0c301be2eca01dcbb11cf2039c73e402d80962302013c0d10269004e0008005028604fc0a38013021a3c440a4851d0eaa2b2c83f805e802700b408e8005005a009c0008143028e00ec0908105025a031400b85910a66011c009809301223dc4199807103de277c04586b5000608b44d64047800200140a18147007604840168053074a009c126810514aa004c509846d13be1c0405e86bd018e0b9402340c59f3600b60138001000a050c0a3803b0242017c0aa809b1515009e00080050286051c01d8121030a017c01680c501be04fc5bb84f317e2014406081e3025a045405a802701362962013c001028e04840829087004e1d54184833303190616028802d016a00040028143028e00ec0908105002604742c88a2501062e6a08ec001000a050c0a3803b0242041404d811c818b00ec0168051000a00040a3814300be04fc6f184f31db6110406081e3025a35ac05a8121020a22ec062816a805b00140008147028600ec016812080a300040028143028e00ec09080b3005b00040a18bef031e017c01691c10abe005a016c00102862fbc0c78ed900be0554038800b030a15dc04d85570abe05cc0168050831f177c70e826704ba3a2c72b8fe307e6026c65540138eaa004c366411d80a6316408e83b302f200620c6c0910eca06645af4115969a037c6bb40c5861205fc1998765012206646d6405181be2f74062404785ee093201dc0050002011c08a80650002050c5f98efb01ce037c7758edd07221b34029803b02e23242016c33100a21cfc1f88341005a066404840c5800238840368e1c8013002406240d78012035a005c1e10015062e004867c80ab002402a406180120182018c0310015062600488fc830b002466240d581aa002a0acc159001506060c0800a8307060c005417d8012083202dc05b001501fe03f800a82f7002469f41798656002a0bbc00b00122dca0b9c009073e002a0b8cadd001505be004904682db002483d416980123e8a0b3cf2d0015059661c800a82c700247f74161801238220afc009092a002a0aec009188105563a8800a82931da400541418012167209bca71001504c662e800a82471904005411b8d9e002a08cc0090675045e24d800a822b17e4005410f8c5e002a086c635001504162fa800a820717cc00540fd8bc6002a079c009114d03c600489fc81db002445440e380122802070c009132103760048986819f00243cf40c1801227ca05fc00913d102be00489ec815700244f540a780120d5a051c009129d027e00488aa8137162c00540978012263a043c009131901c600482da80db17f4005406b80122412034c00912010176004890680b300244c540498bee002a023c5fb001500f6391800a802f3e0c00540058016016468d803d002e34340738b33000a432c677804719c6177c03440478016432405c80490246095c2c58caa802f00147cd800b00b2346c2af8ce30b16001400b8b3307222f248ec40178ed64322002c00b0002016468d803d1a06030c68680df166608a4671801719de0a9c827800500ba011c0a48f2f026e332c05c80bb194e06e403583991a2a01b455c8d1c80db10ac86c406b8016016468d803d1a06037c5998f2f0176030c7a78d0c808f002c00b8cef00b2346c01e8d0301be2ccc0618d0d0452338c023806984b6335200bc00b0012340c02c8d1b007a037c59980c31a1a01c400b8fa31e9d0166000806b00d2016467780091f4641c2034c5770002343408680dd00d10166000805900d7340c06780bf166601a60a78d1880b32f7c2d38d1c808b012c45f403f8096223a001c00913ed0006005800100063a9422084430c81000e022800101763eec5e28231077a0384074806303aa3b4a000c069008a00fc09583d71d4a0004031853301c100060268069007e04ac1eb8ea50006017409c8145209e052c02c8d5f19ee31f46608dd71ce203dc01c81b9054e01ac00080ed01e6082a035c04d0272357c0a58dd7028a33dc8278c7d00d2000c12190e6800308440788000807f01a4001805d008a0134769873f1d363d3c7528063070e04e40a2904f0296011c6af8cf718fa375c11e80f7007e0de4107810480d3002c022821f1f5a3ebc7914045808a39c402c81d300d2000a02cd04f00b231f2034c00b00d2373402283f31ce10116005800900d601a46e68e0f04d2096c133806d1d76000c5e2806104520112036c00b00d2373470782cd04b6099c0018bc504b2355a035c00b0012013403489f7093611fc1688e7105b600244fb82d1145e29bc041865d119501a60048e0f00d201ac5e28267175101ae0058009009a126c827814b1bae035c48a8c53009231646558d010f3101a670780691ce201ac14d8dc904b6000a035d04f04ce2f12034c00900d231f482780e303a63fac00140699c1e01645e2826b03a63aec00185910abe0aec033c0af00c50166004804d027205140a5830d1b86357c67b8dd7057a0bfc873404d9e6e) (ReplayFast.packedGroup 6 0x2204003805f049a0044004800d11e21aac32e400d849a001c02f801100120b7c4984009822601540c588610311001e008853f002e000c033857700e2001c47888f300aa1aac74588ef1cfe133459080311715001e124853f002e00440388003000e030403480cf021e14fc00b8011000601cc033817f016638b472b822b089a39fc60780bd1ca20504053800d1e6a390c0428dc4800f043c124801100ce0b441818e2d0d56244c05e89de800b02cc7164003800628e4001824d0022296400788e1000a000c01e810f01e200441688065006a021c05e80710012303c7464003800a00f403f847f0022001c0328003089a004c126804d02aa005c01483a5042a1c0435e8bf31dd6396c608825d05e9004e032803d00fa01fc03180511af22fcc6f680f701b2013401e847f02aa005c0138e5b108e135426981c7048e29da001c065000e001401e807d00fe01b4031847f00220054026815500060b4400c801b0202009c6bc8e8d108e002c0b784d3192a089c009401b800a0044607801d01ea059200cc01702aa00f4008824d0032044c00d88c7112a02dc06a4019802209340aa803d08fe06dc6088d128007000c12680f3042e0162001c00302a6028c07680970226022200ac005021e004401a8bd9009a022c00480c90b4605ca003c0c1000a043c01e8011006a0194168804d02aa00640038c0f024a0022003c0c10022295401e847f0cba01f403f806d00c604046bc8d1b1d1a079407b800b02de00e464a4005807a001400a800700ca00640248044803300fc0258155002e00b4456824901a9001e0028075007a01f403f806d021e004401a8007074a006429e8b8f03060e3c0408091005201e4607815d0456008c0b08ef11e660c5c0728065161a20fc02080f906e5006600a801111c20934007c113006d001e00a800f000e0064003800f002a001403a803d00fa01fc036810f002200d40588081011600a422a813d181e03940508141050a009200cc065007a01f400880d71bc9001e0078015000a01d401e807d00fe01b4087847f002200d45c78183010202440148c0f02ba08ac0118ef102c23ccc18b80e5000e00cc0328e80801f00540028075007a01f403f806d021e00640588071001e007c5c7818312c2005c54e878f10f602dc49c401f821e001403a8019016201c401e807f1da6007c00b87aa803f3b4c655810f000a01d400c80b100e200f403f87ab021e0762007c10f000a01d400c80b1002a00d4890804f001e02e405d8091005e034c0d58319003d00be0028075021e0244058803d08fe004401a805b02ca3bc42688317003e116423486fb0e4213d44984019802a001403a803d00fe043c00880350116006402d8091002e014c08c809d02c208ac005802f083e02943d5402f806a043c029808b02d603fc01e807d00fe01b48908285000e093404f889b1146239419f8076803300d4087808b02d600540028075007a01f403f806d18b232ac76980190586013c04881190536058c0ba8025800e238200ac02f004a0e9400a4025821e001406d891e802b00bc01e807d00da0094087800501b60052017c035007a01f40368025021e022c0b5800500ea01fc0088029181e11540a080e5008e09d42104015806a043c045816b00e200f423f801101fe00bc00a83cb195608c40c3817108b2014c23484d10e021bec35e872109ea068a017c03d00fe00bc11b87aa805f005c0af85711baa042a002c03d00fa01fc036810f002200d4226802f00520ecc13f8005012600947b8808b01fe01c4848805b012a1eaa002c03d00221134036808d11720014089824c811b012c4594033800600cc076402f807a0554017805b1471007607a801c8117033406580a7026d00c629980308077012c46140398072420a000c03b000100c6018800080b7016c0004087984a000203fc14f000101f60a6800080e70414000406d828e0002033c06d0001018e09d800080bf012c43c404d80fe01265c78182808f03bc07281a8805f167c22081228053000402f806d0265008e091843902c900860b4825e803b10e4091400781f6008a000c02f000e011c0008029003a164401080491612018a024c04d005e000400e85910042040c0038047022e303c6578127020e023c29787e6800300740268007022e01240938c0f00010126017804d008e04ac08b8007020e042462c83f102ae018c0ae87e6808f013408b802f000e011c07e801d0aa6157c0248caf0192303c03340498152023c0648b04808f04a4003402f800e04e4026402987aa0f5c01480cb024d00860268117000e058c0b4815d024e32bc1eb8107025e018c081807c800f00840038047009a01240328001005e057411580728093026c0268049000211340ae822b017a021c0a5904f028a3e5c0454087809a012406d823902ee1f9a039cbcb16fe39dc13387371c2100860238087000e13340238073003a02b400b816700e202343f38533004234ac031402182f2043c01a802108aa02e40b68ef080e701340238007028a052c03980eb000101ce864904f00e60334043808b9ae20bf2043c44d000101ce22a8000800f0134023808700ca022c05a8007028a00040ae80730456095a039c04d16fe1f9c0818072816b03f4291809b023e33ea056c5910039021e023808b049a01140568037951602244d78037010d)) (q (ReplayFast.packedGroup 4 0x19c0b3844d000200848e04013800a09340168d31002603b2007c0070006026c2bb80050d721aec323872709ea134409185990b560b440714009867a001c00180730012134408d85990016026c00b80670aee093427a87210e4a1ad432382f50b56096c1338e5700de2e7a005c0070006026c00280971382002c32e889911ea059c4cd400d805629da005c2d1012d001e0038015126900260878628800f2384022824d0022003a002c10f00160014003800901b602aa005c005000e002404180dd0006019c0418339018214fc12481cd0132113472b80b3017d002600580030aee00141268009013d002e0708005801a002c44d80110a7e0934006800b002e000c03382490a7e0b4403b833d0236237401d80210009002e1268007003214fc19c8083039a006c04c844d0492000c039853f05a201dc19e810f1c56002c778401b800e0064041899c803300344708007002b059c51c400d849a001c00185770096044c0088009001a166408d833d1fb21b4c35a86fb05ee16d423580b31385003629f800d067a000c2bb801385a2010a006c10f0022000c039804b0226003417b82e500ae25f4059807a801b1ae432380030aee3232004c04b022617741248d3103861ae435d833d0e3a1bfc08d85990a9215342d88c27018611aa003c05d000e) (ReplayFast.packedGroup 2 0x880070006026c002800d000e000c04d8005151e002c0038003013609340028009001e000426884f50e561b6c0098fd9018234c40768167015d004e0028fd900d50006003800b0006026c2bb800502461664009800100c2010c03540018246001c001809b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28955 : (runProg 6 (evenMask 217) (s28955,get4 s28955 0) p28955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4375 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R Z5643 u53 53) u117 117),Z799,Z799⟩,⟨Z1919,Z6885,Z1919,Z1919⟩,⟨Z3119,(R Z7512 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1070,Z1070⟩,⟨Z2243,(R Z6998 u28 28),Z2243,Z2243⟩,⟨Z3443,Z7710,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R Z5240 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,Z6694,Z1361,Z1361⟩,⟨Z2484,Z7145,Z2484,Z2484⟩,⟨Z3715,Z7849,Z3715,Z3715⟩⟩,⟨⟨Z653,(R (R (R Z5427 u53 53) u91 91) u117 117),Z653,Z653⟩,⟨Z1656,(R Z6796 u28 28),Z1656,Z1656⟩,⟨(R u20 Z2676 20),(R Z7297 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4487 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u118 118),Z6901,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3256 127),(R Z7559 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z296,(R Z4968 u38 38),Z296,Z296⟩,⟨(R Z1128 u118 118),Z5970,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2306,Z7042,Z2306,Z2306⟩,⟨Z3503,(R Z7746 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5275 u22 22) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,Z6731,Z1487,Z1487⟩,⟨Z2507,Z7170,Z2507,Z2507⟩,Z3759⟩,⟨⟨Z692,(R (R Z5465 u91 91) u106 106),Z692,Z692⟩,⟨(R u65 Z1704 65),Z6816,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2869 127),(R Z7355 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z918 20),(R (R Z5754 u106 106) u107 107),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u71 Z2021 71),Z6928,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),(R Z5016 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z6142,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2347 u125 125),Z7070,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7764 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5319 u90 90) u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1555,Z6751,Z1555,Z1555⟩,⟨Z2619,(R Z7205 u28 28),Z2619,Z2619⟩,Z3839⟩,⟨⟨(R u7 Z719 7),(R Z5489 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,(R Z6841 u28 28),Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z7416,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),(R Z5789 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2126 121),(R Z6961 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7630,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6494 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2429,Z7100,Z2429,Z2429⟩,⟨Z3633,Z7812,Z3633,Z3633⟩⟩,⟨⟨Z620,(R (R Z5383 u90 90) u107 107),Z620,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6775,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7253 u28 28),Z2651,Z2651⟩,(R Z3915 u91 91)⟩,⟨⟨Z773,(R Z5575 u50 50),Z773,Z773⟩,⟨Z1826,Z6861,Z1826,Z1826⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7461,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4391,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R (R Z5665 u100 100) u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1951,Z6889,Z1951,Z1951⟩,⟨(R u126 Z3202 126),Z7518,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4952 u91 91),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1103,(R Z5838 u50 50),Z1103,Z1103⟩,⟨Z2248,(R Z7011 u40 40),Z2248,Z2248⟩,⟨Z3449,Z7716,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z428 65),(R Z5245 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,⟨Z2489,Z7150,Z2489,Z2489⟩,Z3727⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5435 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z6801 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2686 20),Z7301,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4500 u53 53) u100 100) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6909,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7581,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4986,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5990 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z573 76),(R Z5287 u22 22),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1497 u125 125),Z6737,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7183 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨Z699,(R (R Z5471 u91 91) u106 106),Z699,Z699⟩,⟨(R Z1734 u38 38),Z6823,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7360 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4594 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),(R (R Z5759 u106 106) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2058,Z6934,Z2058,Z2058⟩,⟨Z3337,Z7608,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5023 u50 50) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2388 126),Z7075,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,Z7773,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1578 u63 63),Z6757,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2635,Z7219,Z2635,Z2635⟩,Z3860⟩,⟨⟨(R u7 Z725 7),(R (R Z5497 u50 50) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1782,(R Z6845 u28 28),Z1782,Z1782⟩,⟨(R u121 Z2962 121),Z7427,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4687 u50 50),Z141,Z141⟩,⟨(R u20 Z983 20),(R Z5794 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6966 u40 40),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,(R Z7650 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z6538 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 Z2437 127),Z7105,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3647,(R Z7824 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z629,(R (R (R Z5393 u53 53) u90 90) u117 117),Z629,Z629⟩,⟨Z1638,Z6781,Z1638,Z1638⟩,⟨Z2658,Z7266,Z2658,Z2658⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z5601 u38 38),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,Z6867,Z1833,Z1833⟩,⟨(R (R Z3092 u58 58) u64 64),Z7472,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5672 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,⟨(R u126 Z3209 126),(R Z7529 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z288,(R (R Z4957 u91 91) u107 107),Z288,Z288⟩,⟨Z1113,Z5845,Z1113,Z1113⟩,⟨Z2256,Z7026,Z2256,Z2256⟩,⟨Z3456,Z7728,Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R Z5256 u22 22) u100 100),Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),Z6720,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2498,Z7155,Z2498,Z2498⟩,Z3737⟩,⟨⟨Z680,(R (R (R Z5439 u53 53) u91 91) u117 117),Z680,Z680⟩,⟨(R u65 Z1689 65),Z6807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7313,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z5728 u38 38) u53 53) u117 117),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6919,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7588 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z6010 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z7059,Z2332,Z2332⟩,⟨Z3525,(R Z7755 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1535 126),Z6742,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,Z7193,Z2596,Z2596⟩,Z3823⟩,⟨⟨Z703,(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),Z703,Z703⟩,⟨Z1757,Z6831,Z1757,Z1757⟩,⟨(R u57 Z2945 57),Z7379,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5768 u50 50) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6939,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨Z334,(R Z5030 u50 50),Z334,Z334⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6358,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2401,Z7082,Z2401,Z2401⟩,⟨Z3614,Z7799,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 Z1589 127),Z6761,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2642,(R Z7238 u28 28),Z2642,Z2642⟩,Z3864⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6850,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7442,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4716 u53 53) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5800 u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2194,(R Z6982 u28 28),Z2194,Z2194⟩,⟨Z3415,(R (R Z7692 u28 28) u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5215 u22 22) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z6610 u40 40),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z7124,Z2454,Z2454⟩,⟨Z3661,Z7830,Z3661,Z3661⟩⟩,⟨⟨Z641,(R (R (R Z5408 u53 53) u90 90) u117 117),Z641,Z641⟩,⟨Z1644,Z6785,Z1644,Z1644⟩,⟨Z2663,(R Z7273 u40 40),Z2663,Z2663⟩,(R Z4063 u91 91)⟩,⟨⟨Z788,(R Z5609 u106 106),Z788,Z788⟩,⟨(R Z1843 u40 40),(R Z6875 u40 40),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3102,Z7488,Z3102,Z3102⟩,(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4450,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z6897,Z1968,Z1968⟩,⟨(R u127 Z3244 127),Z7548,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z292,(R Z4961 u91 91),Z292,Z292⟩,⟨(R Z1124 u118 118),(R (R Z5864 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2267 u12 12),Z7036,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3471,(R Z7741 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1479,(R Z6726 u40 40),Z1479,Z1479⟩,⟨Z2503,(R Z7163 u40 40),Z2503,Z2503⟩,Z3754⟩,⟨⟨Z685,(R (R (R (R Z5450 u53 53) u91 91) u100 100) u117 117),Z685,Z685⟩,⟨(R u65 Z1698 65),Z6811,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,(R (R Z4196 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4555 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6924,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R (R Z7592 u28 28) u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z6030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2342 u125 125),Z7064,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3568,(R (R Z7760 u28 28) u40 40),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1546 126),Z6746,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,Z7199,Z2610,Z2610⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R Z5483 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),Z6835,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2949 121),(R Z7406 u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4627 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2083,Z6946,Z2083,Z2083⟩,⟨Z3375,(R Z7624 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R Z5036 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R Z6410 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2424 u63 63),Z7092,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3618,(R Z7808 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1606,(R Z6769 u28 28),Z1606,Z1606⟩,⟨Z2646,Z7244,Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),Z6857,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3022 57),(R Z7449 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4927 u22 22) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2210,Z6990,Z2210,Z2210⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6638,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7133 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3707,(R Z7843 u40 40),Z3707,Z3707⟩⟩,⟨⟨Z649,(R (R Z5422 u91 91) u107 107),Z649,Z649⟩,⟨Z1651,Z6790,Z1651,Z1651⟩,⟨(R u56 Z2671 56),(R Z7285 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4078 u38 38)⟩,⟨⟨(R u76 Z795 76),Z5627,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1897 u53 53),Z6879,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3115,(R Z7496 u40 40),Z3115,Z3115⟩,(R Z4352 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4383 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z800,(R (R Z5648 u53 53) u117 117),Z800,Z800⟩,⟨(R Z1920 u117 117),Z6886,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3120,Z7514,Z3120,Z3120⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4935 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5826 u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2244,(R Z6999 u28 28),Z2244,Z2244⟩,⟨Z3445,(R Z7713 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5241 u22 22) u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z6702,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2485,(R Z7147 u40 40),Z2485,Z2485⟩,⟨Z3716,Z7852,Z3716,Z3716⟩⟩,⟨⟨Z654,(R Z5429 u91 91),Z654,Z654⟩,⟨Z1658,Z6798,Z1658,Z1658⟩,⟨(R u56 Z2683 56),Z7298,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4494 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u118 118),Z6902,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 Z3257 127),Z7566,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z298,(R (R Z4975 u53 53) u117 117),Z298,Z298⟩,⟨Z1129,Z5974,Z1129,Z1129⟩,⟨Z2310,Z7045,Z2310,Z2310⟩,⟨Z3505,(R Z7748 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5278 u22 22) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1490,Z6732,Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z7173,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨Z693,(R (R Z5466 u91 91) u106 106),Z693,Z693⟩,⟨Z1706,Z6817,Z1706,Z1706⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7357 u28 28) u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4208 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4582 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2022 71),Z6930,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7601,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z6154,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2377 126),(R Z7072 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,(R Z7765 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5321 u50 50) u90 90) u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1558,Z6753,Z1558,Z1558⟩,⟨Z2620,(R Z7210 u40 40),Z2620,Z2620⟩,Z3854⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5490 u53 53) u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,(R Z6842 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2956 121),(R Z7418 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4667,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),(R (R Z5790 u50 50) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2128 121),Z6963,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R Z5045 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6502,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u127 Z2430 127),(R Z7102 u40 40),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3642,Z7813,Z3642,Z3642⟩⟩,⟨⟨Z621,(R (R (R Z5384 u50 50) u90 90) u107 107),Z621,Z621⟩,⟨Z1633,Z6777,Z1633,Z1633⟩,⟨Z2652,(R Z7254 u28 28),Z2652,Z2652⟩,Z3919⟩,⟨⟨Z774,(R (R Z5582 u53 53) u117 117),Z774,Z774⟩,⟨Z1827,(R Z6864 u40 40),Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z7463 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R (R (R Z5666 u50 50) u100 100) u106 106),Z804,Z804⟩,⟨Z1952,Z6890,Z1952,Z1952⟩,⟨(R u126 Z3203 126),Z7520,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4954 u91 91) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1105,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1105,Z1105⟩,⟨Z2250,Z7016,Z2250,Z2250⟩,⟨Z3451,(R Z7723 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z6716,Z1461,Z1461⟩,⟨Z2491,Z7152,Z2491,Z2491⟩,Z3729⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5436 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6802,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,(R Z7302 u40 40),Z2694,Z2694⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4515 u38 38) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z5717 u38 38) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z6912 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7583 u40 40),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4987 u53 53) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5998,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2323,Z7055,Z2323,Z2323⟩,⟨Z3519,(R Z7752 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1498 u125 125),(R Z6738 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2548 121),Z7185,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3764⟩,⟨⟨Z700,(R (R Z5473 u91 91) u107 107),Z700,Z700⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6824 u40 40),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7370,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4595 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R Z5763 u106 106),Z928,Z928⟩,⟨Z2071,(R Z6936 u28 28),Z2071,Z2071⟩,⟨Z3351,Z7609,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z6278,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2390 126),(R Z7077 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3596,(R Z7777 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5340 u90 90) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1579 u63 63),Z6758,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2637,Z7220,Z2637,Z2637⟩,Z3861⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5499 u53 53) u91 91) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z6846 u28 28),Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4695 u53 53) u117 117),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z986 20),(R (R Z5796 u50 50) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6968,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,Z7683,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5206 u22 22) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R Z6542 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u127 Z2441 127),Z7120,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3651,(R Z7825 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z631,(R Z5395 u90 90),Z631,Z631⟩,⟨Z1639,Z6782,Z1639,Z1639⟩,⟨Z2660,(R Z7267 u40 40),Z2660,Z2660⟩,Z3967⟩,⟨⟨(R Z783 u12 12),(R (R Z5602 u38 38) u50 50),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1834,(R Z6869 u40 40),Z1834,Z1834⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7479 u40 40),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4331 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4422 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5674 u50 50) u100 100) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,Z6894,Z1961,Z1961⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7539,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z289,(R Z4958 u91 91),Z289,Z289⟩,⟨Z1114,(R (R Z5848 u53 53) u117 117),Z1114,Z1114⟩,⟨Z2259,(R Z7027 u40 40),Z2259,Z2259⟩,⟨Z3458,(R (R Z7736 u28 28) u40 40),Z3458,Z3458⟩⟩,⟨⟨Z459,(R (R Z5261 u22 22) u38 38),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6721 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2500,Z7156,Z2500,Z2500⟩,Z3739⟩,⟨⟨Z681,(R (R (R Z5443 u38 38) u91 91) u100 100),Z681,Z681⟩,⟨(R u65 Z1692 65),(R Z6808 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7322 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5730 u38 38),Z897,Z897⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7589 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5002 u38 38) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z6014,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z7060,Z2334,Z2334⟩,⟨Z3563,(R Z7756 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z578 76),(R Z5296 u22 22),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1536 126),(R Z6743 u40 40),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2602,Z7194,Z2602,Z2602⟩,Z3824⟩,⟨⟨Z704,(R (R Z5479 u91 91) u107 107),Z704,Z704⟩,⟨(R (R Z1759 u100 100) u106 106),Z6832,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u57 Z2946 57),Z7398,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4614 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5769 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2080 u120 120),(R Z6941 u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3359,Z7615,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1202 56),Z6374,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2402,Z7084,Z2402,Z2402⟩,⟨Z3615,Z7800,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 Z1594 127),Z6762,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2643,Z7240,Z2643,Z2643⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R Z5546 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R Z6851 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z4922 u22 22) u91 91),Z194,Z194⟩,⟨Z1023,(R (R Z5802 u50 50) u107 107),Z1023,Z1023⟩,⟨Z2196,Z6984,Z2196,Z2196⟩,⟨Z3422,(R Z7693 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z386,(R (R (R Z5216 u22 22) u50 50) u91 91),Z386,Z386⟩,⟨(R (R Z1282 u90 90) u91 91),Z6614,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2461,Z7126,Z2461,Z2461⟩,⟨Z3663,Z7831,Z3663,Z3663⟩⟩,⟨⟨Z644,(R (R (R Z5413 u53 53) u90 90) u117 117),Z644,Z644⟩,⟨Z1646,Z6786,Z1646,Z1646⟩,⟨Z2664,Z7275,Z2664,Z2664⟩,Z4067⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1844 u40 40),(R Z6876 u40 40),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3105,Z7490,Z3105,Z3105⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4473 u100 100) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z5691 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1971 u118 118),Z6898,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u127 Z3247 127),Z7550,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z293,(R (R (R Z4962 u53 53) u91 91) u117 117),Z293,Z293⟩,⟨(R Z1125 u118 118),Z5954,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u76 Z2287 76),Z7037,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3472,(R (R Z7743 u28 28) u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5270 u22 22) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1481,Z6727,Z1481,Z1481⟩,⟨Z2504,(R Z7165 u40 40),Z2504,Z2504⟩,Z3756⟩,⟨⟨Z686,(R (R Z5459 u38 38) u91 91),Z686,Z686⟩,⟨(R u65 Z1700 65),Z6812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2832 56),(R Z7338 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4559 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z5741 u38 38) u50 50),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5012 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z6074,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2344 u125 125),Z7066,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3569,(R (R Z7761 u28 28) u40 40),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1547 u90 90),Z6748,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2611 u118 118),Z7200,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5484 u53 53) u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6837,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2951 121),Z7412,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5777 u50 50) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),Z6948,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z7625 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),Z5037,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6418,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2425 u63 63),Z7096,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3619,(R Z7809 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5375 u90 90) u106 106),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1614,Z6772,Z1614,Z1614⟩,⟨Z2647,(R Z7249 u28 28),Z2647,Z2647⟩,Z3898⟩,⟨⟨(R u71 Z749 71),(R Z5557 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z6858 u40 40),Z1820,Z1820⟩,⟨(R u57 Z3032 57),(R Z7450 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4928 u22 22) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z5818,Z1051,Z1051⟩,⟨Z2212,(R Z6994 u28 28),Z2212,Z2212⟩,⟨Z3428,(R Z7707 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5236 u22 22) u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6646,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7135 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3708,(R Z7844 u40 40),Z3708,Z3708⟩⟩,⟨⟨Z650,(R Z5423 u91 91),Z650,Z650⟩,⟨Z1652,Z6791,Z1652,Z1652⟩,⟨(R u56 Z2672 56),Z7293,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u76 Z796 76),(R (R Z5634 u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1899,Z6881,Z1899,Z1899⟩,⟨Z3116,Z7497,Z3116,Z3116⟩,(R (R (R Z4354 u53 53) u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4387 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z801 76),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1921 u117 117),Z6887,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3121,Z7515,Z3121,Z3121⟩⟩,⟨⟨Z247,(R (R Z4941 u38 38) u90 90),Z247,Z247⟩,⟨(R Z1073 u117 117),Z5830,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2245,Z7002,Z2245,Z2245⟩,⟨Z3446,Z7714,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R Z5242 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),Z6713,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,Z7148,Z2487,Z2487⟩,Z3719⟩,⟨⟨Z657,(R (R Z5431 u91 91) u100 100),Z657,Z657⟩,⟨Z1659,Z6799,Z1659,Z1659⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7299,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4496 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5708 u38 38) u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z6904,Z1977,Z1977⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7568 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4979 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5978,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7046,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3509,(R (R Z7749 u28 28) u40 40),Z3509,Z3509⟩⟩,⟨⟨Z519,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),Z519,Z519⟩,⟨(R Z1495 u125 125),Z6733,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),(R Z7178 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3761⟩,⟨⟨Z695,(R (R (R Z5467 u50 50) u91 91) u106 106),Z695,Z695⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7358 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4583 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R (R Z5756 u106 106) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2023 71),Z6932,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,Z7605,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R Z5019 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z6162,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2382 126),Z7073,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R Z7766 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5323 u53 53) u90 90) u91 91) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1559,(R Z6754 u28 28),Z1559,Z1559⟩,⟨Z2623,Z7216,Z2623,Z2623⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R Z5492 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,(R (R Z6843 u28 28) u40 40),Z1771,Z1771⟩,⟨(R u121 Z2957 121),Z7419,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R Z5791 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6964,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3385,Z7632,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5047 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z6514 u40 40),Z1235,Z1235⟩,⟨Z2431,Z7103,Z2431,Z2431⟩,⟨Z3644,(R Z7818 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z625,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z625,Z625⟩,⟨Z1635,Z6779,Z1635,Z1635⟩,⟨Z2656,(R Z7255 u28 28),Z2656,Z2656⟩,Z3923⟩,⟨⟨Z778,(R Z5591 u100 100),Z778,Z778⟩,⟨Z1828,Z6865,Z1828,Z1828⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7466,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4399 u50 50),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),Z808,Z808⟩,⟨Z1954,(R Z6891 u28 28),Z1954,Z1954⟩,⟨(R u126 Z3205 126),(R Z7524 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z285,(R (R Z4955 u38 38) u91 91),Z285,Z285⟩,⟨Z1107,(R Z5841 u50 50),Z1107,Z1107⟩,⟨Z2253,(R Z7017 u40 40),Z2253,Z2253⟩,⟨Z3452,(R Z7725 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6718,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2495,(R Z7153 u40 40),Z2495,Z2495⟩,Z3733⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5437 u50 50) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z6804,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7303,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4523 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z5718 u38 38) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6915,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7584,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4992 u100 100) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z6002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2325,Z7056,Z2325,Z2325⟩,⟨Z3522,(R Z7753 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z575 76),(R Z5290 u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u125 125),Z6740,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2589,Z7189,Z2589,Z2589⟩,Z3787⟩,⟨⟨Z701,(R (R Z5474 u91 91) u107 107),Z701,Z701⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z6829 u28 28),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u57 Z2940 57),(R Z7372 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4596 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z5764 u53 53) u106 106) u117 117),Z943,Z943⟩,⟨(R (R Z2077 u100 100) u120 120),Z6937,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3352,Z7610,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R Z5027 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z6318,Z1182,Z1182⟩,⟨(R u126 Z2394 126),Z7078,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3611,Z7792,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z591 76),(R Z5344 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u127 Z1583 127),(R Z6759 u40 40),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2638,(R Z7222 u40 40),Z2638,Z2638⟩,Z3862⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z6848,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u125 125),Z7436,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4696 u53 53) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z989 20),(R Z5797 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6969,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5209 u22 22) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z6562 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2443 127),Z7121,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3653,Z7827,Z3653,Z3653⟩⟩,⟨⟨Z632,(R (R (R Z5399 u53 53) u90 90) u117 117),Z632,Z632⟩,⟨Z1640,(R Z6783 u28 28),Z1640,Z1640⟩,⟨Z2661,Z7268,Z2661,Z2661⟩,(R Z4055 u22 22)⟩,⟨⟨(R u76 Z785 76),(R Z5603 u38 38),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1838,Z6870,Z1838,Z1838⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7481 u40 40),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4431 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1963,Z6895,Z1963,Z1963⟩,⟨(R u127 Z3242 127),(R Z7541 u40 40),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z290,(R Z4959 u91 91),Z290,Z290⟩,⟨Z1116,(R Z5855 u50 50),Z1116,Z1116⟩,⟨(R Z2264 u12 12),(R Z7029 u40 40),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3469,(R Z7737 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5262 u22 22) u38 38) u50 50),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1474,Z6724,Z1474,Z1474⟩,⟨Z2501,(R Z7158 u40 40),Z2501,Z2501⟩,Z3741⟩,⟨⟨Z683,(R (R (R Z5444 u91 91) u100 100) u106 106),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7325,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4547 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5734 u38 38) u53 53) u117 117),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z6922 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5003 u38 38) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z6018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,Z7061,Z2336,Z2336⟩,⟨Z3564,(R Z7757 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),Z6744,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u118 118),Z7195,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3828⟩,⟨⟨Z705,(R Z5481 u91 91),Z705,Z705⟩,⟨(R (R Z1760 u100 100) u106 106),Z6833,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4615 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5770 u53 53) u106 106) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6942,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3372,Z7616,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5032 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z6382 u40 40),Z1210,Z1210⟩,⟨Z2403,(R Z7090 u40 40),Z2403,Z2403⟩,⟨Z3616,Z7801,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u127 Z1595 127),Z6764,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2644,Z7241,Z2644,Z2644⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6853,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3020 57),(R Z7446 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4924 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u22 22),(R (R Z5805 u50 50) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2198,Z6985,Z2198,Z2198⟩,⟨Z3424,(R Z7694 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z387,(R (R Z5217 u22 22) u91 91),Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6622,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7130 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3666,Z7832,Z3666,Z3666⟩⟩,⟨⟨Z646,(R (R Z5419 u91 91) u100 100),Z646,Z646⟩,⟨Z1649,Z6787,Z1649,Z1649⟩,⟨Z2665,(R Z7278 u40 40),Z2665,Z2665⟩,Z4068⟩,⟨⟨(R u76 Z791 76),(R Z5617 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1871,(R Z6877 u40 40),Z1871,Z1871⟩,⟨Z3106,(R Z7491 u28 28),Z3106,Z3106⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4478 u100 100) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1973 u118 118),Z6899,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 Z3254 127),(R Z7557 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z294,(R Z4964 u91 91),Z294,Z294⟩,⟨(R Z1126 u118 118),Z5958,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z7038,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3500,(R Z7744 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5272 u22 22) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,Z6728,Z1484,Z1484⟩,⟨Z2505,(R Z7166 u40 40),Z2505,Z2505⟩,Z3757⟩,⟨⟨Z687,(R (R (R (R Z5460 u38 38) u53 53) u91 91) u117 117),Z687,Z687⟩,⟨(R u65 Z1701 65),(R Z6813 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7343 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4562 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7594 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),(R Z5014 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z6094,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2345 u125 125),Z7068,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,(R (R Z7762 u28 28) u40 40),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5313 u90 90) u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,Z6749,Z1553,Z1553⟩,⟨(R Z2612 u118 118),Z7202,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3835⟩,⟨⟨(R u7 Z714 7),(R Z5486 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z6839 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4643,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2089 57),(R Z6954 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7627,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5038 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6422,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2426 u63 63),(R Z7097 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3620,(R Z7810 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z599,(R (R (R Z5376 u50 50) u90 90) u106 106),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6773,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2648,(R Z7250 u28 28),Z2648,Z2648⟩,Z3899⟩,⟨⟨(R u71 Z751 71),(R Z5560 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6859,Z1821,Z1821⟩,⟨(R u57 Z3033 57),(R Z7451 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4931 u22 22) u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z5819 u53 53) u117 117),Z1054,Z1054⟩,⟨Z2213,(R (R Z6996 u28 28) u40 40),Z2213,Z2213⟩,⟨Z3430,Z7708,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5238 u22 22) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z6682 u40 40),Z1355,Z1355⟩,⟨Z2481,Z7138,Z2481,Z2481⟩,⟨Z3710,(R Z7845 u40 40),Z3710,Z3710⟩⟩,⟨⟨Z651,(R Z5424 u91 91),Z651,Z651⟩,⟨Z1654,Z6793,Z1654,Z1654⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7294,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R Z4082 u106 106)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1902,Z6883,Z1902,Z1902⟩,⟨Z3117,Z7499,Z3117,Z3117⟩,(R (R (R Z4356 u53 53) u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4388 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1923 u117 117),Z6888,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3200 126),(R Z7517 u40 40),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4948 u53 53) u90 90) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1075 u117 117),(R (R Z5833 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2247,Z7006,Z2247,Z2247⟩,⟨Z3447,Z7715,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6714,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2488,Z7149,Z2488,Z2488⟩,Z3725⟩,⟨⟨Z663,(R (R Z5432 u38 38) u91 91),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7300,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4498 u53 53) u100 100) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z5710 u38 38) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z6906,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7578 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4984,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5986,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7048 u40 40),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3512,(R Z7750 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5283 u22 22) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1496 u125 125),Z6735,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),Z7180,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨Z696,(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),Z696,Z696⟩,⟨Z1714,(R Z6819 u28 28),Z1714,Z1714⟩,⟨(R u56 Z2885 56),(R Z7359 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4216 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4590 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z924 20),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2024,Z6933,Z2024,Z2024⟩,⟨Z3335,(R Z7607 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),(R Z5022 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z6202,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2384 126),Z7074,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3593,(R Z7768 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5325 u90 90) u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1574,Z6756,Z1574,Z1574⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩,Z3859⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5495 u50 50) u53 53) u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z6844 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2961 121),Z7421,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2151,Z6965,Z2151,Z2151⟩,⟨Z3386,(R (R Z7647 u28 28) u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5052 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z6526,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z2435 127),Z7104,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3645,(R Z7823 u40 40),Z3645,Z3645⟩⟩,⟨⟨Z628,(R Z5392 u90 90),Z628,Z628⟩,⟨Z1637,Z6780,Z1637,Z1637⟩,⟨Z2657,Z7262,Z2657,Z2657⟩,(R Z3931 u38 38)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5594 u53 53) u100 100) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1832,Z6866,Z1832,Z1832⟩,⟨Z3071,(R Z7469 u40 40),Z3071,Z3071⟩,(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z5670 u100 100) u106 106),Z811,Z811⟩,⟨Z1955,Z6892,Z1955,Z1955⟩,⟨(R u126 Z3206 126),(R (R Z7526 u28 28) u40 40),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z287,(R (R Z4956 u91 91) u106 106),Z287,Z287⟩,⟨Z1108,(R (R Z5843 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2254,Z7020,Z2254,Z2254⟩,⟨Z3454,Z7727,Z3454,Z3454⟩⟩,⟨⟨Z436,(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z6719,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2497,Z7154,Z2497,Z2497⟩,Z3735⟩,⟨⟨Z679,(R Z5438 u91 91),Z679,Z679⟩,⟨(R u1 Z1675 1),Z6805,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7305,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4114⟩⟩,⟨⟨⟨Z35,(R (R Z4530 u38 38) u50 50),Z35,Z35⟩,⟨(R u65 Z856 65),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7586,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4995 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z6006,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2330,(R Z7058 u28 28),Z2330,Z2330⟩,⟨Z3524,(R (R Z7754 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5292 u22 22) u50 50),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1530 126),Z6741,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2590,Z7191,Z2590,Z2590⟩,Z3789⟩,⟨⟨Z702,(R (R (R Z5475 u50 50) u91 91) u107 107),Z702,Z702⟩,⟨Z1744,Z6830,Z1744,Z1744⟩,⟨(R u57 Z2941 57),(R Z7378 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4602 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,(R Z5766 u106 106),Z956,Z956⟩,⟨(R Z2078 u100 100),Z6938,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,(R Z7613 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z333 71),Z5029,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1187 20),Z6342,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2396 u106 106),Z7080,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3613,(R Z7798 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z592 76),(R Z5347 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1588 127),Z6760,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2640,Z7223,Z2640,Z2640⟩,Z3863⟩,⟨⟨(R u71 Z739 71),(R (R Z5536 u38 38) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z6849,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7437,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4715 u53 53) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6976,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3413,(R Z7690 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5211 u22 22) u38 38) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z6602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2449 u107 107),(R Z7123 u40 40),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3656,Z7828,Z3656,Z3656⟩⟩,⟨⟨Z635,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z635,Z635⟩,⟨Z1643,Z6784,Z1643,Z1643⟩,⟨Z2662,Z7270,Z2662,Z2662⟩,(R Z4056 u22 22)⟩,⟨⟨Z787,(R (R (R Z5604 u38 38) u53 53) u117 117),Z787,Z787⟩,⟨(R Z1839 u40 40),(R Z6874 u40 40),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7484,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4434 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R (R Z5678 u100 100) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1965,(R Z6896 u40 40),Z1965,Z1965⟩,⟨(R u127 Z3243 127),(R Z7547 u40 40),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z291,(R (R Z4960 u50 50) u91 91),Z291,Z291⟩,⟨Z1119,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1119,Z1119⟩,⟨(R Z2266 u12 12),Z7032,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3470,(R Z7739 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1476,Z6725,Z1476,Z1476⟩,⟨Z2502,Z7161,Z2502,Z2502⟩,Z3752⟩,⟨⟨Z684,(R (R Z5447 u91 91) u100 100),Z684,Z684⟩,⟨(R u65 Z1695 65),Z6810,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7330,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R (R Z4195 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4554 u106 106) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5736 u38 38),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6923,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5007 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z6022,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,(R Z7063 u40 40),Z2339,Z2339⟩,⟨Z3566,(R (R Z7759 u28 28) u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5301 u22 22) u50 50),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1542 126),Z6745,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u118 118),(R Z7197 u40 40),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3829⟩,⟨⟨(R u7 Z707 7),(R (R Z5482 u50 50) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6834 u40 40),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7404,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4236 u22 22)⟩⟩,⟨⟨⟨Z88,Z4623,Z88,Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5772 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6944,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3373,(R Z7623 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z6394,Z1222,Z1222⟩,⟨Z2423,Z7091,Z2423,Z2423⟩,⟨Z3617,(R Z7803 u40 40),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1600 u91 91),Z6768,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2645,(R Z7243 u40 40),Z2645,Z2645⟩,Z3875⟩,⟨⟨(R u71 Z746 71),(R Z5549 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6856,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),(R (R Z7448 u28 28) u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4291 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4926 u22 22) u38 38),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2207,Z6989,Z2207,Z2207⟩,⟨Z3425,(R Z7695 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5218 u22 22) u53 53) u91 91) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6634 u40 40),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7132 u28 28) u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3670,(R Z7834 u40 40),Z3670,Z3670⟩⟩,⟨⟨Z647,(R (R Z5421 u91 91) u106 106),Z647,Z647⟩,⟨Z1650,(R Z6788 u40 40),Z1650,Z1650⟩,⟨Z2666,(R Z7283 u40 40),Z2666,Z2666⟩,Z4071⟩,⟨⟨Z794,(R (R (R Z5621 u53 53) u107 107) u117 117),Z794,Z794⟩,⟨(R (R Z1894 u38 38) u53 53),Z6878,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3114,Z7494,Z3114,Z3114⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4486 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5696 u50 50) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u118 118),Z6900,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 Z3255 127),(R Z7558 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z295,(R Z4967 u100 100),Z295,Z295⟩,⟨(R Z1127 u118 118),Z5962,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2295,Z7040,Z2295,Z2295⟩,⟨Z3501,(R Z7745 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,Z6729,Z1485,Z1485⟩,⟨Z2506,Z7168,Z2506,Z2506⟩,Z3758⟩,⟨⟨Z689,(R (R (R Z5464 u91 91) u106 106) u107 107),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2868 127),Z7351,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4201 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4570 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z6927 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7595 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5015 u50 50) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z6138,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2346 u125 125),Z7069,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3572,(R Z7763 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1554,Z6750,Z1554,Z1554⟩,⟨Z2613,Z7204,Z2613,Z2613⟩,Z3837⟩,⟨⟨(R u7 Z716 7),(R (R Z5488 u50 50) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1766,(R Z6840 u28 28),Z1766,Z1766⟩,⟨(R u121 Z2953 121),Z7415,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2095 57),Z6960,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7628,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z361 71),Z5040,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),Z6442,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2427 u63 63),Z7099,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3632,(R Z7811 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z609,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6774 u40 40),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2649,(R (R Z7252 u28 28) u40 40),Z2649,Z2649⟩,(R Z3911 u90 90)⟩,⟨⟨Z758,(R (R Z5568 u53 53) u117 117),Z758,Z758⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,⟨(R u57 Z3034 57),Z7454,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4932 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5821,Z1060,Z1060⟩,⟨Z2242,(R Z6997 u28 28),Z2242,Z2242⟩,⟨Z3441,Z7709,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R Z5239 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z6686 u40 40),Z1358,Z1358⟩,⟨Z2482,Z7143,Z2482,Z2482⟩,⟨Z3713,(R Z7846 u40 40),Z3713,Z3713⟩⟩,⟨⟨Z652,(R (R Z5425 u50 50) u91 91),Z652,Z652⟩,⟨Z1655,Z6795,Z1655,Z1655⟩,⟨(R u20 Z2675 20),Z7295,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4083 u106 106)⟩,⟨⟨Z798,(R Z5641 u50 50),Z798,Z798⟩,⟨Z1908,Z6884,Z1908,Z1908⟩,⟨Z3118,Z7500,Z3118,Z3118⟩,(R Z4362 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28955 ok28955)
