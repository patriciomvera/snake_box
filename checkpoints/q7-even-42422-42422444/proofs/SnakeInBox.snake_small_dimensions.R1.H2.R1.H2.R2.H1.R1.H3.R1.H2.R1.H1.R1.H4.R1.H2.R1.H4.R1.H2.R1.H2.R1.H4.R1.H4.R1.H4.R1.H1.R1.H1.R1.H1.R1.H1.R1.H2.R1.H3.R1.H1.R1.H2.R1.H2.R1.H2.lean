import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1071957877390688292) (lf 90117)) (node (lf 6644097059) (lf 3489988632) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 94565114118188) (lf 15369543875) (lf 15369543875)) (node (lf 598057) (lf 9150612001129799385178) (lf 598057) (lf 598057))) (node (node (lf 1663115) (lf 9060401176) (lf 936857586492899398) (lf 1663115)) (node (lf 24741897609229) (lf 1035947767908483096) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 1117004865827602484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958565) (lf 8781343810401557757964) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 9060286516) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 918820093004709916) (lf 105564995960976) (lf 105564995960976)) (node (lf 118761350267028) (lf 9150611981338590085174) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260681) (lf 7674638249566820237332) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521677) (lf 1117004865827602443) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559197) (lf 7114129448) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 119855223881800) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244337) (lf 828753601236353050) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3482023) (lf 891813892429758502) (lf 1138823)) (node (lf 55528894341157) (lf 1026915279751708696) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 8265123224305089069100) (lf 126457193447558) (lf 126457193447558)) (node (lf 892973) (lf 123153758896224) (lf 892973) (lf 892973))) (node (node (lf 7527046280383705464964) (lf 918820090991050763) (lf 999907982081310788) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 819740897712603164) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 123153758814260) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136356019617974) (lf 999892585160196108) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004465157) (lf 918834384642424843) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461588500) (lf 85770363551772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769369) (lf 8043699256020504772672) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 828750302432985110) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 1008926172627337306) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028272) (lf 1008926169741606952) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1008918473160179788) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 7674737340853250474026) (lf 1409392645)) (node (lf 10846928735012546469922) (lf 100062672109592) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5973286981) (lf 1035922480751755308) (lf 5973286981) (lf 5973286981)) (node (lf 16040902830) (lf 101166210834470) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 105562444922920) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 9150359765465805717532) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 100061330079798) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 7674755338759085572108) (lf 893021) (lf 893021))) (node (node (lf 100065692762246) (lf 105562176667712) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642841239) (lf 4832264232) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 981890280339488832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7674593214670058078230) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 8456585256) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927751) (lf 1026932872340865100) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 7674728328156437577760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151877) (lf 136348502523915) (lf 7969885249331675054128) (lf 4899151877)) (node (lf 335911) (lf 7114129432) (lf 335911) (lf 335911)) (node (lf 927853687049044106) (lf 105560230330420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 663569) (lf 9329164328) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 8486367050803601473564) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 1026920777310191670) (lf 123159329734800) (lf 123159329734800)) (node (lf 3187075) (lf 8781343814799604269076) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 123154631229512) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16644571321) (lf 100062672109608) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 1035940071326974024) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 126452293746699) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 9150404810258172526636) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 123153758814294) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424599) (lf 828755800930730020) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 8781541981979301953572) (lf 155659)) (node (lf 15235063971) (lf 5771690008) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 8265060173910305767468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 58830516477995) (lf 1035947769519194202) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 123151744958475) (lf 936859785516154954) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 1035951066443415576) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 125351037157428) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7453205258689818394636) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 125351036878859) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8265123215508996046876) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 100064014712886) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 123151745466379) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823350956079) (lf 981896874993221672) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345375905) (lf 1117015860944044104) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391797) (lf 7674611231267590848538) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3424627) (lf 122058140074022) (lf 1204363)) (node (lf 125905692565637) (lf 4832264216) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 9150566939844758159404) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 125352782151780) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 1026906483658555403) (lf 7969930297422576746566) (lf 385041)) (node (lf 103915728511117) (lf 1008892084880736284) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1117019159478976564) (lf 7449747535) (lf 7449747535)) (node (lf 141303956299961) (lf 8781442889593360089100) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312389) (lf 1008906381149601846) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 864785690750451752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833497) (lf 918839885556187200) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 119855223881768) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 112158642454604) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 7305703374689027883040) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 855785096081817648) (lf 4630814725)) (node (lf 127005875298467) (lf 981890277923356696) (lf 127005875298467) (lf 127005875298467)) (node (lf 729161) (lf 100060390408244) (lf 729161) (lf 729161)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 9060401192) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1008892084880834588) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1035927976699035702) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 999917873928011788) (lf 1941693) (lf 1941693))) (node (node (lf 1677910037) (lf 1026926274868150283) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 123151745187880) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 9150593972437638709312) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473693) (lf 828759098526138390) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 94562832252972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808136231) (lf 1117004865827848268) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 999913477223612448) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989885655154692) (lf 9328459800) (lf 999917876343930928) (lf 1188989885655154692)) (node (lf 401449) (lf 1008918473160097816) (lf 401449) (lf 401449)) (node (lf 1679437) (lf 5771952180) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 94567328710700) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 918820090991411228) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586579) (lf 8265123229802647207990) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 7231844334202947633172) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 126450682888203) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259547) (lf 981890277923356712) (lf 12819259547) (lf 12819259547)) (node (lf 53332555735073) (lf 119852807929928) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162411) (lf 999907978994302998) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 136347898544139) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 8043645201829859950636) (lf 15235342531) (lf 15235342531)) (node (lf 991335) (lf 126450951569494) (lf 991335) (lf 991335)) (node (lf 3277145) (lf 7010555471708161441828) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 1071978768111616036) (lf 548883)) (node (lf 12013887651) (lf 136347495235608) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 918828890439909420) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288167125515646877738) (lf 8486529217773582450784) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112710479126669) (lf 136348502523928) (lf 1071971072872398928) (lf 112710479126669)) (node (lf 11068532857727317475340) (lf 125351439925272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 1008926169741606964) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800663) (lf 7453223273088327909388) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 136348502523956) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8412724189696705167388) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 981890277923422272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 999907978860085268) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 7114244107) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 1117004865827602472) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564843680) (lf 125352782102600) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522869) (lf 999917874867535898) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3375481) (lf 7969885243834116915238) (lf 1597587)) (node (lf 125355399856260) (lf 125351036878872) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416071) (lf 1008900881645305900) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 136347898544234) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 85770362912779) (lf 8781623065464292442182) (lf 647215)) (node (lf 6936768500368374268044) (lf 85770363011100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 136347898544180) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477880) (lf 936849886958714892) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 47830836387863) (lf 100062672109579) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 981879282806915112) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374922) (lf 105560230510656) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3408153) (lf 6272631657866327261206) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 123153758814248) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 981896876067078220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359043) (lf 882806692772347936) (lf 3359043) (lf 3359043)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 972878686393663536) (lf 11074183301)) (node (lf 1035927981061849222) (lf 105560230330392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 1026920777309929524) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449747505) (lf 6124985642184786214924) (lf 7449747505) (lf 7449747505))) (node (node (lf 7600842271574581133446) (lf 126452897726504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8043600157037493141532) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 8043699250522946633782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884832141374) (lf 828744804740546580) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 48930482233365) (lf 1116998268757737483) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 136347495333928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1035933474525855808) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 8781442895090918227990) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 1035953265466703883) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 1116987273641361452) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 1026940568519524438) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 6494001601647080685604) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 100064618266648) (lf 909831590682116158) (lf 1138699)) (node (lf 10994736874783047434250) (lf 119852807929880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 126450682888244) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023651) (lf 828744804203675660) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 4362477585) (lf 1026906483658915868) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 9150566945342316298294) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 999887088138846228) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 9060728904) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222563482) (lf 1116998268757737512) (lf 104466222563482) (lf 104466222563482)) (node (lf 1585320401323032608) (lf 7114244168) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309867) (lf 999913476552523798) (lf 3309867) (lf 3309867))) (node (node (lf 8265006124671624773776) (lf 85766739034136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 991333) (lf 136347898544214) (lf 991333) (lf 991333)) (node (lf 3473755) (lf 999895885305741348) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7674638259462424887334) (lf 1138821)) (node (lf 55528357404707) (lf 94562832187416) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736550504854519879) (lf 1035922479141011500) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7315742797) (lf 1035951066711900256) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 85764591550475) (lf 7674737351848366751806) (lf 112711552835717)) (node (lf 97318390292621) (lf 8456585240) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 119855223881780) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986667575) (lf 7305658327697637818380) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 8456142859) (lf 29138736029715) (lf 29138736029715)) (node (lf 29140480991253) (lf 1008892086894460956) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 105560230395968) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 7305604289999667413014) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 8456421387) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 125351037157416) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 136347495776328) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 7969732118148251156512) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106501) (lf 3506553) (lf 7305703380186586021930) (lf 106501)) (node (lf 30239321546787) (lf 8456142872) (lf 30239321546787) (lf 30239321546787)) (node (lf 598087) (lf 9150611975841031946284) (lf 598087) (lf 598087)) (node (lf 7449927727) (lf 936825696562053132) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302673) (lf 9328558120) (lf 999917878491414608) (lf 1302673)) (node (lf 8707709974640019669132) (lf 8043555121041219354652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 8486367065097252634678) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 7305793435686459179020) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044239291965458) (lf 100064618856502) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388194831515674) (lf 8412697187890150195264) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 999889287296352278) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 119855223881739) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 125352782102568) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062975421309026468) (lf 8486511192379956658252) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 122058140024864) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3506559) (lf 7305793455477668479024) (lf 1237127)) (node (lf 2751782949) (lf 119852807815192) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 105557948629044) (lf 113813212455107) (lf 113813212455107)) (node (lf 958563) (lf 7010429357724455305228) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 136348502523944) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 864776896133988380) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 9150503894947532996662) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 999881590580625428) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 9060401224) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 981884780365135912) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195679) (lf 112155958018120) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 972878684648833046) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919820304) (lf 126450951569419) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644392003) (lf 8043600165833586163756) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846534) (lf 1026943867054456918) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 7969741127546529169444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 614411) (lf 4832034827) (lf 909834889216999492) (lf 614411)) (node (lf 783720904639398026) (lf 136347495612440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947140) (lf 981896874993221684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 85770363273244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161584277) (lf 1008906379203444790) (lf 14161584277) (lf 14161584277)) (node (lf 3383707) (lf 7305649324896429572116) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 981896878281670732) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581245) (lf 119852807815208) (lf 1581245) (lf 1581245)) (node (lf 141302345490649) (lf 1026940568519524424) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 6272613645666841002010) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1035913683047514136) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 981879282807144492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8120999977) (lf 9150593986731289870426) (lf 8120999977) (lf 8120999977)) (node (lf 3375457) (lf 909828290805055524) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 7674728330355460833316) (lf 155653)) (node (lf 11208532131) (lf 105557411561496) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 1116987273641525292) (lf 15369609413) (lf 15369609413)) (node (lf 8120770601) (lf 1026940570264436826) (lf 8120770601) (lf 8120770601))) (node (node (lf 1155085) (lf 119855827861528) (lf 972886383511928902) (lf 1155085)) (node (lf 26941055082509) (lf 119853881704472) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 112158642372660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958517) (lf 6272613637970259607564) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 9328721972) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 9150503880653881835548) (lf 105564995944592) (lf 105564995944592)) (node (lf 14094467220) (lf 1026920779055136822) (lf 14094467220) (lf 14094467220)) (node (lf 3293449) (lf 8781442893991406600212) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 112158642372619) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 136347495497768) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1026943867054456904) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260721) (lf 7231889373497756303386) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3506545) (lf 909828290939273254) (lf 1204359)) (node (lf 55528357404677) (lf 94565113888792) (lf 55528357404677) (lf 55528357404677)) (node (lf 126457663250566) (lf 8412697176895033917484) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315693645) (lf 1117015861346893920) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980976582794) (lf 85767678558219) (lf 7969930296323065118788) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 864776894657396764) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 125351439925300) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7305703363693911605260) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 100064618528822) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 1116978477951549468) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 8265060184905422045248) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326229) (lf 7231844335302459260950) (lf 3326229) (lf 3326229))) (node (node (lf 846764701413179532) (lf 1026940570868416602) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028256) (lf 1026940568519524392) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1026932871938097228) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7674593220167616217120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 7969885246033140170794) (lf 2483134469)) (node (lf 10847144907794660253730) (lf 100064014286872) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 598085) (lf 1116987273641803820) (lf 598085) (lf 598085)) (node (lf 131407076245678) (lf 14899675259) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 9060286504) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 819740897712701468) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 981884780365283382) (lf 16040845519) (lf 16040845519)) (node (lf 1711434936395595868) (lf 999910177346502668) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100066162565254) (lf 105558888153099) (lf 100066162565254) (lf 100066162565254)) (node (lf 100617327796375) (lf 112155286732840) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 8412724209487914467392) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375389) (lf 999890386807996438) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 136347898544168) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 1026932873683042380) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 7674737335355692335136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2751668241) (lf 85770966892568) (lf 999907980739133488) (lf 2751668241)) (node (lf 3288670245) (lf 136347495497752) (lf 3288670245) (lf 3288670245)) (node (lf 981897982156300426) (lf 1116998268757737524) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 864776897476165660) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 100062672371766) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 6125039689778361270292) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 125353386082376) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819341467) (lf 1116992771199516712) (lf 12819341467) (lf 12819341467)) (node (lf 123160269275294) (lf 112157300195400) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 7969876227838769135638) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 136347495776267) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 819749698637578284) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 125351439925334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 7305676355290286866468) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 7969930278730879074340) (lf 286731)) (node (lf 11476983971) (lf 123151745089560) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 8412634126500250615852) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609034) (lf 1117012562409242714) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000833945388945089052676) (lf 125353386082328) (lf 972888582535184458) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 123152416636952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871749) (lf 7114244148) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147479) (lf 6493992581253686394892) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 126452897726516) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 8412697168098940895260) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788998) (lf 1116992771602710582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 125351037157387) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 1008918473160097832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909264) (lf 123153758814280) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 7969759136447480545306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3473779) (lf 1071957877524906022) (lf 1335435)) (node (lf 94569074278532) (lf 112155286732824) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 981879285223211052) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 1117018060370149476) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 1035913683047514123) (lf 999913479773749318) (lf 647185)) (node (lf 130304007577741) (lf 1026906483658653724) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 126452293746740) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 882806691430170636) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 1008906378532012043) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 94562832187432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 981890277923536960) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 999887088273063958) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 1026943867054456872) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778560549) (lf 8265123241897275113548) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 7674638256163890004000) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 891813893100847152) (lf 10000375941)) (node (lf 127005875364007) (lf 1008911876090232856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 100061329932340) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 5682263784414951669772) (lf 909421) (lf 909421))) (node (node (lf 1433759) (lf 119852807553035) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1026906483658752028) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 100062672257078) (lf 5436448841) (lf 5436448841)) (node (lf 17181802684) (lf 1071978766501003276) (lf 17181802684) (lf 17181802684))) (node (node (lf 2214797335) (lf 1035933474257109003) (lf 2214797335) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 125351036878888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 1008911878103760960) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 7305703369191469744150) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732825) (lf 1117015860944044043) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 1008900880973856812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 112158642618444) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 8781587015776552484896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728896516) (lf 94567060045848) (lf 8781623053369664536624) (lf 1188989886728896516)) (node (lf 1400875) (lf 1026932871938015256) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 119852807815220) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 6051207673089068548108) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 85767678918684) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 8412697182392592056374) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 7305631310497920057364) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 7114129419) (lf 14698127515) (lf 14698127515)) (node (lf 12819194011) (lf 1008911876090232872) (lf 12819194011) (lf 12819194011)) (node (lf 53332287299617) (lf 123151745466440) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179))) (node (node (lf 864779649745649808) (lf 136348771008632) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 8265006130714777223212) (lf 14161633475) (lf 14161633475)) (node (lf 843849) (lf 126452293746774) (lf 843849) (lf 843849)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 828755801064947750) (lf 548899)) (node (lf 15235113123) (lf 8456044568) (lf 15235113123) (lf 15235113123)) (node (lf 12027664488512367419458) (lf 981879282807259180) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1941613) (lf 1026943867457142880) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 136347495104523) (lf 122060287705176) (lf 112711552868493)) (node (lf 11068532859376786243596) (lf 125352782102552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724033677) (lf 1026940568519524404) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 7969732107153134878732) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 136347495333899) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8486511165991677591580) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1008911876090298432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8781587009179482718228) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 136348502523990) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 112158642372648) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214162190496) (lf 126450951569480) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359031) (lf 6125057710773940551712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3408249) (lf 999907980068044838) (lf 1597603)) (node (lf 1026915284114751620) (lf 126450682724376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416071) (lf 9150593961442522431532) (lf 5436416071) (lf 5436416071)) (node (lf 7449960551) (lf 693631316683603980) (lf 7449960551) (lf 7449960551))) (node (node (lf 9961593105864873607178) (lf 94560953106443) (lf 1071978770393317446) (lf 9961593105864873607178)) (node (lf 8707709976289488486564) (lf 774704901304713244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 864791188845625398) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315055288) (lf 972878683977744396) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832447000599) (lf 1116992772206690358) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1008900880973791272) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388745191374874) (lf 1116998268757917760) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3424537) (lf 6493992586751244533782) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 1035953265466703912) (lf 141300197744817) (lf 141300197744817)) (node (lf 129757741859012) (lf 9150566957436944203852) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178821) (lf 891813892027105312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 122058140155952) (lf 13221666949)) (node (lf 1035927981531652230) (lf 105561572507672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 100062672109620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 892977) (lf 6272559594774731063308) (lf 892977) (lf 892977))) (node (node (lf 1187857) (lf 126450682626059) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8264961085922410414108) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884832075838) (lf 7305586274501646270484) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5972893717) (lf 105562176995392) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 8456142888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1116998268758081600) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 125351439925259) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 94566456131628) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 119853881704534) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 828753601907441700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106507) (lf 105562176487448) (lf 972881985465417790) (lf 106507)) (node (lf 11745468587) (lf 123151745466392) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 7114129460) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 14027202705) (lf 14027202705)) (node (lf 91880723694654925561987088) (lf 1035913683047874588) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 981884782781349942) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 8781370836397368541204) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 112155958018059) (lf 1286173) (lf 1286173)) (node (lf 104466222497946) (lf 105561572507688) (lf 104466222497946) (lf 104466222497946)) (node (lf 1585320401054597152) (lf 136347495612488) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 999917874599100438) (lf 3375405) (lf 3375405))) (node (node (lf 1008911880453079184) (lf 85767678558232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530236715075) (lf 864785694911365164) (lf 55530236715075) (lf 55530236715075)) (node (lf 827465) (lf 8412724223781565628506) (lf 827465) (lf 827465)) (node (lf 3490139) (lf 8781442902787499622436) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7969786164642314584102) (lf 1204357)) (node (lf 29140078370853) (lf 94563771711512) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504854511682) (lf 94565114232876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742765) (lf 9150621011627589025888) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 85771235426332) (lf 7969885257028256448574) (lf 112711552966797)) (node (lf 130304007577771) (lf 136347898544152) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 1026943867054456884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 864791193073483830) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 1026906484061798428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882073) (lf 1116998268757803072) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 7969687076654419230742) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 9329164374) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144030826654) (lf 126450683002920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459523) (lf 8456585288) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 999889287967440928) (lf 3244351) (lf 3244351)))) (node (node (node (lf 172037) (lf 3539321) (lf 7969786166841337839658) (lf 172037)) (node (lf 56627600613411) (lf 100060390408216) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933703852101) (lf 1026915281496997932) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735119) (lf 765696607303057434) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433745) (lf 100064618266664) (lf 1071978771064406096) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8264916049926136627228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 864791191127326774) (lf 14966972619) (lf 14966972619)) (node (lf 1007723) (lf 7674737324360576057356) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 105562176553024) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 94566456066088) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 8486484164185122619456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 6494001593950499291158) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 119856096591962) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 1117019159478976552) (lf 106115557105825) (lf 106115557105825)) (node (lf 129757741613220) (lf 1008918473831350348) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162439) (lf 1071957877122252832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3539327) (lf 7674728336952530599984) (lf 1368199)) (node (lf 2751782949) (lf 123151745351704) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 981890277923356724) (lf 120410416455883) (lf 120410416455883)) (node (lf 958547) (lf 7231790286609372577804) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 136347495235595) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 8043645193033766928412) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 918834387998048310) (lf 114912791199888) (lf 114912791199888)) (node (lf 17248821441) (lf 5903651739295679725588) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404098780955983101962) (lf 9328836680) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136352328261814) (lf 1008906378532012072) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373646) (lf 981896874993221704) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227941) (lf 122058139942934) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 1117019160485757030) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97322144410151951708749891) (lf 8264961094718503436332) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846502) (lf 1035951066443415638) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 999890387747520548) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155211) (lf 9328721944) (lf 936856486981271620) (lf 1155211)) (node (lf 1417261) (lf 8456421400) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1008918473160097844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 94566456066059) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 8043699236229295472668) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564237461) (lf 9150593966940080570422) (lf 14564237461) (lf 14564237461)) (node (lf 3178761) (lf 7969732111551181389844) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 1008918473160097803) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548461) (lf 123151745351720) (lf 1548461) (lf 1548461)) (node (lf 123710025179297) (lf 1035947767908483144) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506477) (lf 828750302701420570) (lf 3506477) (lf 3506477))) (node (node (lf 2885984291) (lf 85769020735512) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 1008900880974020652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778593321) (lf 1008926171754922074) (lf 6778593321) (lf 6778593321)) (node (lf 3408225) (lf 936849888569327652) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 7674737337554715590692) (lf 286725)) (node (lf 11476967587) (lf 4832165912) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 94566456295468) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801099) (lf 1035947768177016922) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217707533) (lf 119852807421963) (lf 122059079745606) (lf 42334217707533)) (node (lf 59926672416805) (lf 119855223881752) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 119852807929908) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 828750301761896460) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 9060401204) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1008892084881113116) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 1035927978309894198) (lf 14497120404) (lf 14497120404)) (node (lf 3326217) (lf 972878684514615316) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 119852807929867) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 8456306728) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1035951066443415624) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277107) (lf 7305676349792728727578) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335431) (lf 3359091) (lf 936849888703545382) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1116987273641295896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 8486484153190006341676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 9150621013826612281444) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980775231620) (lf 981870486713761803) (lf 999913479639531588) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 85766739132444) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1117018059967332404) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 7453277316283856453644) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836929063844724740) (lf 981884783385329718) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 94561490010152) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438467608) (lf 8412634137495366893632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162391) (lf 7305631311597431685142) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 119853881704488) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 112157300277324) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 999890387479085088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8781559999676346351658) (lf 4630618117)) (node (lf 10847144912193109426215) (lf 105557948629016) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5973352521) (lf 94566456573996) (lf 5973352521) (lf 5973352521)) (node (lf 16040706222) (lf 122059750285392) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302663) (lf 9328721960) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 85766739230748) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 1008906378532159542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105581) (lf 8781559983183671934988) (lf 2105581) (lf 2105581))) (node (node (lf 819742003734659206) (lf 981890277923356683) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 5771788328) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 8486511185782886891584) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391773) (lf 6494019608349008805910) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 123154362876000) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 819749693805723692) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6912794663) (lf 1035940071595622476) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899282969) (lf 9060024344) (lf 8781541988576371720240) (lf 4899282969)) (node (lf 3288670245) (lf 8456306712) (lf 3288670245) (lf 3288670245)) (node (lf 981896882577490058) (lf 105561572507700) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007715) (lf 999880490532110348) (lf 1007715) (lf 1007715))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1116992771199778870) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 6272613642368306118676) (lf 3227907) (lf 3227907))) (node (node (lf 10671595675) (lf 125353654517832) (lf 10671595675) (lf 10671595675)) (node (lf 12684976283) (lf 105557948629032) (lf 12684976283) (lf 12684976283)) (node (lf 122610177917086) (lf 1117004865827602504) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 8456585227) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 864785691287486508) (lf 13624729795) (lf 13624729795)) (node (lf 843877) (lf 1117018059967332438) (lf 843877) (lf 843877)) (node (lf 3539287) (lf 7969759141945038684196) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 999913477492047908) (lf 548875)) (node (lf 12013854883) (lf 125351036780568) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 918828889097732140) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 119855224012890) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 972891881070067792) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 123153758814232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 136347495612468) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 828752500785184780) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 126450682724363) (lf 12013723795) (lf 12013723795)) (node (lf 11289650596080848748562) (lf 981870487788011548) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12618104419557713788950) (lf 918839882200711232) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260685) (lf 7674737328758622568468) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 126452897726550) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11732417495893667069982) (lf 1026932871938015272) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976446263456) (lf 125351439925320) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473717) (lf 972878684917268506) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3506547) (lf 7674728331454972461094) (lf 1597579)) (node (lf 125355869642914) (lf 5771788312) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528773) (lf 8412724198492798189612) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 1117019159479009382) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 85769020735499) (lf 8781587036667273412678) (lf 385055)) (node (lf 103915460010125) (lf 1035913683047612444) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 136347495776308) (lf 7449731147) (lf 7449731147)) (node (lf 141303956054201) (lf 891813890684928012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 1035927976698888203) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 918828887084204072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 1008911876090413120) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 8781370837496880168982) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 119855827992666) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1035951066443415592) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 8412697194487219961932) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 7969786161343779700768) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 909828291610361904) (lf 11074117765)) (node (lf 819750800901554310) (lf 1026926274868150296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 981884780365135924) (lf 50033081294923) (lf 50033081294923)) (node (lf 909393) (lf 5903624713299868942348) (lf 909393) (lf 909393))) (node (node (lf 1695903) (lf 123154362794024) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1116978477548339228) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1116992771199664182) (lf 6510223437) (lf 6510223437)) (node (lf 1720444884832141422) (lf 5903633724897170210836) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893719) (lf 105560230330379) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 126450682724392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1026926275271098432) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 7969786155846221561878) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777241) (lf 123153758814219) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933327044768) (lf 1026915279751774252) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526567) (lf 1117004866230616140) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 999917875270189088) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188989886728962052) (lf 94560952975371) (lf 1071978768916922416) (lf 1188989886728962052)) (node (lf 10994466657705893576714) (lf 112157300195352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140427) (lf 123151745351732) (lf 51132727140427) (lf 51132727140427)) (node (lf 679987) (lf 6272568601973985820684) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 981870486714122268) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 8486484158687564480566) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 136348502523976) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 1026926274868150312) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401323098192) (lf 125351037157448) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 7969903249436533407766) (lf 3244331) (lf 3244331))) (node (node (lf 1008894837821505680) (lf 85764591550488) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 8412580083304722071596) (lf 15235375299) (lf 15235375299)) (node (lf 843817) (lf 136347495776342) (lf 843817) (lf 843817)) (node (lf 3391835) (lf 7453277329477995986980) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506539) (lf 828759099599880230) (lf 9518817198302440800260)) (node (lf 8338730055520019054755) (lf 94561490010136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347394) (lf 1008900880974135340) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 893035) (lf 9150612004428334268512) (lf 893035) (lf 893035))) (node (node (lf 95118293049477) (lf 9060728856) (lf 1071975470918910040) (lf 95118293049477)) (node (lf 97318390292645) (lf 126452293746712) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 119853881704500) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 6494001588452941152268) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 136348770959412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1008892085552283676) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 1026926274868215872) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 999917874464882708) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 136347495612427) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 119852807929896) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 1117019159478976584) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 828752502127362080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 999917875672842278) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 7113965592) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286983) (lf 1008900882987483180) (lf 5973286983) (lf 5973286983)) (node (lf 8523735147) (lf 792710508083281932) (lf 8523735147) (lf 8523735147))) (node (node (lf 1187979) (lf 94567328481320) (lf 999913480042184778) (lf 1187979)) (node (lf 8707655931444491223180) (lf 7084324429206577840156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 8043645207327418089526) (lf 14966989007) (lf 14966989007)) (node (lf 136905708208312) (lf 7305766414088694906892) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10256632915856673923090) (lf 1116992771199516683) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015777091735) (lf 1026915279751708712) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191309338) (lf 105561572687936) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3490073) (lf 828752501456273430) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 125351439925288) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757741858980) (lf 981896877409255500) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195205) (lf 936849888300892192) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 1071957878195994672) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 112155286896664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1116992771199516724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 663601) (lf 6493920523659648335884) (lf 663601) (lf 663601))) (node (node (lf 139277) (lf 126453166161960) (lf 139277) (lf 139277)) (node (lf 11879702695) (lf 9150404801462079504412) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 8412634131997808754742) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544902529086) (lf 7674521155976508391444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 105561572507659) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 100060390408232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 105561572851776) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089))) (node (node (lf 87045020344130017658339344) (lf 1117018059967332363) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 819749695013699628) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1117012562409111638) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7305658340891777351716) (lf 3178833) (lf 3178833)))) (node (node (node (lf 221195) (lf 105557411430411) (lf 122058542874686) (lf 221195)) (node (lf 11611234467) (lf 125351037157400) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 136347495497780) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 936845490254913676) (lf 94565113888779) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106114751783085) (lf 85769021095964) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352197) (lf 8412724203990356328502) (lf 14564352197) (lf 14564352197)) (node (lf 3514795) (lf 6272631656766815633428) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 981896878013235276) (lf 18143888236565) (lf 18143888236565)) (node (lf 103366039781530) (lf 112155286896680) (lf 103366039781530) (lf 103366039781530)) (node (lf 12986944727638820388896) (lf 8456421448) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 8781623039076013375510) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453062800) (lf 981870486713761816) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55530505183301) (lf 918828887084433452) (lf 55530505183301) (lf 55530505183301)) (node (lf 827433) (lf 8486511200076538052698) (lf 827433) (lf 827433)) (node (lf 3539291) (lf 855785095276511268) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 855785095410728998) (lf 1335429)) (node (lf 55528357437477) (lf 981879282806915096) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263053914246) (lf 1116987273641639980) (lf 113263053914246) (lf 113263053914246)) (node (lf 893029) (lf 1035951068054077536) (lf 893029) (lf 893029))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 7674737355146901635140) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 774704900767809564) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 123152416636980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 100064618414134) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461703188) (lf 1035913683316555804) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 105561572573248) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 6051252714582900473878) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413228692) (lf 1008926172358901850) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 136347495612456) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 136347898544200) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 303109) (lf 3187075) (lf 909828291207708714) (lf 303109)) (node (lf 56628003282983) (lf 981884780365135896) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416069) (lf 1035922479409578028) (lf 5436416069) (lf 5436416069)) (node (lf 69826438324327) (lf 122056529059872) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 100059182333963) (lf 1071978771601277016) (lf 1695889)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9150449851752004452406) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 7969885229540465754124) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 105562444988480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 100059182432296) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 981890278997311552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 126452293746728) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7305766425083811184672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 7969876242132420296752) (lf 1630343)) (node (lf 3288670247) (lf 125351037042712) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 1008911876090232884) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735))) (node (node (lf 270353) (lf 136348770959400) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 8265006121918684200988) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 981884780365398070) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 6272586620770541846548) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590831888008332066826) (lf 119852807815179) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1026920777309929512) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 1008918473160097864) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 1071957876451164182) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 1117019159478976523) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 8412535047308448284716) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 123152416637014) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359063) (lf 8781397866791225835556) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1269899) (lf 112159246352408) (lf 122058945527876) (lf 1269899)) (node (lf 26941055131685) (lf 1008926169741606936) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 1026932871938015284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 135255098540210) (lf 7453178237092054122508) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3422724115) (lf 100064618266676) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 8265060165114212745244) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497235140) (lf 1008906380545622070) (lf 14497235140) (lf 14497235140)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1035940071326973963) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 125351037042728) (lf 1548445) (lf 1548445)) (node (lf 141302345490641) (lf 119853881704520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 7305631313796454940698) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 85770362912792) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512800755716) (lf 1026915279751938092) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 991305) (lf 8486529214475047567450) (lf 991305) (lf 991305)) (node (lf 3440993) (lf 972878685588357156) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 7969885242734605287460) (lf 548869)) (node (lf 12013838499) (lf 112155286634520) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 8043699245025388494892) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 9150621008329054142554) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 123154362794008) (lf 1071965575314260038) (lf 42334217805837)) (node (lf 59926672416781) (lf 1026943867054456856) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323595) (lf 123151745466420) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523817079) (lf 7305631306099873546252) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 119852807651339) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1116978477548617756) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1116992771199942710) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 122058139926548) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 123154362794070) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823350956087) (lf 112155958018088) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345441441) (lf 123152416637000) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375413) (lf 7453250302382673575962) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3391859) (lf 972878685722574886) (lf 1597575)) (node (lf 125905692565667) (lf 94566456066072) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 981879283881033772) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 1117018059967381604) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 1008892084880637963) (lf 1071978770259099716) (lf 253969)) (node (lf 130304007577765) (lf 981870486713860124) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 125352782102580) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299993) (lf 7969786150348663422988) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10537312403) (lf 981884780365135883) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 819749693805658152) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 9150503900445091135552) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 7674566193072293806102) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1026940571136852058) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1117012562409111592) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1117004865827684428) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7305676353091263610912) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 999913477894701098) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 105558888153112) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 663625) (lf 1116987274044571692) (lf 663625) (lf 663625)) (node (lf 131407076245678) (lf 130856782831726) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 112155286634507) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 981870486713958428) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1026920777310076982) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 999913475881435148) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 1008911876090232843) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 119852807651368) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 1008911876761583680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440925) (lf 7674611229068567592982) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 123152416636939) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545776) (lf 864785690750517292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 9150621000632472748108) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 999907979665391648) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188972293469110276) (lf 2684551179) (lf 7969930285327948841008) (lf 1188972293469110276)) (node (lf 335909) (lf 981896874993221656) (lf 335909) (lf 335909)) (node (lf 981897982089117834) (lf 112155286896692) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007667) (lf 8781316788803793485836) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 94567060275244) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 864776898818342940) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 100064014549046) (lf 5839151123) (lf 5839151123)) (node (lf 3252619) (lf 828750302298767380) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 126452897726536) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 105558888153128) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 112158642372680) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 136348502573176) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 864785692227010604) (lf 14161600707) (lf 14161600707)) (node (lf 6913040457) (lf 125352782102614) (lf 6913040457) (lf 6913040457)) (node (lf 3178841) (lf 828759099465662500) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 999917875538624548) (lf 286739)) (node (lf 15235080355) (lf 126450682626072) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 9150503889449974857772) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 1117012562812010586) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293082253) (lf 126450682494987) (lf 122059750834256) (lf 95118293082253)) (node (lf 11068532859376786292748) (lf 1035953265466703896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886871693) (lf 8456421428) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800679) (lf 7305649320498383061004) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 7113965579) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 9150566931048665137180) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 105558888218688) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 126450683002891) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070564040734) (lf 1035940071326973992) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1153045214564909216) (lf 1117018059967332424) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506485) (lf 7674737332057157451802) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7674737338654227218470) (lf 1335443)) (node (lf 1026915284114751620) (lf 123151745187864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 8486511174787770613804) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307430383788) (lf 1117019159881777254) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 647199) (lf 1116978477548142603) (lf 999917877820325958) (lf 647199)) (node (lf 130303739076749) (lf 1116978477548240924) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8456585268) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477912) (lf 909828289194442764) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 47830433718291) (lf 100064618692662) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091763) (lf 94563771711528) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 1026926274868330560) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 6125057705276382412822) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 119853881704459) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 123152416636968) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 8486484170782192386124) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 8781442900588476366880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 936849889374634032) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1035933474257109016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1008906378532012084) (lf 58829979623499) (lf 58829979623499)) (node (lf 909361) (lf 6051198665889813790732) (lf 909361) (lf 909361))) (node (node (lf 1695919) (lf 123151745089547) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 819740898920677404) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 100064014434358) (lf 6510223433) (lf 6510223433)) (node (lf 14093884496544902529086) (lf 6051207677487115059220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 1116998269764829248) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 7113965608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1026926276613275712) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 999895884366217238) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 123154631475296) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602263833815416992) (lf 94565113954348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 1008926169741606998) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 8781623044573571514400) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188989886728962064) (lf 9060122648) (lf 891817192172601406) (lf 1188989886728962064)) (node (lf 10994736874783114616842) (lf 112158642372632) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535388921869) (lf 125351037042740) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 6493929530858903093260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1008900880973791243) (lf 11879587985) (lf 11879587985)) (node (lf 4362477609) (lf 1008892084880998428) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 981884781439172662) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 136348770959432) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563498) (lf 1035933474257109032) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401323098144) (lf 126450683002952) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079196) (lf 774704900767711256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8338874188302428700867) (lf 8486367059599694495788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912811049) (lf 8456585302) (lf 6912811049) (lf 6912811049)) (node (lf 3440987) (lf 7969786163542802956324) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 7305703377987562766374) (lf 1106053)) (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 1026915279752052780) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315742821) (lf 1026943868799320160) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479093893) (lf 8455913483) (lf 130856783380590) (lf 112710479093893)) (node (lf 103915728511147) (lf 136347495776280) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 1117012562409111604) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 828753600296828940) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 9060728884) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 1035933474257174592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 6272586621870053474326) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 9060728918) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292335) (lf 123151745466408) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 126452293746760) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7305649331493499338784) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1071978768245833766) (lf 1089541)) (node (lf 1368103) (lf 136347495333912) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1026915280154820652) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 936825696159399948) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187975) (lf 3489988619) (lf 999917878088761418) (lf 1187975)) (node (lf 8707709976289488486540) (lf 774704902646890524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 8265006136212335362102) (lf 16040730831) (lf 16040730831)) (node (lf 140754200232120) (lf 7453340366678639755276) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10256777031044749778962) (lf 1116992772475125814) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 135802505339063) (lf 1035922479140667432) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 8265123235300205346880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 7969732112650693017622) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 119855828156506) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1117018059967332392) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909249589412) (lf 8412724216084984234060) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 972878685319921696) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882795696851353733) (lf 3473791) (lf 7305766433879904206896) (lf 882795696851353733)) (node (lf 26940786663461) (lf 5771952152) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 100064014286900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657385143260282928) (lf 828743704692031500) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2214731789) (lf 9329000488) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 864776895194464284) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 918834386655871030) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018081) (lf 7969669061156398088212) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573015638421454868) (lf 112155286896651) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184567) (lf 918834384642424872) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 1116998269160849472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 909828289865531414) (lf 3326241) (lf 3326241))) (node (node (lf 87046200935750735069642768) (lf 125352782102539) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 819749695953223724) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 119855223881814) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7674593222366639472676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 352267) (lf 9060286488) (lf 891820490707484740) (lf 352267)) (node (lf 11745452195) (lf 7114244120) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 8456306740) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 94567328989228) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1116978477548503068) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352149) (lf 8486511180285328752694) (lf 14564352149) (lf 14564352149)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 981896874993221643) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551409306) (lf 5771952168) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025179345) (lf 1008926169741606984) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440941) (lf 1071978767172091926) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 1026906483658555416) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 94563771940908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121000009) (lf 1008926170412744794) (lf 8121000009) (lf 8121000009)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 882806693175001126) (lf 1597573)) (node (lf 55528894308389) (lf 1008900880973791256) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 94566456410156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893005) (lf 1117015860944126048) (lf 893005) (lf 893005))) (node (node (lf 7526974222789667537028) (lf 864776894657298443) (lf 7969885260326791331908) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 85765396955164) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1117015860944044084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029701) (lf 100064886849590) (lf 29138736029701) (lf 29138736029701)) (node (lf 11363716796102272647188) (lf 1116978477548781596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287234073) (lf 918839882871832640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 1008926169741606923) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356162593) (lf 8456421416) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 981896874993303628) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 828753601639006240) (lf 3309887) (lf 3309887)))) (node (node (node (lf 565253) (lf 3219847) (lf 972878685991010346) (lf 565253)) (node (lf 56628540153895) (lf 1026920777309929496) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 9150620983040286703660) (lf 5436416069) (lf 5436416069)) (node (lf 16040902862) (lf 101166210785318) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 105557411561483) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 774704904928591900) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 918834384642572342) (lf 14966972615) (lf 14966972615)) (node (lf 1007725) (lf 999907978323214348) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 918839882200645643) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642841255) (lf 105557411659816) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 9150566950839874437184) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 136347495776296) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024039) (lf 1008918475173527628) (lf 6913024039) (lf 6913024039)) (node (lf 3227975) (lf 7305793446681575456800) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2751668229) (lf 100064618266635) (lf 7674737344151785357360) (lf 2751668229)) (node (lf 3288670247) (lf 126450682888216) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 1026926274868150324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 401425) (lf 8456044555) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 8412580074508629049372) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 1008906378532274230) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162371) (lf 7305604288900155785236) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033204142090) (lf 123154362794056) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16644513974) (lf 1035927976698888232) (lf 16644513974) (lf 16644513974)) (node (lf 123160269373598) (lf 1026932871938015304) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211559) (lf 7305766419586253045782) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 126452897923174) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 819749697295401004) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1117015860944044118) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408215) (lf 6494019616045590200356) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1400971) (lf 112155286503435) (lf 1071964475802632260) (lf 1400971)) (node (lf 26941055131661) (lf 1026940568519524376) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 112157300195380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 991349) (lf 999883789067042828) (lf 991349) (lf 991349))) (node (node (lf 5570207763) (lf 105557411659787) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 8412634117704157593628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497235092) (lf 1026920777712959542) (lf 14497235092) (lf 14497235092)) (node (lf 3227913) (lf 6494019607249497178132) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521685) (lf 112157300195339) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559213) (lf 126450682888232) (lf 12953559213) (lf 12953559213)) (node (lf 123710025113761) (lf 1117012562409111624) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 6493992588950267789338) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 94560953106456) (lf 3422871587) (lf 3422871587)) (node (lf 13758931139) (lf 1035922479140896812) (lf 13758931139) (lf 13758931139)) (node (lf 991273) (lf 1026940568922259546) (lf 991273) (lf 991273)) (node (lf 3490145) (lf 122058140057636) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49261939198a48f0c9c8e7524580720232921c0bd0601490637f876ca44f037c2559226a47f12941eb923d8866105291bd237016548ee25e8644a4730b7c32252378e2e1bfc03552358b0a137a38ec71d016548ce0a58136a46302e4917c0cb05f948b63038456a4570c8c12652298dfe1f62913c26908721b9a8f9c14b23e5489638980b2a44708d41214827908a209c337522180a204aa90fc259007a019a90ec0cd019619123c0c6ff0f01486e0a580dd04ba0b048cc52198b7a192290bc5d50c9146ee01f844300d1466638187f70eca0904007800523311c0e381872d237546b68d682448f3b20643ce521584f60be28ced1b50e791b8e00a80b3233a1b8a3b8c7f70ee1484e081920e828301640a05211819e137a907c059038604fa901c1af00ea480a904c059020648223dbc82f0f6d483610282b6a4170164904c1b5027d1f163d087c4a40f0eb41805205832a44c2901c38d02b648063cf91ff8fee1d0238ac7150165467e059919f02b547f68f583a6a34f080c8d351d580a247528fdc6ff0e1547e62a584e50a65460e02d918284db01dc13651f785ae0aca8fac2e9074d47b615982b901d647b28f9c0dd0352075409a91f1a36a1d4a8f7c0ef0601107602e84b307ba1072387c7710fee1c3a8f6c2d5060146c603d80eb054a46c28f5c8350f4d47a63618833108a210a8f3c4030b71479602c81030281460e16a918289c313842b751e390a61fb642287eca3c30bbc1d04835906e20d238dc71b0165477e3f1880110b11b4634886d0a30f03a48c3484f90a2213c8bb51dd898619128edc4b701a147662618560a3af0b9432251d5840608aa3b4c83d0ed1474e0fe85c9048d1d864178760a3a31d4c37fc82f0dfd050e02c8142a39709748e551cf816646cc09c51cd81e216140f951cb8076019a384c83f0e11439e33786c321ce20928e4c6f90da1471e33f86f922ed46c6026809c8ed720fc3b551ada3621d823aec1e7079d1bbe0d381770166022c389883d0e0d1bb63e280b30dde1c72370c75d0eca1b8437686fb0f8646b28e2c71701651b9e05987130e2e1b8437386fb0f7e46b68d6806aa38720bc3df51c183fa090a8dfc19503d546f608091aea377019c0018134a37302048dbc4b101a146be8d780b2a36b20bc39451b38e5246c64178716a35f1c648908134a35b001c20a518780f606548c34725907a1c928d5c03d01ba052c8d4c067231302cc8c486faa34f0b8402d833304991cfe40c873ea32b46543ae51a5835a04d28d1c83d0eb91cee41f873aa34312ec2b247bb907a1eea8cfc73b233b20fc38a519b8e9e075a09ec10302791cae39588190ec5466609a8067232f1c948cac83d0df5464e41f871ea22f020488b51918dda1d928c7c853101f2114407518d81d60bf211ac76501661bb438d422d845a007411a518b83fa09023bfc2f301661dfc8c4c83d0e25461e025809ca30b016c17091838406093240fc05b05c2080c12746f38de6207a8c0c05d07ba10828bfc01f006608aa367c6cf0df3213c37c884190821b0a3cbc4bf0ac91bde37b8796a2fb096c194420f841a083c33e517b8aa607342b75179812212828bbc6870f151e264228788a2eb1e9c1d051738d2a1034285517189d613fa8afc6c30ae2457c421516f8d3a1b641ab86b28deb1ffc37a87ab074545b688d8034a2d7143c27f422f809a08ba8b4c6930da1459e3d1916583a20e8a3c9c8510f25458e2a582ef21e545860678562a2bf21143fd478b8d721b42378c78b07461bc43d3515d909e21443c3515b863a4476361911d0f151a9633f86a4a2b318dc20690aca2af144420690b0a2ab04cc1954829905219ba3f5c7eb10a21d0a39ac6f50e69454e42887eaa2a3079c2c9514f8de21e5419547dd90a21f728a6c37106e60c5413c514b8e8e452641b878aa28f02440f2819ea28b1a6428a9143826614328a0c2db04f144fe3148403093144f6293913b8dae1aba270c835106e1ff226bc4d7017a1382103c207040a0dd289cc37106ea01fc10282dd04f144de25f86b4a26b041c095510787ca441a899c08109720f942335131820604aa897c6d70d6d44b6095802f046144ae1bd8374a25302e405e855ca24f0dfc3655125817a03340f6512380ba1072890c8190e55447e06180c90069447641b8846a237081c104867ca233017425c841ca22f12ec233511589860342889cf151db2141c78846b5837215720fac69b0d6907be0fa80b903dd44462bf910f896a137a886c0cb03e1442e07783bd0601442616c8646a20f020425c845e8b13162436551058afa1b2a881c4b509be02e42b05101837207ac0f690ff8db61b2a87bc08107be43da2afc4b3083f01741ee841e8ab7157c066855aa1fb12cc26f50fb837215fc87cc4b50ac143de24284b108bd43d6259841ca1e71b0c1d08843108a1e92878c3830d9543be1c086caa1db153435e844f0c3243ae29890e98d861fac873c8511081439635e8619089e183a402c8451009438e35e854d0c4e438614690df8d861de44108848a1bb18b436550db8d7a15342278536a1b3175486450d78a9614ca86ac83121a7214442750d18cfe1a2c28d86a4a19f044c0b850cd8cfe1a3435250cb89da13bc01a50c984160b6c12a50c78a96431635e84e50a61430e30f855108f143061768621051942fe26584cf1b79) (ReplayFast.packedGroup 6 0x2f405d8644a6430b5c17e52c981124b240eb531f8cfa446c01a85a104654c760d8832702694c6e06d804508ea023298cc2fd262f033c26d530381de4c0c8df5315836a0ec40f95313838204fa988c0f305f94c3e295855ca61b15dc985c4b50ac54c260188107021210942e5c5cb0ba219f2983c52b0ac94c162758548a607461c15592fe87d30fa41f3867c8553461c0ca82ab0551467e03b82c9233d46568ca8242a0e3013c28242a98552162497f81ee9eaf3d5c838530185ae0eb497a52ff87860eec36552fd8966109292ac2ab24a94bee3b08240a5f307e490f92f7a32a090297ac0f306014bce2bf81f2a5e300bc09552ef876e1b2a976c039087e11d403492eba3f6022a974c1c302894b9e1cd837d25a94b9616c82f8a4ef016493b52e3819607aa970c46901154b7e1d882d723dd4b7616591c4a5b714ac0b052d98afe07c296bc1af02b54b561878374a5a70e5406852d185ae07149155115838a4452967c3d308254b3609f92cb8062448a964c7090ea14aae26192aaa22b0b9488a52c7897e108a962c1c122594b0e1ee92c1897e448a95fc47501154af618d87890f4a0e8295dc72b048d4ae62a48564855b0abc15686caa56f0f7489152b586460d6a959c033081149663e3871d0df61f1492c806aa3371f1c8cd52b18b560892957c20704554ab60b9812aa5570b94323519d826e46740ae52a9804a08aa953c6cb0c5208b2952c03b0e3d4a463758786a4e30f4c20a5265875e0d6292ac49501410ad626080d085630ad436482b08fc71874400466f8fc619ba922c71f00d148f60e08142a34b1c948d2523381da124c050522d8e16489e390812287c71b0c3d683a287c30f8c1f0867ca44b019c8cb91a4a4370b941cd51c986360ca43c98786a38f20b48d5c7ff0ad945a63e9882ca25b040c09f435380960654948434b869619d41a9471780b61c5a86bc6b923911bbe06b86eea18701e4913485189564992426c1a92355212e0709254909301e491648478d72471a422c0512259210e02e9270907f06a4919483d8352486a41bc4a7247920be03992449057014411548298d7245a2307c6bb0c1d184635d86108c1b1aec306460b8d76182a29cc6bd0a7114d635e85348a631af429845ad8d0216b20adc07502b50236039808c82bb01d40ae416180ea0582044c0730111115603c845482bf01d40af445380f2114a045c0730115208626690c2863f1a0c18f431d8d060c72190c68306410c6e341831a84e301dc138445780f2115a366c6b90d9914de35e85368a671af429948198d7a435a36ac6b90da91b4e35c86d284df01dc1374813906e20a23f0c8370fc11e5641b87948e6720dc3994807906e201a400c84510551dd642287748e8b21143a246e5905e1b923adc82f0eb51c8641787208f8f20f491246df907a1b7a3d7c83d0f8d1eb63d787ac8f231ebc3c8477d8f5e1df23a6c7af0e991cde3d787368fff20043ff47f390021fca3f1c8010fc51f4e40087d28e9720043a5480d9042204a3e8c8210fa1202641088088dd7214437543db90a20f6a3edc85110191e863d087da8f731e843dc430d90320c323f4c8190fd11d5640c87548f6b20fc3da4759907e1d62361c84d0d8520b642586c29057210c361482590921b0a3d8c8470d8519be416866e8f0b20ac33746eb904a19ba1edc7b107b50c363c2830c802b1bac00a46e98dd20052372c6e500291b7e36f8014a54706bc164838ca34b04048d2529b834e4a6a8fcc6bd23f11b4635c86d0a28301fc8a052a180a244d287ac05d21e94446078911088bf020422f40a580f60292050c07b0141436602d90d8849b016c126446181021182232c08108c9095602d825484a3016c128424f80b6093a129c05b04a509e603f8278828b01640a2409f80f6027a04ec07b0139028e03d80a2827f016409f50cf80fa433a0b8c07d02e1108602e842088470174211511987ca4462864c05b21911c7e37e883f0e3e048a94fc6290d954a762d083ee827b016409e529b80ea03ec0ba815aa533124c26d529785224a563c6877990421de28e5c0df23954a46074807b013e02740f592910c5a0dfc1595293836a050a948c0e900f6027c04e81ed03d618b415690fea51f0b0c071839f05e54a3636d928b86fe4372944c04b02554a1e0dc857b03d94a162bd81ee884b01742125283837215928ffc57b0fef06e42b1479fa24a158a3b2c7f70f3d0f368ff8764878b0f3436383c49eaf408c1938f568f9b1e843e64739907a1ce2940c235048d49fe03980d90506010c044527d857249ee0758300a4f301f40df922aa4ef06d40685275817249ce05e8564a42f130490b471985be1922296c52f0a5a439a059c719016549c607984b301a149be27290eca45703cc394c4b501a11c5e0598717105e1ca49158134a4db0e7c0ea526b889e2de2934c077239d499e3dd86faa4cb01e4376923ea4c71ebc3d683a6a4c311a426d51f1a3e2076a916c3d7245946b68d680b2a3170b1c8c5525f8f7a1f2641f87c8a4bb01fc16980d088c70204231471381661c4c41e86fb00d6001491151b3816646cc09b47bf81661c4c38b883d105e1bec3df925b80d24966003841288cf0204233525780b60b540685255887e134290bc2e3242d494e05e80cf05f94946261924f85c61912926c4b50ac9492e25a85770ac1)) (q (ReplayFast.packedGroup 6 0x84c1ba53e78fda1fec2b753e580ee0afc38d53e38406093a9f0d3570706027a22bc4ab07ae106c92f8456a7bf12b41eb85c908354f7634786d4a7b703bc0db80d0a7b3122c36553d781de4f560dc80d0909f213c41853d38b2e16b29e8d3c101a201f41ba51e9a3d243329e7c2ed21e54cae9958412a79b398c0a68e48a3c7478c29953cb8dae4f261ac86b2a78f03c40748e60a78b00e4237808a8e1f09fc3874f63888a10fc7b1470f81121c3c13653c3835a04040ad52e18ffe20b296cc0d500724b642bf84d902e64b829e0c07f05ba0342922c44124894906920826ca77f07f413653bd80aa00d29ddc5a527731a7c33e53af895e170420a53a78376042c0a248d38972234a9d0c555010e120c9a2818aa73f18349cac385270f09ac1b753758fe621643f8880d0c6a182c9b9c65f0d994da61b492e6860703ac05042fb860602ec17d5353a2921e9a9a8c391061e0dba85bc09b034540de81b8b510bea329281bc5ff0be22d2a4e8c9d1079d276686986cc93a34b442c949c38c6e40da4d5c56f11571ffc42c488f8db21b2a23dc6350da90fd64d5881507ea27643a5807308f622ac03a818913a2270c0e6888e93c30e1436849dd8e8a1fea4ecc47b11564da44ee8553216d26ae4f0807900ee4eea4c7c37d0d9511ee23d83f492fb1874420494b89fa24b633b85b288f711ec4d5936913ba278403a80790a1e25f44a583810db227444e1854b0a6a1fbc3f987ed0fc221643fd856f0392263c44784e50da245141c2892d06ae0f224e8d3690a4e27724bed36913ba25f429389c292fb143c03a80790a9614d43f687fb0ade0744447447ba6d227741be847b0d961b5c4e186d912960fd40b586ad00ea13ac2a28549111e12ec2b181d103723dea486c80d272523ce16e839a88f701cc03b861308f62744315939511e6205c3be937488f7184c9b489dd13c201e403b847b0c5a27644be9393102a1f4c4869353216f270c29383f492d3155c230490d80f201cc23f84cb12d11dee27584fc88f723cc340861313c20df423d811726d2277435c877b0efa1b0c9a989c30a4e13ac27e890d07e24ee23bdc8f30c264d4223dc47b26e6270c9d393bc88f71dec365847b270d1dee309877b26e6270c9d0934d13a225f434090b6a6e74da44ee93618a4e45c23bdc7cf0fb64e5223dd36913ba278403c80770dae270c23d88f3013625f430f939e88f74da44ee86d912961b5c4e189e10d7201cc03b862105da0a3c3b9877b0efa454c3e986c30d0211ec4e84ec98986191a469c3e508490fd64b4936913ba0fd436b89c3099e4d8427e84eb275e26ac4c787ed0a9614449c543f587ea234c47943f59d920fd44e8847d8c561b2a1fac9691d9201e403986cb0c2618b44be89d907ea11f2469c9e100f201cc03b88d30c420bac14787730fb64eea764cec9022e01cc03b88d3121a4dcc3c6877906f623cc310821b05214dce190821b26e54d869b08403277b27442f98968a7774e4c4ec53b98c4a01cc03b822105221ddc8a48807063e19ac2d6536187e225a49b489dd00e601dc4be861f277215442aa89c311561b5c48693bb11e64ef43b99360a77b4da44ee86d70fb60df49ca86caa77701e403983830d9618ac4e889d908fb132c9aa938d08f94d46039807726a14ee61f8807300f225f430f84810fa2278435c890d276f1a0c4124ec99d9225a29dac8170efa43029abc0ed014144ee1838791063542de30989e10d724d949ab4ec9a2e226ac03c80730a0a13fc9d7898f0fda1fec9da913b1386156c2a5856d216e3b24264848d12f944ee3399369227627729dac519111d4ece2a5856ea763185c9aa53af80ea01e427184eb0a7226aa9c9c61527254eb62758502a75701cc03b936ca72b278403c80770c264e529d4c09b270f05ac0d0447b80f201cc9d393870a060fc4201896912fa132423d53a78a9615444d5897d274b13ac9d1c4030a05183e30d88410fb6183a9d0c9e100f201dc309862912fa4e7e4ec934d271a4e4a9cec6db0b154e6e183838706554e66412880d0c214e5e3ed8772a72b27649c9c6350c1d4e460f383c8a71f0e141b8538d8fb61f3a9c5c7fb0ad94e260b58544a70f01d403c84e309d614dc4d553858d0e1a929c1c4cd2703187c23f537f8252140a9bec5a30b4200d29a5c55326954dee2758542a6f305ac9bbc4eb0a894dd614782eb11a54dce1bd88f2a6e347ac1d1536f83ca077c068536d85da0a3a9b5c37b0d954da62ff88d2a6cf1df41485365901a20929b1c6c30cba1a929b0c2910436234a9afc3790d954d768b4934ca6b71f443f85359840a09e29abc62913b24d544e8534d80f201cc9a6535580f201dc9a353538c2601e403980770aa225f4316862911e627644e885970c22205c3be935185220874469534fa3d21a929a6c4cd08fd4d2e03a8073039e06229a4d1f90fde20d435253478b2e18429a2c7d10e911f0e3e191c3232247140058242a68701ec07480d0a683006c115533f809e027a99ec05104614b6607892d8a6770f5c21c9339882a499c0354729837203c4394533782fa022299ac2c3073e0e32999c03f01be09a4221806aa6630b0c1cf871b0eca0e32997c0d908e60114046532d807e10b420a932ba4ce01a282ed05d20c2110482c505d885a10dc82e5329896e190a993c62d093d4c9629e90cea647) (q (ReplayFast.packedGroup 6 0x7cca5c88bb2032521c7e654b9917621aca43805d086642ba443c4cf110d4af618392bca96f0bbc1d354b58a0e3cba996c3d32659405e02e805b1fab3f541319016a96313ac2ae5497a5220c6a85bd41b0635257e1e983f691930e141aa48bb917623244c3851f12b1232628a851912bd22ee44388770a222202435d487292e21ac02d805911923dcc81a90b706ae098445d50b790d6232402c8f732172031405b81f31f9a052c02d9035018e219412e8929a5ea41a2464c059216e3dc4464805900b63d0c06380c5016e07cc795815510ca097497a8f4e9193016c02c90b71e8621ac46494970db20d5c494949d8d361aba494d49d0a2a24a44e0823f11995276432949d10e142de464814d110e144443b4941a5ea418a464c86b292e52c402e80c9018e016c4a083571192248c11f90b7131925064c38941296a220406280b700b207440f98f2aa96b21ac4a08987018a02dc0f9888103a205347e654b180b2016c81a8f43029a2202a4bc86b290e525aa57c05900ba032405b84df21723dc485584370a0e2562a4bc05900ba016c849908f210a3d6c8148507292e1a6c34e898d124608fc4645497a126017484280591eb6141c06386b30db2250497a88c905de414aa43c0c9018a158a435c0c9018a158c4354ee79dce052c0a78ed09dcf3b9c0a48f209dc701747758ee329613d06123872b027121ae43580c5016e0164a4386ab292e07cc1ab94851ee23d0445d549790d6016c02c9497295e3d0aa4bc05d292d52ce0a58fb8a92f052ca4b8fc7296310e446154af80ba01647b48439295b098446154ab93b21fe2a54c0c9018e017402d90b78d36222e32285e090d7143c06480c5110e2254435888b10e242dc36c942d0ce619d4440856329520e1441488590ffe15b42a5855311064e2443154a9910e031405b837906e20f240ac81c903da15cc0b587fb11061fb48fc50b790e2225406480c7018a21cc1cd83870ac641d2445c05b00b21a7443ec30f06a121be31b86cc90d7225444386ab10ca1ab4287888b295221cc1ab83b7077a21c44378693060e21f443586cc90fb017402d86310bc218dc446486b90a621643c487ff063a0c6c2b68117043615442a9886b10fa42dc43154a9873a5262a53c387105252861d0917d8f5a216a445c88710ca21bca50887306ae21c41838693111620a442988550f121e548be831a91170c1c1c28379079607242b987fb0f120c6c10d821f10d6222c315935ea943219402d8059073a0d64a5094a5870a528e1878354a943017402d82ef07421e8c869878b0da61a3c31885e11119527e1c190b6a92705ac0ce548d8f120c7280cc95f10ee074449d4ed58296053c76a4fd7826625627a0c017004a3f5c118948d00b60164032891d12ce08fc7a08269029640641de9492a93b08fc446549b80ba016c21c8261205d526606380b706013e7613082691f39525e02d82611f4952561bc83ca9dc7016c1308ee2a927016c1308fa29faf016c13382611fad3d5602e80591eaa052c7d948bb90ca232409988baa923097412c8fe6a91f18ac2dd548d80ba016ca45c59f0bbd412e12e904aa913005c0128230a90f423ca42c0c9016e137a92dc7010f8210cc92d533583564cd2a41c2c124451b863708242a90319dc33d8214a8ff0c3ca3ec37b06e151ee0dd813ea8f30f4c2148412a8ef0b3c1215475803e009c0168033219614023dbc4a508d6114c1fb87b70f9551ce2608424a8e3033405e81f2a8df0f7c22f546d841e0932a35c98f01391c3e15f870ea8d306b40808138a8cf0fb433e5465816e02d41ef80530069518e29f9106a8c30b1c123545f836204e2a2ec40700a216e2a2dd36f0b215166412880d0c15515e40687f0a8ab04fc1aa535186f20dc277dc37926a13be677c8efb0a0e3b3aa29c05b049e00ac06847eb8fd6062223cc62708f1449e36d9126a8a31a74357544f836e4f02a24c615289219a4330944d8c16512e8c786cca89318549ba943ea88f1b240cf819d00960282a22c59f0b65202e3e9880aa887189c0438483904a1f4424154418d8a12842c184fca87f152c298543d8aa245a4410543b8c6616643055439870618b404d82b6a86f0e1c1d15435809e029283fd07f085a421aa19d01f085a4082a18d0132046181c815542f8d3650b636c86b0a8571ec48cad149063541268ca806a9e933d2480a8327209150a63ee850ca84f149c3595425810201f42a3542382663d6aa10c02b0499507e970856ea83b0c743c8883b0d49501603d807f056e0ac43159404a83720243c65419860e505e08e831ca82b0c1c18e541380f601f40d04ee5870201ec03e94129dbb030c05f808100fa158c2a34e8380fe3b74741817702f23b92741cedd00f601fc72981751d05504e0f3819ea823113c305540f889e14c2a06c1170341455634c9154a817020403e9304a81301ec03e819e9ef300e40334edd80f601fc03e8e771ef205f476e5407901a183299dc4ab2675501600c802b0461500e9b2860ca8032094379865691ef185431088f686571a34195514fa29e2152195c32b27ff1a9437b883aa7fb137c24e51fb807201a48fd882ea7f718d484b53f9902621529fbc2e70cad4fd616d820b049d4fce8cb8134a7e30b549f153ef809e0282144c6830f1220041448320a7db0844109867ca7d71b1c18a93e98cfa) (ReplayFast.packedGroup 6 0x45ca5c803b1d0e03543b688650e16022413d8ead1f2e1c7c90f48658eda017402c8f2501f2045ca5c803b244d1db602e8e8701aa016479280f900b63e8408b94b90076031c05b8e7b10ca3ef40d882cd064e4c74924872d04b21d947cb838d073a0be413d82950eda3e9a432c0c7016e01741d6836b1f4e48543b6c05b00ba3e840fe82c701aa09b43b686ff04c2019a431c19706c6017408b805b1f420974a5c886486c7017402c836310c63ad44a081a91d73111c7b24941832e053c02e805b00b23ae48178f6520be25048e54eb9832e053c06e803b00ba016c02c84cf03ae1d4c37f87211d76472c75c8f3e9d77017402c8f4b1d7303e40914eb5888e218c1b1819700ba016c02c9081205e3d9407c9499073a0eb478491f2928303e40a792a490c70d8c0cb814f01ba02dc02e805b00b2005c0b9817d02ea111c8178f651d763e3c0d4809d04f6218c8d88299200a410490f81f9058e4902431c05900ba3d9402d902f20be218c8e5825d24921bec84c876906d64efc820486380ba0b0416682c720ae0dac81c436380ba01644a081a9034e06ac78c8f5f06c625040d4805900ba3da40cb814f022e52148828eb9295e068c4314941819202dc4a084de9d3309647f54941832e053c06e803b022e02dc00b8eb50ea61bfc0338e9929aa3afc9f08863018e02dc02e8017004a527c17e822b12813afea6a86ff029e00ec02e805b00b23afc79f80f9244d3afea6a814f022e032405b91cb2962218c26d80c7016e0174a4f849305fa417274cc197029e045c74c81a31d72218a74cc197029e037401d87530dfe1d4438480c9016e3afc74c9261011525064a09017243e3faa756c01725513a66364805d018e016c7568e9923964be47514ebf829e031c05b805d00b605f474c91cb06f20dec75f4eb58ace065c0a780dd018e02dc02e81d703b605f41ce94d51cf63ae41bd83631d6a0e7c75fc2f91d453ae602e819729aa05f475f903308863ae275fc05d220a3afaa6ac17329aa02dc00b809f0926045ca588504a9ab02dc0b9801706f60272a69c17d01ae022aa68c6af299b19cc27f54cb8b664c0e33b850286a74c0c8c382a106a552c62c186cb295f032405b849509b54be61df92f4a5df0c9c41e52b585060232858c58529094186a4c83bf877e4bba821c37d02e13f163c88320930f1a2c352492988923d9a375c44920c1178606f825d05821f1c8d986fb0006019a1dbc6db0d960ee42c743a9875210dc219908c8753420c22290808547110c224909e852f07f491141978872261c02e8ed30dd617844c381971252031402e805b00b215fc22490831ece40c47e280dd029606a42218261213e40cc365829720c20b0441e92490646426c1d4921b0c9e42c214bc05d004a0edc1519007007a017402d903104c2031c05b80670df61bf48d1875905fe07e413d8297044a410c2f391c1858e4702151c2a3105540ce06480b7295d3b7e12c92f892830b9c12e9016832f24a406480b700ba42bc2208445214242ac2c78197296124a6063805d0db63b7c49490330afa2502819c05d2932417c222906092531b6c0638433086e24a42be949920cd24a649490b89dbf10e402e805b29964ad4819857d1dbd532e8419085088a15f484052b5a99a1b5c36d805d0892532c95a883ca99f06c492454cd80ba01647b38f69088a15f47b254cba15e16047e241978046005c0cb812aa98b13f42758564a9631b2ca57c49109b53bae06380b705f927260b5830f06e1261e22186eb0bc2261c2bb84fb00ba111c21c909c930f017421c84fb21411786a6285e1019203142198563295d1786a6285e10192031402e8987215e52c427e45e18bc221ac4e486eb1dd6100c2fb89bca993198c18e49878bc221ac4c389c8a53320cc788c78928293c261939098930f145c4c34eeb819202dc26c84fb00ba3b4a76fc05d00b640c4222902e9da7111c22490a88dd710e402e86eb088e3c32375c05d08723c4402c8ed3019202dca4285770afe3c3c0a684411e12220428b889126c2532494c805d1dbe3bac0cd86eb1cb9532606480c5016e008c0b8837d2532068a375c17710c507fe10081ff0dd517862b385e0a98f167c2da46ef80ea1bbaa62c86b0a51530e3e4875ea9830b3492445e18bc2133c06480b700ba10e422484432982137c85454c1819202dc02e84fb09be42722f0c4390bc152fe3c483208bc3133c06480b700ba52fa2eec5e10ce21772a5fc4df1e1952f606280b703e53ec627d8f539ea6052c7d84f7d885a41ea73dce7b1efa05e47434e7b82fa05d473d54bb8e4a04d2a5cc05d00b23c940a48eeaa45b1a1c36650198c5a026c2504f2f87ae114a771c83311cf1e2418d48bb818a02dc0f994b8910f48b4045486b818a3cbc05b888703e622ec43590190296052449d89011dc613ec46188e706421e243d294b6a03321ac0628f2f016e07cc80c80c9018a01642b18f2aa673004c002933890d7111c43548e7842e087c10d8963291e239aa49c37d29253cbe797888790d6221c43b54b980b23b9aa56c433087e41daa43c61d283d3cbe7eb8f2e80bf017c3714fd78d3a0d5ca164f2f90d6111c48e80591fae1b6406380b700b6005c01288c3295a3cf413482671e763cbc1db82fd08fa08c245dc059117652e4a5d916f10ee2474a43895902663dcaa5dc0c5016e)))) (q (q (ReplayFast.packedGroup 6 0x5940cf55278192119aa92c3ed08cd4c7698e86590cb618449ccd4570a6d4c76420939922a64c720ddc1bb021605c2a91c38718a5548607884de8de31bc4a0a551f8be237faa8ecc97289232c2a8dc59f2a2954660e7818c90df1a3c43755179fae09342ee55158d361762a89c40d2165544631b907eaa1f4524190550d8c7a41faa85cc59070e3122a5fd4bf106554269a983a6aa0f434ca305505803e08c2a81c0cb03e5213e42786a48a171f842855501840a16e2a7fc4cf1b3553f62068f0ea9f701542505299a5324332a7cccaf0da2322aa7bd3930c6a53d640688570da94dc69b890cca9e708a42dc54f18d724d92a77d149063953b631b93dca9d7085c19054e9963e17a458e53998d764e62a73c61d0d8524060cb8900a6cb4e4c30a9364a9cb0b4c1804a4d839a2932a71c68129b953860e7818693bb073c2ba89dd030d455e31e9156a9bb1aec30b94dca9bf19b418e54dd8b2e4e62a6dc6b929b31a1c9a754d78c3a389aa6ac6b90d7632baa69c513269d533e30e8615194552f60e78eaca8871554a2152c981ae4b228cfc1af233d3a1e0718e86a4b7038492d47b787aa1eda387c0d90e1d4e8631393a0a9730b241c7530989824c22428c0e110a146fe07791bea62b03bc98a52b580864ad2151c4390545512631a9448a6eb18549ba52bf81b64afa9edc2d727b54cde0209336a963139429c54af8a9614d29a6c61f26994ea61be93a8a5db036c976549b859209b2424c4ab1091474e16591d2a933152c2b851cb841a472a7c7c4a51f1d2ace0df8ab2a90b06fc494547b8082534a9e9c61727a551de085947aa8771854a1d5461870e20a29f0c1c524354efe07693e0a4ab03b492a482f81aa20ba992c1bf26494d562a5855112ed123e24782a11c75243e0398077115a227448788a89c7738ec9aa80a0a757118c23084eb26cf0f7c2815355803a007c13c80cf08c14ce62e486e0a63b19a429b52a982d6151a952c16b0a8a19ec1ba514ba296028405280bd26f2118a8a5c01f00964eb42324e3b817602f413c803308c123ee26182df01a123d68a5831c8c1f22dc954860e918f13342b6460f8c1e01d403c88f5118e1a0c362861300e64d3423f89c7098e23ec2c989e50392079c35c88ad0d861d340c44e33822e140a47ac8f5263a183c45692a50c1e231c34186c50c2601d403c80730d8620943a687d103124d2c23f81c9138e131c47d859291eb183c46386830c2601d403c807311ea38cc41288410fa2454c9a684810a6a271c1f89339135d38ce03a807300ee1af44d7816b1c760a8471948f5a63a183c341861311ea4eac3be92a50d854ce647d877aa63b183c4a652f98d721af44dc52d980f2264486389aea5531f4430786830c262094952c6b913c925ae110829091f7183c293896b0bfa278a307c613118e183c03c8077254a4d549c988fa93af080c12648fb91f618ac4eb52a58c261aec930c68326c9183e35d868300f201dc307807900e601dc86f828f0ca220943e8847e918f1a0c309807900ee231c314897f0d764d949c98982a483437c14748c7918e1a0c30989d30d764d9403c80772726275a487d35504424d9c40b48c7a482243c31685f5118d4906309807700e60884148877722921df4341831b0cce1b0a487c5f511652426187834c916f22dc48782eb1212238a91ac6910d99489e27e921f8ce61aba487c90f116e2424471861300f201cc03b828f0ee61f6c9c98918921318ac2fa8908a42b0b5412951f3805e006c11847bf8f7e0004006932aa3970cc412851bf877a07c28d8c20304a1450633c85dea163052ca60509b81be1b8284cc67b06a1417607680a28e3312f438c46e1a6721b8282bc1fd28c13ea62f98fa8a0831a7c2105031a062365c3198d9aa06318dc31a8d92a05f1a7c2cf85d89fab3f5480bc5e90bfe2dfa7eacb830bda36527dec375052a44e2769c4391da53ece7d48d8f0bfe2df27d4c6010bfa2eda7d3c5e50be617c46ca4fa18cfa0f847cbc5a700693e3e1ea846b08a53d961cd837906e93d7e10591409d333f5412e8e98959706d407491be956712ec29f85608c8319045658ab3043e2af2565c21b043a2b2a320ca9d1556088454f463f8c7e033c3204f4b85aa093a79fc04f01393c960f6912703d53c662e494769d0f05f47434f098192031c3224eeb8322027a75fc54508cd3aee293886a9d731b3486a86a49d5b4b842ba4e7b8aee4c3a494c53f02e121960d480e32365218e2c186ca8edb21ac448471f84ba2362375c3a70aea0ea63ff87aa832f10e40cb4363890a136a0cbc3a900ba065c1b180c9016e111c91a9080875301740cb8363075252142bf9084832f0d8c02e876d1cf61bac73d8363032e219402e80c9016e005c38f8ed310c613649f0858890cb24a402e8ed31d5a11240a480c9018a02dc02e805b206221948e583af0dfa1c2496c90ae9d6b45c487b4ead88923af2494c05d00b224a273dc19706c642c473d4e878506022273dc76d00ba39ec0a48e87075e52f42bd844721553a1e73d805d00b6111ca4d902f20be426416080df299d39ee02e80591d71250617683a690cb037c02e805b00b23d9c818909b04ba0b04a67486380ba3b4c81982a28edb0ef4a4c471f9da6124c1514363832e01741b18fb310c63ea438f8eeb0556418238fc05d00b23c9407c805b1f42) (ReplayFast.packedGroup 6 0x53bc32e866728391166314840322f2100c31484b10942116405e8027010233e428184fd022e012c28794bf28d60274093819327d600d267cc4030c5212c425080bd0d4619dcb1185b88a031404344c5f11c25140661886211bee1af434186892bb2118c2328dbb019e00cc1f583df0a9a09e43d88efb229233e4183868d063a4d3c08b850f0a01576631495d908ce00cc00f83ed0456479aaecc6291c421a1c20180cf017a12c4a8084a12c4a19dc28195d92c4f012c04e5625880618a42d94689986218846fb86bd0d1211946dd83eb07be1534a6446898d12100c31484b122f3119c1f685b28d13100c3148c310c4237dc35e86a309421a2423383eb07da53242dc854f2c4645e458a4689880618a43518c310c421af406780bd2a02588c8f386770b3e532470c854f0d12576458a5623809a1b74a3556218aa2152c6d8561f8aa6152c58649e1a1a62782b0ec6d11ba53e6e6e585551f3556fe0e681869f3719946e549fb95c62c540f789fb03a23bc47cd95b9025553862a986832c3a1ae4416874b2c425384adf961eac43588408e8a50ac43154c0c381cd14a1587e2a986830d72073ca0f561d8aa61a0c6aa8c451c520884405961d29c1202e08e8a988ccb1a0c6228e29010e0884b0f81170a060fc4240880b0fa21994412561f8d06062cb0ec7470e9a45243618667063d586e34187470e9a45243618667063957167108dbb162a30c435c95c4a9c3154ca7056198a2614746b856179636189455f49dd8aa62772b0acccf1aea29940998f389b5b15442a58dacac27088410f8b328de304740e586f0ac2358442a6854b1b7958466fc85511b65583e6788d3f070e383ab06cf5f28a9582e24685049c0f381c2a58e232b66386a703ce072b66383ab04c69f0b4e19f2b03ce010a963852b02c221043e2ce2b01c04b01d60272b00d6011bf2153c58b56018a96154c58755ff98f6153464855fd9ebe0dbaaedc6770ce6576aafdc67f194e317c6288687070e435aafccc990a963282afbc0972beb101425055f381024dfc01a83df0942064c28155f186ea0dc416e82789593324c2a58c9a958f2b1c564854f19212b1e2a58553158d53be33f94eeabdf19fc8f48d02abcf579c2a585511b6957b667a854b19d557ae09982211e6957a633f934eabcf36fc2a68dfa9a473484691854d1a6d34862a585511a41579634395e0abc7088459855e18d16375aaefc66d1c6557762a58aa695bb2b6c2a58adcaaa71b0427e85030a1e045c35295531065576e12485e2aa9b0df4aa69550a91b1a942818833022e5232aecc37d09fa140c287811703261a941ba8833060a5232aebc1592bab0e141b954c98cfe1ec48a484fd0a06143c08b94c92ad1574e289851d1ad9138627086a4ab8b1554ae255d18f6238ce8a48807063e38cc2d648f5860e047447a818aab9f13ac27e917107be014c20455cd822e5052ae5cc3504362ec2a77d5690f62198ca7754bf8ce21a148f386a5042e52faae4c21b1755506ea0d93d2957b185c30d8abcab27185cac955c5905a021c3a587d32b89571e04395c58902062c719c3f11c65570e187839706dd56fe28795beab83388cab98e1aab7b0e1c866883121a620a257fd5bd0aa2154c57f55bf822e45c2adecdb70aaa2c42addc69f1f4156e627595b780aa014428155b5a2ee4e3e0ac938ea2771a0c89d55b38c7a55cc8c793dcab630c3c34e867cab5f4524abc5501aa0209e2ad6c60b231e48b2ad5c30f06ed56a61c392bcab3f55cc8c7959eab4f087c95e4b298442087c59455018b465402ad2c61b1059568e0ac826b06e9568642c959f8c7a1a3c366559d819e566e0198278ab332f8c60f8133144d565e0ac8372ab2b03a404e55938c362fb2a15c683285556461878efb07221a741ab8f5f0699563e10f8b3aaaa71e2440795530639506ea0d8320ab1b5284a95558b83a23ab2ac4c6792271561e18795858d3e0d42ac1c7ad23e956061c290d6aaff0884771cee32199548e7af890898c3548c630557d996218f4654480b8902202c2d6557b844255e6183831aa54b0df4952546787d6519aabbc2210d723f167e286c2aaeb0de44474c0b8c2e302aab9c5990c7a182aab8c0f305f144ee89d86c2aa4f0884a934dc186f20c3c1c883708c47370431286231819370661b86271b81302e30d8619181555be0e783e2aadb12c42c546f1870e1bc2779c21706353b867708ef302ee399aab5c4f302de1512ab4c683269d559e18793baaa47548c657556587ca12e42305563819e0e6aa86ccb11952543463a5561860e13948734ee3860e3b8aa2cc6bb0b2e185ca2c555f87d6044c88f8466aabb121425884fd09da13ac233555b8962137aaacc69b0bc5555e0e781cb150d5556a5f86a4aaa719ac30855518102432c27e84ff07be553e0938034aa9b02041ef84fb006a059c0d0554b9bda38c46cc95131c59552634890d6915722ac2b6554788ce12c42504a4d949a2b7aaa2c0cd0735550e0e789faaa8317c42f98d98a6ff10149bf553f86fe223aa9ec5032a77041409555398cfe1a046525537832e25b249dc197127554d634594d287530ea41d3538b8fda4e2aa89c6372a2554ce08b831caa6317d45b45527860e0c7a013c0272a4d54be36b86caa3fb47f435253478c2e4d1aa96c66d06355476a8e8c9eaa571a4c1c386d4aa53)) (q (ReplayFast.packedGroup 6 0x1a4436a4f9b9a46352c3148403288a567c6a24e39a6f2009c22582ed1c723e6c7f881170252543c1c282ed0c364de41be844b0eee1fbc40890c1052650ec135808306de0dcc18a81592a9a4024af38e1d0c525112804c38719d252c466f4ff18c36112c7f891492af233a467e8cf78a9a334c3148403288a567c67b4ff185da1ddc3d382930cf60c540418503080e55327cdc61b257a33a467e854d2b66334c67b8ec78c52100ca224e3986fa0c3c6188e3906de09ac8608ea9aa1e1dda71cc3852a1e0bb48ba4c31861e186c1be844b022e1e9c618836f04d643043b987db0c2219ac8ca4c3185da186c899837d08960e141cb923b2a3630c41d287a50f46203c869943b1c3a371631a860b0cbe1b52618c11705da186c0e481a3010630c414947a785da0df43bb87a721820a4c135808306de068c1c281c9074930f6013844b0dba1b2c314961108c61194af38d230d0e033c05e84bd0066007c1f583df0c6a0bb405082ff2aa2140caa98ea90a1e045c1409554986f1ae435e8e0c96431a0c3d8882522921de418f8b21052130c63bc87a907412c86041940c963b086cabc4b1b8d1a55a2580c80114db1e941d34a41839e586c0c649fb8c42310a4e2c6211889202e1b8836f02ca059cb064665806a0c547d04459ac36062a042c08526f213ac2a281590d06112c22c880b2c5e271433283f113f618bc7f88a6d1f361ae441687d3104229046e44a6d96022c8435c943c93f758bc24589fb21d62906aba94e093f72c6c2f98af48ccb2714405962f010a4de4275854502b21a0c225850309fa045c4fd8ff114da19924fdc08509d613f42878503022e2714405962f08b24de42a281590d0627ec2a98b1d29c254f41bc95912b72223c2438a41186e311451186b9039a521a520ca410d7238a4a7f8221201929062a986830f6220b48a4874b030e0734548952714812c762a9962f0d06310c71895771c4d2afe77d83912a4527ee04284eb0a06045c4e2880b08b21514ab59379157e2c7c58d953d04422bd4adc89fb099e0de48068487111d2716823880b88b202149bc84eb0a8a0564341844b138a2c741f8840307be5594274846109ae12f46188dcb188a2c84a7f880b274130c635c943d1b92358ca8d84cf1b4a45646e24b1d810a4de42758545138a0564341844b0a0613f408b8b1d229629b46e58c451642133404384d71d8d29b67f884e90d7220b43a587d30ffe30c40c381cd14da571c5114c319fe2143c4638b00963b021427584fd0a1e140c08b93790a8a11644e281590c522c747188b2129fe2774aba8d54963b18a404284eb26f215144e28b1d0c425114600863f187a234ca894b1d89d613f461886b90c52143c281811702b21a0c416874b0ffe2c740c580830942131c2b64ddd85060c8258ec629163930c63148553163b511457a85eb163927160ac84eb0d06112c6188e21138a18a42018d872a7a5114adc8e190c7e234c6ee8637081a402410d8bae88b3116428046659b9619945904459810a4de4275854502b255ac341844b08b2271427494e907e250d426b946b1b96311459094ff287a021c71c546b9fe251aaa74c08526f255ac275854502b21164274844b0d0627147f8962aa8d71ae441685fd0e961f4c6b18c012b8e2bd27f8c5530aa22c024e2c4e92b891166040845d08b2271431095d8938b13ac20189c50aa658aa4e2c4030c521a8ca2294e888b3100c31489c508b200d4adc85ba88b3100c31485a30b6502167f883f108b20214b17844b208e58cc2a586bd0d0658a43d8866909ca201c6f18c1b044216b2875d5411c4d3fc622c808521d63fc427e946b2c6737fc2f98d7ca8d7143cb1786830896152c35e882d2c521ffc272856d099e35c27f8d62f0896138c2768467019e02f4a358e0b184e37fc6e982212c660bfc69e82ed045a3fc2b19d59119de2a0c18391452c630c6cb0fc7890fbd51ae27186830a9658a28cfc7ef0fc24512875c459010a411e7098de98be6361a6ddc133045a3ce2042c085080630361ef8464810b44cc2258dbb21d6118c23280cf094612c425e80332c421a0c0428e0b1c1a13a4a8d961e810b09e4341808509d3187c3108c0c810b1af442090d322a6431c042951b1bd221bc6f740858d7a20b43e9884122a6310c6e48e31099a50fca57847f208e19842748085010e467c86b50eb9b7643ac314868328d6309c70694450c42587e35c96311c0951ae8758629226651ac28181172c661884b0f5633988a511431f8c3d1802544ea898c1aac3f1af4341884122a61ec48a4844b29be50faa8fc7e10fdd51ae314892ca1d718a4a35961e9b771a0c2258df718621884a8f8dbb0a9a377427286bd21d5547e61886211bee18a4a8f8b150a9e511470c86bd1c4258c6400885310dd547e314946b86fa51aa280c5f10bfa363222cc50108b2547ab17c6210c3a30dab16c6870d1a3422b14c6bd105a1fcca1f551faa3e152c35e96192c5158ae28184fd022e143c32e56298be230dc6f186212c471a2cab455f39a7a309c6ff8cef29df0bb49f5c22125791166280845929de4faaaecc5fd180153be314840306f251aea3585b3297f100c2818629004e19e42d183ed2be2119c08280cd096257cc0b8546b8c52100c49644598a0211649f5c4652c424d3e1f583ed07be33e628184fd022e143c2d986130cbb) (q (ReplayFast.packedGroup 6 0x4cc7b584711ec1515661082ed287e239c674543f98420bb46e7940d8d2240341c293a1a9421b529b3c7890636086c5d0534f87220c3ca2a51958bfe2e824cec99d134218a424f8097201337142d94ddb85d62e826e2c6770b461684aa785028b2b16542018baf1bb6185435c868306fa18d46e2863508061534b088c091b4245e43488d230d9a564442990090f120c1c5c58ef384360c6a2cacbaf1bb6021471c86150d721a0c1be86350b2a37164128841101a434c8a98dc5246a36826e2c635089e43946e2860b04d60e14334837302b2436a2cac6350d721a0c2a696111b421a4427286cd10a621543c491791a46564466983071026165477985b6a2f3368434886cd10b61eb460482ed0742529c1c2900d19a538e6314849f06fa45e40c98e38a2f316ccac485ba9c7318a4a654ddb8c2a376c1f8840306fa185435c86831c72113c2a6917529e2209436183050fa21e442fe831b09020a045fd51758d72113c2a694f1104a2104135880d21a60dbc1c28dc49bb7376c3438629129645664188f9ba1a63b2e31a922c9bb71ae43418ddb0a9a38e62ff8b8a975f361c3008bae9c130c5c33e4ddb8d86536cb1587910a1e19dc28285b7022e53aa6d7c30f270d252e352850f129530f61248c318bbe176c617c4c1224502161be8081010a12ec5598561184b032c0e2914c97c718a44c748e7aa560e1ca50413d870a4032042c08508964de489988e7185e2f8c703846308ca033425884bd07d60fb41ef951b0a0656c409e8c252b3230442668f70984b512461286152b3d2f8e61788e726f2009c1be844b187a311c615854b1b5e30c45f1868d1bb61194019801f2aa2143c35288330fda431c60f4daf988e1b743658629269e119261ecc2f11ce4de41be8085187a18d46ed8463180e12c425e84cd217530f62259448985f239c9bc913306fa021435d86830896186c6178c3d1c0e118c25e951b1b5e579c4128841101a454c7044daf8d7633dc6d78551104a210440690d32ae6452c6764dafab3e36ba67bc54b1c7130f604288e7185e186c9bc837d0d761a0c2258c3d1d961b0c420879122a633dc8638e0f19e61a34a694cf7a6f233dc23283eb07be140c08b941519cd33de1be8629080633dc2dc82172af2339a61ec61b0d761a0c2258c3d104a1b0c40687910c6a381c30584650b2a19ac1f583df0a06045c18f82170b6d38e635d884122a6209440694af287e056433486610c22435c668c26b2ba930f601385510a96381c232961119a200cc00f83eb07be1a1c18395510a06143c08b941c985f186c9bc913306fa1aec341844b186230bc8068385072e48eca8d8c3d104a210440690d322a63714704d43b1c12431c6f54c3d9d96152c899951b0c36112cad98d3b0c6a0bb417d906c985f30c4187861b06fa1aec341844b0dba1b2c314846308ca033c01983eb07da0f7c13c95670cfa0dbc3428385187a209440690d7299250ec71748e7a6f20df4042844b11ce308461a8c2f182a14c627293750a6130be610854d1bb63022473d379010a30bc618913306fa1aec341844b0c36239c4128841101a434c8a98e39111e18a42318465019e12f401995171f3650ec70e4f9b9f36452e31a90eb8d261b3271cce39208f388c2fe8d8a9c731aec341884122a6434c3618791104a20341be844b1f360c1c8238e38a18b54cc2815047860e18a42018cf71de616e27cdcf9b19d1239e042861b26f230bc899837d0896239c447862908c61194af380cf096212f40199517208e373c6d58df51aee132c8ac50478a9a567c6dc500999d2153466948e7a6f20df44738ecb9bb6579a473c8e7010a4de431a844b2012118c2329611017a12f400f83eb07be1a1c050955305023b2a473d379010a30bc61888e71bf233a46e7830706361e4441d90d114f9239e0429379185e18d4618837d0102112c2a688e7070a40242318da1019e13948a6937502b214e2804d3791c0f0df46ed48e78a9a381cb088cd30d0e0c1c4734e078c52100ca228e0691cf1b5447388529c0f186c70396250b2a56b2618cefb1862118cace84649bb7589467bc677297d30c620186291df654040679178985f4de41be86bb0d06112c6188c2117d630d430a8c2f08ca30241f583ed0a9a20944208ddb101a434c8a995b1201130be30a8c350c52100ca22959f185d30c69bc837d0d761a0c225861b19ee2094420880d21a6454c6188d371a963e6e31a93931b8a182c13583850cd20dcc0ac85369863112c35d86830c3633dc412880d26f221048a990d322660df46188ddb1f36572c804d3931b8a09ac1c2959720113e6e225943b201a0e141cb8dc52476546c70e4ddb8d761a0c36187910dba376c36583070c5238e618e8465022e0fac9b34c3188964de467b86bb0d06186c42091530d861e441be95791bb630c467490c519bd30c635d86830c3620943bc90c104d621048a990d30d861e44406837d08960c3c618900d06ea0c7c1c281590cda371429b8dfa9bb71aec3418825101a112c36e86cb0c5211941f583df29925704ab38cfa99ef186c9bc837d089630f47cd82ed1c72376cae59047070e33dc674504787421e943d1880f21a650ec6e295e71d8e38726edc2ed26f244cc6ed900d8d3a0c3c405c37d1015376e2258385072e0e8491d87a50f46546c40790d3287638746ed8ff18c6a) (ReplayFast.packedGroup 6 0x4d8e2fe8c72a6ab17f463652af995a325c640844f2a3931e62a8854b18f146ae1b8837300fe38828cac07d00fe0dca7b6c1331ed9456e29085130a3a295a862c0b5017e07cca04500986fa388401a8f9b82ce57c228bc5170a36148c6b5451794b6145c5394e39985247e460e4e21862a0c5c01a48c78aa2231a704d3550c1d371631485a11b8a01ec5374deb8d06456a68fc6bd1082454c8fc85371a3e113c6984dcb833a068407481f292eb13344ba4db185da30a267cc6bd0d76382a4bac44f12e933de41d936294df551c24f49c581da137a4ddc2d304f126b6afe8354933b21048a990da810b0df4042899b89d6502c9bc816b0a9212ec6128562929713342a891c691ef100c423c3df08c11f468ae831c810b156c042465d889e33da23fc3150b4619f2238c44f2891021642380850c2a2712042c84708e21a0c1be865d010a0fc42018401080e579c23f89bb1c1a36d470789b71b021aec2648dd709ae120c28880831d5a07240d1819f024e13e427d8165006a2a1409f85a31ede56c40998cf288ff1a0c23f899d0d7a100c1f888f709ca29ba23fc6830d7a100c1f8882d0ffe11fc3e888f7935a100c6d447d18fa2252a23fc40311ed021632e80852bce11fc6da8dd7099a2a1428a8e0d0d761a0c8e3447f8d060df423f850f0a0a04a44ce850f09fa19dc27186bd1082454c5378da9132e266c86d90cb02b2081c2db4a6f8a2a43b4537499d9bde145454c447f8d7a1a0c1be882d0ffe23dc23f87d11aea18045cf47d18d7a21048a987b10fc2431c27291f9089e05646e08cdb228a29ba23fc6bd0d062094379880d0fa2252c6d4844f1be234d460f82ed099a50ec32b8ead08fe37ac31881c90106167c34d85b70bb647540d1494b8d7a21048a990c7283e113c69481d114dd23de4638dca810b0214314849f11ee152c35e8683105a1ffc4ce48f7812e01ec314837d136e388232ec8f70cba252c2fe8d8092971a0c35d840307e2252c4d6c44f2879252e2fe8d668cbb23dc4a595e70cb925d69c590c68cbb25d435d865d2bc255a232ec9750d760df44d68da9089e1a0c41287d1099a3ab423f81c9010619740d149ad8d76588a4a5c629010a127c4d688f70d761a0c3d8883519f21a2c4a54cf9932e025c03d8cf8935b025c03d86290a9626dc80449758a26148453d465d822e197247bce0d0a9630dc34187b1106a2a648688dee908f211c20184e9108e100c238868311ee26b426b8db112ea154435c884121a625e46edc6911ad318d436649799ad218045ca4975880e10042018db312ea25e46ad8635099e367c28890bb217218fc27a859f0d3638243324db18d06152c35c837d104a210440690d322a6376a6bec51f2b1526b642384030d7211c43419621135a36c46be84cd1ba620b428891aa935b0fc435c868306fa1b0c420882d0f22454c3ff89ad099a120c8af80830392067c0d18159022e537c29949ad8806358c267856d0a22369247bc847080611c447b89ad1c72154435c86831f36210271cc5fd1ab538162cc863d273e4f724d6c54b0d060df467b844f29b6144c28e8d5891ef1a1c35c86832c421ec441a96190d49211e42389ad13f6184ca65812911ee21ac80449fb8c2a27ea4d6c9ad108e1ae423886831c72381431a90c50d221b34429885710021bcc2a891950cae133c6ad51958aa2301c1758b88a18b1a0c70286350d72367c6098551099a2094379865705d62e52702c6b91c1658846d88841105a133486987ff10de15b4702850f0d36511436286ae9c7302141be8629093e01ec04b8e3910d6388271cc07b13624022710cdc52996479c0c992ae935b11c4042854b0d721a0c1be8825108220b440690d322a61ffc4ce89ad1bb718d436686d30cbe2ebe33083850c1a20641359596935b11e426784cd1ac511e62a586b90d0621048a986c30f2211e440c8159105a1ffc1be915f0ada0724287819d09fa045c33d831d06e2198cac0499d86fa18a489f849f098e15b428784fd0a0a19dc33d81932272479a423c471010a211c4ce89ad09d3185427449ad8c26127c30a89ac933b1b04309899c908f11c45d788470d0e1ae43418ddb0c6a48b44298855100220d42a886a50a26367a6edc6832c422a0c29094da908f152c35c868306fa1b0c42088470f22454c1c2854b2c5611e433d859510312ebe04284710c52127c04b8baf00f617a42d9859f135237124d6c09700f626b467ccdc52c492ebe314854b133b0df4343894b106620c43c487ed21a61e2c1c28479103205641b8867b0cf233e223cc4e30cda4312238c68308e2388461a8dfb0d76186c4ce83f10806579c6df8d8b104a113c3e884cb08f126762388e21186a186c35d8dfb010a1a0c1be8de109ca38e4af38dbf104a1b0c420844f101a1e448a985372876056470e859f0b6e085c89c8305063516560ac837088e32ebc30a8595184218d423884031b5635dc26585fd1bf2515469b959119d20c1c4ce9367103926766ed86568e6b19cc27a86ae88e318d430a86b9010a1a0c1be899d1b5646546fc8dcf0d22515469b959119d21cd423889d993b2210239ac3071b9e29f409981170db2373c3488635063a1e343c3878f0de6434c39a86d5070a51ac27e850f02ae35dc0e484cb27ee0f2aa35c67309ee1aba238cce91b9e36ac28184ef09ae35dc53e81410996))))) (q (q (q (ReplayFast.packedGroup 6 0x33c0f984df033e020c117835920a63184148839f070e2f542678fb498cb310452c95d904260c3c1be90c51832045c1828085186e319431a87d10da532768478fb90ad237aa632cc652be531865948ffe988329641be8213218a0c3caec855b18820e141b9914d05a60b7c05d80cf09be3184808838720da2f12620d5d904261a047548a59061e0df48628c411d52156c06580b9019a0bfc26f8645202241b464e8bc8a0db18d4176906ca023316464ec4cf193931062ad94db18820d6483a4c4185ca0d649fd4a5986fa084c8628c19022e0c3c18295d9186e296451c8c8f0a2a310260cc37d033a30646e54c658a9637aa52ccc371bd6152c6a08a59185531063408c65147257e40e894869833032c0db914c84270214ae582132716045c1be8371070a576461b808518321a7423c4c1984264e2c08b837d06e20e141ba8f5f2be200cc89c95d90ab630dc04293e909ee58e431f84212c661a0ca99962f0a9637fc6e88dfd22ae35e223cd5e10d065834acb854b2b05084e04295c506fa0dc4af8837504263104ad888f3036e067c041803327d21a6c0668425005e050434286812716045c1c2826b227257642ad808508f213f424990bd1da630646558291180132ae31a94f527ed30665c28c05043a585223cc37d06e257c41ba8213188256c447981b7033e020c9f4869b2716045c1c2826b227257642ad8c370d4e1b2c24b8cab20220a4460c8853101e58ac23c50118d02429a655c63f0d023aa4655901098830214ae280852bb2156c1be8371070a4e2caf8803309ee1a0433984f92c7642f408b837504d644e461b8c4122c651443628a6f01060a4460c963510a6216c3d6880122ca152c50e516386fa0dc41c2837504d6576447981b7033e020c148963698830214aec855b06fa0dc41c2938b2be200cc27b86810ce613e4b1d90bd022e0dd41358c37188251443628a6f0106429e148916298831a041be837504d60dc4aec8c3711e606dc0cf80830522429c6208c450c664fda85ec63f09d2533c7548cab217958ee1be9639abe20dd41098f5f006630c2b1bc479102318d440893f688f3300461384cf08f14fde2cb860c90232044406914910ae4fdc18e563597ce2ca45f28511201d58ce17d84e920d2403c81a8259167e0bb4592562f8d06435c3318deaaa67353c5498c3b1c0654cc5dc562b8b2e58a631a860ca2c72cec615916317e5560eaa49582ab2f34e4675959714fd58366a78a931a06565e1839596abc3317c5e68ca718a253e617694a69d5330dc64a94f90a961be260cc6d129da3062148c2211d520a42853c811101a4524412831d0a960c1c6795011a14e16ac8084cab8c6a18cc65553e9a7d257c2aecc4eb2bab05ac1be93890a92309428555cb8c2a58baae3c6570f5a15a41d255c58c2e58baae0c45d1c4149061769240ab5b08745005509a6fe0ffc7104c0b83a22c0252cc2ed0be6296460581d12a11569635e86bb184d568635e86bb1bfd56762f985f5165554ce2a59532ab33131c24d5407904a165ca035597a2ca4d4c18e47318f121cc2874d0e923f1562e233849aab1312ec2ae55839a5e4f3c60b5581897a519c23342b580ba0ad2abbc16b2609302e661957b17f1188e6058622a33f13948cf91f898af323c51c914518ad55ce171946caaab1aecad250d58d4a435436a53498d164d22aa9c0cd09b1553e0e88a1caa9b17fc5aa5547821e05028fac7a523e9547ea8f90c6aa830bb41758b68aa7b452c8ef9144aa670744ac186c2aa4f12ec23155238962118aa00c2ed280154768a9853290471ffc411551785de2cc2a89d43b2a1f013c0d055018c6a54aaa7fcf5f29e30ccc1b754eb8a161522479c37511e60dc2a74c7f32b414e7e3198e1c903b20745f582ef1665207617682eb16d5206e40e881b101e434c36686d30cbe4e7aa70c69329bf18d44ec54db87364532a69c6b90d7638c2a64c4bb08c152fe171824ca8d70c1c6f554558b3e16daa1ec1d1074d50ee0ce81a101d20282a0fc6bd0d7637da9dcc59f277130de35d8c36a52f4a5c18d53fd9706086c601504d85d60a3281ec3070d1a0ca2021d04d1d5e40f4021870ea7ef198c36a53dd85d20e8285dc33321754d8e368882919c9309605f8c24a5c301ec04080b501864ff243bc19710ed4abe03e8021235542ee02d8f5f1c8b38841b74e07804a085413b80d09b8b4f74804497580fa02fc060839b2355147603e802b2be110ae09f834a810b10ac201837d0a3a135c4ba8407080202142ad8531191621ac27490b909ea13eca09900908fe1aac847451d885614744bac4eb26f205ac2a484bb11ed1476042842b08064abc298851d26c617f44ba4c8b899a133c633451d991614742888c8c991731d42898c6898a7322c51a8c5318ff13948a24c7b8b3218cc306499b8a5213f2215c37d133610aa285c4bb0ac510ae63d80850a6210ac274c4e91452145463444e98a3e1444516442b810a31ec2988c7929aa13a42ad84d7085625d4267856d1c8a4b82215cc7918fe31cc6578c951916133434884e5214a15b4215850b0ff9327631a90ba92eb31e46338c6912ea31aa63dc6291c0e532c89f849f0252024426f80c91b8a16ca298cc91190e31ec64e8ca12bfe113c29853dd818e09e29c5c37d1b960dc40db819ca31b0dbc1e582d323194d9e2fe85ff1681) (ReplayFast.packedGroup 6 0x4f4ac884792bb2188c40d855b186e1b6454c89e1146a152caf68dd1184629fc099822d1746086c79c4a358d06312ca6f481b946a324a311cc371bce380c7148c3b194e340c272854b0c361a0c40087df228a2a4a23cc13d2b2202141be8479148657642ad881b0a96188c6e98cef184e08844f08dbb1505188e09e84791486576440d854b0c4617d45ca46239036152cac886230bea2d62311c81b0a962f5c2cb881b0a961b0435c8a8510aa188a542c3070d0229dc511c4e31c65206e35c86812b221b649af86130f62452440d8a851446306cabd8ce294471a0435c884122a6200442987df06fa13948fc90c7175e0564296826b0cd62c84511914517bd206e35c86d926be184c1be881b0d721a0436c935f0c262004429862297af087caf14a998c26263a542ccef2af6309a521c479027a564436c95d926be184c8298c370d02200452187df1c1a37bc6848c7f1531290e2cb868110021ec43ef87fb17ae2a142728be714ee290a5f3c515228a15b42678cce950b307c5428ce697af30ac6798a85844256ba53bc3070d32204a23cc13d010a29dcaec84790a9617cc6354479ab2211e435c86812b9620043ef88530d9a18d46298c948ad318d42b44a778d0204f4ac894d5191e32bc30b95d9193257e427288010fbe315a3dbc3070f6d28d66448ca318a228c4272953c935726ac3c549e1a74e050401783172be11ede9fc914a8cbb563c5e94623a29627822b4d3f7231e1b4a109d3730c1904f6aec8085042604f46d68623186e15a43db8a3514ee19743418471194519761be88010cba214c6f194611ad21b4253bc6231b4631f4348868321ae0e141c3900d19a928d66e18e291bce329c272868321d91ede7018dd10d22324c34190d7070a0e1c8068cea8ad335346a78d2508e234e2296c54b1082454c40088530d221b448fc852d070a05641828370827b021410986232bb230dc2b4813d0f6d19862a5836f06ea0e140ac90d70cc2206209ec54b0d020df4542813d1036306c34890d7070a0e1c5f3413d950a152c340837d05da206c400884110a6454ca30813d099a457c0e88a350442438c1358a77175f47e4aeb86d0827b369466b813d0da12a163408a85182231149378c1e950b152c340837d05da1b0c420877d0f22454c5428baf195e37bc11091f921c655e40ac826b25aa34225d7c2ed0a961a044209153089e431c6058a7a950b320c6d4822123f24304abc815904d64b5466d47b7810a576410985690c4630dc5428baf0aa2588463c8d9f180e165c31a82210d220bb4366885310ae20143ba880f0de64f4c149860b0cae17cc3db4baf8d022ebc6098c9d184d2ebe340880110a62ebc31a8c95044244ec4f04baf9002214ca9589e0950b1a0461b95e7150915a6311837d0ad105460a883208ad334843408c37175e15a4340881b1a621a4427288011a3e435c4298159070a21bc366837106e6354431886750cf23d7c2ed4baf9a5234d46a0926f1aa92a166eb8a851b6a074428a8a1b899a3ab2109c0852b96084a40dc54b0d022004420885322a61f6c2cb86350da62ebc36647b7808a1eda1d2c8010f4a2502109c3a5010a576461b821302b22f5c620881b1436330c60b4a1b9036152c0428c371d52378c64486350d063184400900d10a6286a754c54b0d2247e43f98859105a1b3434186351945206e0428c3706fa308c6ff8dd119260bb431a86910d063184366830f201a214c42d881b070a571c4004c4198be1a0c6204d69870a403467f4bd79bce380c8fc854b0fe620b43418ca6944f0fc42d649e193c2374c66e8635201a286e1c286d293c31a4436886cd070a18d48068cee8fdf020c1f8844b2b3115a637c8ea8874b084c0ac95d9144e0e943f789e10a9628746098c2703a2145434886350ad21b3442c87ff0caa15ca4f0c9e11986286c60d81d10c6a2f5c42c87ff2932133c5fb4bd7a8c21b4c09e8bd699871a448fc87f310b2518436886cd070a18d45f3d00d17bd278650e8c13184e074428a86910c6a52ac2b747ef97ce1fbc5f443a5944e1a0410981592bb230dc6b48fb50a960bb44f08dd314e218d42b481d10d26337480683850da645f41d249e185da152c3488569192a2a0c11081d118320e9c67787a313c240322b4c54b0c6a1b3442b885b0de61eb432b84cf0ad20e941c28387201a330a7dacc371082454c400885328c23ed48fc88190cc2435c36683850c6a40346714fb585da200442987a5287a29c46ed8a829ad335a42a595309ad31a04400884110a6454c75487ef103234c43308d689d5334ac6ed8d3c8fdf1a4427291f90fde1fcc3f088590da21b341c28635201a32ec8a28a50944f084c34081592bb230dc5138ea91f6a414e2a585f517513ed661b8fb4944f307c6158bf3144e404628a854b23f207449f34fb5900221043d291531282074454291f914f53aa66a08d350a9643a264ec63518cb1a444ec4c618d06312ca6f94f92bd9312e348869319c131066a68d2f1a721a4431a854b13b12c861108b209833518452cd15d2af111e63488693189508be110929684270214ae58085045e5764109830f06fa57848628c19022e0c142ad8c3708f20e148a680bb0196033c0f984df06b23272117c0852b8a5764109830f06fa431460c8117062a156c0428a59188231941c28373229a09ac16980bb0196)) (q (ReplayFast.packedGroup 6 0xc1404295cb0d0233dc3c8831b044256945904531861e0c1433d837d02d64e242a484bb0a62045cb16941c8ad32f3c3ef81510cf604f46048c4329a61a24705854b0ad12f3e3ef8681027a32b45e78625195e53543448c950a96536260dc50f1447314c27f47df8be21f7a4dac5132b7914d630594570a691f7e2cb86bb02a20c3c182867b0d0204f4aea89b517c23074614869909ca209c3ef9145144926d609e868102a20c1418786bb0b2e19ecaea8a230c2e0c5c18a82211c661ec42a59611136a26c49bf803507fe266a511cc55191a1a6464b84e5104e1f7c60d468998160542298c503034212349d5415182a21a242f885308bf308842cb83071446452a298c5f902a204f461982212bb237e4a0f8ddf09ca313c67d86990a61313e0a8813d189e30dc77d8dc11ebe05949a7869f0bca386a298c5970d0214c2627c151189e1a2609e8e1f010a1a224cec6bb0a9a2672629c1171bd5313e2f88c4e8b4b16947cb4c4f82a204f4aec8df90bf230cc1108d490d02377c2728e230d2243b46de85958c6a0bb43f786cc8a67139441695490fe60e142ca853298831a7c464c7dd21a61394286878b025a23222fccc4102a217e2625c3ff0a0531060a8813d193d2f7e8ef850c94ef139453b4b2196362f7a53bc6a5144f20cc41887ed21a656d4299484f8d0e213a40dd3bb2c12402240cd42910611ede1c3852103a24dc237cc50307e2198685b93d282a317c40a845698d0208843d8852d900e4524190831b022e19ac513850282a315a42a586bd0a5604f46048c370d0214b40a88efb1b823d7c0ac8165269e19cc34f86610df220b43f98e3910320884334866d2ba11be66568c8d195253a48fc46618a961af462541518ad2152c35e813d18121a041be86610df205640a8881b1bda339460e8597060e1a4c11087b682a3152c6468151070a0dbc1358a768df3152c35e8c090d020dc41c286f894ef32b462a859717cd19862b4813d0cc1206e2a5852b1812139453b46618d7a1a046f88cb11c62311c68584e50b2e0884183881a8a5b15a42a586bd0a5604f4604868106fa14b43d8884122a63104330826b1642056471c88190442138c33495de96431a0435e880110a60df41b883852a921e2c60e86631641310609e85690a961af46048c4102b204f42a586bd1812312e340884122a647e46f84c4587e21412620c68106fa0dc46ab83850d861eb48b28a9a8a5b152c35e8c090d0232b45e88c8d0b2e55543f990c70a5a32c237cc6f926c5306e8a28a3694471a0442988551446209a2b4c56902d6306a2b4cc41027a30241be837106ea57641c2826b0ad2382a620c13d2bb2383a5ebcbd7192d30d62899348983f1a2c3468cdc8b5b0fc440385ac935b04fc6998151070a26b260dc13d182b17d45d34813860e1a4c4094c118d3e4d3a605c67b2ba91dd63ba87a49813189430b8c4297cf18d48a5918f0c192f6e58d8c88975f19fc35d861b23d23144b118ce08bf317e45a44a7799f21a0453b859721d2382a53bc7b1105a29dc3f991f919e12a663bc826b05192a1617f80eb01de067a0a3c3a323d6434209ec147027a02145428c9b2b2233d41838c2d1c26376434c8e170c6a1b3442987891de62eaa542c13d010a051c6a18a8519ea051c09e80851c26385c31a8c2d05da50346ec4a85828e04f40428d43185a0bb47098e17146b0e1c31a958c900b0c74b0f850c828f04f40a38de88fc30c3cafe89088f6f1ec451190e68a630c1ca4b4147827a051c2fa8b96828f04f4aec81472b221aec2cb85310fc21a0434884e50f6e18d4366885514ee17d45ad47b7827a1eda3f0c5970c2e1aec6488c211b9e33a41108a8510aa452a3dbc5f5169114c63408dfb146a30d20a8c69109ca478c3c54147abb2185c340813d06fa0544298830f201a0e143db8805153257fc5d7854d18123684110869109ca1e2c429885510b61e243f087ad028e29a25d7c1512bb20df409e8531061e40341c288050d02185c3db813d0c6a50fa54cc8050c2e1aec340884121a62a64aa491751b41201630b86bb0d0237ec6f095e71b7e1394420844f22a6306a3dbcd23100914c60a8813d2bb2165c30b86bb0d021edc5d785311842302460a8bdb0a9a0e1caa44531827a576434086bb0c2e165c0a887b7175e14c411082ed0c6a2f9c605854d22f1302e30b86bb0d0244eca2c844f19a52ebe6fd8c0b18691ede6918bae82a304f4aec87b7201a0e1460f8c2b182231042fa8b32828f0e8c1908151028e1432620c22105da18d43f786d298232f2c60882ed294130de1be802f1f3530ae2fa8bb0983f17d45b54c1b8a6e568ca6e4c1199423fc464348059a96552469647b78b2e1aec34087b7100a2f2c61a8c21182a2f6c31a84e52a5629dc42a480585da2f9c6058635182208843f7952b246a337a3f7c5970c2e214c42b88050eea203c37993d30526182c3f786569823529c6274c0b8b2e1aec3408a3599fa378451a8ca097cf32446748a4327d51ede35d8d4b1a6e34b462e8cb70d2213943db4baf9a9634dc6968c5d196e1a44ab04a999b9e3fc46fd4a4399d20e1c6fd4a3584420c1c272881b8d324a44abc465d812e068a311c635273d11e6110865c827b04f4ac886d9010a11e4aec8c370c46206c3418a351bfe378c67f854b09ca2a6440087df228a2a4251ac37d010a) (q (ReplayFast.packedGroup 6 0x33427d846709320282013cc3706fa147404285270d9618bc013937f00ae0e641cb8213066e0dd44b6813d1882140c1ff93d9092e56ec0d1863f084215ec262936e92db17cc4b64c4189f6063c0c985912342126a19bc397070a02142938c0906fa09ac1b5827927d200ccb048685066e410462084fb092e0682620c63f188238c471695111b31310665587979b3a38bc319907e80af02141be86cb0c5e009c293835d0f2e1a84564816506d60e6c06782d705ca0b8402b8503256e177202bc52702e613ec0c98056984b310c6568d0729de354a02bc057045a3182564c08506fa23cc61281df15911e5e042852706ba0df44f095370d9618bc013937f186e14749f4867d263e05940b5836b18ba0e6c06782e52a4a07e402bd605206d009e042837d0d9618bc61b85270ce619dc27684eb09ee323c0b28c93004e068c51380970aca1e5c88f84c32bb63e9a013c0850a4e19cc33b84ed09d613dc647816519260e5c27a8385039207948e6857b03220bfc24d9133247632442ec954b010a149c27584f5093644cc013844b09ee0df428e8c09192a085c62083a30f4a203c62b8c9900ae432a64cd5db182e11e4abe4c95845a3f9c7fd8651200132461cb923b22660ccc6484c938736033c17282e1224632462f18fa6991f30dc042837d2be20dd40ce82771ebe077c1cd813f06c20d42641c35d1eb24254845903f0c0e341c6f68133152d302e605818f0b1d0fbe33c867b025213ec1f78e2098f3013c9f784090176566a5ebcbd7089e26fe4df8c0e83f33f8480086071ff1010e81181f9008531867e98fe71d1a3f847fb81fd008a1c3a62ecc43195a341c6f695eb152d315e2cb860a8bef19ec1be94130bed314e27d81950935313e79a8fd31fce3fd49778f9498832ca46314c399fce19547fd4c1f9b4e232634888c8935b349c69f8d570a9a26b260dcd3f0f4e30a260bd5b30be63652374c6e91c1d302e28284910b152f6e16b839a979f1a7c2ed4bcd870e0e8258dc4e522852b26513819e937b33646e689bd1a4d29de04286db061e19ec1be816b271215242ac85570b020204230819f29b6007c05d80a0944f1b2c24a8590944734fc6148cf12c1e53ba4dfc21d17211a2634983870d1126f61108c188a67153429949b58f2254b24d3c37d02ca30924d1d51d10811ede3488bdf0d991ba6604837d1a7e30a46ea82ed0d2218d464b82210fde1b541c2836f04d64ed49fb46898c6a0bb49d046098d221a4c67246058d2613940998bdf229517e62b284d30b250e5634884e523c61b32192c37d02d60dc41c9839504250c3618686e884270df428e808502d657c48a3802501a2116c2ab92a882a30df4042862f2a5d04f626a84d301a10216042813d02a2084c70a860902a2084c04285f9137e26f4192867b027a38541878cf50d1a0c1464d941d022e140c3448db70a9a18146f946898cf65422302cc0b064b02140a8813d0426385470b86872bb237cc1be8dd90d4a1a1c419883121a60c949c7878a864b434c7098c2d0c36203c7028e110fba1fb434386bb0cfe1394a58850d0f1648b43028385104e0dbc1928f5f188233d22fcc5f90a1e054404282131c261aec616861b0d1219ec1828a2319351a260a880850426384c35d8c2d0c3604f470a867f06fa57646f98e170a663762304ca870a3637622fcc151010a084c70986bb185a186c09e8e151936588c6ec421382a204f404282131c4e18242fc854b2bb237fa304c5131bc517e604281510426378c042813d02a2084c713868b19465764ad095cb2ad1084e109854b0d120c3c182867b0bf2054404295d51ba236b456489a71346307c289937f179e3882109c0850d12572c18783050cf617e40a895d52ba619fc35d89b50f6e29dc34386a509ca1aec41988310fda203c41390d3218e182430282128d131a240a895d9010a289c2a58b1b19d637040b28efb1ebe30dc2fc934f0d3e17a46fe4b1b8bf2289c0a880852bb21a342a58dd10a261a9441890d31d96380a53bcbdb19c126d635d8c230c3633ac58d8c928f6f1aec61d861b2bdd1a262fc8151010a26d4605830f0cf61a2436086bb14ee564c30d8bdd18761edc5104a77979a57ea4dac5f902a202141be89b5144e1b042a595d91c06374434385130d4a20cc418880f21a638143688dfd070a1a7c4054a278bf20544042837d2bb2289c30d8c3b182e308c343851314ed289e2fc867f0d760544042880110a61f7c7658de6936b17e40a880852bb2289caf6854b1a72380c4da8dd0944f57642fc86bb02a202141be8c1b0c362f7461d8c171846144c2728a272199306e33f88010fbe214c6f38d2f28c23382344c30f060a19ec3448ac91b5a57b42a5937f0d1a269c4d18dd11c42144c5e7c3ff29191a2635d8689179b1f7c5d78ce08d132f343448c88975f0c1c60d8b1a9643045c27f47df8cfe54d2344c513175d17e60428151027a30e465286830c361aec71585f90cf60c3c68095d52c0e53822fcc151027a02147158c39194a1a0c30d86bb06fa576470096070a6637922fbd5090a0514c69ca83a082a304f429881511c3e17dc6c341518be204f42988151193e185c619830f19f61aec71185698d2617e2298c13d0fbe14c4b0c8a970a3e3662298c7df02a20c3c5e785690a621a242a58cef2afe309a344c1510fbe2f3c2b48531061e) (ReplayFast.packedGroup 6 0xc3c33095cb004e0df410c8c43195a354c7188ded04421a44111822106420c6c08b866b0a0a16b43d342238f1a1e1c3bc90d321824e543c54219845e0c3c3308c3706fa088c1488219033a059409f8ee70f0908661118218852319841b04219810a572c33094d3045e0c8c18789bf0dd20864013811702520a440b2819305fe0c3427e83f112da506c19b82210bca30fa186c4ed09f229ba17fc6c50bf2302a148c37d06e20dd40cf838504d6020c1488811188d088eae5866129a608bc191830f137e1ba410c802706c20c3c61b808503be04fc0f2837d0a3a05cc7ac8223031e064427f85051e0a3acc33984ed080a0104405896d072e0dac80482ff207e07dc387905084470c3c191837d02e644e41b895f106ea3e347fe839703ee3d7c9e1821f05fe409c39e905105824bea10cc5970d02318c5e88913191a32c434884e50c6a165436687b7289a28dc111821910a61144097830d104d26fe042837d02d64de41b895f106ea451c4d38557004a4f0240dcc97190245d4658479786fa077c0c788f2845f0df401395cb0cc21e5c31786cb07de534c340881b0cf60c1453b84ff09fa08bc08b83f11446506c6f5854d137d206e1be80272b9619843cb83ef29a61a0440d822f00ae0d744f08ffd227205948498565019e130c25d935919051e5e042879710360d6c51389a70aca033c05e84d309860bfc542d051211a194484a4a2786b6424a4ded12312eb13b44b4c3ff09f9206e1be816b26f2269c479479786fa19ec27e937f07fe54dc4ba8e208f0b17cc5314661804e021436b86610cea0c3c9e44661804e198437cc0850dae5142332c4910b25198604286d706fa54bc013862f1592302c0b581650aca134c2c9818f29a10c66707899d1b9908be6468c9724de3202109d37912d21522013c08506fa009c10983190c5e1b2c2bc8587034608bc187880b06de19cc63c8502845f02141be819d02ce059409f81a30106149c604835d07de199460b8221045e19ec18286f8845f0dbc135822e8633084c0428527063254dc2fb431986fa02140138527186e0dc41b781651ebe04fc330837d010a084c013836f06e205940b587850a4e0c641f74785803a007c202809704f2068c06791cd2b150fbe6838d531c620e1c6124319810a149c1be802707de0dbc13582131812165c18c81a3010608bc6238be717c108be1178307092f17cc6664319810a149c1be802706e205ac1f7835d12da0dbc0b28213282607948e6857b03220c6428183ff1b8a081413b82ff2c0a30e218cc59707de0d747af826b29a61a0427186730cee13d4865849b040a09dc22591332b020bfc9a385e30f2e20343048f070f0a0c6461c4213810a149ca698c0906fa045c24b8305061e084c31786cb14ee0fbc6f58a230a9a26f460743ef98c62f4462a94f91961084e04285270252125c18a823306fa0c3c4f0835d18ba165c0138c0907de05940b58213188215dc6298665991a3154a118a3687df0214293953702520c5433c8675060a045c1be8373008609ac03f8f5f04f2032c06782df05a615945eb831d0bb61e34211880d07de112c308449789ee04a401380850a4e534c604837d06e205ac4b6849703f2015c3328681144614b43d8854d1b9a349c60c8cd8892f0df40428527004e0dc40b5896d024e059409f836f1ebe063c28e81290426310426a84d30aee04f492e82770466125c330c3610695125e1be836f1ebe0d7462781f90442305a013c0850a4e0df4013867b061e0da4a9b84c5092e17dc33081a0892f009c18784c506d202141be8129092e18bc05086cb0b0e067a262c0bb01720e6a24bc027062a04a411984fb010a149c1c2830f184a0d741be89e12a6e0da41b38c090086125c0cf84c5144e1b142c18499089644cc40d80cb150a48ec5eb8c53982e08847ff4c17983a2f84a118a2497af318c5e8906d1961206e1ae86790cea0e149b4921b05ae0b842f18797187256cc61f8221195113161b389a70aca033c9b4449789f6149c1c28c2506ba19e433a8c0902e6077c8e6819518a64da4225913305ae0b9417085e318c21e5cad9950d044230fa021c67b281657042a44027810a149c1be80270d8a160c2bc858712da010c24b81a3098a140c0278665866e3e9a299d4d30a651316042837d034613149bc84ed0a4e19cc33b839712da1474a698c0903f2015c7d38665009a30c41998ffe8ccb13b405090cb017a191489195da898b02141cb839906fa149c4b695f701224f4433283370a0618fc1ff848d08421312332d5f7072e0df4042852726f225b428e8385181219cc33b84f521961264225913324763244aed954b182e1e5a24bc0850a4e25b409484f7066e125a299ce0b1c6237b42998dc8892f02142938fa6866f0df428e881a80af1a044df8221183a30a42998c4680870214013857926f2161c2c186c5070a149c1be835d184a015c0b2836b0736486c05d80cf05ae0b8419b849708c6010c0d18661a7de140a021c173032608b402141f98be631d2021c1f917ae010a24bc6c5010a160c2c3857926f2015c0b2852706fa25b461b851d181257dc109850307e20ffc80484970ce2381c10b93d3100e19943308307197a1e9c5f0466598c61e9c5e844978cca3e9a19bc6730cee13b4649421389ee13ec0c9944080af0df4af888f3033a067c00e80330172)))) (q (q (ReplayFast.packedGroup 6 0x1a840318873109e0e1c44688708d43018c05b80c503e62334064805d00b61a8434f89df12a6158c44a81d11f4a17147e346a180c602dc06281f30d462334064835d12a6158c44a81d11f7110460b5812f86fa0dc2031c8cd00c610440978997136e225427290d1186a20c40ac87dd228a370449c412f996e104406480c50ac6233403186a3025e14a44c6412f8d460e743428cb921a2213c2fb883105a21f74350869f10322c6c097481980b2206449246a1909e17dc16886a3073a1a143508323025e18dc4d4412fa1a220e43ff917b10621f742728c350a1a04bc9014cb98cea32e4441488d8d3e17a44464cb9909e30d41c2815926a1263602e805b206a42bc2e2898d0d3e248c430884e996f018c4edc8cd0a26270e290888090c3016c02c9035064e3dca40cc35f2845104606480c50ac619cc03186a30046005c9c4812b0a5213fa207c84f064e20644c3423d80b20c9c7ad423b81ba07548e8806880c721ac02fc0c9018a017c0318563196d018e13088d880bf017c1af80c9018e031402d869f13b6158c4f386471385017e46c8cb91326218406480c7018a017465d89330d3e276c448856313ce191c31b823b047a04bc09890b3081e1044031805e99770c8c1af4cb986be032406380c500ba016c02c869f13b6158c7a18f690b92191c7bb4cb780b640a24e0c05b00b219e43388350919b27044664caf80ba016c02c869f183e19e41aa49c19e122702228c59f00ba016c2284cad8c564c0c2dc49c19382016c02e85dc938317b44e04cab8baa1812654c0411d0d329604d932698af185c62b4ca38c2e4fda650c62923cd327e06c92b49933035c99b4c958aa24d3260dc62b1835324e3419538992306ac9984a6d887e00fc034483f8ec61c04033800504851afe0a5925b0866448441f801100064caa17bc2f7050f1afc143828914d90bde40087b10f4a45246ee83a685eb0bdc17a80d0991f15343d84c83870a478263cc0f123b5318616c93d698bb073c2a9856e98a7185430f8dc8989f3c140a48f58988301ec040849e987f19cc33a811498730df403e807f017e030497392ae986f168420085b2984b174c33e4c1f8d3e177a3dbce210f6e00d260dc5a3044e16d260bc0bb2a05302e01a8167235530265a3844f16852f9e20184a097af10042768502964301f403f837495931b1c0d14a238102288a54dc1c506e108be117903b1d4e0a047f7422f845e09f41418e9e845f3a4c13f8fe482d305a41174a978172554a53bc0550b65296602292be944f00bc9a04a2387be00d24dfc9bf1dde052c76b49e181f204da4dfc149029e3ca24d6c3eb08bd25b61a893130699230e07d92d7240252e240dc163033a06d408a48118d264e6a405c45d0931202682d842d20bd1fbe27981690fde201ea6485488fdf150c2a2846102d2447a3dbc12702ce4e2a3d3c1970a66230a3cbc67318611e1634f86610cf91c3e31382928a6714cca488fd28a2f456c28b46f986a21ba6087867c8cc30c443304665809e48ca299c2630a65198618980348c13065c461460585c6093a2fcc68721a917de3438eb8864b0c946e545ad997618f465c4595a19600d409384fe8b1b026c24e4569a0e641441cf8fb68a67524480a451d8f2a2152280c69d07dd125e08381090cf9121e343860888a31a6c2ef43ef86260d3219bc26904c24052192c1b903390c6652c952a861b0bbca5342ff8a9a5522148c08f033d08be279854484470d842154219899e13346ad41f987264b4a021c0270a1e08640fc8501004e143c02181f90df237b46cc8519152d07e62f880270a1e010c0fc86f90be6300a0fcc22f004e010c176822303f2088414885f30c6a35cc3f79234852336746f88519153508be02182230be6346a111c0270a1e1be2021c5f12b96009c28786810086534c1f785970446311c5f88bd117c20e1c183869308f6214c3c48827063a138c590422387de534c0fc82910ad2125a109c4870d95010e013850f010a0df4a9786d7008619cc33a84ff09fa1e5c3324043810a143c9e540278be202141be80270db61b2c109862f010a3b9436d81e706fa08642938043061e3bec6e08391064a05941e582d32a6e463409e8c410345010e04282190a4e54dc1178305008617dc08b82231c16341c7188ded152e1a4c58d961f0639088e1118c14852317cc6ce422f810a08642938325045e310c7058d071c6237b454b82210d260c1cb188b1a845f149c60a8527044717cc6ce8d73199a18145314213810a0df401386db0d9618bc1098219810a0df436d86cb03ce164c2c78491092a269c27e819f09d60bfa109c0850a4e07e2021c67b26fe05ac02140278be2009a02bc16b0a91009e117830f0cc2572c340837d0432084c299822f061e0864109866129a6572c013868106fa206c02b82230a0a0fc49e98809100e209460d854d181e1e9c693422386fa1984ae594d3043208bc18782130d02206c02b862f186e009c04281170252088c148815902ca04fc1868ffd283608cc10183f106a219cc27e430d861e084c61b837d0a3a534c340832128361e1c3c8878907e21b0c3d284fd09c619cc2768319101626b485d8385074236c42a68c1e85230c3c1be8371033e0e649ab80a124e61632111c08506fa1b2c1878581031e44e48074213810a0df4275816b2be200cc1094219845e) (ReplayFast.packedGroup 6 0x31e6364819e98a300cc0158025003a0df47224c3584064cf25efc91104c60bca5eec69117be1e2a596c04d26ad2c4e02984fc95cf1394a074a5380a24a84095816f06e126de26191d69353294c4d489b695c318a42dd4ad980fe0b7c63c4a5382fa26da523d06f0b8a40724fec4af267127e606a806a93e706ac072871c93cf12cc21149dfa2fa50da4edc58b01e2163a4e1ce551ca2392c7268e5d1cbe462c0d380e3095646449f249b79d0a05d473c49a982f23dea2f4c5e913522edc2f28bba8bd317fc2f885e9176526c64d88c5104362f724d8c21f043a2f124d4c5f50bda38924cbd42101a1244601e8910932709a40374783807a01a20ecc1d90eaa1e0a4c6c15502963d624a9c15502963d320e9c15503a520fe12e883e929f00e40444137820204da49cc10102b924ce93a80d0925f0e040cf4925897614fca3749238aee070c27f84ef027d232624288c88f0314ac0b842f38f020bca48dc4b109b5245e20480310255244613180668a4b141c292490b87ae12ac20a4905807201a247ec68d0d16330246cc0b9019a136a466c50714ad23262588846917732746ce48958db64d7a440c01b110122460e18142911b2e3c0438b368467015401a84010465220e03b80751ced2206018840890fb06a48f881348eff01dc15f827d0efd21ce31585b290e32c4c4fc81d115c121ae36b859290c3082c16d824c90bf372c0da819c909f0034009922288ef11dc1494839a9da0bbca504833906607440e789f29067291c0e68ad8903320646a58a53039a2b9a40cc8191632072c546481983a2073c4fe47ed87be532231dc63b0d991f4617182528edb155cab685428e3f303c2ff8b2c8d67143c771423380aa08ca350c6c528891a1e33b85450a920fb4a6445f780aa288a2b6c681280d1486160909a8a1b1a4c8a788288a1309cc04244e1836601f407891b6881f129c2839478878312ac1eb8412847b042ca4241ff807649120e9c14b1e6d0326813832720e5018e06f806a80bf017c02e805b00b2018c28783c1081e261c41890d303a6245c36885f7070a18c406488fd06aa19e42f1886f121503260e980c9018a158c03183c1081e245c28789871062434c0ff823c83a7017c03183c1081e074c35180c500b6008c1b0934f06bd07fe1e083230d460d7a0e9c50f130e20c486980c9018a158c02c81d3047a508c44a41d38a1e074c062805b004607fc9a7893883ff261c41890d300b6016436885f7070a0d2c31a892e83a723344c388310d1619fc06480c50ac6017402d805909c2143442f89391236390c2fb884f1eb6421481481d305a212bc1c585090b8a07fc940450d930e20c4869868b060e08f4a0e81171176225211ec05b047a1b42270c05b00b221f2207c19712b10f06270886b0eda0f0409980c9018a158c02c8cbb1eb50f06207876d019203142b1805f00b6016443589330a1a14841e081491e863d6c1de88d904ba3d3a1e0c52100b601641e083af2945148602c85211de2052c76c45218292053c795450d919a031405b805903e6253c0e88ef102923caa207c0630046005c3b6812b022e143c06480c50ac6017c466886b13ce0f0465d8933018a016c02c802326f24d3c18789b1129e0d54464838522cd0f0602c83c1284624ca1e0c91113ce016c02c834b06a20e1418287d10da1018e06480c50ac6017c466805900c60f04207850d0eda1454627450d9326220435986d91175103e02c840f11021484627440f8a26424a1e0c063019203142b1805d00b601641e086b9081e19fc343850d270a20c4869856d0da242bc81a8f732226218416685090b8a03e40d88149026a07fc95d456d881e0f042868063019203142b1819700ba016c02c90af206a3dcc78a85f7109e1714257841901f206c40a487c1224204da286c9db081f233420784e10a2a1db2207c063019203142b1840f09c321ac4c9440f80ba01644358f732226052444843c180c6017c4cb88cd018a02dc02c88950a2a26fc0e481f307821abc4f3898710721ffc8b893b3136d018e011801700c6265c20788950256138443589e689c3265c06480c50ac6233402c898710724de43ff89b71ee6152c0a5856e881f233428a8894844705ac33d837080c70324062856300be23344358063120a264c1118923081e138211ec23d2051138608b91771e22214a207c2231246270c430422380b60164a5289c3109d018e03180c9018a158c11180c9018a158c43588cd016e016c02c840f1122145481a8f7302963f340f983bd0e3e41a2207c05d00b23d6c84985072109088e0118017255a008c00b812b0d222334289805b206a01647b9805d215e14242078223029603740d488830a261a4442782cd0a19088e34888cd0a26016c81a80591ee601748578509081e031405b8fcd03e6063c1ce8f91035a0404111815d0e82213c3b282cd0719088e28986910a961382031c0c9018a158c2758023002e4e24095405f90d6018c4ed805e80c7018c11180c9018a158c435856d119a02dc44881f303a20d847dc456d90d6253a286c6a510721ffc41887dd10661fb42a584e5186a431c2b6850d00ea12948de41d390761eb441c87ff03a615cc07383a689cf03e4273850c8447018c40c80b7018a07cc35180c900b2158c111835d29663d6a111c6a1018a018c351805b0046213c1c282229033)) (q (ReplayFast.packedGroup 6 0x399c07984b724ad3a4e4308e529d1b093401781409d1703bc93b4e87894a3a161ea84549d0719347304e798c9e3952737c4431cd710941ee8e5a9c730b5472a82e31c67193c733400f83620c9c71991c5239e1d8400782469c6700240058f408e570af416a82d71ca239640fe8327048e1caca344d419c4e076a3acc1a9035639241a28e588ba707ec10b85d51cba16f406980bd007a10e4133806b26761bec37e8e5f0ba61d6472a827d044a350432a83df1cc2121423045d381e639842e984a7095239742ea8e668ba703bc72680f31cc2034c05e80b90e4a1eec01e85bd00ee38cc72e8433106e372c00887010eaa38e405682c90596396473385cd0ba639ac724814b026a399419193e10ac60e742b381da9cd70d140a286e9821a1ba271cc84d0f8e39240d381ab1c9639641a293a69c6703cc730803d088e372c2de86fb234638cc72885d51b9138ce0fd82c704b2090a715c0f31cc238cc06980f31cc203bc7268e2b1ca202ec7358e5d1c72093a735c0ef1c9a052c0d4807701e6398406984330f06399437d86ff0f8e38341658e591c874aac7334e39806602f42124e33894a129c72f88d31cb938ae03b814b03520b1c12c8edf109a530419184a91cae39647328e671c530eb49f04e2782963772712c7bb1b7a43648648e5d0b7a10e420c4e239cae469c7274e1fa1ea398270dce531c2b0a5417d4e11886610dc73085771cc5383e0d582c30f8d383603b82c92389381e25384a50952397472f8e651cce02046308d9f1ca9380e1f093bc9bfb016c48880671c9e00dc101803f006a0f8472d4dfb9cae0ce47244defa8ee392a6f6c6511ca937a69e3843304c600f46e54de584ce00f499d4de3875a395a6eec1451c91375e1de8e569bab19447334dd38caa39526e5c0e100d537263268e669b8b0ce472b4dbf8976335a6dec3331cad0a5e03b82969b77394c6dac36b1c9536c60d2930d1cc9039e07382cf04ba36b621989fc9b53232472d47139cc216f41608da50e26129c88c8e5c9b4b000400590489b4301e425287129b3f06e425f85630afe19547304d559c924f349244d4da7ea394a620c1a502852cfe2e483d3095e106a0ecd28f073e06ac0ec4aa3a7ba4d4c7794a1b885a10cc85149ed9f6e053479049eb829a054c0aa8ecc93bf277c140827d1cdd277e735827f1e65270e06a91fa8dd7154c375499d84c2099c7e9491584c209a474a48e1922a23824cbc26704c23e4a48ac91503a20734551491596d6072c55448e19416280c0e789ec91bb158476e80d08adf2cfc5948b6c875307441d4856e91af18644ce48d58aa2286a460c4cd0ae922e631488b8830f20b43a581869173100c6204021804217fc2fe88c4916b277ca30489b8d8e4312434c28104fe3bda010c021018600b489146ed8d02516231ec07d2b550cbe31690f085f319d433c85d882f718849e7402b8aa655ba010c0c1016a237431e832f00420c04a02402182f6008431e80b501820be41338269010201ec038801900fe00ac03e822b11aa3f9c7f68f7f1fd63a2c7ef824f06720ccc25583d7087203542de8f331fd210540d682c90dd90cbe0bd80210d3a18f436386b11aa601fc03e88d5066656aa0bdc021064618f406080bf016a020403d8029003201f446088d7122a0ccc19788b910d21a0c590837d1aa6226c09581eb11c20be445a81cb023a3a0c35c89c31db605ec17b49158d3a1ac43638d5491af008403e807f2b55008631e83590041235606080b5003200ac324c2f9045624da010c0bf018218f403f807d07360084358867506ed0086010802d003201f436391aa8c7b008405f80c3016a03047eb899700f600a400c807f005601f469883791eca19d46a4942d075a0ebc324940902562454115893711ae238446a88b910d2226c31e811d1dc124de130826904ce3f4248ac07b003201fc01582b11a9a08c246ec8dd04ce09a413080c1016a006403f802b00fa245449b95ab1aa60be41158fd106663f9a49bc8dd04c2099c48a80c3018202fc01080b5132e0d6c1808336922b245403e8dc11a6224dc1c289eb060e1a4c8e44d878c56449a6b4c1cf160135561878b209aa701fc03e830f2255353603d807f0c5635326a8c553297935361bd82b69a9319d48a04d419c9e16ac72d4d3582ee075a699c0c3017e158a698c07f00fa34b2697c07f00fa0dec1b94d2d86f20dca694c0c301821912691c40326063282690c6bb0c3215544004d1f8dba158c34e95628127024c1bd862d05720aec13a80f32bea00d256ecadd0aa6153c69b4d0386f6340c13a8e449a0700d40b791aa9a030ffc22e932699ff18ac20394f299fb168c1138ca099f718ac201809b20323294aae8cfb186e29ba67dc40320323294258809b06f64de40b591ff033d33de35d86152bd10c2e185811b063933d62a988009937133c63446b58a7e1ad25e5cb49193608745e54c2dac2657246164cf382d63702678d2670781246e24480ed1235339e0f3858e99c71bec0334ce189264cfa536c0e114d9337e30e861f1b45336e34f83548a6b14d422790e50cd24e6229ac619089e153429a4cd787d614ec23346f9869a0d440e086f9027d335613a912a998710dc8024cbd803a4aca65dc04b014932e60258035024e029265bc62b0b69327620184fc98c3130c6304a9b837e2a6a184c3090639) (q (ReplayFast.packedGroup 6 0x397425782551ca217241388e49035a01d46128023005202a419183130e361c748d691910f8a097c1238e651caa004c91583cd882a10c47304313804600a40548eee84ab00bc2e6825501be3d2c72a425582b2173412a802f06260b6c17082d51ca6396472a83cd187d0c4e2e68edc84ab371472e8271004600a401780a9094612bc7338e6505c609540688313022a13cc93a438d9b7a09320adcdc51cba09c47248075035a03dc61291cf0a0e398c732871b0eca1c5439d8c91071a056c726839d02e64a1261fcdc51cba09c47248075035a03dc61291cf0a0e398c732871b0eca1c5439d92d7254605cc648839d250a39322e6c2711b8a056461f82e30b9a00c400d8023005200bc0548e65098615942798785049930fe61f82f90bb219dc08a4e11896639826f6c1110226175a6f2c3ad0735378e2ea8e329b9309c47248023005202a496880f31cb2495c1938e509b8b1dbc9654dad898237223b8d3331cb51d0612e8063000a090239fc2611b4a46b21e6c32304a10cd63a087650ee21cf43b081fd064e526c12082e9254509c6018873f1cce0f3478282710e7e399c1718e51066a0b7c72982d91caa09748c583231dc10cd6138873f1cce042c72582d91caa037c19a80cf00ea309407b80310ebe1d8439d8f0923890f36138873f1cce0b8c72882df1ca607f416c8e5501be0b9472c80cf0216392c087810d184a16f42e58e5d04be3c441e682428e7f09c43278e5502160b5c169810d06ed0cd613880cf0176042c7258c25004600a405381a7035e39947268e59222a4f6c1708e671caa394412e83351cba27f40738e1109be398219ac0a91bc909c6014802301520cd406882711c9a4f1c6f18e671d1637b2138c2711cba378c73380310e7e12a470f4c419882397a39fc10b1c96069c39f4c418b7a234a39fc10b1c9601d46128029004602a419a80d101a602cc39f8ef71cbe03dc0188ea8906f14ac23342719bc6399c41b8029004602a419a80d101a609c472c8dc51ca2042c7258c250b9212bc6d68e4d034e31026d6c0d31b5a4f1a77bc44b01520cd4085810f257239926f1c3350c89310603a91ad064648f241bcdc504c239423b7c4bf1cc90cd619a80e11d9912e69808e56866b09c472c84b91cae0cd462044b9894602f41388e591b8a39440858e4b00ea309438d91c52322470c7068e670ede12e42588e5d1cc2172441b80131e32097c72a8de306011dbe0858e4b00ea30942518dc51ca2383473391c52386397c73284bf096a397473085c9247d09c61388e0d1dee1cfc1388ef10216392c1c28dc51ca2043c086802f1e0e16f42e58e5d04c21dbc788c1af184a03dc01882971e130584255852b08ce397a783c64704e13c16a398e5c9def09c4778810b1c9606bc03a810f021a30940598ef7094e129472e8e5f0b96234a77bc10d04e2042c72581af00ea30946e28e511de202cc01480230152128c7328763070a00bc730922b1caa097432385bd23821dba778c023005202a406980e101a212dc7304271804600a405482711ddf034c07080d11d9b398425a8e648edf3b3472942719cce042c72581af070a37147288075021a309407b8031005e3b3472981fd0ede09c43038e5f1dde02cc39f81610a56445c7324eef806212a42578e6121ea39723b7c075184a03dc3b7876b0e7e1c540b084af095a14ac72e91331cbd3b36a3e82789b8b371476645d78b9e175c33e4ee18152050a76ec02f049d3b36017824c984b3b3415e802f049a3b346128e6705a22132612ce0d00520af40118ecd0062006c0178e211dba093c2e68c249dbb02a42798edb8aca399276cd47d1ebe0dda766c2bd1ca20b3c73386451ca20b3c75cce671c1b130c7324d4d895212bc2568e611cba397c0408842802306c437f80e11c1a394c37d87bb001200443e382cd1ca24fd42de85d5106e3972397c1b101c2052c003872f0df61bfc3dd8725026a00240088eb91cce485c72e84a7106e38342de8d4c8e5f03842238068800f06c40708001000e000c01e81351c9e1cbc8da93f10f8a16f441b8e5d0baa399c75cc4a905a24712759ce591bdf06c472481af1bdd3ab6054813e80c709740314ea781ba055403446e78ece468c3e286fb082a001c03641a5a322415a054c0a901ba1b9a054c0a91ca2098473280a91ca206940e181c5037239247538e589d534b6c2334ea7a162393266bc0df122102a605480cb19ae395a426cdbd1cb102a6724884d1cca070c0e281b91c9202a47264e8d84ce393a715c3e70a05335e19c8e8c97bf12bc2568e5d2232397a426c14b0dcf39340dc8e64815302a490e8e66859739641cf82c301ba275c7278bdf04f609f4729820b04f102a606e80a91c9606fc73241c7909a04b643080771ca502a605481a500ea04b472e85c1095e10e437382cb04ce080c727412d839204b40ac81c700ea02a40668e2b0066080c727842504ce175c426820f095a335c72f4e2b81520b2c2568e5f07ca033489142cb820201d40d280cb0e2d02a606680b90196031405482cb05a20b147298e591caa082ca2781c1037a39347248e4b029638ac727803d04ce4894191824c9c570e648c14de580ba008406882d71cf1174e1658e67057e39542e98e2a8fa337942de87d09d3f07040a24de581523a7c72a91831bca393a74fc2bf1d253a5616182d11caa) (ReplayFast.packedGroup 6 0x56c2b3857710fa076c731864700061d4c2ea86ff1cba10e4753415b894602a42b141398026052c16541319c9a03dc72884a30152158c726814b0aee398c95585d51cba10e446640f7829602ac05780b1001e02a441e92ef064639649f0839d0052159c6a092ab0eaa16f441f40298946158a009c2e305ca004c728400f815200a4011803104e239246e28e5d02b6392c00784a3095e12ac2538e671cca397c730853f08be43ec5598e4d027a0b8c16c82e51ca23954009d2ef1cb1003e0ad8e4b04e2392461280f7004600a40548e650026003c09c8e670626130c06881311cc24f1c93c8e4d1caa052c43241318262069472641319b8a39740988e51086600a401181391cce39946308e55046a14842de82711c923094009800f0e560c4c92c81b12556396211ac1391cce04c47288e65004600a40d28e4d18c2097472a41a5801e399439580131b8a397413886bf1c9104e6732800f0e56004c0ad8e4b1b8a39741388e49004604e472a92791cc2069435f8e4c834b003c73281391caa004c1388e49026239443958c251b8a39742e4841a8273371472e81311ca21724732800f0e56004c1388e49184a008c014825f04aa06a4726872901ce3982007c013026239446e28e5d04e239246128235027208e473385c9001e396416b82dd1caa394c12f8651238239843b387c527be2cfc72f90f71cb504e60678013026239447328dc51cba09c472480f7014e038406f8e611caa372416c82d30272399c729872d0b92069211cc013026239441388e49184a03dc17282df1cb2394c0d8832724d108d600981311ca239940ad8e4b04e2392461280f70a7e397c03c82350472399c1728e590362491a11cc23502b6392c732853f1cbe14ac00981311ca2371472e82711c9230942e4800f08ae396430382dd1ca508d606780131cca09c472480f7014e038406f8e611caa372416c82d30272399c72987270f921062009c1311ca239946e28e5d04e2392405485071cc6004c07080df0e56398472a80cf0aee372416c82d30aba399c72985c920ae530c20c40139b8a39741388e490a0e398c0988e511cca008c0148013035206c47268e590af61f0c73382350e5239840738e5527ae0ec4a384235819e47fa009c1311ca2371472e83cd1cb2004c16b82dd05ca39547298e6700ee07f42e4825f2905004e16d81311ca2004c72b83cd1cb2371472e8e6502b6392c61287150ed608d4123823904be39541d6836b1ca609b413d82fa848f04c4728815b1c96309414b836b1ca508d62de85c91c85004e73282350026399c18984c32432091a1e6cdc51cba09c472481311ca20c9c0098e6706261714123cc250262394413091ac802708d40988e511cca056c7258dc51cba309401185c905b647148d691c30ec2097c1238e55002649e41e642db9cca056c7258023005202a403c8e5f097614fc49942359cca056c72580a9019e08d403c8e5f048b14fc2b24235846a39540988e51184a47143b082451cce0b7c729825d231509166e28e5d184a172412f8244846b04c47288dc51cba309416c82d31cce394c2e48077046a415a098ce6502620b6c72982e31cce01dc61282d51caa037c1388e4905c239640d8871d0f9a106406780a90ac910660ad8e4b1b8a3974295853f1092397a098c1310ebe371472e82711c9203dc01784331dba16f420c87c122420934191945f109904c63af8e6502b6392c6e28e5d04e23924612802f0a0e398c38b8131029639342bd86b51cbe1c6c428471784e239243af8e650e56309407b802f0f7e1c5c0d88e59005e0e323e1c4c323fd1ad625d86b48f7f371472e84331cca056c7258031015201e40008e5f00d212ec29f845f0e0a157423487a10ace13423afce650e56056c7258dc51cba09c47248c2501ee008c014802f0152398439484b51c9a06a40a5875f0a0e398c2bb855d0a7e397c03c87168ebf39940ad8e4b1b8a39741388e49184a03dc8d987bf00f210b472f8e5b0a7e43da395c023005202a406980e101a212d4730471b8b7a093a2e6ce39049912e625c8e588837003c72c8e57075a47ba189c15b1c9600c403c83131cbd0cd62e4825f04a90c4e25e816f08cd09563e1884f0835056e732815b1cb200a43af8e55066a008c054872b01a20c4c73382551ca209c40ac8dc51cba3924018801b0b9a129c9e38e4d107a0c8c91c871a8b9b00a43af8e55066a008c05480df0e5603441388e49035a01d461280f70e2a1cec2e6816082b71d7c72a82551ca209c4724832702b51d7e1898e6704aa39441388e49035a01d46e28e5d184a03dc011802901520b64778872b01a203bc0798e4d1cc2052c2538e57235e399419183271c523962395c3131d711c6e7108f6488634aac732415b866a037c12a8e510862056a2e6c52b24e910c66e28e5d04e2392401180290152128c25380d1278e4bbc72643358626399c12a8e5104e239240d68c2501ee02a406782e505be3964729833502c214ac76d43139cf20c4c0678dc51cba095472885c904e239240d680f701520b4c16b8e531cb21cac193850723a617347328e630ebe038439d8e611cf60582189c3131cf209c472482551ca2173472b83271cb210c40548de48b9b371472e84af04e239240d68c2500ea1c743e2871b2322095472885c901ee46bc8d682470026019420a44319b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394419388bc81cf04b4031c15b1c9239640d8801301a602dc007832300c6394412a807700f200247298e5f04160b3c72d85f71c9e039c73093c701e6393472a814b0269039e00780771ca6082c03c8e5f002602dc2fb8e4f00ea392c004832302b639240d880d3098e039c72a80f5026a4f3473282db8af61ad2035c2630026034c223806a826b04d48cb8910859f095400480010646056c72481b10026034c1678e5501e603bc7308e4d087e052c9f98068859f0954004832302b639240d880130caa4f1c726814b026a1cb43b2933484ab0c8c0ad8e490362004c06987c70df60ad407382550ee2395215ac01301a639849e380f31c9a324472a425582b639240d8801301a602dc05a800f01ce395472b8331067608d4727803d04c6111c91b42358406380a073c01301de0952031c15b1c9239640d8801301a6018c036c2612981018e191815b1c9239640d8801301a602f40a58e4d278e03bc72a825d00da396c95b8e5d08660c4c000800b25ee018a036c03f052e10fc91b86fb0016468c1204013802608d473080e71cba0174036815b1c9206c40d68e591c96399403e91151ba9004e11a8e610026039c72e806d056a3944160825d01be0b3c72d803f087e48dc6d2807918810b3e0738e5d07ba039c72e9123046a39840738e5d00da13046ea4297807e10fc6e542358026039c72e805d00da0ad472882c104ba037c05484b3059e008406882df1ca601dc11a91c5052e1bfc2de93330abe396a11ac2cf01ce397402e84b30152008406882e51d6507f60d48e4c802739945ef8e6702b639240738e5d00da4b0c72d81fd1cc2367c00941fd815e039c72e806d056a3944252843f1cbe08d446940e7801e02a407380af03f9039e15a8e5101ce39842e2806d04ba0b0416d80df0dc210dc6d88e6285b7003c05481fd827e039c730806d056a3944160825d01be02a472481fd0b7a0b6c73384b7068a3994009857f0ac50b6e03682b51ca2039c73082c104ba037c4fe84371cc6399412fc577221d07f6724806d056a3944160825d01be07f473385c9095e0cd41fa9223235a1f1c002813319c507f672480e71cc201b415a8e510582097425b85c5087214848618e5f1cca004c2bf87191ca647048d186fb2666396c24284d881cf01b415a8e510582097406f80a901ce0b6c21984a71cce1b842de81fd1ca601fc16f80d100b2392412f885d06271f1c8e2923724b21bec3b0800500de04cc120425f8362097a0fec2b51ca201b412e82c1094e037c21986e10b7a039c73381fd04bf10c472c41fd856a39440fe8077094e01b4160825d01be003c0548def238a1d8412f8240856b0ad417182cf9cce193c03642b5856a398402d80a91cca12d401080d0856b01b4138c2e71ba501b60368e5484bf0c8c1938ddc84ab091c72641a58866372a055ce271c9901b6010806d0b7a02ac7288271034a39742e08eb8834b0b5412a8e10815701b401080a90b8617147338e5d05b20ad2036c06d00b6394413088d11cae01b405580c7240d02ae02d8e5104c2017472e80590156392400780a91cb232bc16681a503620d14a6084a71c4e395c7308e4d077a4732036c021001e02a4036826104ce39447278e5724ae0b548c182030676128c19880ab1c06396c3b78e5d265a097c8858e4c80db0c4c733802101520ec41a48e510bba0b3c1c680d100da0b5c72c83cd02b639240d8832717be1cfa1e6c4431cb64b0c732434987620c4c73380210152495c1a48e5d05f23b3421c8021001e03841e68e4f2306080c34f8e031cb60b7401f87c50e0a372a1a4c2d5004202a41a443b1804202a41d88e5104e20b549f88e4f01560f3472e884304aa3982107c20f049d0f3601e933b1cbe12ec73243b18626399c01080a9059e0e3492e80d11ca601b48e091a30df60ec472e84af06890ec6737806b007e39aa1c6c2cf004202a406784a301560d1472e834990863a0a1a2c4390dc10c4e01080a905b2383406842dd894e109c93842db8ca23ae212acdad04aa02a4a2942cb815212fc16582d504aa514a165c4bf1caa109401986051ba909c6054825524ad09b672a8dbd1cb218f412f87590646037c007830f266a1e6c3b286ff0e0637f41a48e4884bf052c6fd4255a42a03bc72680f31cc2091e72b832306720ccc724872f1cb108e600780a90a0e39241a28144846b131c12e82c101be16f46d087131cbd069672481b11aa902ae0708e610152037472680d301564bcc73240ab81be395406e8dd71c9901b606e8e4d01be39540708e610156034c00780a9019e0b6416a82d31cce394472985c304c247043b387c500da397421c81310dce0f5c1e98e5f1cb604fc24293cd0b0a1362036c06d02b7003c756406d81ba393406f8e5501c239840548e491cae0ef403691cd279901b606f8e5505aa394416b8e59064e098416c8e670b860b4c72991c123461bec3b1912101c239840538135000601b4221841d1cb504e616a838c826310e49d740f7804202a44218e7880533994009ce4d0296004c0148e55097202ac058805b1ca2395c06380b7064e3b7c72782fd054e4182009c0210152004c16c922a8053052c05580af001e02a402d8e51107a4bbc12e81970646396403793e10e020e743aa8d410ace00a2009ce4d1caa004c0a580ab015e128c07b8e51026239641cf81390646) (ReplayFast.packedGroup 6 0x1692397c2e104a51cb639681cd03a22b8a396d54314a11bae0e786ea8e5715444604727865e021238ec2ef07511c6e1778b008e2f19441d347138172158a381c1b90f3d1b9e0e788b48dc3167ca4592510bb1085612482148d7f45f43c546b58a4e13fa323c527027e040c08784fe8c7b1b6c1c089d102b518162cf8ca08ba7174c63945e18c5a4daa2e9c601169d173639b87e48b1b10fc854456d8c4241322afc6350c6e38b22aece2f0c6638c2290cfbb02963d72285c4b709bd12e6043855521be0a4a1a4c34913be39b2251c0ef03e5115e22b8b2a88bf04cc19642cb82660b2a22bc4a30f121e9422f8bd508ae2f9417783a1070e301222bc5f517fa115c36c869b0d5e13eca2a44a39792117cae68bd488bf117c34e959d17fa16d42db86c509f61aba22fc6790cee2cac2fa8bfd2772115e2f68bfe88630d3c1a882e1041d107e7cf814b1e79106e17081bd073510661779262879b149c89743b18a26261a1c6c51b12b10d360d481d68693020c4ef8f3105063d121a2c3e922450cee05d92e2866b03a405143278c6a328a0ffc0fb03fd0c8e0cf804b03390c4e082817085cb03a4167c04b013d0b2e08e81570e625052163c3e908410b0664d8c86856b0ad42f285eb16f90ad65bf85f317650a5e9be85b6852b185c2b642718d0643ca136c26104ce3f7212ac26704c23f6a123c4050a0509061c1819c84733d7c66d4235a0860dba115c031003e04aa105c08109764f520fecc4f029a054c76841c78ce619ec1a7415b8db60e049c84139a8ee0d3a09ac62d09b504b602d823481ef12fc01b40f5931a27b2073c28b01634a5418d40ab8c2a31ea054c62b0b7101b613d808480d7447458e406186fa0182033c1012339018e2948c9c80c34e2402b8a9b0a1500de0e28562805318b40424013812e101424f40118c5a1632007c6790ce20d32005c3810795001e0278a22800b12349f74003800e0c8c0148e5102b639240018013000a460c72785d31d2500160038323005239440ad8e49001639340a580030162004c0698e5501ea0b1415f80051cce394c72e90c90fa216f472f932d1b51001e0ad8e49001639340a580030026034c0038e55057e0b0c0028e531cb2397421c899306d61bec8d28e4a800f00a4728800302b6392400980071cb2003c72985d31c9e080c09c400f800e39640148e51001e056c724800b1c9a052c00980d304160dac7259225006e00f472782950455001e00980f31cc200a4728800f02b639240058e4d0296000c05880ad01a60b440038e6700ce1bec00894ba8053395c0ad8e49001639340a5801301a600a4727803d00060b3472c82c11caa0eb41638e53001e0d6419192251b6900a600182cd1cb20b0472a83ad058e386a007c003001e394416082cd058e096472a8e591ca6393c72b83ad1c29003e0058e4d0006004c05a80a900c239641618e951caa3984123800e8017000c00980ef1caa0b0c72c82bf1ca60b1473382c11ca202c40028e5d00161bec71282391cc61f0c732400b802603bc72a80051cba000c1618e59058239446f48e22800b000c1618e59057e394c1628e67058239446de90d88007004c05b8003000a381c9e340058006001400980f5005239740ad8e49017603dc0054005800a000c057815b1c92004c06980bb015203cc0778d4d1cc239347338063029639947288e571c5201b472c4005800602bc0ad8e490026034c19180051ca201ac0778e4d029609848cc406b80060c8c0028e5100d6131c00980b71c0e03d2035c15b1c92004c73093c701e6393441e8e54800b00a472e8013000a393c0318e61278e03cc7268e5504c609b4105806b1956399a035c01300c639840798e7880c700a472e84a91cca399c2ea82ca800b004c05d80291cba080c12780051bc63952014c15b1c92004c25384af1cc24f1c005c0291ccd001600980bb015203cc6a68e611cce129c2ea8e5c8007002c0028e51000601866de91851d19000e0028e510016056c72480030296395c726833324c9000e0ad8e49000607f4005806300c239540098271278d000e00580051ca2018c0ad8e490026034c8d48003007a46bc727832300d50016009815b1c9200140a58e4d278e03bc6e94005815639540058063000a004c0ad8e490352393432a93c6800b02ac72a826102b6392400980d3017a1f1c8e291a90bc21bec3b0800500de090c20685bd08463972055c26100160184031c07700ea36ea030c15b1c92004c0778e4d035203cc73080d3017a1f1c8d486fb007e01bc72d8433256e3972005c15b1c92004c0698e590362002c72a80ef1c9a052c030806d1ca101860ad8e490026002c72a80ef1c9a018c8c18e4f038e003e8c18e8c8017018c005826304ba04b472782031ca1002e00980d302b6392472c81b1001647143b087c70df6018c05e80ab1cb6003c7288327298246b43a082b50b7a01840d2841f1cb9003e031800f007a393c035c2030b99003e031815b1c9239640d8801301a6002c3e386fb0176003c05491a91c4e39349e389d700d6393a055c03f0155002e0318e5902b6392400980bb016e003c03b80790002002c7298e5f01ce393c10285f71cb604b405586fb234604d44eb8e50826b0c9c120412d802602ec12e824d1ca102ae00980d3001e02a414b8067278e02aa073c06302b6392472c826301ce)) (q (ReplayFast.packedGroup 6 0x2a2ca644dd7940a04cc5bb4dd5856e446c47d4dd383760d526e5c88117f924ce8678171062624ca6e4c91d17922fe42758bae8fbf247463687df18d11fae3f585368597073428a82ca9b8b29e427f4d5b8a9e15546ad4ae98a9a2ba2123cacf0aa6331208ac115048e00d2577caef0aaa154c6ae4aef95de15445744dbd81764c5a6ddc6151b1936d605d910c9b6302f406681ea9b5b187c30e8d5e83a7074c7cc814d1e3936a610d821d18dd369699083c89b4336846d2846f08d63aaa6d2d07908ea3aba6d0ceb1211211cc83d4d9fab9e55da6bdc54b1ab5031634c80c4939336142a58d7a92e327245ba49638706258a42fd27d0565125ea3b885e836f02fc06580cd037a06dc4b88d9f092a31e200bc017092d2ff600b8bfc80ff005c03f4993802e264a3b5c0170ed51cc600b87308ebf005c3af463d802e18f214bc017052d082e00b820a9b3f005ca2d45a5802e16926aac0172371001e00b80069a9b005c70145f7802e17da681c0171a051e1600b87849a8f005c9be48dd802e2372049c017012532e600b8cb88467005c1194ad9802e2b626a0c0171c890bd600b82f489c3005c2704c61802e3182424c01710911ede00b87b69447005c51141f9802e07e22cac0170b2904f600b813c8cc3005c3304d35802e3882673c0172355338e00b955099c3005c7d04caf802e513a655c01727ad329600b93c09947005c9ed4c9b802e4d0a647c01726dd1ca600b872897a7005c88a4bcf802e4b42068c01701a100d600b803494f3005c8654a47839e52da4e4d26b170127062f0804292e3005c06688d928b525a600b809b293e406465284e10341259e316953e92c718b404d82b892b30bbc5be493b81da136a48ec6bb0d72366a480c40728ba140a43bc0a5286a012c281422386fa088c02b483b8cf6015a0a3c14722e120161be816b06e51d760e78a5a8deb193c1d045178a2e29e2374c6f50ae9182600b92a5271209d45e9422f802e01ec01a90cb12d1017e07794e4804b09245e740238dd204fa00bc22f0c12009436c86af0ce6017c011801709fa13fc09583812a5e079c819886a8c13017c293822f845e1822324c6db07021d72117c5ff2a6d07ce30c9410818f403c12c9034818b04cc1838804816f3c7c0a68fac80b7096479d4059845e05341a44025804a005c02c860900b602dc063864880bb44f429394cc80b3016c30480c7016e0c0443b805d12760164177883b06c203147ce8ebb12a5031606280b703e60e340f5483b8c12016c06380b70602522449b47a786fa27223acc62b21e115ce0e885728bf304cc79445898c561622228c6bd191d0e6e1c1809b0c5a0aea1c6c3830c5654ba0cbc0a700d1051e2bd9492819303247ac405d9202051c02e953710ee114408b819700b6016407a841f1eaa143c4ac868b283a0c1c48e834b2b0e0e144b389710b9217e20a3c05d2a6e065c49d81c910ee051c48e8901071a433441d87ad1dc60e9c10b82e70735051e02c805b06960e140cb814712b1114602c8ee710ed017602d805900ba1d644e095b08737016c3d342919ea24194283906a80bb031c062839b1276065c148805d00b624744b88963070e11445238966852352a40cb85e512cd078e0f182909923014ca874c8789d6433a63dc36d0cf931ce33c86750cf6177cab982f8989f08dc1964c418c52100ca654497892e13e43b54c2d8b46080c2da4bcb985a2f2a61fcbf711862fd261ccc390be23eca61ccfa91f6617d45c142358a7e08d24d6c07300f239f229dc53b097626b211ac30f046930961bd836e8c0f181c45e4c0b80ee01cc03c8e9c97fb432c2814bdf8a0e418a5e9c4f309e200d24c9c67713252dfe327904e969f4bd4067855e967f164c0dc858a91f701341184713817a1c4a1bbc14d1f9d08d611a837680ff01fc47d4b2b8172033426f4b1b86f20dba23cc47916a6087410f8bd290d321a400142bf80ee0afc8e2455f81e6137a28bc5171b121454531455d8abe157258ac8c124be0f0253cc51714f235cc28f8dde95cf19d433c85da95c7026c3168a6e951708ac9d54a51897a51ba50dc61f108127f664e8677194127e617795a693db541c3c349df8c3e18746e149d181aa3de24c9c1150b4926365e182ef1aad261e4c38fab0c9e3f2a4c3c6550c9a3eba4b5c6790861253e30e8a6a9267220428142c9859a0b24809472d8e5a351c58a81cb151524460868e9e920b121c34c8d0a91a346548a64767834e1d9a466c6152c51230e2a68ae68fdf00bc3f740438b52010a013c5a9004d204e35c8812918312ac79748bd88d63a1a45ac0f30a15220e36d8ce690fb03cc972486581aa241242ec03913f100b625e9238803300b400c42e5832a0b92428c0731105213e0768ce0909b1af498e484986fa302a421c62128011fbe00d87ee907f06bc461483d8d222c6a409c68310251f46312896a8033006461c47c38aa24e0a2a0c5412abd1efe1ee8e2a8f3f446420e849c81d303a499f47718cfe1a0c64b476f81d23baa3b5c05122d91d9e06b8d348ecb04ac029877a826f06b409b476384fe253a3b0c04f07be1234204436389620d8a3afc1bd27810eae1d583b30d950b7e16f93588eb319cc84c458d8b1a10dc50d458d8b1a1104222909c8b1b163484f4741a95a420239fc5270dae162a39bc6710cf20b1a398c129024e) (q (ReplayFast.packedGroup 6 0x3cc98c4bfd888e2ff23a0c741295a3df267ec4d70b192ff6221907a94df29bc6914b098aa215342aa8b0894df22e4201862917ae29bc0268bfd19fa027405e80ed08ce44fa681c4eb100f201c1ef854895fb153c2a68afc99ef2aa42a78ba099734eec2d2878495a72b4c2a78ce8995f18ac36e90f09943356c5624c4b89ca344225cc4b90935293635d8a4c987f1854400480789d6201c9bb4bfb843e55e25fcc11d04c60c825f5c1cd17d52fd6a4f839b00be258a5e6ccfb01092f1e09481271a8d2ebe6918ca10252049c45c8d46965340645118010843b2ca42b7821d178d2c462678db686770cec64d4a4d8c3633d240dc1410286043440d46b38d662bea4b8c9712aae29346a149058d063482304d4250c11078e1bf81e28d171a2c482476381aa1d8a4d6c6db22a100962d380248fdf00c43f7491180ea26b21a0c34112212bd62768c4a9177247445d42f78d060bda487c6bb2805024e05a80928a27144c48742958d760a520ffc15303fd2bb60718e0e83b3038c0ec4ae9838a347a29ac54d0a692b9e03d8cb895bf34bc6814abda32a35024fbc8d9028525c656f89f703a22c42496d119093123f628e847a91ef2a1c2a989f691932d0c2a68b4686071b1436382b2854b0a9418148218b4a387a3efc14123ca13bc27f4797828648f40da83c88edb18a449646b38a962bf2352c44b27251a8e35c8e4c8d1b04143b2467f8cf619d4a368ae68c97059c01a451b82da1522289cabd2c2d12e600f809c84b7096c725441b8706059c42481a1225606740478587076a51c4657435d9b0a15446b0432b880638a212dc25b0bfa1a8c010832b1872167c3158c1b1c5a32dc61b82170b2a4d9c3598e56865717f42f88ec70eda096c2f8832b0bfa167c60d802119fe29e448e93671cae390c5d7864b1c910cae2fe825b0be218ac2cf8cb7224e085c9b38e571dc617fc289425b89721a9470186a31872167c1be825b0ce619ec2768c311ebe0dbc20d837484b7146c25c8bf526ce0df470186a50d4617f461c835d1cce3b1c01092991dc6096c08b838517ae140ca898407274e05ac6a08bf908ca3d7c10d89711ead096e183868d1dc63974195825b1bad12e635285fd1c061a8c61c8ec711fa12e433f8aed1bca2bd41768bcd1cc919fe25c85fd0d4619fc712891d1082454c41044b98bfa380c01086a318723b1c35288fd1c4a247433f8ccb17aa32cc5678de3197e1f7c1768cf7010e20941c284b90a1e1de410b8797051e531c203840104d61b246a047df923a2f540bd8cb28d4b1f7c3518c390d4a3b1c0f386db1cce0e049b38e610a1e1e5c44191511192269c25a95770ac91f7e04286a48edb17fc731451b8bfa17fc727851b16ed1a962fe86a318723b1c5fa8e650bfa1a8c61c8ec717ea2bd47338ae909d61f7c36d86a50a1e1e5c8b8876d162623dca9d85488d4b1a348ac86a497eb19fc2fe8e25123a21048a98e670d46208661c8ec7104230fc6e447978b3e515428284fd23aa45fc3cb48218cfe17f4712891d1082434c41085d31d9631da410c5fd123a19fc71286c30f2221048698b1d170a3b2c5c047df8bfa1a8c61c8ec715de399c712891d0cfe20b436187d30f221f7c6e48bf5179230045fd844f2af2396441047df8d1a17f43518c391d8e2bbc712891d2bd219fc36187911c56085c3ef4e2b8d4630e47638aef123a19fca2a83f11cd64d546458e2a9cd7247433f86c30f222c742894e678bfa395a3efd5790fbd2fe65fa854d17f131ae633854d18d5399657c85551acd30fe61f8c009cc72a942aa8b749cc34a647718117042e068ca4994550cca4fbc72fd2750b2139769ff903c9cb70e1c5c24bcd870e2f348be847a9cb3085c1f894549caf380caa64e258c2a188460045af880216521e5c5af1c490bd617a81e906fe0f2a72ac04d00a2068a729c59f29160f746184e33880238ca714c62918822b840938e2898cb15446324e518db643ba701ce4b0be2394431586290d3e39148bf85b1144e380c27184eb0bfe19fc2fe8b8116f243b45ba4e518be238e62cf869f004230dc71c85b29c9f17f4502435586aa51dc1b84e4d8d762f02725c5fd202d336e90e91d70046336a724c5ff0c2a2f02722c59f0d3e0084a2a8407080230f470d4e038042380a721c5ff16c938e661882491c67167c2038e1a9c63100c26b4e2fa646142a716c01b080e16ee71485ba9c572f246339443158938a661b80210b6619dc3388e029c4f351c2d94a8990e2072c0e78a889c4b13d433e451396ee144c5bd45bb804216ec2da8e23880e351a496c403125a32720f8c0bd019a07c20e3c1c7041d388602781a284730c3c1c88dc11df606ec11c4e1f89d619f270dca790f09385602582ba9c230e5c1cc80d09c1b0f746174e078ac606fc2a448fb861e242409c8ed8856f0acc47d82b696272c4c27f4e038ed6140a6fec4b3068920c60e280d08be317c441846bf8d7e0e8a6fdc627097137a630f8450906317fc5dc85ff17322834868883121a637a26f7c249183d37a67658bb491ab187c46a46cf8d721b3a6f2cad70aaa34326f1cacf0aaa32fa6adc55318d92bb655b855517e92ba66ad8ae915d92bd66b1855515e9194e578941914b9192e329864b11cd051e0a393789bbf0e0c04d819e8a1b04cc2864ddd8db6079c005463d83ce3b9431e88829517) (ReplayFast.packedGroup 6 0x1a6c35843298d260ca428e882888db45948be86d085c7167c34d8c3113ae033c17191232a350fa6818826c86730de411b401f803e35bc2f68b76846f0c3c74a8354803f2ddc00f85f51ad9007e2cf823717ee18ac60d85b3003e256c719423796ee007c3108c690d061a7c48e82eb043617fc6b98fd71a1e0c3c7638d591d722bac1be823702f64e5487042378aa244f46b5401f803e18c4660823717ee2ddc6348b1d0f0e434c8758d74852f195c236860a846f2ddc315859f003e16cc60d85ff1ae61a6ca5f8e52803f2ddc19c8d0f1ae231a44ad825b0bea35cc6b686d9285e0d5c34d859f2a3633042ed8d75060e08dc43083e9070a0de46968b1b1bda19fc0679123256e11f400f917f052d0fa634988fd06510ce61778d750672529c66043399ae235d431a82ef04b635cc2fa8d6d2a361a6c2cf85db073a0094ad8830f068a3c6482a83330672295c76c8f510226052413383e91e0601447f94bed8d021a0c6374a899ac2111466145e589da19cc33b8c3109de19ec35785050d8a04b609694c687f308a4113803486c30d6434e836080df037403742dd85ba17941fc456f9796074410ec21d0ade317c10d8bec80171b64005487190e22a240e68d449e771cc428142a39bae4bf41514f1f88863c7a79cca9b0ac93cc604b82309e5f1a0c10d8fc49a0f1b6c94f4b2d9a0e18d468542af8d063f12026c04d277e2cb415791049e57070c0114f29894a11ac4254e99807e01a453680dd1f4527ae4f5906897bf0bac1778a1693d72f7c7a7405b80b63a64131825d296926fe4f589be80b73a64283805b1e653c9e4198a729e43551c27f477585d21dd278fc4391f7d3c6606792428343068c78c81a08947128c06591ee9e3b51c4a904eed9dda05247934f058caa424259ac6731e09280e17782ed166927fe4ff82ed14053af620680871d79085613a821480bf0ae402f82ba99ff19dc67f8a789e3306cc2514b11962213346af492d8d7a457a404c92d10113bfe8ef886e9cb3234c4f39181093125b634e896c901711744054ae188062b82140c28120711cde39b91810b65388e7118bc6960b072c5824139861e04e41b84afd8d062d2a405c4f110164c2c2a1496d8dae509a40fc96d103e4f8c1a780cb027d21a672c84d6838f1a740e3834a8007000c43482831dfd285657e89ff043e28523dfc22b0f7d3c56017801b0062386a24bd12d092d2896560811d14492bd61158af49e23519c2324f098d8a1b241e7450182523244281442b8a0210aa783d4771c993c1633b867b0df13a76a3b8e9d1b553bde31a89d89deb4dfc3db459592ea165420281290a0922ee45d8d989de31ae48e3479fa2321e7c24f4b09a90213f2359cb090d6536ae2758e4c95fb0884ad646b38d662bf46d5421d8b520872777c6350ba53bae13a8c509dcb06fc1224ee38186448a484c3911211025e04b94fa9dc3059c1ba4edf8962548276ec4911ca11976094865c9db700cca824ecfaaf2174a766c27301a12b4e56985531d9933de67b85532bb93b362a58ad09d971ae43d8491789fe2c4c48b84fc8d672c243594e0f8806383a4b4c38312d108562d3821495fb152c57e494b8c3e252a08acaf502292a2e25d8a8a85eb02d417a47eb8a9e1faa117c04b045d0a1e360828695130e7454441b78d8a06da75dc1e9250d3ae61758dfa957b26ec55e4e8d86d631e265dc6db131e0e447468efa866b2a6c2b140a3a86a417419a8cbb01464eb41884eb385d60a4a757c221166d3a7e31594c69cbf167c054840119fe397c74f4eada81613ac3c24355861e0d5259fc8d9167d34be69785929d5705bc6814bc78cee2f1c281496b8cee25aa754c4ff162654ea74fc2151c65387e187837907223bec7af8e1e9cbf09d470d43118db6397a10ac31104290fbe1f7920f06953a760e19376883734d42ca803509f6106a2d7ccff0b5d32b60548bc7195912062aa84809ba7374ca3e4e95a7ea53c2749c51522f53a3614d8ddc9d172abc5c8808716711dd6146877527b93996af88e65219d39ee34c8e7a854b01341524e878c3e36da741ce83161e15345814e838aaa153c6d949938cf2264a73ec6210c3a2cd273dc66f18fd29be9d28a6e9cf3188430f8c0e9c5b0bbc8fe48099c5a2022737c61529ad389600e809c9623132c5884a69889e21320d2ca691c4900f601e81a49cdb052c7674e6b90d23bd270fce1f06e12aee0e881cb15751ba60e886e89487290c69b4e67abe20c4c732c0cb04f206f2731cd991aca113c6bf41bd86de06f41ba434982920d22730d3a711224dda72ec4a11cb3556c24f4e57819e55124ecc6b913b138a685f8e28929f187c4a74dab8aa636aa3aec75d1489293e5448a4e9c9f04cc7bb4e4da9d61512725ca6700ca2e22724c5930b1e03cc721c4b509b50b5616a946c8e1f021c3874dd78892375a716c43f086641625c5c4cf09962e2a0dbc1c5036d38ae7b18f6e9baf110c6eb4e299aca13346c44e2594aa133452d4e1fa8ee0d2a534c4cf099629a2707c4fd117229e22e2d027029a3cf22e0c5c10b86171484345c1a04217048154de58a42170c20f4de3a04210cc8124dd7888e428a6e4cdc904b209747f74dc9a036098c7ec4d61a01610cc8034d5ba01e098c8344d478176032c0f64d41a45e07b21f4c3e9223e0d120edc0dd03b534be25a858e9a3f)))) (q (q (ReplayFast.packedGroup 6 0x4447c081751dfa012c0778107012204aa088c007203e1bbc04689c3027a3a6437d87af012203bc81280b9022205c4a42892482bf001c80f86ef011a270c09e8e990df61ebc0488f9f01de409405c817702be3e04811811102e214ac7c7409181223e040b98007203e03bc4e18f9f06ce1bbc046902501a604f474c803f25da1bec380823b1d2e1ce43aa80eb03ae40542b3839f22524074295834102ba040479e409182e6001c80f80ef13863e7c1b386790cea19ec377808d204a034c09e8e9925da1bfc74b80eb083e024480a8c7b28c6404c81184a5057d0d9e0d581a9203a08461a08f3c83b7096c508415f82fa190a003c9c31f3e274479e81a9027a03bc046902501a64b0c81084a702be03ac80a873d0dfe0afc809821103b601e403a90231f02044400341db81de270c7cf92c32042057c075901513a23cf40d4808d204a129c069813d0e7a1bfc15f901303b60d9c80e41db93863e7c961902102be03ac80a808d204a129c4e88f3d035204f41cf8aed0e9e2edc0ed49d181de0434907413d938604f238ac7150b89270e05a80bd017632ac6a249258a563e3c811473d8dde21940378e9701d60cda38ac149181d03be6b080ef204e02e4492873d016a02f481480bb0e2a3e7c65590150dde32a44e14929894a408a492c5c502a631a239ec46920520234812846f204611d43f6901e8e2b00e4077902720521bbc04690250ad63a9c0aa86fd0e021c1438487550f421d9c7c0873d203e1c54234846f12491c56377808d204a034c05c947b0116134477e84a50e291cf6077902700721bbc75387050f421bf4384808d204a15ac81480b908ea2964794947b13a1190e4948efc81df35640779021205202f40af91ff1f3d057e74b8039011a409425386ef01a6072468782c50e161cf43a987cb0fb2190c80f815f09a21d9c234846f19833e04492c9252045057e04690250ace44a42958cc108de408c29f8f8102ee069c0af4cc181a602e4a3d808b11822742321c8650dfa1ed401c847512bd107e0759015011a409481084a701a602f405d932d0b7a1944321902a858b0b147cf40ef811a409469680bd20524b0c80f808d204a11d4660901501de107c326902b2212407c046902508ea40a437780d30b9636fc81184a509a22ede2b38712883f3e7c3ec87d70dfe1c2420f8bb690bb1bfc42e4d6ba4123cf2687c1c90dde02e46874d6389f6407a687c6ff1a1d00f6299803d1fa5358674b8d5981d635166609014883f1bbc05c8865225a107a42ec26910b934b674b80eb0cab195480a4cc1811a19548124ca984f60a0c13f8fd326b2404a4e8cefd0e2b24a481146ef811a409405e86ef087a4adc80f46ef811a378a256ccc10e29023607980ed202a3a5c256808d04d22742046c08d205603c47cf80ed1d2e03cc80a8ca90892409c3778efd1a5a1074221901e9a5b13eca194cc3a5363e02494c17302ee3e040828928995303cc19b84ad14092eeea428f808f9b270c64f827b04fe0b7c7e946ef8dfa1c240be8ca919321d8c7e9827b05bf0b7c80944ad81e204f67cf80b9198502360768e97007203c47cf80d3177640a409e9433011a01a4162c41f029e484c77e408d827a4084257902901e6405416280ed1d2e01cc0788f9f01a61bec04687c7034e3e0209ec13d204e40a45dd901f01e6405416280ed1d2e00e40788f9f017a02e46969123249644641e8852b204612b423986ef08a63e043e6808d0e222744175932e9a5b03c405e80b9259a107a687c8651987107c0a78c68827b40a406980f301da3a5c0788f9f1776407c01c84411d4e330c37e8709202a02ec0468f8102ee1d8c044901304f64d62046c6fd0e121bec5dd901f01e6405416280ed1d2e00e403980f11f3e034c09e8aed0f8e40740d48f3d011a11cc811823d02e61d8c687408d811a09fc687c36b202504f605c80bb016a12bc25690212046518c29f813d2251330e37e8709202a3f4c6548c9f24fe3bf4239817302ee408c7c08105290a40a25ddc0f3202a0b140768e97007201cc0788f9f01a6107481084af1776409c21b8ea70df61f1c660c1a7035232f67c094771e7931a68968efc981f13ec77e4bbba05215dc3894bb7a8f63bf25dacc2d297d25f6340897c8eeb0df4187816b0f4e0dd41c2826b0ee91a5e34b83870c6e4e82555c1c32615293e17695a890e321c452748c78c2a243a440d0d31bb51a9613586a490b32eec3008d948ae718842b94835880618a42dd8a2715c115ce58e821b0f1a1de4759456d843615b219cc39127ea0ce21d8cbab17320ec45558835141a15cc8bd4835975621645cc43b197320ec42b9c7f921a622021d8cb990ae622045db8b991756215441a83b08ae72eac5cc8573171a231c42cc515141915ce5d58b9917722df4288832f0db22db4267888110b21ffc2b98a0c9103376c5da4363890a43dc1b184d7197a2204a32936097ef03748cd4b779cb62d52575c6150c3e358a52bd50b18ed016e02d8dc893af2e44640821b181d256e28c9172915722ac91a4831896a20c2497d1810842279c01881411c550d260e685530ae9000e1a480031cd5242600e92f091fb01dc96e455d84b61572437c52b0ab520a66e3886f1b990ce619c89088da30714652467fa2aa007a005c1e70dae26b44418e49096a2364926800b03f205ac076892e8b67) (ReplayFast.packedGroup 6 0x3f4c05782a5066d02be234848d12521342045c15d2049011604881730ace011480f80af1f3e022c812810102bb11140ae4101846a40a2045c08b1f0202bc7cf8045203e0244080815d89f6409a080c07d01aa05cc2b3803d000e1074810843710ca1bf438087090eaa075c0d59029203a12d43af8bcf20261d8c80a408b815e3e7c01c80d5008a407c041809102e6159c01e800702b21d9c0cf87530ea21b1c37f870910ca022c234810109f6390c2c741018b224b0c6f140af808a407c0b98091031e3e046b580af0afe40a2057c0af2049034e39c93c2815f06b401c803d088e08ec432846908de1bec8118739127214ac528813c808b03540488045204e019c79e81730ace00f497690250b0a3e7c1a687530dfe46ea033c10301a501160338f3d008a3e040488567007a110443287010eaa1d9c9048f9e808b05cc057902108520114234847508e6409481190290a7e548a022c045007a08ea057c18f1f3e019c79e804502e602442b3803d015e11a4045870d0eaa075c0d592c5203902be0c78f9f00fa01140b980910ace00f4003810101161c1c38687af0eaa075c05781ab2052407425f94630ebe2f4c81194311d09040623982bf2045019e02281730122159c01e80670a0e40848148101031e3e7c1a687510e12022c234847328c6408a080cf81020206b425f8091008a05cc2b3803d047a022c383870d0e721d540ae834d0a564a0c7cf423d810611d4812857f0afa31e44c740678122143c31e804502e600f415487c10e1a08f4045902108d211cc81191070a560afc7c081ad00cd0afea319028855305cc0488567007a44843aa8137069a3e040c78f9e847b0f4c21480450ace00f4207841708260f0481290290b7a02bc25790230afe40ac7cf92c904f621f480a827f0e32404a11dc86501aa4baa11ac0e5007a00e443286fd0e021c243aa808b278a1d9c2348cc08423001c2348475059e3a5a0afc75d13e10246108902102220242098d2c12051024604890250262409c1089021203e1dec0af803d14da1c143d08f2902a508460989027012240940f5c42f003e05de283902924263cf20afc56b1f3e44dc81441318122409427d84f7203e04c4234843f007a00fc53686fd0f6a257c1fb83fd20420f441ea90230102234c32685ab20563f4c98485d10ed5054e88c902282630244812803d0349024604880072052043625a84dc812302440989021083a0432098c09112ea409c0a9901f0ef604c20a9c153155640a206fc43701bd054e24290230122409c2348f3d086a141c01e83c1162a40a43e0852b096a158489081bf026e3e0206fccf110c90246234803d09f6407c01f809102a64084a19895f0f721c1443280691d2e037c154901482a712cca904091a03e001c0488f9e826343d48108429003e141c79e9029038643e2086c77b020f156c8144091812243f4a19409181ba00fc01e80690dfa1ed44af83f720420f4487a408da22240a201ec0911f3e04340488f9f000e057c0488f9f007a40942c2808d1d2e00e406a800702e6137c26b84b3096212dc2349021204640ac04583d70e16470c09840ad883a4082053c12b021213f2046c0911f3e02340ca8efd02923cf411e80911f3e0844046c03d204a02447cf8007057e07b42c290270b8a054c0bb8efc807b08d408380911f3e0afc1698007046a02447cf82c5057e07ac11d80a7015a1b6c1ce8107011a408413d8f25055a0aac80a853305e600f215fc091057e3e7a11dc2c5046a041c0488f9f03c208ec169d1872b2a3bf400d8149027e3cf211dc00701223e7c0838235058a078407086db073a023481084a7055a3c947e982a1055608ea162c0911f3e001c11a81ed057f06e48144235820e02447cf81951dfa052479e823501223e7c11ec1b52052483c0878f070ab508ee80a85330efe404a11ac10701223e7c108c1951dfa054c0b89026836318e4815417780964812046c10701223e7c0468efd230e0654172800702ee06d4565928d03d905de08380911f3e023477e8195000e17140afd287205102360488f9f02923cf49058031011a51cc09e408d81223e7c0a48f3d036a050c0468b350b9604f2083c15f1e7a041c38a901e82bf19540488f9f24123bf40a9902702be14a40b8c57b2051057e0da81430856191c98a413d8c9a40aa088d2c32051043681385c502a6482477e4107887e3a5c0488f9f020e043406092df1a6247ba086c0911f3e03bc23a92df021a09ec98d87110f42212c2b384a301223e7c1dd83c304f64c6c383901d01de0444164829b0d95044680e80db00e61f1c0d881af197904360488f9f25be407407780db00e6001c086817314b21c1c3d782fd24620af416982d90f8e404c81581b1035e40a43038f3d1f02408c0858235274d04360488f9f25be4074077847501b601cc003810d0fae1f543e482fd057a0b4c16c87c7202640ac0d881af2052181c79e8f81047a408a086c84b0ace3502083d0151d2e041c23a870b105e327c328827b04fe3f4c16f902a820f217480a40ef895240ac630902881a7483c814409183920b14814408d821a482a003d02901de1bbc046902501a6270c7cf8367000e407c09e8e99007e1bec37e87010e721c243aa81111f02024452c823b03ae3a5c2b380eb22524054295839f02ba407408082108123057c74b89c31f3e)) (q (ReplayFast.packedGroup 6 0x407a048c7b90e4501be0d580451dfa00f40be80d5193201bc0ea827b202a0e7443e4041807e40740d5808b204e01348118079008a3bf416880911d2e010406b80e50112407c045902720524b0c21a90208123022480f808b2052001c0568091015d03968c48ea6815b022480f803f203a0b4404590272052001c05680afa04a12d4332884f09260e0c09a910509b102b60d5804d204601e401e800701ca15ac4f9919b0f4205cc057933e8113022c0228c44807f022c8139029009a408c0228efd000e071407784b5194a404c044901f008e0f5422080dd007e1bf437f87b507ee11cc74b807b17a640ac47e81a703523e0479e810b1c224ba2044c0ef0116409c04484370159022606e80451dfa00ec81481c5000e03bc25a8ca52026022c8138ea70dfa1c2407c8e9702fa02243b1827b202a0b5c98840f98df61da40e28007096a3294809804d00f619945e9883104f650c415e826e81df4094003902901aa3a5c03d8bd302790246813843b085e407c9619020811740a4048808b1bc640a4003825e811740a40228efd007a001c07c803b01ba01a437e870901de12d42bb84d908d2124c04540ef807a011477e90290076037403486fb0e72024481080d51d2e03f479e81a901de03ea07ed02901f2035474b804f00f6007c0489021009a408c25583d7007a011477e803b01ba01a437d87bb082a1a542878079000e38fc72081c301f6069c1b381ab1f02407408593a717a60d1c81583e10b8e00d40fb86df01fa03fc33784e681f701ec026902309560f5c3dd841500f2001c3e382bd01a2130c0d840d5808a3bf40be80d481f3001c07c84b50202137a07cc04d2046024481084ab07ae407c08080f901f6105403c902501ca12b42de82bd0c723b248154101a03e0134811803d0ace15dc024902481f70134811809120420f5c25587bd23861f6407c85670aee4094072846b09a103e63e4804d2046001c06d9025096a1364234886f08a5036e3e480da81df06fc66140db90de3e3a04fce070ab5024625f912307ce01149618502809b44640778e97013e3e7c0228efd02fa0354048901f008e036c01e804d08d250cc11d40ef81f2027c7cf80ef0912409423480451dfa024480f81011f0201d40d38103021240a407d8081000e0af406881c5203a0b2416190150532389413c4109808a027c080837d0339040e21384a707a6039402387c7238a1ecc8e182dc820303ec772902881df03bc07dc4bb205103be07c80ef204a024480f9029013e3e7c0228efd007a29b437d873901f6159c5598cc281f700f407790250122407c53687010eaa129c814809f1f3e039404080451dfa001c03380d1057a03ec1228f8081f701d40d3817517ed03e688c902081df013406d409f81b640a425d91fe8123036c0228efd013e3a5c04880d502fa05e47cf8f8105b640a206fc10b2415024604880da813f013c003848d013e4fbc06d87610eb2037c81284b10b06136206fc007091a013c04f80451dfa00ec0b99119204200f421980e100d21bf48c980de81b740a402280db1d2e582c29d804509fd038e2bf84dc81b7011406d8eb50a09036e0228efd01aa05cc0bc8f81205214fca428031222d03560228efd01aa038c07780db08d21fb481440dba04a036c0228efd008200f444340efa04a036c0228efd008200f4811846f110d038e81280451dfa010401e901f14b21c2c39080df8246011477e80d581f203ec65e4091890a01362588007009a1372045d47b1d2d01be071926c80cf011477e803d038606e40df8f3d1f3e3e040ba834c809329b49148f28808b019c8108045006204c2022c0d5203e01bc813844101be3e040248f9f01aa407c0379027008a02442b3803d007e1c043aa876725123a5a024c0d5203e01bc0228091000e40a42c081b90afe4094108808b00923a5c2549627059e40ac156807f161208ba06fd02901aa01bc022932509f900fe01f8ea680cf035480f806f204e01140488567007a10a427e810900ce3cf428385250fce1eec39283c1026e40a45dd902281ab01bc8138045007a044481080d5204a213c74b80ef204605dc06f40ef822240840379027086e03548128045109e3a5c0889021007a219438087550fd201bc81380450122159c01e85251e7a040c9049029290a03ba06ac11101a903be7c087671f3d0356810806f03d6409a045c03d00de409c22288650e0a1e8438087550dfa1c2406a80450122159c26884a9094a40a48159023290a02043e68f81202a1d9c0778f9e80df358c048808b00de0124252815281170134812406fa04201bc81284a70092358a037c091009b15dc8144049808a02442b3803d042229b4914884a808b02442b3803d02e6011474b819503263e7c7c081a700de407c024902501ca075c3a986ff14d901260228e9703320244024849500990126037901f008a3a5c0ca8f9f03263e040d38199009605cc04880070142012492a804da20a40a2024c27b0ace00f480a80e303ae1d4c3ad9029009a44147e982a10092404c29981fb256101be0228e97032a3e7c0c98f81034e06640258173012201bc20e90210ace00f406e81d70ea61bfc0458fd30f06335c21b9015204e4954431408b89260134814406f808a3a5c0ca8f9f03263e040d380910ace00f40b9902501ca075c3ab87a10ea61bfc045806f0f06) (q (ReplayFast.packedGroup 6 0x518211ac5f3030508460ed8211030617ac507822f8d3644f2108ca0b14261ae4108818301be1a0c2f58a0f0b3e58944a58a068423060c5058511141107fe07d877a83f72d2c2f38b4c80bf1b1402f8ac881df06cc07740498d2601220fbc67112d506a636d81a883e7169c6f741eb8d7a39ea0ebc67b1cc9075635c8c648363354c72f41ad86623a520d5c62126d906a605c82f4834f079c67983911df632ec6ee89bb04ee4c4418882fc8333154c14182851481065e08e85532b7d060e5028b850326060c0cc8b41032e2d54183801f027a2d945bb850c83332d040cb8b55060e007c3418183032624745bd8515170a14345bb8b650db21c9c4a58b74832f007c0c98fd716ca065c1c28b85033211b45bd419983263f5c0cb8b85072e0e641c28b4103060df400f86830dae54bc309819916ea0bfc5bc816b25ce55dc135801f0d22112ca7b8b8083330df44e0929f0261065e0c98fd716ca0c3c34e818306fa04e411b87a706aa04bc5bc824902b2007c0cb901116f5065e00f84e51682060c3418193118a2474293859516ea1534a8e8a1a8307060c3418b40830706645bd819716ca2a940e78b85003e1a442a9891d03061b0c8af89d90f5a1c5a0ccca05170a065c5b28aa503322d543788b408333048c0c9419783322d045528193003e065c7eb8b548333064c8b78b5516822a9450294190f0e434c5c2914b1701065e0c98a050a4e0b2c5bd419384b62e0a0c0c1810261060e30a8b80830316a461c417785c645fc3158c3682eb0df4590864b2be105c668d82ed18050576310861f180633ec6b241538c42301209bc37d06dd002e0988b55001617fc666400b94762d54005813702a618a49af415396aa28ec005813706b216cc2f68cc8826f1a0c48e86d90dae32cc66281d1296e1e9409b88010656091a09bc6151995002e51d8b550d06247465f861f00161b6436b8cb3198a07442a8871a801732fc30f8a3b199e2d54341891d00162b3c08e85551bd61ec44008825060a4524429880d0642085c10d8bd5199618ac1bd8e05298e3322005c91f0eb2021489e83cd0a4e002c1b04135822e0172098c135198e04dc09a8cc702623f5c68a4135826a36440a9878721a6452c6c641538ca631ba09ac5f11b1e04c468a81351b0604f62938883135a12d40f38381112a019c0b58165249904d62b381311a2a17c46c786d90e4e36b46af8b110aa204d452e8515003d04d65f6891d238d04c60988d91198e2df41778a351b1904c60988134826f380c6c741359b76360c5f6839d123a0c3c09b882d026a1fcc09e81cf15e21e9c0978d7902b247e400f413d97da247440087a5296e2df209bc30f1b0625942a585530aa235e45788d5f0f4e05ac9bc84eb2aee0df43938ae926fe11741ba93ed0f6d04d61c2891d18de256413841319c06363c091c69d227904462cc81f2821f4dd4461410d8d36394c2db410b9692180463641098c3a3a1a083c1070c4a088417682930d060424190817d03060e92084c7910f121b0c3d281811281041e11086250d061ddc3be877922921ea4190831b1282199c0bf86c2820753fc1aa410185d60bb45b940ff8b0a3c7207ecbdf13fd03ee27585490916340a07cd3610a4e1a32077c191067503b612d885881cb18d445540e38f121e94a5b8ba681c3547c63f40df81ba28dc2ff8a0081bb037c51880dd145217ac51940df8bea280206ec69b227a28a47638a2b145e13242748551145a28e406dceef1155029e02880a681af19cc33d84ef103d035653b85b481a70c3c6e940af8b4216e2056c479177230ec10d8ca6808f2854023408d82d618d41938c5704d6112c41d837481174794aa3850281134794aa3881a80cf067c19180ed00cd01be1bc827307260dca035c04b020a064c09540699a0a18cc684404f84ba4152026c68300d5012617483872741011e5108a3104362832022c78528d900fe13482671fe500f636486c51b4a3c2201dc6b91d71001e01f8f9f000e02348124007809a408c003901f007a29b402486fd0ace036c8144007822200fc7cf8007036a011490580df021e05c401d4045807e3e7c00381b5008a050c59a84fe8077393408340079e7a40840269023008a3bf401e803b000e011c03783c0808f10e48104007808e013c79e9021007e3e7c2839029204e001c8888de2800f00fc7cf857b0372011477e803b009a408c81083d7095600f4003902501c201a437d87bb0f5e242c460808908a9001e810803f1f3e0134811803d21f6001c295849311823a5c3e586ff10c9011e0228efd1e7a01348119021095600fc7cf803d203e50cc02390290a0e06e4813857b01164c2c812408b807e3e7c0dc804d204612ac01e8a6d01c21bec99687af117a3e3c044c6330a5647648154007807e3e7c2bd80070219013e79e803f1f3e001c234804f204a40a425a80e2808f011c967806f8f821f148908705032e2782027c469009a408c01f8f9f08de11ac74b901f009e03a43b781731f02038426380451dfa00f46f1803b00d2034c37d4067892a04d49ab40418e4e135a01fc04d204640a401f84ab20420224961901e807f022c8138449008240ac01f901d0356022c8139029009a408c03c80451dfa001c01d80dd1d4e039437e870105860b243848755202a01fc0378067037e3a5c2b58f81053240940ba81ff0cca) (ReplayFast.packedGroup 6 0x74c1de80c518922f1428c8058818b04cc03283191e65029e0328da91791019e8b780671122007406f86d9014e26fc3938702814f03141a380a6818b1b643938967045a0d048b780671122007408580df002a08ac484811f018901664b382d1003a037c00a916f077a461c6e4886100b1019e36c872700cd031e1a082d101be042c28a8015077a356a033c34105a2007406f810b0a2a259c00a916f00ce4794484882b13fa03141de8d47049a3722062c51503a619044d881cd0bf1019e1a082d1003a037c085851512ce00548b78067137e25d428283bd224a448c20189eb045a098c80740678282050c0178a2701960934063401d818a4a340338179018a03a48b786d905a20d040d9801503ae03ec06780bd09a634bc1de805b10c2093400e8909013a07ac100821f008e019409842019df22a2402481fb823a2ada0f5c21b00b22a2402440fb818a1b6416880fb03d60edc248922683d703ec06281d700ce03a48b786d9068206cc00a81eb0ef614144848565019648c4126805a83d71244aba40fb80ce031436c82d1273a164c1dc81e922024a0c3bd80f901f5075e03380c50db244640eb939d0b2612fc96081e9256e12e20ebc067018a134c16440678db203140f38883135a0e0476e8d2f00ce39420d9d2931122163a0bcc9fd01d31db411640e190c2485415940c5818a0b8c48480e11c1e01444fe40e1818a0b8c484916f23ca25d400a8845023e03844b381d30436019422b40e1818a0b8c42286d901c24a2c02340e180922424074896701c1047e00a834105a245bc1de8d47224a0934891805a81d313ac168834122de479400a86d909fa03a45448491077e016c126811981764842074d49d2301038648483791cce075c5899134818b1b643934015868208441b3835504220d0436c916f02320dfc074811723ca08ac86e80e1002a138c23e8465057a047c0628b5916ae49bc5b0411f967a0afc7b6401581d2046436c837f21ba038408b801504220d048b7811f02f22d6c59e8b5916ae1a0c35e894a82f305e4165941517421e1c3ee883d176105e60998b470216073463f85cd02ad047e36c811906fe43741aa8d87122d03a68b78f2122e204641bf801506aa08441a086d9023e04cc4df8ed7023a43745a381b302f239d40748504836704cc78d919f0366042c64386b4823f45bc36c8341042207ac00a4119802a08441a086d922de046408f81eb967a0474a4e8b5f03060bf4a7e411fa2de0b441a08355002a046479082110db204cc08f8ed7023a26fc1de83b91e9a07ac73a90712b2907ae043828316864a9c79b411f842204cc592811d06ed046600a835504220d0436c916f022e4794484822b1056046408f81331e6e060ca4e81fa823f45bc1aa86d90682084400a91e5121208ac415811916ba060c2f3949d16bd046608b949d13fa060c2108ae702322d5c5938ebd16bd046609982df111a39d200ac35504220d0436c916f1542005408b949d155a0b7c0c140e186aa1d94755877a802b0d5454f868322de2a841838341042245c45538397023e046400a805d155100560998699113231fc0f580e10fca0f6437b9155065a0b341008015232216fc121439784222a8409983778fbe3b5a1aac34104220d541b3c51903050d561c0821106821b648b7949d0112060c1aa81330bd62d7a1aac92f08723d9a1a6c6d9244d07ee16f81fb1d5e2eca1a3c3810db24a7a1a0c2f30db252745cd833b8bd6060a194c51f099e0d2218cc2eb17910c4636c949c85ff43248e5872f16350bf6210918128e90bd62d8822c85e7180400f406780ce06fca6242e59da646046eb42e38db25342158c2bb1d1a0ac216fc133081a14644978f6723ca3c3a16ec49109ad0b6e1d88bb885b3188402642d385d61c3a168c6d90d6d0b3e3979215078d0b263df9122858b0d8489e42bf9812174a15ec68115f907ae8cf80e10a5e07aa156c8e1130d08fe11f8cd285530ddc79642a5854a27bc50b81cf143d0a9655d8beb1569052679181491dd10a4e0328ba084af0c1c60c8387294e095c19442858bea060a137c5111de109763118e1881df03bc0c88db0848f1a043f1423d8d5e0d8435b40a7880629bc05389fc847708443008049809229820afc177298d01261088247143209bc0af8a3b047629140248a64847708442fa813102be28ec137824714320bac30a823b0db208f406f821b163a1e349af87790de618a432b847714a9057e11d869d048e3f5c06f868302be44f452d42478476091c7eb825c84df18d4532425d84ba084411d85ed14be097e0bb8e9e84bb091410842478422091c2f68a5e848f08441228a45048e18c43158c1b1d3e167ca2280df042e08ec34d887b14ca0c6451d830f1e2a3532123c23b0d360844177887b14ca18d412385db2a2a0974098862b18363a7ca2280d5042e037c1ee8035063237b451d830f28fe0dec7de91a720a909762fa8210848f08442cf82458bea04c20afc211148a28642b3808513e2057c52691f4847b186c108823b123a3f5c06f804d147504362cf810c8477096c53141ff82d607fa11ac22f046a08ec5c98b8f171208440c18b8709ca3bfc4ad423b846a15345d488c9172a2e9431a86910a9a1b344298789227a017434e8117282a2d6211ac52709d61dec403816b01f108461088235141908de35c880110a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7940df89cd03b2260a0dfc1e50136099403c81bf12ee51244bf41e583ca0a6c04a809b00e21fbc34380fb09e256c414f893f129a098c4aa429f853e260c30f89e51232154464a86bb0d0645a214fc07900ee0a7c4bf89210d260e1ca7b429f992a098c3e7950712610a6e0f28095013601e403b8947139a4c143048687138e14ec31a93932b62203449588572a5507960b581e484cb01d413241e5813601d40f2826592f6271c4e6899f0c6a15341ca898883cb026c0a6c14d037e076603a807900e626e44cc87c326b647e20dfc07900e61f0c13187cf22a64b620c8c07900ee251c4e389cd2726203442b9501125605ac34e830f1e21053603c898312fe51240b5897680ff01d403c80770dae0b441c1832f2a5e01fc150814d1f0e149c171414d870654bc15086d7065e01d403b956503b2549c606846308ca06fc0668031032205320ecc6d7065e55941c1952f054201d403b87ef03b214fc3f68559029b04fc78b8f8500ee01d47c1807500ee246c7c4842710f205342938f8a83b30e0ca9781bf03be0d4c9b041bf8dae246c2c8407f8dae0cbc039807700fe214460581bf0a7e3a820dfc2e7181501fe29382fd00f201cc1c1952f05363a9436b807f0b1e162c0ef8ad90c9e3b1203fc07300f20bf448883832a5e0a7c748829b1d4a09ec2b38173037e0dac75b826503b23a240f2857f00fe3b043288ec485fb0e0c17e819f03ca077c139820b1aaa1cfa17ec6d7065e05ac173d5272a461cfa168c20105a10b8e36b819110d634bc49d42d185a222dc16fc37d2a5d0b46293837d2a5e183ca9786d700e601dc16882df253e52740ff83f505c624fc4bf81ab272e02aa171c54d0bd6257216fc2df1292262c03a807900e601dc0d581ff0ee626948a994b085bf1b5c03a807900e601dc2d487d113821dcc6cf915305be25cca58897685bf15344ae85fb11950b4616f88f1138223ac6cf82d085bf4a7c47581ff05a3153447642cd80e601dc0d542238ef206aa100c201044609b629380148447080444a89e3044622bc10086db0d92244c30785551302437494f88f904da2752111c9e304460e1403c8077072227a449a869329ed0a2e9c989e884db01cc03b93b1272e1f42111c9130402088c6c388db0bea2752111c2011bba0b9c03a807900e601dc47c88db04360a2c07387730cda0c148a984110a7226ca10fc07713d201e49c989e28403080410f822313d2080410f8223136601d403c94af04da278a15fcb1d11b509b603c93748447088c2a5860f2ae9088e4c28907110a1b647eb89270596229487787271c11087e10089cb1fae22244cf821f070209b42a788a6843f267c49588cf021601cc447860f0a9a25ec4b3857311dd0806111821f04022222136c07500e6042c49588f5114d087e7eb83790db201e403b8201021627344958e9d0d962624099821f114e50644e3890d0f19087e03a807300ee05acabb8f17091e39a2100c3790db23a743658fd70c1e22dc2a985510402259c014821e8487154c2a888a08447278c12188af0702272c4f4808519e624d4349816b13d201d403c807300ee18d413194f713020e1404d822306e600b4740426380f201cc03b87c3271a4e4a121c9131396154c34189e90d7201e403b936513c5087e3148512840301e40398077124221fc4b9895709ae133c0998f6b1ce6123c7a341eb8726351ca4a41d7813621a480c41b381e6135c316886882f33b54776413d9baa0aca08fd20d057503ee01a8d3519a903e6adb823081d31d047738048818f0cdc5fe8182818b00d4862812a814f39bc6298cfb13f5019e5128bd080b7121c3458df0807f28fc5498a210d72013200ec5ed0bea2a3a00ad16f002a0074033805b0db21abc34d84d70c7e0b94818803e80b7016c1c086d9014e031427e85b10d95031636c921e814f1b649138edb003a0154204405b80b60d3436c873509fe2424422882b0b6254fa02dc067003a1b64062805b0a0a08aca4e8049084233f202dc0c50a0a029c1a0916f23ca031c11580c500ce007400a86d900b6074c10f949d0842135c31f858d2062393c005405b85a22424115834122de479403380150db20ef46a39125049a5274212805a818f019c1a0916f021614547b98133158607340638fcc818b45bc16880c506221b640748067002a0efc16e863f05ca0fa2074d49d2429031606286d922de1abc39a869b04a2242427f40c5926e0052053c067014e13ac2ad40a7814e007427e8d0300ce156a053d3251d51019e09e80a701f203140339325062613fa062c13d05a2029c07c801d002a0d0436c916f273a276c2c783bd077207840628932814f04f4168834122de007400a86d9014e4e744ed858f077a0ee407d80c58fbe52742c489e709b6033c06240a7827a0b441a0916f0fbe005436c80e9075e0ef41dc811f293a11f496380a723963b6208fc01d027a1b6407d40e9827a007436c80e91b0e03ee90f891681d31b642c98d2f003a136c05d834122de1f7c09e82c91c920054a4e80c584a6029e02d8a2724420172033c01d0db22cfa02cc1f906e100fe1369215007d007602c916f0db20b4403381b3003a037c4df83b9253e0164168801d01be45bc36c834100ce06cc4df83bd002a259c07480a7018a0194624405992ce019c07482d10db227f48b783410366007406f8015014e) (ReplayFast.packedGroup 6 0x2c20bfc21b05a505565f4954f184105360a681cd039634da0a6ca49039e29f209bcdf91ad234fa058c0b121810496aa0951717d1039e6c086011751024e13f82831fc502461f283ed0bc501fe122818280f30dfc36c8fd70f2e01e41e48385079e0054287942f0122024c03f8210812750bc7eb807906fe1b641e783c9242a267415383aa8123485400385c304c2084431f852080f300542878fd7285e1b641bf82cf00f20cdc1e3838504220cec03fcb5f177a2e6c099850d0cda2f7203cc079054e4bfa03cc37f0db250bc7eb82cf285a19c44ce8cb7056901de03b8f0520a901de3268b7e80eb2c7c31a8b2280e7069c1af407183b61804531406d860a04da02fcc81159a021c5e8402d82aa0aa2014c6bb187d003619894fe801333fc9dc400184b60024100807900ee00043b987db12aa4e4c4a640018402002445f800111ca01cc03b862105d60a3a004c001001a238c0068009000201d4039886d039604740c2874b0f5652dc459400d801201cc03b82ed03561de43d483a70396219c014800d01bd00a610d80de801b1a0c176807300ee06ac3bc87a9074e1ddc8a480e70642199c0bf814c801300a44588201113e000444e807900e601dc0d587730fb601c2000c001005222c41008955001226e403a807900e6266427287eb0396225a000c00d001201d403c8001133e00b43a1915329622622016c00d0002017c100894700ea01cc004899f0a9e06240e58888800301b436b805f00124be403a807900ee01fc40a87f301220004049854f0059024e004807900ee2694a7185550bc225da000c00900be01b436b92f900fe20543f980910fa6205c3a6880d0402024c4a2800112ee0dec94f40938012017c97c807f102a1fcc04887db00ea01e42a785370cb61854420407f801201e403b807f2726024603a8079135e52c44c8407f80f201dc8a9807f272600244d789d30a9e25f203fc06d0dae18ac9b5405f805201e403b805f0fe22034038d3931159017e0048029114a01d403c94b111450036014800d116222b4014800900be2292006c55300124be403a8079001a4d2c3a1874d22a652bc48386830d8618544d7400d8012080403a807911fe2514a5787f50e9a003202fc07928910026038800900da08044aa805f0dae27349a581cf0e961eaca5b88de80bf00241bd802900fe017c4e6407f80120dec038806d2a5e17843078555130501c600480291161017e36590dd0486183a028c68129cd00360cb8874801301b4014837b00a201c402f8009115a25fc4e385550c1e54ba004c37b0d7201b4014807900ee4e4c40b8815101a1d343e9807f0002229c36b847d115217d444c40018c2a0034004800100ea01e403980770aaa12049c093b729c6062c0c484cb03960fec048812480ff0dec036802900ea01cc450897b2a5e21fc0e588b7023a061202fc6b9048601fc30a826300be228203fc8ad12fe4d2c9a28c9480bf01e403b934b0e921d34406805e80e301441bd8201129a24fc100861900da01e431a8263128e1b5c23e894312921a442cb944c80a30dec35c806d0052080403c80770c5a54bc0288947113e25342a98615272620349db88fe80a313ac049805100da0dec316952f062e05bc54d8e4c80a3024c03685e106f618b4a97820100e201e403b81bf00fe03ec56f853f06d626dc5749045036601441fa41bf88ba0ffc28d880a812701b4014837b0c5a54bcab58543037e024c45689c7039e154c9a587430e9a1d2c86988030f561b3438b8570837f0dec036862d2a5e55ac2a1845d00e21a1434783f5036701fc69a882081271174036837b0c5a54bc03c807729ee0e1456f807f813218b4adc840501263972036c07900ee27a44ca869113c64e4c31a944a805b18544264029805a1dcc3ed8029043d00b6014802d11f208041668950805b00a403a807300ee01fc0b589e913c601b473b8911005a18d4740406d8052080403f89e30366203442b806d13d20dec4a88071012a023c30485570ab25184068893504e6570a03fc029136601fc3f8880d13c606ce014807900ee0a2a03fc02900ea01e4a58899480db00a44f180291226272c03f89b30a961af4341806d11f206cc3f9882d0c2e18644ea8cfb130106ce03a91f9132901fe014807900ee278c4f4807f0f4a203c9c9407f805201fc49a87a7070a08044a889cb22ca224a0a6c07300ee053203fc029122600a44e5807100fe23e40d985510a9626044d9809b275234040b58129024e03ea0d9c0290d0601e403b89e30d76538c4ea8cfb130218649ae407f805208044a8807300ee0afc111878c8053080403f802883230bb434b414d8c424902014c0290109017e30886590d85014631b863313c900a60ec81bf029a0644014958900a100a60c880290172033423383df03ad01460df807500e639fc0df807300ee01441b58ea080a33bac0b381bf03b205340c8802900a202ec28489630bee075a028c167037e07640a683830e4e00a402890191652025c029805e80a3059c0c8872700e6121425884e112d206cc1cd943900a200b41b68ae32a4a1504a3395b1028a1a6c35483f5219224546f28210832300a403c8073093a440c761414d829a06fc0ec807900e6156c761414d83b206fc1c181e5033e07640a6819083cb51c423141d9837e05ac1c1819f26ee06e46d541bf8136)) (q (ReplayFast.packedGroup 6 0x2be40a9807f0016333c1838d8b016201cc48e94c70b3e085ca1585512c4a359a0a9c61d0c3e054c0988cfb1acd04b609686151b3504b6341891d19ea1e9452381828017002c0588183070e01cc17791e1146a1e943c485f50262531c10b8ece821b52dc0c1400b850a002a058c073003e0434024898f016104360468d9700ae332436c8d1718e2095c0c140b1811a31c46648d8505962bca046c5ed030501ce039862900fd01ce08680730162240c36280570c5e060c2f6812d18e101ce05885d3016231240398c590d921b14046813108fa2f241768a3518ed02360588c4900e6295c03980b118b231dca808853101e18d434986810d92184c51a86cf05da2f243168c6718d634840468ac481630a140988073016224f436486c508fa015c0bb800b030617b40968d1682ef1b24142813100e602c4362847d17ca184c48e8193050a04c431480730162343402b854d0aa215546888d1303162b5a058c6c900ae0a1409880b10c521b1423e807304c605da058c0b1050a04c43418613123a2094361880100da20343d688530016060c8f08385035206c2096c12d0b6506c602b869d0d921b1423e861311d2300418787e11c0a04b45ff41a98d06184c364891d0f62452441287791de615b41829386832701340c140b18d920a1409886c508fa3014058821b0305062e29381fe8163062c364828502621b1423e8c0505da18a46b38683123a37ecabc8af9229202c46f4816b01cd062e364828502621b1423e8c0505da18a46b38d9b0d06184c48e800b0306086c75c830f15f2062c3ba866d01ce153487188d7055e20fc0bd418b85d21b243098aa306360e143c68a9906dd05de0428aee82e304cca80851d1021051e286804880e701cc086c62b00fd01ce0c1807302ba05c40a38131199630042f68307163a364c3c387930092015c00f817702661a64627810c828f051c2d4862e82e301cc2e941478c520912039c18300ae005436486c50bea04c423e80730a4e0212039c1830bea04c431486c90d8a11f402b804902ba0054309891d028e062c31a800b02e201cca35804d03f501ce02b80150a1e2f24039810b158a0bac32b88230691062e0988057002a18a40a386c90d8a11f40c1861318ee301457c821b123a04741574181810e15ca0b8c26d00ad05767eb8056828f015c2938aee80e7322c085405784b631d402b818080db1a0c11b40578d0606a46b28d9900ae35fc937801e80af01cc57b805703521d640b584eb26f2340c4cd85790ef5015e0d48d6500e62bdc0ae80571a361a0c48e8c030316045c03681c912821e9440085510a9a36240a38d7e80db062c08b805702e2300c0c9807315ee057402b8d1b0d0624740d886c302f643843c8838504d601b418d41b1835235940398af70a9a524c6bf418b80ae05c460181a91aca01cc57b815d123a4ff415783210a9a1e343c48d7f0ef21e94146818b04d60e1440241938436064a0d4cc3900e60cac57b4073830206cc0c181a9180601cc66685ed036221620d9c0730352300c666830f12de089c67f93b91fa906a634180571a36247413d82ed020e04c40d98dfb106a3592039c0571a363674378807080af015c601862118ea01cc57b83790352153c2a985551afe36246b284eb1a0e36740988d99003e088431a86910a5a215436641a980ae300c3108c75123a4edc3bc820b03523332105c057180631d477d826b0ada060a02bc07315ee0dfc1058d890db63674153813121ba36646b286350aaa1bb42258e6300ae4dea153c20b1b0e3622105cd991b3a01cc57b855318ea1a0c01488531bb6007a039cc391b3201cc0428cfb054e082c039808500ae4a9495486a51b390a9e4068857041633cc666914b1b39082e0398d891aca35fc2388d9c80e731d40d38ccd060e01cc1c28d9d0d2601246cc847b10aa1e5433f407380e6056a0d4c04d0325057630e815d0261015e00f81a9061e333434c867b058a0a9c6c482bf02d6015c28b806f03c6082c6ef8d651c5236742a880e51b310a9e162837f18ea1b6c23e85e11b3a04c46cc8d650c6a452c2cb944d10a6112c482805715ed06a663a801f06fe25bc54d82a70db6155c23e8d9d035204c4348838507221e2c66688530f122fec0c142a7858a0dfc54d8c75003e0afc0b582a71c990b1630a8d98857f31d457b86831b12154c45d41a986f60dbc0d48ecc854f36746cc8635003e1a443668853101e215433d84e318720a9c42c85990156204c1358ccd184a3bec0c183851072346a153c62b1b3a366431a801f0d221b3442d87ad0ce6060c15384bf0dc10a9e1bd867b066a3ce429e90ff28fa320c68d429f9442186c548429b9716060a147c6bd13450a2e1158bd6842b084410a818284cb3da40a58fc68017002c6244263858a0f32121d3f523d9088e1798b9a843f140c5eb841a825b167c187869f025a307c2ed84c119b504b62cf95b1061e1a7c1998ed929fe044c364812d288902be20080ae842b111c0bc400380062c945938a9d165e0b2c599420189da4a720f2d21d0045040e0818abe83b7089c10a4103861e0e441bc810283b318a45f3400180021b8a059c001016506fe00086e48367060c10d8c7483573b9c038410182022fcc1778b3a83170e8468d4189880a29e20c2d2b7019a04fa05bc953016d03868d880e081630c1c17692bd19a2) (q (ReplayFast.packedGroup 6 0x18640738683016218d40ea8a7d01ba0e3453f40dd95061a0c30c863503aa29f406e80b108d217d411a40dd8c3202c403681231479020e04180d5824602c2041c08301aa015e06e800b00ae000467d80e700160864725861f0aa21ae43418d7d04de29c206ec00b1842039c35c8683073a000450e81550a3e23541958c0681ab02345d140838106034e13d80850001020e058839d04c501fe2f9800a80ab069c042405186fa0774a9440298996002a000c02904b6000403886d70a4e527400585eb150100ae09882108053002c2fe8029021a00ac01480550bfa34fc0e58051023a01fc10b80e3064101fe02a80290bfa00ac69f81cb00a204743b88ae11d0636cc30f961b031a020c0438c290c560dec67c8e0b0572286c6f580e704d61f6c33588cc80a300a464b85230056015462d81cb2bca015462d8e2d168d00ae55380290c062c3a014c05504c60006000802900562e8408580551a6e01446f98a4313f1014608580512af22c7410b8c211d3e17b46fa405180aa34dc3c487a514864782015c0e70d7200ac2a9802900aa01443738b690bea0b6469c8be900fe17b469d407f80aa3a7c10b8d2b2af234f4440878680a3015462d830d168d00a6015800100aa313465a8ad319d22d643418a470f4a00a4677402b8002015456d8aa705de2b445868a3501cd0006000808d154d000607380551c0601fc06e8683000234fc56e8be900560e1469e868300aa185431a86cf0d2234aa015c30f00aa30940698d3d04d634e430a86350b2e243a000ce0300fe039c1878055000230840158df300a230946fb826b064e205c0a684191741014600080dd01ce0e146fb86830c6a014406a88530da5014631a8dcf0d224e841778cf68057380c03f8001184226846fc80dd0d06039c18780d3070a37dc30a8635005637d4004c1db001100ae347883919ee1b3a000c0dd0d06380c03f80e70d7201541878553039e0144083802b070a0e2c1c4947d184a056413580d31c16185431a8029121e061c09b88530cbe166c2ce812102360bc431d800081a70c3c612827528fa06ec3158d5306f61a74069834f035a531c9dc944502263532015c1cf0d720e8c01587a30c2a434cb0e4107839e154c08383a70f4a00a4613410780aa0492028c051184617d45984051839e154c34180e70d720c3c083861d12fa01441f187db0e9a0e14a3e8c2502b209ac0cb83271505041e2a986831bfe00a43d28a471745037602a8c5b0216073c56380e70d72174c30a863501ba20043d294b7168d037602a855b1c7a391c6da81f10c8901fe073805500fe325c0858c5b039e25043d587ff00160ca406e407f8d72015403f8add0d66154c0838df30c52100c00594450bd637d203fc6b90c421a0c40087fb0f4a01540a689411a6e01fc52440d5805237da02ac055025a380c06a41318bea29fa096cfd700a90356073812d026201541c88e0b0c2a0c3c612826b0ee218d446382950cbe38046c380d482633a0c9469600825b2e9c02a85ed04722162086cc151c010356b0089d880ab0154058c25b174e0236300800a80ff0ca40054055802a149c4bc80e700160154039c0df00ca2d1a02ac0610d7201cc08b807f023a2b44553808d00aa17d4585408d8d06005428786d905b2252c55c928b15f501fe35c800b13ea28f42a982110bd62a0416c85f5143a097c53f407380e627d451e85530d7251ac309957480e7002c00a850f00e6019455340738d221ae42a981cd05963a4c4d587fb070a1d143c495bf031a0c740ac8289060a51f45ec40618016015e1498a7c80ab310435940498f0e1e2486987a50dea1b5200fcbc70b42168c2038174802f17ac2fe88588017015c005826d00ae005c0468d1700aa012402b808d00c21a7400f8cc9060e0e1c0a3406180ae44f40054055811a365c02a807300ae057c02b804900161b5c039891d0262149c00a8d1d05be4dac57c81071809015602b81230015012602b808d18e2005e117800b802e002c039898f00aa328406a84e90092060c38e8c588017007c06a80170016015462c80570d3a1b1c63b86910092074403086ad02720e1435f40618016005c06a805518b201240e8830f09d21b1c0c182ef00c23eb483494710fed018678c84a3066a3f3202ac15d0015005e04680170016015c0308fd71a2d005e0c18061048a015c005869d00e63f5ca63859f288a24f402a8c370cc21e1400b80b080c304b4098861d025a04c4005808d00fe0c3c06a8683123a04341238cf513922bcc2758060821b1e9406a804903a20432096c07f01aa060c177815302ee1e940964177811a0354341891d19ea20045798bcd06b9054e04686151b2501fe06a8683001601cc48e818300fe531c2cf944500aa3b1c61b82ef1d5a054c024943d0f4a20042a88d7a82a73b1c575412da87a012206ac0570016042c4b0808d1b0a1a74039891d050a04c4a2294c70b3e100c2038401042e357475686610c3e35dc2a682af022e56c4058c3cb0bc9002e005805700e655d2005c00b1a260354058813115ae154c68e868119661a4c30e89d90c6a3462058c07300ae057c05840d5801624f405880570d3601cc0968131288a167c06a84010f6e30b4729412d801632cc62c83070d063474349891d0c3a34642cb8635003e376ca2688530896209cabb8c4a8017002c63b8d8b025a) (ReplayFast.packedGroup 6 0xe861ff84d683db01241c9869b0cee10742ec85df096e493a078c0f1096a0e4c024869b227a2cac2b140f1883a0e4c024869b227a0e84078849103de50bc1dc888e81e303c454b81ec87430e841c9839700921a6c1d383a31fae102463983e087470e841d183a78726012434d913d073d0e8e248957507250e861b58fc6873f01fc4b843978726012434d913d080a135a1c9cc39073e0e5c1af8392873f012471c85b11c890e5e7188c3887270e5c1c9439d865222aa154c4c51cae137a024c049011a135c20182b480bb057427f402d805a0aa40a58f7480930184136913d00ba1a1434e811700920e66041808d16bd0126041808d169a2dbc5de80492829098e136826280930e1c0244397879a00842c284fb00e23b9c04180ed083a0e5c61c84031c6627da1cbc02f03e605021c9c34106d6107484141b983724c3a1c8c8950c5230e21c6c15d0269002e205800a871710b400543898866002a1bbc43700150db6223800a86d710e400543678882002a032c06500150d762f7800a86ab0fcc0054353887a002a1a6c44300150d26267800a868f111400543418892002a19dc51900150cb6206800a8653144400543278a56118a18cc52b08c900062a280008627151c00043118a920002186c45b000105b60b6800085fb117400042f78aae0002179c559000105be0b7800082d705ac00042f189e20002175c4f3000101661bc805885d3154ca8c42018802080215fc37d057d0116022820e85cf202400542e58a9624b2171c08d032d043e227810e82ab167c34f815485bf589461c42d3899a091214ac5af09f90a062a68a6884ff23349ca847a832705fc0c9427d9bb6060a12cc04d0351039600b829509d60184072830f277230e2072c01704fa15540d4801704fa15541228247060e08e4169829500e239841af94190de204740998787046e3b443c9837922aa03941c28a5304b23cd213ec08d0469005e00580171f51024e13f80931d3609f4751409381260a02169c1ad0aaa075a00bc00b1d8e005a168c5fb00150b3e78f800a859b265c0a782671cd90b2e172800a858b446c07c427f9fc63a3c13f8fea857f0c5c770426f84de002a12dd3790001060e00586010305073e1958c388247073c09140d584b6035202fc25b00bd019e12d80668357096c0d5407584b601d2038c25b00e1016e12d805a854f096c41442a384b6275a14bc25b1d150a5612d8e828527096c714428d84b639e2144c25b13190a1e12d94d2850b096c4fd427184b639ba12fc25b19c9095e12d8c8c848f096c66c424584b6320211cc25b1b4d08de12d8d26846b096c557422784b62c0a110c25b162d087e12d8ac08433096c631420b84b631520ffc25b178507ee12d8c3283e3096c5f841dd84b6311a0edc25b1aad075e12d8dcc839b096c6f841bb84b6342a0dac25b196106ce12d8be08363096c57241ad84b62c8a0d4c25b1721069e12d8c1c8347096c5e8419b84b62ce20ccc25b1599065e12d8b508327096c5b8419184b62d8a0c5c25b15a9061e12d8c528307096c5df417797c630e2053c25b014d05d612d8b2c82e3096c6218635188d05a612d8eef1961057e0b4800082bb13ac0004155861e19f20a9c0950345054643082510e5e31420a6c2eb05de2fba0a3c2a3001504fe31a844f21b619a43054139a75a000209bcf3b0cf903ce079839a8227127c25084b12aba218c2af40f38c5a4dac1bd896304ea1654089901910c603cc0eb411387fe044a09ac543000104c69bb8000825b361c1368c388247048c17b8a40824b00bc6e541238d820a1ca8c87470e9645243d5832103320e9a090c6831081046e31a86b907424e8413887a50f52197c40786f3052d025e08f82bb012e47cc5944113880a106a086ccff0c56087c4c740099aa60c3c00441078b1a002a073c08d16cd039634c845e81bb096c5ce40d5991a047458340d3a25a04fc2778502816306d40cd408989660b22039c79f09662712030c017001500ae34e86b08003002c01580d300020e0406a807301ca022406e84690016156c0308c4d0216321409984c9020d018605880e500c102c607386b901ba1544086811301ba02c4073800b0992154434186d9000243bc309826e8227000405886d90702035466e8dd1172a0b6423e8c12821b002c2fd8b95001617ec072855b01aa2d6406e800b099200041c080d500e6039404484690266041e26b8f7080e702c400a80dd01ca29f42a884690a1e01cc07340e584da02c206ec0b1002a149c06e40e38e82002a06ec0b10db2000439380dc81ab02c47eb80d481bb392c00540d58056002c069c60116d101ce53e8a7114ce13340728a828057002c015807280af100420386608057015c2b380d30055020e2f5800a80af02c402b808301ba33a436b85270016527406a40dd8056039c05880dd01c627b409a941481c706446fa40dd81ce00ac06e82ed146a37da06ec22f016103562f58cec80af015c01582210b5209ec1ce80d5045a049417d83591fcd015e2fa8ba08087147c005402b8086002c01585f3010500ae03f80e7005637fc67581711ba1010e058800100ae1b5c3ac802b0b52020c0738bd9060e2f641c3850d182500ae073802b0162000406e85a90086054206eca83005628740418689147900ae000827b01ba299c67d802a81bb28740008a8314e2)))) (q (q (ReplayFast.packedGroup 6 0x39440424005800a020405a80bf0182030c00c803d1ca22372002c05106fa001433b86790ce24fa2002c37d00a20014188867b227216d461c400580ea023c728837d0d9601440028001134e16040cf832301220dd404e8d3501760bf4050409186fa38ec8a382fd194a339a002c075011e01441be867b05e20dd489c95f108c209dc8a38c8f1872067c00285b8811f0bdc12d407580a2021202cc2a118f1014e11c81d7029e0e52028cc3900a232bc02c8051030633ec053837d00a601d431a81830d76016467d837d014e01440298075029e15341718683105a1fcc047815921b613940e6408f814e016467d818306fa01440298075029e153435d82e30d061b0c3d681db03fe52dc0e491e1070a11448a4947f048257340ba407585c618ac03a854d089e1a0c35d8451105a21048a487f30fb6182c87286690cd609ac86d831b02b2085c1b991f710bd01d611b81d7014a28d4004824680a7014c02c82e3030633ec05380ed0aba18fc04780750c561cda047c6bb02221534930407584720cb4859406f9c4633fc14a405380b2014467d807500a6033c25f806f057e0064315837d10be08041fc406f80a6130c25f80cd017a033c3ac85810af20164028818319f6029c135806f02b2059c047830101220a040a740918a6a08e4052829100120512047c18301da15742cc85350c1a463c153406f80a200641be819f053a0a6405140538eb21604028801906fa014c037802f0062059c15f8849033e023c368406f80de01640288095012202761be837506e607149b4409580a2006402987590b0218ac1be8275006a02540cf829d015d025602c809182ca4c1a029c7590b0208a404a8ac900a6523a037c05901964c1a02cc0510032060c053837d02d6027423e86dd05e60bdc2c08323033e023c06882732b860afc1ba837301f619ec33a89b705ae0b84188844b012203b42ae835b2b3e0a2482a405186fa04b4075816b013a11f4699805109760c4433d82f105d60dc41fc80fb076a0ecc04a82b080a30274096816b00de078c699837d01a201640fc87f700a219ec33c8317062a0dcc191829d0622288c05440eb825a21bc096818319f603ac079810d09ae0a4c08f844f216a0c9c18c8115019e00cc1268090823f02340d44115897a0c9a086c0eb01e6157431f835f212d03ce77d8009067103ae096837d0cea2c84338862b0ce6240460d8295021a13ec4cd40a5846e0bbc0d440a38c560df415d8095056609d48788cad015e106a04ec16b06fa00f40af8001010219dc1f5862b01f60fe464885b8807b05ac189403b820a1e02009c62d25c203cc1c18cfb007608c4798865d1dbe004a01dc32f0db218b497080f301360e0c18a8275023e082462881bd1e32157c5ed8ca3203256c427c949e801b00ec00688950c26019c6e0828702d6039411a821f1e5e066201dc00d050e00ec0728235043e066416c818a80770de40f3816b007a067a006c8950c260de4033803b1c3e37040068159013a02340b980e5032e0a5c22c409d9b8205b40b783791a0e30442f4403b86f200ec6838c38807705cc01d805f0076082c01d817300e2028c1af8131274e0272051c89102e601c41af809d84ae04cc0518e70807705cc07288950c260de403880670db61a0c1af803b282a0c1c3c3878f0f261d2c02d80a5031a07241e48385013902960b980e5014900ee3418191048e06cc0dd821b0075035606a80a5851a1a0ca0a9149014a021ca3586b903b903560d98087048d029676581d6813b435c8aa81cc807b0e040f386db06be00f203dc029048901d625d832680cf019c136839080cf1b6c03381150b22052413688d9022e06ac1c980d280cf045c0a4817904da01c403381e903c24a1c27f86730cee008c0fe40678db6045c136807100f605240bc80d500ae1a44033809d025a01c402b80e5051a0294341811d00ea2762052c24500be00a4758409d822e09b40a4817900ce01c436d807b03da02749d18c38813b4c9427a89a91b7e126c6d0822680f715dc88881ec80cf045c0a4817904da01c403381ab1d7607f2033c149022e05e403d86db241e00bc00d84ef1b8a15ec01e837f013a029407593a300cd00f61e786cb01d60aac01e417984da079c1c0819d28ee06aa0a4c1150291053e31a81d682931b6c0bc859104da01c419e83930db6164408b85030ce619ec6fe8265022e0e2c0a78148867b05e436d859104da0e4c069839111b105e6136817911220cf479580831872167c076439786da0dac7e14179822e1b6c136807103da15dc1b6817883db164c2c78923137d049631a8182822b0454136807103ce015c092818282c7361c61c412580e21a0c31a861501aa1a4407289d8822b09b4171406784da019c03883c5070a324c31080d501ca552402bc1b5023a06b2022c093166d008602b8021022a100420380f10d36011202bc021022a015c9dc40458b3e00848918e53019e011208ac4f909ea1792078c69b2916546c2cf8c73176a1b1439a867c816301241c9869b227a38c4024839301623f5c07883970d3644f401083a1022a10740f980350462049c5fa8124822b01241c9869b227a021407840b1883a03c41cb81ed009200841d186790b4e16943988125092602c40a18167022902c62d281630162264a1d1c39303da012434d85d92ae6177a049c36b0125) (q (ReplayFast.packedGroup 6 0x1b6002826d0db21c9c002826d003618ba02dc36b00b5019e0b5812e80c70dec1be82a480c30014010944480bf001434d85b31ca61a8202dc36d2101015e130800680a7063c0f7404da1560ddc85c401f800a1abc34d82ca80130dec0044019800a05741888c9d06c613f2004c0050dae11f40048017a27a0012004c0050dae149c33990dd122d001602680090032001400b8236800b0064004846903e2007c0d880530a9a0012029c183003200240f880e703b61a4431382190d063bda00fc00903b61ae431382190aaa4edc3bc819280330064014805701ca007c61c828d00b6014c0ae801900f601b403082468033016c35c801f18720a3402b80e500a6057400c8245024201b4869824702aa0a9a00cc06700b6007c61c828d00a6057402b80e50032021c031805e80cf016c35c805701ca087c0cc8683024a210a00cc05b003e30e4146805302ba015c07280190346018e03681b300c30554030401985da016c35c801f051a014c0ae805710ee039400480191c6e38d46de957080b7007c146805701ca06d40ee81ad0d060a1c00c405780a6007c002c15d001200141be807504b605ac0518501012a0bdc2bd8311288e31e404880bb0139015603e8080803f30e419580531872057464e852900a630e4314840302ba3274145801f03b2127c26985771d7e05bc2dd401f9872014c0ae93a30c52100c14281832c4e580c035804b09aa0c4409582e70896007c076959f014d014e142801700a61a0c02d405380a6005c35e81cd03ae1534420915300a9006600c807080a7005c02b82ed024a018c072854d06fa08e44739235048e216c18782a300a5018e35e81251082210c8699235005208e202dc25700b6091202bc1a703461c7c272868302890156461818280a344641c6404d8012014201ec4cd04dd00660e583a4801b19ec0de8c8706e9002600481630012003400481630032002402681a303ba1a0c348803d112a0394309817113b1013600486db009a01540bb8062809b018402b804d07220022026c0e5009a1af40048067051a09141138247016a03542b9406380121b6c0f3835f02b6192487781b724a6347c9838590809b0064026805b814206d2026c00900ce189c2a6804d0d7a3cbc05a404d80ae018200cc0190012018402680578d3e040a026c1a70c42095c12f830704ae1af436d80671bd603942a6817704710066096800980c20de400c8009009a015c1c68713221e44fc61c405780c601d40528c39045214a4707404d80ea002457a80610032002431692e106f2013402b830d00b6018e3028c3880b701d40528a7900c630e202bc62d25c2013469a8837066a02ac098816f07f230e2026c62d080a0264250811309620aec41b815d2b6d00260c3828703060064171837900120134341807501ca016c77b404d8d0601d407288410fb6454c4008853039a411c0eb80af118601d407286830d861e4402b8114803301341468018809b013433882de809b0a1461c801900ea0de40308605023e20ac537401980ea0394004804d0d0600640b48132809b03940888149009a06d40ff81bb030206b2026c149009a095c085816903a9013607286b91002214c361877d009a05fc13e80dc8223044435c81d68293069c0fd81dd02e20752004c0610d3e00240814145a1da060a09fc86f211d04ce12b81b5073a042a088c1110489047e052815d2235046e0659160822b0c7c10b80aa809b087c026823482231c7c12c824680af039441687ff022e044402b404d81ca01340c5411181ca045c0ae805d0a06143c1f88293090605f44a5822080af133439582e500ad043e89282c8821b0d4c83e40fb856e080c18140f9a23201cc24c40f3a11e0e24842407380e6135a075c1ef0559006e046807f05b500267eb80ab1fae03ac004827104f600f41718efb04ea37040ac80e5042e03e400d815c81d73f5c03040c18cf219d42ed84c11a9102ae0308e9f1871015e0ae916a80a330e417180ab00a21a0c35c80e506f6060c060805710022104187800910a61f6c70280ec818318540c140ab85c6060c30a828700a206b40ed80e50d064edc02b880d061e002407680ab04d630941c283e3039601c202bc05105c60394060828701d6015c03840c185c6014407286830d721ec48a488410fb6200442980c106f6060c057941700e103aea3581ba81a305ac00040c181ca06b40c5806d036102d6a358190815f19ac1828663060e09fc0dd40a986d63c32053c2ed03b902960178315040e08140de8780803f289c302401985a6042a002c051003230e400282170b6a19e400f4005807a18840028e5100e9006e35e86830d8626d41474005800a00f41be81cf0036153411b824503ae293c123830f00a6216c13e82388037001435e803d06fa006c0da81db0d0644ec36181bb061e014a00dc00500361a0c12282570143043c0c1405385da1eb43be80a08037263c36e80050d7a00f41be86c30efa006c08b82af043205ec86083851b5e029200dc98f000a1af442087db22a630e4028801906fa006ca1d8159030604fc029401b8036101c71185050b72161c72a408181020c42052c20b070e0862051c0b903be0594a2340a18a62430204ac15d02620c4427e82f7108d023e30f837d02360e141b8836f02b205ac1358280807b0144046819a800b05ac00240198032) (ReplayFast.packedGroup 6 0x2e4165806913ce012404a409f8536135c02840698172424c389811b013e028c84a8a850e26046c0518d33261620c439481c30ad2045412980c901ce01a204fc11b1d9102561bb836720ed01be595930b09be12c409a404d809a0d1c1c490ae803f014409c801f012a02d4028807900de056c27d84f702ae058c00f81610182055c88c809f00e9058e9dd807c82af0d340ab41618662175a0adc0510272007c04a80b500de056c0afd2c708420f7403a415b869a13ec0ab401f8086007a0abc36b2139007e059801e812b0234108805100f60b2c028807b0d8a01fc0308b99003602a419d80951406419a031c157008d000e001806282b3000c40e414d80060aa2075c00301d500ae001814c800b00ac0024157800615ba0a7c00310e1052e0018c168293000c0d040ff800603fa077c00301dd03f600180fc828b000c152413f86c6001209cc00306c104ce0018f1c825f000c251412d800649ea094c0031e3104964b680048247000c793412180062d3a08fc0031de904760018496822b071c002411380061cb2088c00312e1043e00188e08207000c10e41018006226a07ac003103103c6001883281db000ca3840e7800616b2072c00306490386001938a81bb000c86240db8e6a001206cc00311e50356ad880048197556400240c5aa2a001205fd12f000902e60fa8004816b1abc00240b38dae0012057c6a9000902b634e800481571a6c00240a980062db2053c0031a4902960018d428147000c18040a1800607ba04ec003149502660018c5e812b000c17d409180062daa045c00316dd021e35880048103000c6a7407b8d5a001203cc00306b101c6001839e80df01c4054806f1e02000c78c92b680df01bc038c34d1e1501be706864f1e2501b600180e680a7000c02940598006090a000c001062212ec01b4051800a01440fa805900dd0146002852700da04fc028806f86d64202036c0050a4e01b409f813880db13ec1a6907a80b34b1c8474055819a02f406784b500f10026001815d00b213f4028800903de206402a4059800a000c29381ef1032016409c822b059e4464960838c80b300140018527103207bc028805581620e5a028d2c300a100e6002812902ba01b427d802f0706049c02a801300de1b1435386ad1c4e000c362815d058a016401c899d018a4fd4ab3886080df00bc3ac801a80db0014001823d02ba0154093806d005e0e0c094806f19c605ac188406f800a000c36280130066016434d869d06c203843ef83371e32128c884842501ea170454a40598d8a0574162805880db306c0374059a7da00e6001885f0572046c0358000802700bc0098039010a2ac201cc00300262cec5cf8b5316e600bc5d882110aa6047428a81230072199c3c7831c80272f0430a86a3173e2d4c341802f1762004c5c9894b0a2a0842009c003000a2e7c5a98683005e2ec45b9801306520d246a88ab0808b000c11680ad02020bec7f740438a4e0012010c0b1003d0056001815d02d6096c188811b013a12ec3fb80588017002c6158e168017002c00a8085139e2f1c43940158106008470e400b80062c646a58003002a20640218045001601945d8400b80860d2400540398ffe3172005c553023a15d437486eb13ba1fec3fe87f9058606bc3a287890e660ba4a0c830b06420c741848bf902ae036401c838f050619ac336879b0f321e748da875b037e1cec38480b328be08941aa800b07b605842268c9e808b2a342a983490aea200c3d694b70421010e0218a7b06522a32021c33b0086378200ac015011a2d4a00ac045002a08bc00240458006042c02280e7168a0b0417784e90dd5011608583290aa60d2406d402f84c6001200ec68f0d22088a00ac083011a2d32001c005003a01c405880050006005403d86ab06ae01c40228141028600bc06580cd049a4adc4454045800a000c038801500f61aac1ab84f500da09b402291251a8e043ca36888a808b00140018071002a01ec355835709f601b4136803f042900860108004807f13d401f92b72586030c067808128da095201fc00501e2019406f82d111ee0a7c01f4003800a000c00ec37f0db211f4136801a8007000c9188005002a01c427a807b0d56000c05f918106ae032c129808100da02e479f8937010e020c0224003800a01c4136957505ba001400a807100f655d417a835705fe0de40a186ab09f613d4036826d000646fc1d68215059a0074200840708fe2af2001c00500e201ecaba82f506ae0bfc036826d0db207ac002807b06ae00540a180710d5613ec27a806d04da24dc1088215224a326c0018087a7da09e2040ca27223608ca03dc07101620014038942f2302016a03ccd55071901c600280151fae01b403886730ce21a6c35580790a06242441582510b6e267415a407186f200147eb808b00f60204002807b002a09b40369125021e47fc038407b800a01b41368fd7111e024416486d9012a18a42f084df0abe08b405d8645010e177403d4095800a09b426b4091800a3f5c13680cf096612dc04385dd09ae001436c86290bc2494c116807a810f0014129946d0cee5452040c36d069a3d847e0814b042209841338269205a400c8c1905a80fb4b0403ac36d00e901ee49b82b480eb0d34852407180e20d4c1c490a080e342941c590aa80db00141c0888f000a09b4036862b0109))) (q (ReplayFast.packedGroup 6 0x4015876d002608b4081800b004b00ac1a0900e801702cc015886f0e26484c00581d3007d004e000802b0eda02cc00484fd0026046c389910f2586028c027801f80e20e5a009c0b3000200ac4ba8009162613f4002876d058a004c0948121137a0132009c1170d8a1b1c059802b07360aec89884930046007c6178013007d002605980010d8a4b8401589750eda1b1c002867709de13e40a380f9186217640f98107186a22d470a8034800301fc00480b3000201b453a8da31bce32246ec8cdf1732154435c868303a21c6a004c0b30d8a00ac61b84d7004a30bc16581f3020e34a471940018166000454980df129e29ac54386830aa200f2000c33b016600ac0008dc31c2e0204653804513be13340e8868305ca017401c8008800302cc35c8001014a026405386831295000605980011696042c63e82ef0aa20ea2000c6b901661a0c0008bab021236dc177830f00622c040168110806336dc57f802d811e384a000c6830d7202cc0e888d5171a0c3c17783a90a962bfc0ae816b0002019a012c0b30d8a00ac61b84d70596009481794451dc638ca002c0af000900ae03d8004805302c4165402781620b2c008c011005e02140504011800a00bc050838301da052c055807901ba0044029947f0c8a0ccc39885da8023001401780a101da01e418780e102d600440a5864500520e0c0a480ab068a009a014c19501de0382013c36b20c6193c859402386da0dac855401d805e028200dc34106da419a009c0b70ca200b2008c0ed0371003e03c8004801701740ae806f022e007a003c36d02ad00160038125000a001c056800f001619dc01180cd165600ca007c01d0017002c00780a1000e02b4034850f011a004c08782bd058a1ae47ca836d0036040c5e586411cfa3542005c00b0b3e0014008802a800b003c0058027005208ec00380050d8a02840348ee709f601c407c82ce8053135c028808d0535009e00380050d8a0182008c0cd001e2cac164805a801f009c003800b006200440078b2b000a1b1c08e400f800e02b40288029019a04ec0e18033001e178c0c2810c8067001c0568343068a016a014c0290056173c02d402b800e02b40114029800e02b401940118016009c018801100d203fc015401180d200a400380ad069e0d2c125800505f21b1488c807301921274008913f025a011a018ce2f000e009c0568031001e07941a540318062002a019c00f004500c62ea805a805704bc03b40278016001c01384d700821b14080802b049200c433b803300e60312019ce2f004d00c60039567023d00ae005802700821b1c00380332b0d009e003800b000a016c36380f7004e00ac0199585018200c2019c1c1023900ae19f85d6804f001c00281010d8e016c00580ad00d219dc33d801d07ce09241a284f71c3603b40a98084803b2cd4003400d80da048c0788b048017002c006805b0846108406781290066093c063400da302016c005c04900d2001c595800b015a143c06981f7000a1b14363830f01aa0d4406b93f500b2009c006400b80d2017c005834900a203fc26b8b2b02324ca4718930b212e3ee400e80f50c6e053a00ec8b9000e02b45e38baf19f64f8c8bf80d70df24dfc330400b801600ac02f863f0172007404e80650121007600e805702b20bbc315809f175a3964196908680af001c05693a1070a23ea015c05f005629cc0328b96805701b40438a7b03a200ac3148e590806015a043c223069218dc0288b2b02324ca4985909680bf017c043835d0421021e04380650151021e00380ad010e21bc08d815d041e0fbc000836928ee10c2043c05f010e3ee40e880651755021e076842300ca42141968b9880bf2a3c0328bb280634adc03a4007800e050c034803100862caa018c007028200c40a180cd22462244079405781c604cc167403f86920272015c03f0015001e05f8007011a027c76380bf0056023403f8baa809f0e0c316809b012d00fe26b8094805702341a4805100d2084405f813300533b9c1a68fb0800f00fc05f802b09ae01440148151000d00ae05f802b009e020c5d6402b817e013c1a48051029a046412980bf024200fc04182b5073233ec0158f48809f00fc0a88056805300a404f8349047e36e201fc03f00d202fc050804f017602f4129842300be13ec07182cf02420cdc087405f807e013c05d8253017e028407d404f807e02fc050804f1dce032407490c90e5e48548d882511a4608346128046809f01a4050822b09f6021c21080e3059e048426f84b7009e043a01fc069017e028401f805f01fa032c773822b09f621140738f53025214cc087808b059d032e034805f0156032408a822d058a18b433b84f501f2032c28580e2822b267410840fd814202f407380fb9dce03a602b821081cf01a4050822b09f6211489180e3059e0484299810e807f02fc05080871dce00fc108408780d2242427d824d0176033c16484df01c500fe05f80a11dce032476388610156021c36286c7007e048407d8047845a011c07e8fe6807f02ac04386c5017e028477380c91d8e00fc07c80e8807f02ac04386c70d8a218405f806909ea00fc16a813c8193135c0d28050817302e400540bf808601a2045d0f506a60142015c02b166e0bb404540b98c6e0972027c04f029d02561a4805080d302fc034404f800e013c2e4904a80d3) (q (ReplayFast.packedGroup 5 0x1600180ab00360004281800b000a4b0c003801700120db40388fc88017002c001801b02aa003a005c007000a000c05580170012007a003c011000300140008003015602d400b8009003613ec005953b00d656dc0068007059e004c00a803b261600941c640158002000c05580b509f6003400380171655004e0028001000602ac05a800b09f6003400380cd00760152006c00b000a08ac88c912325820e34066803a8017000400180ab016a001400682c909f6004c3649445002e0024005400d8006000405580b509f6004c364837b000a005c05e962710d20032009c001000602ac00b801b00260c5c9f490dd09ae0032009c001000602ac05a8005121213ec00b8009244204ac02580130592001c16784d70232157c2f0814504f2024a009c0050002000c05580b509f64884a2a822b0012033400690f5096e0be400980d8801b00040018005015602d411584fb00fa001a002c00906fa00340ce8127000900360b38005800a0c3c00740058002000c05580b506fa005c06e8009003604dc27d8e2119c1000e017800313ce057a001c003000a0004020800d0012004427d801d059d004600d80b10a05003600d8001004213f2001c003071a234c098816f00220024000800d002a006401182cf244201ac012c4d70bc2084c0a283650abe024a011c48509ad006600d8503003204fa00ac003071a234c011400d80060e3446980110012015401240038022002400184bf00aa130c1cb800d01ea053c196863706da42b2001c01b002a009c188856311a6112c008800916560e5c07a8003029e044c310959e802b0054013c16d0ac500961cb801d8106053a00ac0010022006c188811b006e2a2c2f088d0802300044c780150109002600d8001002200741be8025008603b40208423000e13ec00480d102d60392004c01d00020094021804100220022012c01b004e13f200dc0010ce619ec06d80170036004405082c70082001a00dc0010ce602d427b8017004a006c04480190026003a012c15d0ce6005c437800101b6010403a401b800219cc06d815d002e21bc03a40199882135a009c0ad002e02c4005c071059d002643780ed0846008a002c86f0045000600780b30056000400881330595000600980010d8a00ac3b680b30016001427e80f902ba0024167886f045a018c0124005802602cc00086c525c200ac4ba876d000a101427c8661058a19f40148cb90e620414018802d023621bc38991dd0146006407582ef003500c605986c5256e30bc03985d7025224dc075402d805602c40264029805600a2009c0b300021b14970802b12ea141427f81890cee00a40028c3c8017) (ReplayFast.packedGroup 0 0x1000602ac00d850300164adc1ee80c3000a394c2038d350bad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36316 : (runProg 6 (evenMask 217) (s36316,get4 s36316 0) p36316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7530 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1746 106),(R (R Z5254 u100 100) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z5826,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7749 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z4878 u76 76),Z1082,Z1082⟩,⟨Z1949,(R Z5371 u90 90),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6931,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5008 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5497,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3355,Z7123,Z3355,Z3355⟩⟩,⟨⟨Z667,Z4547,Z667,Z667⟩,⟨(R u126 Z1542 126),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2490,(R (R Z5686 u100 100) u127 127),Z2490,Z2490⟩,⟨Z3547,(R Z7322 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7590 u28 28),(R u65 Z24 65)⟩,⟨Z882,(R Z4778 u76 76),Z882,Z882⟩,⟨(R (R Z1815 u100 100) u107 107),Z5285,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z5849 u117 117) u127 127),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z296,Z4079,(R Z7800 u47 47),Z296⟩,⟨Z1112,(R Z4906 u84 84),Z1112,Z1112⟩,⟨(R Z1976 u110 110),(R (R Z5402 u90 90) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6979 u47 47),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z457,Z4327,Z457,Z457⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5053 u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2261,Z5600,Z2261,Z2261⟩,⟨Z3415,(R Z7192 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),Z4624,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5165 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5718 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7416,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7668,(R u1 Z40 1)⟩,⟨(R Z938 u3 3),(R (R Z4809 u76 76) u117 117),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1833 4),(R Z5306 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6411 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4140 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z4935,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z5445 u100 100) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),Z7022,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4434 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1379,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1379,Z1379⟩,⟨Z2339,(R Z5631 u127 127),Z2339,Z2339⟩,⟨Z3447,Z7222,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1651,Z1651⟩,⟨(R u52 Z2619 52),(R Z5739 u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3647,Z7463,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3967,Z7714,(R u4 Z156 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1920 u117 117),(R (R Z5348 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4188 u84 84) u127 127),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1172 71),Z4986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5475 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3318,Z7067,Z3318,Z3318⟩⟩,⟨⟨(R Z625 u29 29),(R Z4488 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2451 u127 127),(R Z5658 u100 100),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4707 u127 127),Z794,Z794⟩,⟨(R u65 Z1694 65),Z5220,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R (R Z5801 u107 107) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3719,(R Z7502 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7551,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),Z5261,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2738,(R Z5831 u127 127),Z2738,Z2738⟩⟩,⟨⟨Z268,(R Z4023 u76 76),(R Z7754 u28 28),Z268⟩,⟨Z1095,(R Z4884 u76 76),Z1095,Z1095⟩,⟨Z1954,(R (R Z5384 u90 90) u107 107),Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6940,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5029,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R (R Z5505 u117 117) u127 127),Z2204,Z2204⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R Z4595 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1562,(R Z5140 u84 84),Z1562,Z1562⟩,⟨Z2500,(R Z5691 u100 100),Z2500,Z2500⟩,⟨Z3564,Z7338,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R (R Z7594 u28 28) u47 47),(R u65 Z28 65)⟩,⟨Z909,(R (R (R Z4787 u76 76) u90 90) u100 100),Z909,Z909⟩,⟨Z1820,Z5290,Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4099,Z7823,(R u7 Z305 7)⟩,⟨Z1116,(R Z4914 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5410 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3104,Z6991,Z3104,Z3104⟩⟩,⟨⟨(R u106 Z484 106),Z4342,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1363 u28 28),(R Z5060 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5607 u127 127),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3425,Z7198,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R (R Z5171 u84 84) u127 127),Z1633,Z1633⟩,⟨Z2560,(R (R Z5724 u107 107) u127 127),Z2560,Z2560⟩,⟨Z3617,Z7437,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R Z7688 u28 28),(R u1 Z45 1)⟩,⟨Z958,(R Z4830 u76 76),Z958,Z958⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5315 u90 90) u100 100),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6884,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4154 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z4945 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z5449 u100 100),Z2041,Z2041⟩,⟨(R u126 Z3208 126),(R Z7031 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u4 Z548 4),Z4447,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1387,(R (R Z5081 u84 84) u90 90),Z1387,Z1387⟩,⟨(R (R Z2346 u110 110) u125 125),Z5636,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3455,(R Z7238 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨Z1655,(R (R Z5196 u90 90) u100 100),Z1655,Z1655⟩,⟨Z2632,(R Z5748 u117 117),Z2632,Z2632⟩,⟨Z3663,(R Z7480 u47 47),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z3980 u76 76) u84 84),(R Z7727 u47 47),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4852 u76 76),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1924,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4208 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R Z4991 u100 100),Z1193,Z1193⟩,⟨(R u57 Z2102 57),Z5481,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7074,Z3323,Z3323⟩⟩,⟨⟨Z632,(R Z4495 u100 100),Z632,Z632⟩,⟨(R u93 Z1485 93),(R Z5119 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,(R (R Z5672 u100 100) u107 107),Z2469,Z2469⟩,⟨Z3517,(R Z7275 u47 47),Z3517,Z3517⟩⟩,⟨⟨Z804,(R Z4731 u127 127),Z804,Z804⟩,⟨(R u65 Z1701 65),Z5239,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R (R Z5807 u107 107) u117 117),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3729,Z7513,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R Z7565 u47 47),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4766 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5267 u127 127),Z1782,Z1782⟩,⟨Z2744,Z5838,Z2744,Z2744⟩⟩,⟨⟨Z288,(R Z4042 u76 76),(R Z7762 u28 28),Z288⟩,⟨(R Z1101 u30 30),(R (R Z4890 u76 76) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1962,(R Z5390 u90 90),Z1962,Z1962⟩,⟨(R u57 Z3030 57),Z6953,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5036,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z5590 u100 100),Z2247,Z2247⟩,⟨Z3380,(R Z7155 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z680,(R (R Z4607 u107 107) u117 117),Z680,Z680⟩,⟨(R u93 Z1580 93),(R Z5146 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2504 u110 110),(R (R Z5697 u100 100) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3570,(R Z7392 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7614,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1824 52),(R Z5294 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,(R (R Z5871 u117 117) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4119 u127 127),Z7829,(R u7 Z316 7)⟩,⟨Z1123,(R (R Z4920 u84 84) u127 127),Z1123,Z1123⟩,⟨(R u71 Z2007 71),(R (R Z5417 u90 90) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6996 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z500,(R Z4355 u117 117),Z500,Z500⟩,⟨Z1369,(R Z5065 u84 84),Z1369,Z1369⟩,⟨(R Z2316 u47 47),(R (R Z5621 u107 107) u117 117),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3433,Z7203,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),Z4642,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R (R Z5177 u84 84) u127 127),Z1640,Z1640⟩,⟨Z2605,(R Z5728 u117 117),Z2605,Z2605⟩,⟨Z3621,(R Z7445 u28 28),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7693 u28 28),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z4834 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,(R Z5321 u90 90),Z1888,Z1888⟩,⟨(R u56 Z2888 56),Z6888,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4170 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z4958,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z5456,Z2052,Z2052⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7043 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z559,Z4463,Z559,Z559⟩,⟨Z1391,(R (R Z5086 u84 84) u90 90),Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R Z5643 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,Z7247,Z3470,Z3470⟩⟩,⟨⟨Z777,Z4675,Z777,Z777⟩,⟨Z1659,(R Z5206 u90 90),Z1659,Z1659⟩,⟨Z2656,(R Z5790 u107 107),Z2656,Z2656⟩,⟨Z3675,Z7490,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z194,(R Z3990 u76 76),(R Z7735 u28 28),Z194⟩,⟨(R Z1049 u29 29),(R (R Z4868 u76 76) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1929,(R (R Z5358 u90 90) u100 100),Z1929,Z1929⟩,⟨(R u121 Z2955 121),(R Z6907 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1202 56),(R Z4996 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2126 121),Z5486,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7079 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z647,(R (R Z4510 u100 100) u127 127),Z647,Z647⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5125 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3524,(R Z7284 u47 47),Z3524,Z3524⟩⟩,⟨⟨Z808,(R (R Z4739 u76 76) u100 100),Z808,Z808⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨(R u56 (R u52 Z2677 52) 56),(R (R Z5816 u107 107) u127 127),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3738,(R Z7519 u47 47),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7583,(R u65 Z20 65)⟩,⟨Z871,(R (R Z4772 u76 76) u100 100),Z871,Z871⟩,⟨(R Z1790 u3 3),(R Z5280 u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u62 Z2780 62),(R Z5843 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R Z4051 u84 84),Z7777,Z292⟩,⟨Z1105,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R (R Z5396 u90 90) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3034 57),Z6964,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z443,(R (R Z4311 u90 90) u127 127),Z443,Z443⟩,⟨Z1296,(R Z5041 u127 127),Z1296,Z1296⟩,⟨Z2251,(R (R Z5594 u100 100) u117 117),Z2251,Z2251⟩,⟨Z3386,Z7181,Z3386,Z3386⟩⟩,⟨⟨Z695,(R (R Z4619 u107 107) u127 127),Z695,Z695⟩,⟨(R u93 Z1591 93),(R (R Z5159 u84 84) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2518 57),(R (R Z5703 u100 100) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z7407,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,Z7636,(R u4 (R u1 Z36 1) 4)⟩,⟨Z919,(R (R (R Z4798 u76 76) u90 90) u127 127),Z919,Z919⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5301,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u56 Z2832 56),Z6083,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4128 u84 84) u90 90),(R Z7843 u47 47),(R u71 Z320 71)⟩,⟨Z1127,Z4929,Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7009,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4366 u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨(R Z2321 u47 47),Z5626,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3441,(R Z7212 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4647 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R (R Z5182 u84 84) u127 127),Z1644,Z1644⟩,⟨(R Z2611 u122 122),Z5733,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,(R (R Z7450 u28 28) u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z4841 u76 76) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1898,(R (R Z5340 u90 90) u100 100),Z1898,Z1898⟩,⟨(R u57 Z2935 57),Z6892,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z4982 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),Z5462,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3303 126),(R Z7050 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R (R Z4478 u100 100) u107 107),Z599,Z599⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5094 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2431,(R (R Z5654 u100 100) u107 107),Z2431,Z2431⟩,⟨Z3489,(R Z7253 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z782,(R Z4695 u117 117),Z782,Z782⟩,⟨(R u1 Z1678 1),Z5214,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u116 116),(R Z5796 u107 107),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,Z7497,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4003 u76 76) u100 100),(R Z7742 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z4874 u76 76) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1945,(R Z5365 u90 90),Z1945,Z1945⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R (R Z5001 u100 100) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2171 106),(R Z5490 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3341,Z7088,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4524,Z657,Z657⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5130 u84 84) u100 100),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2486,(R Z5681 u100 100),Z2486,Z2486⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4746 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5250 u100 100),Z1735,Z1735⟩,⟨(R u52 Z2681 52),Z5821,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3758,(R Z7525 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7541,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4755 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1755 106),(R Z5256 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 Z2686 52),(R Z5827 u127 127),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z247,(R Z4018 u76 76),(R Z7750 u28 28),Z247⟩,⟨Z1088,(R (R Z4879 u76 76) u117 117),Z1088,Z1088⟩,⟨Z1950,(R (R Z5372 u90 90) u127 127),Z1950,Z1950⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6934,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4268 u90 90) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5010,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5498 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3357,Z7127,Z3357,Z3357⟩⟩,⟨⟨Z670,(R Z4551 u127 127),Z670,Z670⟩,⟨(R u126 Z1546 126),(R (R Z5136 u84 84) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,(R Z5687 u100 100),Z2497,Z2497⟩,⟨Z3548,Z7335,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨Z883,(R (R Z4780 u76 76) u117 117),Z883,Z883⟩,⟨(R (R Z1816 u100 100) u107 107),Z5286,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2789 62),(R Z5852 u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z297,(R Z4087 u107 107),Z7808,Z297⟩,⟨Z1113,(R Z4908 u84 84),Z1113,Z1113⟩,⟨Z1977,(R (R Z5404 u90 90) u117 117),Z1977,Z1977⟩,⟨Z3071,Z6985,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u42 42),(R Z4334 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1341,(R Z5056 u127 127),Z1341,Z1341⟩,⟨Z2262,Z5601,Z2262,Z2262⟩,⟨Z3420,Z7194,Z3420,Z3420⟩⟩,⟨⟨(R Z704 u110 110),Z4626,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5166 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5719 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7418,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7669,(R u1 Z41 1)⟩,⟨(R Z940 u3 3),(R (R Z4812 u76 76) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5308 u117 117),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6559 u28 28) u47 47),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4142 u84 84) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z4937 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5446 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7024 u47 47),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4435 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1381,(R (R Z5077 u84 84) u90 90),Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z5632,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3451,(R Z7224 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R (R Z5192 u84 84) u127 127),Z1652,Z1652⟩,⟨(R u52 Z2620 52),(R Z5742 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3649,Z7469,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3974 u76 76),(R Z7715 u47 47),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),(R (R Z4847 u76 76) u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1921 u117 117),(R Z5350 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z4987 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R (R Z5477 u107 107) u117 117),Z2083,Z2083⟩,⟨Z3319,Z7069,Z3319,Z3319⟩⟩,⟨⟨Z626,(R Z4490 u100 100),Z626,Z626⟩,⟨(R u93 Z1476 93),(R Z5100 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5659 u100 100) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩,⟨⟨Z798,(R Z4715 u117 117),Z798,Z798⟩,⟨(R u65 Z1695 65),(R Z5221 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R (R Z5803 u107 107) u117 117),Z2665,Z2665⟩,⟨Z3722,Z7505,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z7557,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4761 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,Z5262,Z1767,Z1767⟩,⟨Z2740,(R Z5833 u117 117),Z2740,Z2740⟩⟩,⟨⟨Z269,(R Z4026 u76 76),(R Z7755 u28 28),Z269⟩,⟨(R Z1097 u30 30),(R (R Z4885 u76 76) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1956,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1956,Z1956⟩,⟨(R u57 Z3021 57),Z6948,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4294 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u47 47),(R Z5508 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R Z4599 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1563,(R Z5141 u84 84),Z1563,Z1563⟩,⟨(R Z2501 u110 110),(R (R Z5692 u100 100) u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3566,Z7339,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4788 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),(R Z5291 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2816 126),(R Z5862 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4103,(R Z7824 u47 47),(R u7 Z306 7)⟩,⟨Z1118,(R Z4915 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,(R Z6993 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4343,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5061 u84 84) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z5617 u107 107),Z2295,Z2295⟩,⟨Z3427,(R Z7199 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,(R Z5172 u84 84),Z1634,Z1634⟩,⟨(R u52 Z2576 52),Z5725,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3618,Z7439,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7690 u28 28),(R u65 Z66 65)⟩,⟨Z961,(R Z4831 u76 76),Z961,Z961⟩,⟨Z1871,(R (R Z5318 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6885,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4159 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z4946 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),(R (R Z5450 u100 100) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7035 u47 47),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u4 Z551 4),Z4451,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1388,(R (R Z5082 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u62 Z2351 62),(R Z5637 u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩,⟨⟨Z770,Z4667,Z770,Z770⟩,⟨Z1656,(R Z5201 u90 90),Z1656,Z1656⟩,⟨Z2651,(R (R Z5749 u117 117) u127 127),Z2651,Z2651⟩,⟨Z3665,Z7482,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z3982 u76 76),Z7729,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1023,(R Z4853 u76 76),Z1023,Z1023⟩,⟨Z1925,(R (R Z5355 u90 90) u100 100),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6903,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1195 56),(R (R Z4993 u100 100) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5482,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3325,Z7075,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4499 u100 100) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1487 93),(R Z5120 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2472,(R (R Z5673 u100 100) u107 107),Z2472,Z2472⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩,⟨⟨(R Z805 u76 76),(R Z4732 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),Z5240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z5810 u107 107) u127 127),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u3 3),(R Z5277 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2772,(R Z5839 u117 117),Z2772,Z2772⟩⟩,⟨⟨Z289,(R Z4043 u76 76),(R (R Z7763 u28 28) u47 47),Z289⟩,⟨(R Z1102 u30 30),(R (R Z4893 u76 76) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1963,(R Z5391 u90 90),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z6955,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4307 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5037,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z5591 u100 100),Z2248,Z2248⟩,⟨Z3382,Z7166,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4614 u107 107),Z683,Z683⟩,⟨(R u93 Z1581 93),(R (R Z5147 u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2506 u110 110),(R (R Z5698 u100 100) u117 117),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7615 u47 47),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z4794 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1825 4),Z5296,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2826 56),Z6039,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4123 u84 84),(R Z7831 u47 47),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1124,(R Z4921 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R Z5431 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3120 u122 122),(R Z6997 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z503,Z4362,Z503,Z503⟩,⟨Z1372,(R Z5066 u84 84),Z1372,Z1372⟩,⟨(R Z2318 u47 47),(R Z5623 u107 107),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3434,Z7204,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R Z5178 u84 84),Z1641,Z1641⟩,⟨(R (R Z2607 u116 116) u122 122),Z5730,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3632,(R Z7446 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R (R Z7694 u28 28) u47 47),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R (R Z4837 u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R (R Z5323 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6889,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z334,(R Z4171 u84 84),Z334,Z334⟩,⟨(R u71 Z1158 71),Z4959,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5457,Z2058,Z2058⟩,⟨(R (R Z3235 u47 47) u64 64),Z7046,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4466 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1392,Z1392⟩,⟨(R u62 Z2364 62),(R Z5648 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z778,(R Z4679 u117 117),Z778,Z778⟩,⟨(R u1 Z1663 1),(R (R Z5207 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,(R (R Z5792 u107 107) u117 117),Z2657,Z2657⟩,⟨Z3677,(R Z7491 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3998 u76 76),(R Z7737 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z4869 u76 76) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1931,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4235,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1203,(R Z4997 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5487 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z7081,Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4519 u107 107),Z652,Z652⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5126 u84 84) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5678 u100 100) u107 107),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3527,(R Z7287 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4742 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1715,(R Z5246 u127 127),Z1715,Z1715⟩,⟨(R u56 (R u52 Z2678 52) 56),Z5817,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3739,Z7521,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7584,(R u65 Z21 65)⟩,⟨Z875,(R (R Z4775 u76 76) u107 107),Z875,Z875⟩,⟨(R Z1791 u3 3),(R (R Z5281 u107 107) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u62 Z2781 62),Z5845,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R Z4052 u84 84),Z7778,Z293⟩,⟨Z1106,(R (R Z4903 u76 76) u127 127),Z1106,Z1106⟩,⟨(R Z1972 u110 110),(R Z5397 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3046 121),Z6975,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z446,Z4318,Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5043 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2252,(R Z5596 u100 100),Z2252,Z2252⟩,⟨Z3388,Z7184,Z3388,Z3388⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4620 u107 107) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1604 u127 127),(R (R Z5160 u84 84) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2524 57),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,(R Z7408 u47 47),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3864,Z7639,(R u4 (R u1 Z37 1) 4)⟩,⟨Z921,(R (R Z4801 u76 76) u100 100),Z921,Z921⟩,⟨Z1829,(R Z5302 u127 127),Z1829,Z1829⟩,⟨(R u56 Z2833 56),Z6247,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4130 u84 84),(R Z7847 u47 47),(R u71 Z321 71)⟩,⟨Z1128,Z4930,Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z5439 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7017,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z531,(R Z4422 u100 100),Z531,Z531⟩,⟨Z1376,(R (R Z5072 u84 84) u127 127),Z1376,Z1376⟩,⟨Z2332,Z5627,Z2332,Z2332⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R Z4648 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R Z5185 u84 84),Z1646,Z1646⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5734 u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3642,(R Z7452 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,Z7707,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z974 52),(R (R Z4842 u76 76) u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1899,(R Z5344 u90 90),Z1899,Z1899⟩,⟨(R u57 Z2936 57),Z6893,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4183 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z4983,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5463 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z7053,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4480 u100 100) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5095 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5655 u100 100),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3491,(R (R Z7254 u28 28) u47 47),Z3491,Z3491⟩⟩,⟨⟨Z783,Z4702,Z783,Z783⟩,⟨Z1680,Z5215,Z1680,Z1680⟩,⟨(R Z2661 u116 116),(R Z5797 u107 107),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,(R Z7498 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4004 u76 76) u100 100),(R Z7743 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1076,Z1076⟩,⟨Z1946,(R Z5366 u90 90),Z1946,Z1946⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4251 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5004,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),Z5492,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩,⟨⟨Z661,Z4527,Z661,Z661⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5131 u84 84) u100 100),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2487,(R Z5682 u100 100),Z2487,Z2487⟩,⟨Z3533,(R Z7297 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4747 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u42 42),(R Z5251 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2682 52),(R Z5822 u127 127),(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3759,(R Z7526 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7547,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1756 106),(R (R Z5257 u100 100) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2731,(R Z5828 u117 117),Z2731,Z2731⟩⟩,⟨⟨Z263,(R Z4019 u76 76),(R (R Z7751 u28 28) u47 47),Z263⟩,⟨Z1089,(R (R Z4882 u76 76) u127 127),Z1089,Z1089⟩,⟨Z1951,(R (R Z5382 u90 90) u107 107),Z1951,Z1951⟩,⟨Z3018,(R Z6936 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4278 u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5022 u107 107),Z1235,Z1235⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5502 u127 127),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3359,(R Z7133 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),(R Z4591 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1553,Z1553⟩,⟨Z2498,(R Z5688 u100 100),Z2498,Z2498⟩,⟨Z3559,Z7336,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R Z7592 u28 28),(R u65 Z26 65)⟩,⟨Z887,(R Z4782 u76 76),Z887,Z887⟩,⟨(R Z1817 u107 107),Z5287,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),Z5855,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z298,Z4091,(R Z7809 u47 47),Z298⟩,⟨Z1114,(R (R Z4909 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5406 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6986,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4338,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1353,(R (R Z5057 u84 84) u90 90),Z1353,Z1353⟩,⟨(R Z2264 u42 42),Z5602,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3422,Z7195,Z3422,Z3422⟩⟩,⟨⟨Z705,Z4627,Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5168 u84 84) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z5721 u107 107) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7420 u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7677,(R u1 Z42 1)⟩,⟨(R Z942 u3 3),(R (R Z4826 u76 76) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1836 4),(R (R Z5309 u117 117) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6677 u47 47),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4144 u84 84) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z4940 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,(R Z5447 u100 100),Z2024,Z2024⟩,⟨(R u126 Z3201 126),Z7026,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4439,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z5633,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R Z4658 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R Z5193 u90 90),Z1653,Z1653⟩,⟨(R u52 Z2623 52),(R Z5743 u117 117),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3651,Z7470,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z3978 u76 76) u84 84),Z7717,(R u4 Z161 4)⟩,⟨(R u52 Z983 52),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1922 u117 117),(R (R Z5351 u90 90) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2942 57),(R Z6898 u47 47),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z4989,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5479 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z628 93),(R Z4492 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1481 93),(R (R Z5115 u84 84) u100 100),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5661 u100 100),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R Z4719 u117 117) u127 127),Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z5235 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z5805 u107 107),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3724,Z7508,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R Z7558 u47 47),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4762 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5264 u117 117),Z1773,Z1773⟩,⟨Z2741,(R (R Z5834 u117 117) u127 127),Z2741,Z2741⟩⟩,⟨⟨Z270,(R Z4030 u76 76),(R Z7759 u28 28),Z270⟩,⟨(R Z1098 u30 30),(R (R Z4888 u76 76) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,(R (R Z5388 u90 90) u107 107),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6949 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4295 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1256 u29 29),(R Z5032 u117 117),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2212 u47 47),(R Z5587 u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3376,Z7153,Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R Z4602 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1574 u29 29),(R Z5142 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2502 u110 110),(R (R Z5694 u100 100) u117 117),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3568,(R Z7358 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,Z7607,(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1822 4),Z5292,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u126 Z2818 126),(R Z5864 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4107 u117 117),Z7826,(R u7 Z314 7)⟩,⟨Z1119,(R Z4916 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3116,(R Z6994 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z493,Z4351,Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5062 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R Z5618 u107 107),Z2304,Z2304⟩,⟨Z3428,Z7201,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4634 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z5173 u84 84),Z1637,Z1637⟩,⟨Z2585,Z5726,Z2585,Z2585⟩,⟨Z3619,Z7440,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R Z7691 u28 28),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z4832 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z5319 u90 90),Z1873,Z1873⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6886,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4162 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z4950 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),(R Z5452 u100 100),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7038,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4455 u117 117),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R (R Z5083 u84 84) u90 90),Z1389,Z1389⟩,⟨(R u62 Z2356 62),(R Z5639 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,Z7244,Z3458,Z3458⟩⟩,⟨⟨Z771,(R Z4671 u127 127),Z771,Z771⟩,⟨Z1657,(R Z5202 u90 90),Z1657,Z1657⟩,⟨Z2652,(R Z5752 u127 127),Z2652,Z2652⟩,⟨Z3670,(R Z7483 u47 47),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z3983 u76 76),(R Z7731 u47 47),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1044 u29 29),(R (R Z4855 u76 76) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1926,(R (R Z5356 u90 90) u100 100),Z1926,Z1926⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),(R Z4994 u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5483,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z641 93),(R Z4506 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),(R Z5121 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z5674 u100 100) u107 107),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3521,Z7279,Z3521,Z3521⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4733 u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),Z5241,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R (R Z5812 u107 107) u117 117),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3735,Z7516,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3808,(R Z7578 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z859,(R (R Z4768 u76 76) u90 90),Z859,Z859⟩,⟨(R Z1788 u3 3),(R Z5278 u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5841,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z290,(R (R Z4046 u76 76) u127 127),(R Z7765 u28 28),Z290⟩,⟨Z1103,(R (R Z4897 u76 76) u127 127),Z1103,Z1103⟩,⟨Z1966,(R (R Z5393 u90 90) u117 117),Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z6960,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R Z4308 u90 90),Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5038 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2249,(R Z5592 u100 100),Z2249,Z2249⟩,⟨Z3384,(R Z7167 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z689,(R Z4615 u107 107),Z689,Z689⟩,⟨(R u93 Z1582 93),(R (R Z5157 u84 84) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,(R Z5700 u100 100),Z2507,Z2507⟩,⟨Z3575,(R Z7401 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7627 u47 47),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1826 52),(R Z5297 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 Z2827 56),Z6057,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4124 u84 84),(R Z7834 u47 47),(R u71 Z318 71)⟩,⟨Z1125,Z4924,Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5435,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7002,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z514 u3 3),Z4363,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1373,(R Z5067 u84 84),Z1373,Z1373⟩,⟨(R Z2319 u47 47),(R (R Z5624 u107 107) u127 127),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3437,(R Z7205 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R (R Z5179 u84 84) u117 117),Z1642,Z1642⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5731 u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3633,(R Z7448 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨Z969,(R (R Z4838 u76 76) u100 100),Z969,Z969⟩,⟨Z1894,(R Z5325 u90 90),Z1894,Z1894⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6890,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4172 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1161 71),Z4964,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5458,Z2071,Z2071⟩,⟨(R Z3237 u47 47),Z7048,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4467 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,(R (R Z5090 u84 84) u100 100),Z1393,Z1393⟩,⟨(R u62 Z2368 62),(R (R Z5649 u117 117) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z779,Z4687,Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z5210 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z5794 u107 107),Z2658,Z2658⟩,⟨Z3689,Z7494,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3999 u76 76),(R (R Z7738 u28 28) u47 47),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z4870 u76 76) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1937,(R (R Z5361 u90 90) u100 100),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4239 u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1210,(R (R Z4998 u100 100) u117 117),Z1210,Z1210⟩,⟨(R u106 Z2164 106),Z5488,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4522,Z653,Z653⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5127 u84 84) u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2480 u64 64),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,Z7289,Z3528,Z3528⟩⟩,⟨⟨(R Z810 u76 76),(R Z4743 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1724,(R Z5247 u100 100),Z1724,Z1724⟩,⟨(R u56 (R u52 Z2679 52) 56),Z5818,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3741,(R Z7522 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z877,(R Z4776 u76 76),Z877,Z877⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5283 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5846 u127 127),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z294,Z4055,Z7798,Z294⟩,⟨Z1108,(R Z4904 u84 84),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R (R Z5399 u90 90) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,(R Z4322 u100 100),Z452,Z452⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5047 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R (R Z5597 u100 100) u127 127),Z2259,Z2259⟩,⟨Z3390,Z7188,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u110 110),Z4622,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1606,(R (R Z5163 u84 84) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R Z5707 u100 100) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z7412,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R Z7646 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,(R Z4805 u76 76),Z924,Z924⟩,⟨(R u52 Z1830 52),(R Z5303 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2836,(R Z6337 u47 47),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R Z4131 u84 84),(R Z7850 u47 47),(R u71 Z322 71)⟩,⟨Z1129,Z4931,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5441,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7018,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4424 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,(R (R Z5073 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2334,(R Z5628 u117 117),Z2334,Z2334⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R (R Z5186 u84 84) u127 127),Z1649,Z1649⟩,⟨Z2613,Z5736,Z2613,Z2613⟩,⟨Z3644,Z7454,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),Z7708,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z976 4),(R (R Z4843 u76 76) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1902,(R Z5345 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2938 57),Z6894,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4184 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1169 71),Z4984,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R Z5473 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7056,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R Z4483 u100 100),Z621,Z621⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5096 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2449 u107 107),(R Z5656 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,(R Z7256 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z787,Z4703,Z787,Z787⟩,⟨(R u65 Z1689 65),Z5216,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R (R Z5798 u107 107) u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3716,Z7500,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4006 u76 76),(R (R Z7745 u28 28) u47 47),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z4876 u76 76),Z1077,Z1077⟩,⟨Z1947,(R Z5367 u90 90),Z1947,Z1947⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6926,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4254 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5005,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5493 u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z663,Z4535,Z663,Z663⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5132 u84 84) u100 100),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2488,(R (R Z5683 u100 100) u117 117),Z2488,Z2488⟩,⟨Z3534,Z7300,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4750 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u42 42),(R Z5252 u100 100),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z5823,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3760,(R Z7527 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7548,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4757 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),Z5260,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2735,Z5830,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4022 u76 76),(R Z7753 u28 28),Z267⟩,⟨Z1092,(R Z4883 u76 76),Z1092,Z1092⟩,⟨Z1953,(R (R Z5383 u90 90) u107 107),Z1953,Z1953⟩,⟨(R u57 Z3019 57),Z6939,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4283 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5027 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5504 u117 117),Z2198,Z2198⟩,⟨Z3372,(R (R Z7134 u28 28) u47 47),Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4594 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1560,(R (R Z5139 u84 84) u107 107),Z1560,Z1560⟩,⟨Z2499,(R (R Z5689 u100 100) u117 117),Z2499,Z2499⟩,⟨Z3563,Z7337,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R Z7593 u28 28),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4783 u76 76) u127 127),Z897,Z897⟩,⟨Z1819,(R Z5288 u117 117),Z1819,Z1819⟩,⟨(R u62 Z2792 62),(R Z5858 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4095,(R Z7816 u47 47),(R u7 Z304 7)⟩,⟨Z1115,(R Z4913 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3103,Z6988,Z3103,Z3103⟩⟩,⟨⟨(R u106 Z473 106),Z4339,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1358,(R Z5058 u84 84),Z1358,Z1358⟩,⟨(R u106 Z2280 106),Z5606,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3424,Z7197,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4628,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5170 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5723 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7427,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7679 u47 47),(R u1 Z44 1)⟩,⟨(R Z943 u3 3),(R (R Z4829 u76 76) u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5312 u127 127),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6705 u47 47),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4147 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z4944 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5448 u100 100),Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R Z7028 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,Z4443,Z547,Z547⟩,⟨Z1386,(R (R Z5080 u84 84) u90 90),Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5634 u117 117),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3454,Z7233,Z3454,Z3454⟩⟩,⟨⟨Z754,(R Z4659 u117 117),Z754,Z754⟩,⟨Z1654,(R Z5195 u90 90),Z1654,Z1654⟩,⟨Z2625,Z5745,Z2625,Z2625⟩,⟨Z3661,(R Z7471 u47 47),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z3979 u76 76) u84 84),Z7723,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4851 u76 76),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1923 u117 117),(R (R Z5352 u90 90) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2944 57),Z6900,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4206 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z4990 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R (R Z5480 u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3322,(R Z7072 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z631 93),(R Z4494 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),(R (R Z5118 u84 84) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2454,(R (R Z5662 u100 100) u127 127),Z2454,Z2454⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩,⟨⟨Z800,(R Z4730 u127 127),Z800,Z800⟩,⟨(R u65 Z1700 65),(R Z5238 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2669 52),(R (R Z5806 u107 107) u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3725,(R Z7512 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7561 u47 47),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4763 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z5266,Z1779,Z1779⟩,⟨Z2743,(R Z5837 u127 127),Z2743,Z2743⟩⟩,⟨⟨Z287,(R Z4031 u76 76),(R (R Z7760 u28 28) u47 47),Z287⟩,⟨(R Z1100 u30 30),(R Z4889 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1960,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1960,Z1960⟩,⟨(R u57 Z3029 57),Z6952,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4299 u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5034,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2242,(R (R Z5589 u100 100) u107 107),Z2242,Z2242⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨Z679,(R Z4603 u107 107),Z679,Z679⟩,⟨(R Z1579 u29 29),(R Z5143 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2503 u110 110),(R Z5696 u100 100),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3569,Z7378,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7613,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4792 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,Z5293,Z1823,Z1823⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5868 u127 127),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4115,(R Z7827 u47 47),(R u7 Z315 7)⟩,⟨Z1121,(R Z4919 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6995 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z497,(R Z4354 u117 117),Z497,Z497⟩,⟨Z1368,(R (R Z5064 u84 84) u107 107),Z1368,Z1368⟩,⟨Z2313,(R Z5619 u107 107),Z2313,Z2313⟩,⟨Z3430,Z7202,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4635 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R (R Z5174 u84 84) u117 117),Z1638,Z1638⟩,⟨Z2596,Z5727,Z2596,Z2596⟩,⟨Z3620,Z7443,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7692 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4833 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5320 u90 90),Z1879,Z1879⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6887,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4163 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z4954 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R (R Z5453 u100 100) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3233 u64 64),Z7039,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4462,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1390,Z1390⟩,⟨(R u62 Z2358 62),(R Z5642 u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,(R Z7245 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z774,(R Z4672 u127 127),Z774,Z774⟩,⟨Z1658,(R (R Z5204 u90 90) u117 117),Z1658,Z1658⟩,⟨Z2655,(R Z5789 u107 107),Z2655,Z2655⟩,⟨Z3671,Z7485,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z3986 u76 76) u90 90),(R Z7734 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1047 u29 29),(R (R Z4858 u76 76) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1928,(R (R Z5357 u90 90) u100 100),Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4227,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1200 56),(R Z4995 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5484 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3328,Z7078,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z644 93),(R Z4508 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5122 u84 84),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z5675 u100 100) u107 107),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩,⟨⟨(R Z807 u76 76),(R Z4734 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1706,Z5242,Z1706,Z1706⟩,⟨(R u52 Z2676 52),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3737,Z7518,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,Z7581,(R u65 Z19 65)⟩,⟨Z864,(R Z4771 u76 76),Z864,Z864⟩,⟨(R Z1789 u3 3),(R Z5279 u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u62 Z2777 62),(R Z5842 u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z291,(R (R Z4047 u76 76) u127 127),(R (R Z7767 u28 28) u47 47),Z291⟩,⟨Z1104,(R (R Z4899 u76 76) u117 117),Z1104,Z1104⟩,⟨Z1969,(R Z5395 u90 90),Z1969,Z1969⟩,⟨(R u57 Z3033 57),(R Z6961 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R (R Z4310 u90 90) u127 127),Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5040,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2250,(R Z5593 u100 100),Z2250,Z2250⟩,⟨Z3385,Z7176,Z3385,Z3385⟩⟩,⟨⟨Z690,(R (R Z4618 u107 107) u127 127),Z690,Z690⟩,⟨(R u93 Z1590 93),(R (R Z5158 u84 84) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2512 57),(R (R Z5701 u100 100) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7404,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7631 u47 47),Z35⟩,⟨Z917,(R (R Z4797 u76 76) u90 90),Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5299 u117 117),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 Z2830 56),Z6081,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4127 u84 84) u90 90),(R Z7837 u47 47),(R u71 Z319 71)⟩,⟨Z1126,(R Z4925 u100 100),Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z5436,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7003,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z515 u3 3),Z4364,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1374,(R Z5068 u84 84),Z1374,Z1374⟩,⟨Z2320,Z5625,Z2320,Z2320⟩,⟨Z3439,Z7211,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),(R Z4646 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z5181 u84 84),Z1643,Z1643⟩,⟨(R (R Z2610 u116 116) u122 122),Z5732,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3635,(R Z7449 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3884,Z7698,(R Z87 u68 68)⟩,⟨Z971,(R (R (R Z4840 u76 76) u100 100) u107 107),Z971,Z971⟩,⟨Z1897,(R (R Z5326 u90 90) u127 127),Z1897,Z1897⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6891 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4176 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z4979 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5460 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3302 126),Z7049,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4471 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1427,(R Z5091 u84 84),Z1427,Z1427⟩,⟨Z2429,(R Z5652 u127 127),Z2429,Z2429⟩,⟨Z3475,(R Z7251 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z780,(R Z4691 u127 127),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5213 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R (R Z5795 u107 107) u127 127),Z2659,Z2659⟩,⟨Z3690,Z7496,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4002 u76 76) u100 100),(R Z7741 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1939,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1939,Z1939⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),Z387,Z387⟩,⟨Z1222,(R Z5000 u100 100),Z1222,Z1222⟩,⟨(R u106 Z2166 106),Z5489,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3339,Z7084,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4523,Z654,Z654⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2485,(R Z5680 u100 100),Z2485,Z2485⟩,⟨Z3530,(R Z7291 u47 47),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z4745 u76 76),Z811,Z811⟩,⟨(R Z1734 u42 42),(R (R Z5249 u100 100) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u52 Z2680 52),(R Z5819 u117 117),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3756,(R Z7523 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨Z879,(R Z4777 u76 76),Z879,Z879⟩,⟨(R Z1814 u100 100),(R (R Z5284 u107 107) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5848 u117 117),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z295,Z4071,Z7799,Z295⟩,⟨Z1109,(R (R Z4905 u84 84) u90 90),Z1109,Z1109⟩,⟨(R Z1975 u110 110),(R Z5401 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z454,(R Z4324 u100 100),Z454,Z454⟩,⟨(R Z1312 u28 28),(R Z5052 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2260,(R Z5599 u107 107),Z2260,Z2260⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨(R Z702 u110 110),Z4623,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1614,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z5717 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z7413 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R Z7648 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R Z4807 u76 76),Z926,Z926⟩,⟨(R u4 Z1831 4),Z5305,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6409 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4139 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z4933 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5443 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3181 62),(R Z7019 u47 47),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4427,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1378,(R (R Z5075 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2336,Z5630,Z2336,Z2336⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R (R Z5188 u84 84) u117 117),Z1650,Z1650⟩,⟨(R u52 Z2617 52),(R Z5737 u127 127),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3645,Z7461,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3915,Z7713,(R u4 Z155 4)⟩,⟨(R u52 Z977 52),(R (R Z4844 u76 76) u100 100),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1919,(R Z5346 u90 90),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4187 u84 84) u127 127),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1171 71),Z4985,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5474 u107 107),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩,⟨⟨(R Z623 u29 29),(R Z4486 u100 100),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5097 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5657 u100 100),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3500,Z7258,Z3500,Z3500⟩⟩,⟨⟨Z788,(R Z4706 u127 127),Z788,Z788⟩,⟨(R u65 Z1692 65),(R Z5218 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z5800 u107 107),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3718,Z7501,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4007 u76 76),(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z4877 u76 76),Z1079,Z1079⟩,⟨Z1948,(R (R Z5369 u90 90) u117 117),Z1948,Z1948⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6929 u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4263 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),Z5006,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5495 u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨Z665,(R Z4539 u117 117),Z665,Z665⟩,⟨(R u126 Z1541 126),(R (R Z5133 u84 84) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2489,(R Z5685 u100 100),Z2489,Z2489⟩,⟨Z3545,Z7309,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4751 u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1743 106),(R Z5253 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z5824 u117 117),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3762,(R (R Z7528 u28 28) u47 47),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36316 ok36316)
