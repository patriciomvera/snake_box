import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 101164465717260) (lf 90117)) (node (lf 6375858207) (lf 981890281211904064) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1116987273641361452) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 9150639019429028773972) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9731907717) (lf 3391851) (lf 891795195497594902) (lf 9731907717)) (node (lf 88859811084653856798556166) (lf 1035951068658057312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 981886979388424244) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407411962059) (lf 134704134307866) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 1053928084040663068) (lf 7305658340891777351716) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 837755299309240348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 8633977046484216512566) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 16443375704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302433935496) (lf 116553870114827) (lf 127555698245674) (lf 828750302433935496)) (node (lf 65424633159703) (lf 100062269456424) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 8265096213702441074752) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 114358336602120) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3293511) (lf 936833394820726804) (lf 1597573)) (node (lf 10625756967207516209168) (lf 1008916276754251848) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55530505150531) (lf 8633941012189639344172) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181459523) (lf 1103458883646619656) (lf 7181459523) (lf 7181459523))) (node (node (lf 42334217674757) (lf 3252619) (lf 738675005445144602) (lf 42334217674757)) (node (lf 1333091880732491784) (lf 136348770959460) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1044949476249731208) (lf 981894675969933364) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960495) (lf 1103490771363348516) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 109960491499560) (lf 8781442902787499622436) (lf 12013707411)) (node (lf 11879702699) (lf 9150503880653881835548) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1008906378800791606) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248936159) (lf 6124985639985762959368) (lf 17248936159) (lf 17248936159))) (node (node (lf 120407194837147) (lf 837769595577647158) (lf 127556637884486) (lf 120407194837147)) (node (lf 136352328261814) (lf 105559827677224) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 9150620994035402981440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 828743704692031500) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 765693306419363860) (lf 1409392645)) (node (lf 3422855203) (lf 1117004865827602443) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342661) (lf 9150503889449974857772) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 1103503963624030216) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 101165405028378) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 1008892084880736284) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1035944469373550644) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958563) (lf 1103478677137915946) (lf 958563) (lf 958563))) (node (node (lf 10182981046450943836164) (lf 136348502523944) (lf 828755801064947750) (lf 10182981046450943836164)) (node (lf 91880723694654925561987088) (lf 94561490010152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 8265042167208377647162) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 6051252706886319079432) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 100062269456395) (lf 999906875724726340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 1053954470104891432) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 981894676641169480) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 6493947545257412608012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3408225) (lf 6272586621870053474326) (lf 1105927)) (node (lf 55528357437477) (lf 1117009264881107028) (lf 55528357437477) (lf 55528357437477)) (node (lf 113812943986883) (lf 1116987273641754668) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 134702523645972) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 819740903416971292) (lf 828753601639006240) (lf 1302663)) (node (lf 1351106279510458380) (lf 85768618278940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301325) (lf 1117019159478976564) (lf 121510062301325) (lf 121510062301325)) (node (lf 134155586912434) (lf 16443572408) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1237139) (lf 1008900880973791243) (lf 127555698212902) (lf 1237139)) (node (lf 12550856883) (lf 109955995041832) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 8634085135074296856634) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 936839991085285384) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 1008908580441292858) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 126450683117608) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 9150593979034708475980) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 936838891842076684) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 936857583540027404) (lf 155655)) (node (lf 10671579287) (lf 105562176782400) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8264961094718503436332) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 9150593986731289870426) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 106507) (lf 3309935) (lf 6125039693076896153626) (lf 106507)) (node (lf 127005338427555) (lf 1053965467436007520) (lf 127005338427555) (lf 127005338427555)) (node (lf 110514274869385) (lf 1116994970222805044) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458690250) (lf 1103478676466827296) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 6494019616045590200356) (lf 14026940553)) (node (lf 8707709976289488437388) (lf 8265006121918684200988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 8633995060882726027318) (lf 13893198023) (lf 13893198023)) (node (lf 3113076) (lf 16443572312) (lf 3113076) (lf 3113076))) (node (node (lf 101165808402568) (lf 119856096297012) (lf 936857585955946544) (lf 101165808402568)) (node (lf 101717107957927) (lf 900822184887795752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 8265123235300205346880) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 891787498916200456) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3162443) (lf 6272613642368306118676) (lf 1204363)) (node (lf 10805813393) (lf 1035937872303685643) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 8043681230626878980140) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1103469878763061256) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 6272640667264605274138) (lf 81000834017446539126980612)) (node (lf 32438613270563) (lf 1117019160754192486) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 1053952271081603124) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 792724801734443046) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 116557292929064) (lf 127555698196516) (lf 12013756563)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 1035927976699265078) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1949918) (lf 6051207670890045292552) (lf 1949918) (lf 1949918))) (node (node (lf 120409073868947) (lf 900819990092513334) (lf 15570960568) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 954873077803057192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 8265060189303468556360) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 114359141908500) (lf 4630683653)) (node (lf 12013838499) (lf 981901276328181844) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 8486457131592242069548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608643271) (lf 1103466580496564236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647185) (lf 102263909990407) (lf 909811792090742810) (lf 647185)) (node (lf 8633859947400709554314) (lf 1116978477548240924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098199620) (lf 119853479051316) (lf 182524098199620) (lf 182524098199620)) (node (lf 974931) (lf 1103489672657010736) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 94561490010123) (lf 7231916401692590342182) (lf 117108525670547)) (node (lf 105564995961004) (lf 900814488306286632) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 9150485882748046737466) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 828750301493461000) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1053942377691824182) (lf 127556637098054) (lf 88521223397517)) (node (lf 35738356244527) (lf 116554944118824) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1008916274405441608) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7453178237092054122508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3539297) (lf 6493992586751244533782) (lf 581639)) (node (lf 55528894275589) (lf 119853479051271) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486189767) (lf 900819985864507444) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638249672) (lf 134705744871444) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695903) (lf 954848891969896476) (lf 891813892027105312) (lf 1695903)) (node (lf 103915728511147) (lf 7084369465202851627036) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 8043618185729653817398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958549) (lf 1103490773510832196) (lf 958549) (lf 958549))) (node (node (lf 100615985488019) (lf 1053936877918584843) (lf 882796792335859750) (lf 100615985488019)) (node (lf 12550824083) (lf 123151745187880) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 7822320312737077985344) (lf 14967005383) (lf 14967005383)) (node (lf 3293453) (lf 765686707604766728) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 1053944574500093963) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 1117019159478976552) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070927) (lf 8634112166567665778764) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 7453232280287582666764) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 999876089399148556) (lf 286739)) (node (lf 35736342749213) (lf 1035933476740448320) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 9150422824656682041388) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 9150621008329054142554) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3457393) (lf 7305631313796454940698) (lf 1155211)) (node (lf 1035927981061849222) (lf 126452897726564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 981890277923356724) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071985919098699946) (lf 134704134357024) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7674638256168252833928) (lf 3489988619) (lf 1044928583044513828) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 7527172387765978988572) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 954863183272247350) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 5460866824533992112136) (lf 2105533) (lf 2105533))) (node (node (lf 50029725442067) (lf 6711312395) (lf 999913478297468976) (lf 50029725442067)) (node (lf 101167352135830) (lf 1008908577555300392) (lf 101167352135830) (lf 101167352135830)) (node (lf 1558297154224275482) (lf 1008911876358930496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 127557308579848) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3440973) (lf 6125057704176870785044) (lf 1597587)) (node (lf 12953329809) (lf 954875280517398604) (lf 12953329809) (lf 12953329809)) (node (lf 97926090784102505085681668) (lf 8633977040986658373676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 134702523547656) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552868493) (lf 3187075) (lf 747682206444732442) (lf 112711552868493)) (node (lf 58827831861283) (lf 85765396955164) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 1008918473160097844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 134701314981926) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 119856096297000) (lf 936856485638996004) (lf 29139004465171)) (node (lf 35737416622121) (lf 1008892085149630492) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 8043645209526441345082) (lf 5704933395) (lf 5704933395)) (node (lf 17249018081) (lf 936831194992132104) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 954863185621057590) (lf 108857557303358) (lf 8043618171440365453450)) (node (lf 103366643826858) (lf 1035937872303685672) (lf 103366643826858) (lf 103366643826858)) (node (lf 999919527894007962) (lf 9150503904843137646664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 1044916486805815308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 8191246162823429537812) (lf 11074084997)) (node (lf 15235080355) (lf 116557293060180) (lf 15235080355) (lf 15235080355)) (node (lf 954875284611965060) (lf 981879283478380588) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108608413863) (lf 134702523580428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 85770966990876) (lf 114359544774682) (lf 1187979)) (node (lf 1417261) (lf 819740897712701468) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 123152013983796) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 134701986283568) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 864785695783780396) (lf 1044931881713664038) (lf 117108525670533)) (node (lf 105564995944592) (lf 1008900880973791272) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 8265096210403906191418) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 828752500516749320) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 864793387331960843) (lf 999910174259609674) (lf 121506572230805)) (node (lf 34638576148527) (lf 1008926169741606952) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576312652513787934) (lf 1053952271081832520) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522861) (lf 6125039685380314759180) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3457381) (lf 828753600967917590) (lf 1630343)) (node (lf 11544076450) (lf 1035947770391609434) (lf 11544076450) (lf 11544076450)) (node (lf 15503843527) (lf 1008906378532012084) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 1103478675795738646) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 114359947214880) (lf 1140957193)) (node (lf 130303739125901) (lf 819740900799725596) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 8043645207327418089526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 1103512763743715396) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 100064886702132) (lf 114360350081062) (lf 12416376981)) (node (lf 1387172460461703188) (lf 136347495333928) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14899888326) (lf 8486403099391829803072) (lf 14899888326) (lf 14899888326)) (node (lf 3260687) (lf 936845488643506184) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1116994971498381370) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 900814488306352172) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 8486484175180238897236) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 765688908372852748) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 6125012668180596998164) (lf 1106053)) (node (lf 53330676293649) (lf 954873077803057159) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 8043645201829859950636) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 1117015860944076896) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 3359091) (lf 6125057707475405668378) (lf 1155085)) (node (lf 22542605918217) (lf 128652189450340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747652) (lf 1053947873035026484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833036972) (lf 1103478676735262756) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1812127763) (lf 102263909990440) (lf 7305703376888051138596) (lf 1812127763)) (node (lf 7449468971) (lf 8486403079600620503068) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 8265123229802647207990) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 7305541231908302716936) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 136347495333895) (lf 12348751934) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 918839882200645672) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 1035933474257403968) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 6051198665889813790732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3391829) (lf 828753600833699860) (lf 872488965)) (node (lf 8265006124671624773776) (lf 112159514984524) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342723) (lf 8265060173910305767468) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603345245796859940) (lf 1103492968507588616) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 112711552966797) (lf 3416479) (lf 7453250302382673575962) (lf 112711552966797)) (node (lf 102816082665643) (lf 900805692213231644) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 1117004865827602484) (lf 129206509461699) (lf 129206509461699)) (node (lf 3014766) (lf 91267317563430) (lf 3014766) (lf 3014766))) (node (node (lf 46731190509573) (lf 9060515880) (lf 127557308809252) (lf 46731190509573)) (node (lf 35737416605713) (lf 1053928081826021404) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 9150449853951027707962) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 6272586614173472079880) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 981884783653765174) (lf 1044946177378304068) (lf 18143888236557)) (node (lf 102816283967642) (lf 981896874993221672) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 8486457146985404858440) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 5903651734897633214476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 127557308678164) (lf 13221601413)) (node (lf 29139809902627) (lf 1035944469373550603) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 8486511174787770613804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 1103464382010146836) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695889) (lf 774704907143184412) (lf 6493992592248802672672) (lf 1695889)) (node (lf 26941055082509) (lf 918820090991247388) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 126450683117620) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 134703463465030) (lf 2007219) (lf 2007219))) (node (node (lf 1252017190627065862) (lf 954857684640038923) (lf 909828290939273254) (lf 1252017190627065862)) (node (lf 3557187603) (lf 1116987273641295912) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486509076) (lf 8265123232001670463546) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 1044925282630533128) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 954865384912748602) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 1117012562409111592) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321423) (lf 954875277900152908) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 936836692818788364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 11544076420) (lf 1117012562409111563) (lf 11544076420) (lf 11544076420)) (node (lf 40136939708425) (lf 1116992771199516724) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 1103472078994309146) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 85770967482396) (lf 127557308776480) (lf 3288473609)) (node (lf 103915728511117) (lf 7379535384781250838556) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 7527172402059630149686) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 134705745281094) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805747849) (lf 105557411659787) (lf 792726997066711082) (lf 10805747849)) (node (lf 34638307680279) (lf 918834384642424872) (lf 34638307680279) (lf 34638307680279)) (node (lf 122059885166742) (lf 8265060184905422045248) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195157) (lf 114361558433800) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 954868683179196480) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096835744) (lf 1008900880973856812) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 193520556769312) (lf 9150593983432754987092) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244351) (lf 1044931879968833548) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 127555697999884) (lf 155653)) (node (lf 10805829787) (lf 1008911878707740736) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7084369473998944649260) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 1008926170010091610) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13490069641) (lf 3441003) (lf 114359276339222) (lf 13490069641)) (node (lf 88859811120685952419553286) (lf 1035951066443415563) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061188648968) (lf 1008908577555300404) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407411962027) (lf 134705744920602) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 1116978477548142599) (lf 936839992964333604) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 9150422815860589019164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 9150485880549023481910) (lf 14027448519) (lf 14027448519)) (node (lf 140754200461544) (lf 134705074274398) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 87970997764232) (lf 116557561364532) (lf 1044942877098541098) (lf 87970997764232)) (node (lf 11437512784544503578662) (lf 1035927976698888232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346960968) (lf 954868680830386240) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3342663) (lf 693635712381304852) (lf 1204359)) (node (lf 10805829789) (lf 109957874253831) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459491) (lf 1103463281693196296) (lf 7181459491) (lf 7181459491))) (node (node (lf 42334217805837) (lf 3375481) (lf 7453223280784909303834) (lf 42334217805837)) (node (lf 1400875) (lf 1053968763756265483) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1008916274136809524) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 134704134389796) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 112155286634507) (lf 101166076117028) (lf 14161191059)) (node (lf 11879702695) (lf 8265096193911231774748) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 8486511180285328752694) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17181819102) (lf 6493920521460625080328) (lf 17181819102) (lf 17181819102))) (node (node (lf 102814874558611) (lf 864791193073483830) (lf 114362766786634) (lf 102814874558611)) (node (lf 1531963) (lf 1035933474257109032) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 9150639008433912496192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 666609714825691148) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 936845489448812564) (lf 2483134469)) (node (lf 2886000675) (lf 1117004867103031372) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 8043735273822407524396) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 134705744773128) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 891813891624452122) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 85768618180636) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1053958868151468084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958547) (lf 1103490771766001706) (lf 958547) (lf 958547))) (node (node (lf 10182981059645083369476) (lf 136347495235595) (lf 765703200279183398) (lf 10182981059645083369476)) (node (lf 106114751783085) (lf 819749693805658152) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 900822186766958650) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 6125039683181291503624) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 1035927978913873974) (lf 1044957172494745668) (lf 1279038238836817932)) (node (lf 12953559197) (lf 1117004865827602472) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 8486484168583169130568) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 828747003226963980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3440993) (lf 828747003898052630) (lf 73735)) (node (lf 55528894308389) (lf 1117009263874179083) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512067) (lf 8634112148975479734316) (lf 13490512067) (lf 13490512067)) (node (lf 136904835915977) (lf 1103489670777962516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 837755301926486044) (lf 936839992695898144) (lf 1433735)) (node (lf 1351104630041640972) (lf 1035913683047710748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 1117021358502264884) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 134706147819630) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 1008900883859898412) (lf 1071957877524906022) (lf 12282224791)) (node (lf 12282388643) (lf 112155286732840) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 9150593969139103825978) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 747672310840082440) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 102261292744715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 128649974808616) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 1035940071327170636) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 1044925282898968588) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 8191246158425383026700) (lf 155659)) (node (lf 14966579355) (lf 105559827677195) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 819749696892747820) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564941984) (lf 1053962166686482522) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 221195) (lf 3375473) (lf 6272613645666841002010) (lf 221195)) (node (lf 127005875298467) (lf 1117015861950873696) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 900825483422728244) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458690218) (lf 134702523744288) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 94560953106443) (lf 828755800930730020) (lf 11879587985)) (node (lf 1433647) (lf 864776897073512476) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 9150503894947532996662) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 134706147213400) (lf 2105589) (lf 2105589))) (node (node (lf 101165808386184) (lf 123154362794036) (lf 1044943977012838448) (lf 101165808386184)) (node (lf 101717107859607) (lf 918836583665713192) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 981890278594658368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 936859782294880264) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3195211) (lf 828750302298767380) (lf 1335435)) (node (lf 12953329821) (lf 1053952273296474184) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 8265042159511796252716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 1103472077786349576) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 828753601236353050) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 1117021358502264843) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829174300739) (lf 1117002666804314164) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411994831) (lf 1103478676869480486) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 116553870016523) (lf 891802890870964260) (lf 14161240211)) (node (lf 16040452263) (lf 981870487385358364) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1053942375477182518) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 6272568599774962565128) (lf 2105593) (lf 2105593))) (node (node (lf 6862900449933387776138) (lf 900819990360948790) (lf 130857454469230) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 981894675969933352) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 918844281857867848) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227941) (lf 936830095748923404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 81369766543380) (lf 4630814725)) (node (lf 15235063971) (lf 1008922873824018516) (lf 15235063971) (lf 15235063971)) (node (lf 918844288368394372) (lf 8634031084182186917932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 1103469879031496716) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 116557561364487) (lf 84668301426714) (lf 647199)) (node (lf 8633913991695816810634) (lf 774704901304713244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 182524098199564) (lf 1035947767908483124) (lf 182524098199564) (lf 182524098199564)) (node (lf 974899) (lf 1103490772168654896) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 94567328546860) (lf 7305703377987562766374) (lf 10537312389)) (node (lf 97318457409680) (lf 918828887084204072) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 918836585276473402) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 936836692550352904) (lf 3416479) (lf 3416479))) (node (node (lf 103914654638235) (lf 1116992772206690358) (lf 999913480042299466) (lf 103914654638235)) (node (lf 35738356244511) (lf 1035944469373550632) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 8486511190180933402696) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440941) (lf 936833394283855884) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3375461) (lf 7231862349700968775702) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 119853479051275) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 918834384642424884) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 1103469879702585366) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 954848888546885643) (lf 909828290536620064) (lf 1695919)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 837769592960401462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958517) (lf 134704134651972) (lf 958517) (lf 958517))) (node (node (lf 12282159251) (lf 1116987273641295883) (lf 936857585284857894) (lf 12282159251)) (node (lf 837769598262853778) (lf 6711312424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005335) (lf 8043681241621995257920) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 936842190108573704) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615890572) (lf 1053944576715079738) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 1117021358502264872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 9150639015030982262860) (lf 1827023) (lf 1827023)) (node (lf 3522871) (lf 936839991353720844) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 936831195797438484) (lf 548883)) (node (lf 53330676293663) (lf 1053947873035026443) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 7379562415175108132908) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150639022727563657306) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3482023) (lf 7453205266386399789082) (lf 1269899)) (node (lf 1035927981531652230) (lf 126450683117579) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 1008911876090232884) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 134705744969760) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 100064618266664) (lf 828759099465662500) (lf 1204243)) (node (lf 7449485359) (lf 8043681221830785957916) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8486457137089800208438) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 5682227753418909384712) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 126452897726516) (lf 1071971072335527984) (lf 50031738724379)) (node (lf 828762948696850582) (lf 102261292744744) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1558297154224209946) (lf 8486511185782886891584) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 5534689831825006821388) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3457357) (lf 6493992585651732906004) (lf 1597603)) (node (lf 15100813457) (lf 981896874993221643) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 9150485875051465343020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603345245797105732) (lf 134699301715976) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293049477) (lf 3219847) (lf 6494019610548032061466) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 819740897712603164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 112156897542196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1103489671985922086) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509587) (lf 123154362794024) (lf 936857585150640164) (lf 46731190509587)) (node (lf 4362477615) (lf 8486511165991677591580) (lf 4362477615) (lf 4362477615)) (node (lf 6107586627) (lf 8265006138411358617658) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 675614716802023432) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 954863182198259723) (lf 13959364670) (lf 8043618172539877081226)) (node (lf 103366643826842) (lf 1053952271081603112) (lf 103366643826842) (lf 103366643826842)) (node (lf 15101305051) (lf 8043735289215570313288) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 936859783100186644) (lf 13221568645)) (node (lf 12013887651) (lf 116554944118795) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8486484153190006341676) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1103490769752735756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 85764591550475) (lf 127557308727322) (lf 1187975)) (node (lf 26941055131685) (lf 837755296490618908) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1035951066443415604) (lf 130306155323595) (lf 130306155323595)) (node (lf 13651122103079349665842) (lf 134705745100848) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 954848892909928580) (lf 900814488306286603) (lf 101166210334758) (lf 954848892909928580)) (node (lf 1466419) (lf 94564711235624) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 954865382295502906) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 864793392365174842) (lf 122059750096984) (lf 103914386186381)) (node (lf 34638576148511) (lf 119853479051304) (lf 34638576148511) (lf 34638576148511)) (node (lf 1576312102422429726) (lf 1117002666804543560) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211569) (lf 6272613637970259607564) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3506533) (lf 7305658333195195957270) (lf 1122313)) (node (lf 94569074278532) (lf 1053962166686400523) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 100062269456436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 134700241240086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 1008892084880637959) (lf 936856485370560544) (lf 2214731789)) (node (lf 103915728511141) (lf 8633895967397272535068) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 864791190724673590) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 134704134668358) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 102263641554996) (lf 999913477626380326) (lf 10805764233)) (node (lf 11363716796102272647188) (lf 837769590141796392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14899888278) (lf 8633977051981774651456) (lf 14899888278) (lf 14899888278)) (node (lf 3293455) (lf 792708307113869320) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 918828887084269612) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 193520556818520) (lf 9150566961834990714964) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506491) (lf 1044928581433901068) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 6272586620770541846548) (lf 1138821)) (node (lf 10625612834976808796176) (lf 954873081225707592) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8265006130714777223212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957921293) (lf 3391859) (lf 6272631660065350516762) (lf 24740957921293)) (node (lf 26940786663433) (lf 136347495727111) (lf 26940786663433) (lf 26940786663433)) (node (lf 936859236700815496) (lf 1116998268757737524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 134702523777060) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 105557411561483) (lf 936845490522554404) (lf 5570224147)) (node (lf 4228243495) (lf 9150485866255372320796) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 981884781036519478) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 936825697433911304) (lf 1941693) (lf 1941693))) (node (node (lf 85232590831888008332066826) (lf 136348502523956) (lf 114362364133444) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 954868679756480552) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 1053947873035321408) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 6124985642184786214924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 936839991890591764) (lf 1409359877)) (node (lf 1335331) (lf 1035940071326973963) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 918828888695078956) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 114358337052680) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 765696604954247194) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 918820090991149084) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 981901273039798324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 134701315194918) (lf 24696963120) (lf 24696963120))) (node (node (lf 46732801187861) (lf 126452897726504) (lf 1071971071530221604) (lf 46732801187861)) (node (lf 4362477613) (lf 1116978477548732444) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 7527172404258653405242) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 828747002958528520) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1008906381149601846) (lf 114362363347012) (lf 15944730714125)) (node (lf 12953559227) (lf 1008918473160097832) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 8634031099575349706824) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 6051225687487578062860) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 1071971070456479764) (lf 11074183301)) (node (lf 29140078338083) (lf 1053958868151468043) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736542807803314182) (lf 8634085127377715462188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071984270166999206) (lf 1103472078591655956) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302667) (lf 85770967089180) (lf 936838893184253984) (lf 1302667)) (node (lf 11068262641749675245580) (lf 954848888547082268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301381) (lf 128649974808628) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 13960151157) (lf 1859795) (lf 1859795))) (node (node (lf 1252030384766599174) (lf 954857688331354156) (lf 114361558679590) (lf 1252030384766599174)) (node (lf 3959873587) (lf 100059182432296) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 9150566947541339553850) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 6272640657369000624136) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 123152013983784) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9150539935839179931724) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 6272631652368769122316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 936845489583030294) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 864793387331960884) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 765696606900404250) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 6272640672762163413028) (lf 3288604689)) (node (lf 130304007577741) (lf 7822257242551085383708) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 7822320307239519846454) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 1103512763877933126) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416458901) (lf 105562444922932) (lf 1044931881982099498) (lf 12416458901)) (node (lf 30239992635415) (lf 954863182198259752) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 918839883811356736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 101164197281800) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 954868679756480523) (lf 6375596059) (lf 6375596059)) (node (lf 1153027619828400288) (lf 94564711301164) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212113) (lf 1035944469373681748) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 101164465504268) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 76971720032268) (lf 286725)) (node (lf 10805829783) (lf 1008911876090232843) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 7527091331768779194412) (lf 5570617411) (lf 5570617411)) (node (lf 141302345375905) (lf 8486511200076538052698) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 900799099506311300) (lf 3457387) (lf 999881586957287446) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 1053965467167572064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 102261292744756) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 1103472079396962336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 747687704002871332) (lf 10805715081)) (node (lf 8707709976289488486540) (lf 7379562406379015110684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 7822338321638029361206) (lf 14966989007) (lf 14966989007)) (node (lf 140754200461496) (lf 16443572432) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101165808402580) (lf 119855827861556) (lf 127555698294832) (lf 101165808402580)) (node (lf 11437512784544503578646) (lf 1116992771199516712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248486494280) (lf 8634031095177303195712) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3277079) (lf 936856483759947784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3408201) (lf 6051252713483388846100) (lf 1335431)) (node (lf 12953329823) (lf 109957874253835) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 7527172396562072010796) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772475619) (lf 1103464381204840456) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 738675007189975066) (lf 80999653353768227677749252)) (node (lf 25841543503907) (lf 1053968765970890854) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 109957874253876) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833839) (lf 134701180977188) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 112159514787880) (lf 909828290805055524) (lf 10403111059)) (node (lf 16040468655) (lf 954848889621086236) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 8634085132875273601078) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2097390) (lf 936830095480487944) (lf 2097390) (lf 2097390))) (node (node (lf 120407060603027) (lf 864791188308672523) (lf 127556906319946) (lf 120407060603027)) (node (lf 34638576115739) (lf 1116998268757737512) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 7822338331533634011208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 101165002375188) (lf 4630618117)) (node (lf 11208532131) (lf 981901276059746388) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 666609718516678668) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 9060024331) (lf 909828290133966874) (lf 253969)) (node (lf 129205167022243) (lf 1035913683047612444) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1117009263874179124) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 134705745051690) (lf 958515) (lf 958515))) (node (node (lf 10182981059645553156100) (lf 136348770959400) (lf 936842192121839654) (lf 10182981059645553156100)) (node (lf 106114751766673) (lf 837764092583575592) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8486403096093294919738) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 6272613635771236352008) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 1035927976698888203) (lf 114362497564742) (lf 1279039888305586188)) (node (lf 12684992669) (lf 981901273039798312) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8634058121173113978952) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 693631312589963276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3490145) (lf 1044919786011836438) (lf 188423)) (node (lf 29140078338053) (lf 1117009265149542484) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 837769590141796404) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 114359142359060) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 864776894657298443) (lf 936845490254118944) (lf 1695879)) (node (lf 1351106279510409228) (lf 1116978477548339228) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793800333) (lf 7084387493895012302902) (lf 121509793800333) (lf 121509793800333)) (node (lf 991349) (lf 134703462531134) (lf 991349) (lf 991349))) (node (node (lf 1302679) (lf 94567060504620) (lf 114360349868070) (lf 1302679)) (node (lf 12282388627) (lf 116553870114856) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1116994970223149114) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 1044926382142177288) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 1035930175722176523) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 136347495727144) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827035) (lf 1053954470105088076) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 828753600296828940) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 114358605250572) (lf 286731)) (node (lf 14966579351) (lf 1035933476472012864) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8486322023603420708908) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564843680) (lf 1117012562409193562) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 352267) (lf 3408241) (lf 828750302701420570) (lf 352267)) (node (lf 819750800901554310) (lf 1117015860944044043) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 918839882200645684) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458493610) (lf 1103489671583268896) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 94567328481320) (lf 765702100767555620) (lf 14027071633)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8043735279319965663286) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 134705745477726) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 123154631229492) (lf 936859784979234864) (lf 1269787)) (node (lf 100617327796375) (lf 954865381221548072) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 8486484164185122619456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 114358336815112) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3293515) (lf 720657308400746516) (lf 1597579)) (node (lf 15100813469) (lf 1117002667811340360) (lf 15100813469) (lf 15100813469)) (node (lf 55530505150469) (lf 900814490185564204) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 1103473177297993736) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3506553) (lf 7453232287984164061210) (lf 95118293082253)) (node (lf 58827831877675) (lf 1117021359777448042) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 954875276826345524) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994799) (lf 101166210785318) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 116557561364520) (lf 114360215650340) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1116992771199893558) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 7231799291609604079624) (lf 2105569) (lf 2105569))) (node (node (lf 8043492070650799079562) (lf 918834388870463542) (lf 127556502716478) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1008916274136809512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 8486421118188385828936) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309861) (lf 666609716570521612) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 936856484565254164) (lf 9463472261)) (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 9150539918246993887276) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777095) (lf 1103472078054785036) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 136348770959367) (lf 936856484967907354) (lf 647215)) (node (lf 8633913990596238000266) (lf 774704904525938716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 182524098150412) (lf 1053962166686400564) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 114361021407280) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 819749699509993516) (lf 936845490656772134) (lf 14295474325)) (node (lf 864788446912544912) (lf 954857684640038952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369429) (lf 9150503897146556252218) (lf 48933972369429) (lf 48933972369429)) (node (lf 3449251) (lf 6272631650169745866760) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 1116992771199516683) (lf 127557309120586) (lf 86322065875085)) (node (lf 35738356211759) (lf 1053958868151468072) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 9150593976835685220424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 693631314334793740) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3391845) (lf 7305649325995941199894) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 119856096378970) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165251) (lf 954863182198259764) (lf 13893165251) (lf 13893165251)) (node (lf 136355080093896) (lf 1103472078725873686) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 101165807894560) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 8043600157037493141532) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 9150422830154240180278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 134703328460868) (lf 2040053) (lf 2040053))) (node (node (lf 10805764245) (lf 1116987274916986924) (lf 891803991590617126) (lf 10805764245)) (node (lf 29140480991253) (lf 126450682724392) (lf 29140480991253) (lf 29140480991253)) (node (lf 14161600663) (lf 8265042170506912530496) (lf 14161600663) (lf 14161600663)) (node (lf 3211535) (lf 828759097586614280) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1116994971229945914) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 819749693805723692) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 8265123246295321624660) (lf 1826975) (lf 1826975)) (node (lf 3359035) (lf 765688906628022284) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 5903651739295679725588) (lf 548899)) (node (lf 53328528777233) (lf 1116998268757737483) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 7527136367765052981292) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1035951066443448416) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3506545) (lf 936836693758312474) (lf 1400971)) (node (lf 8486322024707295297670) (lf 126453166162020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 105559827677236) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 1103473179177041956) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 100059182333963) (lf 792723698531827748) (lf 1543675923)) (node (lf 3154468903) (lf 8265042150715703230492) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 8634031089679745056822) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 5903588682303826657288) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 126450682724363) (lf 999895880608448560) (lf 50031738740763)) (node (lf 101167352037526) (lf 1116994970222805032) (lf 101167352037526) (lf 101167352037526)) (node (lf 1558295504352788506) (lf 8634085138372831739968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 5682263784414951669772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 936838892378947604) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 981896878281670732) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603345245797105700) (lf 1103489669972656136) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 112710479093893) (lf 3375485) (lf 828755800259641370) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 837755296490520604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1035940071326974004) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911023) (lf 1103490771497566246) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 123151745089547) (lf 114360215863332) (lf 46732801122323)) (node (lf 35737416605737) (lf 9150593952646429409308) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586579) (lf 864793389747929146) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 5903651732698609958920) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 954863185889493046) (lf 936857587298123844) (lf 1286173)) (node (lf 103366643761306) (lf 1117002666804314152) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832853205) (lf 8265096218100487585864) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 5682272791614206427148) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 114359142121492) (lf 10000375941)) (node (lf 15235113123) (lf 116557561495636) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 9150566939844758159404) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 134704134193164) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 85771235426332) (lf 6125057710773940551712) (lf 1302673)) (node (lf 26941055131661) (lf 864776894657495068) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1053965465221333044) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 1103512762401538096) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 918828887084204043) (lf 882806693175001126) (lf 1237015)) (node (lf 3691421747) (lf 1035922479140667432) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 8486457139288823463994) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 936838891573641224) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 954865384644313146) (lf 15570960472) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 1035947767908483112) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 9150620998433449492552) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 828750301761896460) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 936839992024809494) (lf 40134926016521)) (node (lf 11074289796) (lf 1053962168901124186) (lf 11074289796) (lf 11074289796)) (node (lf 1646665) (lf 1035927976698888244) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 134705744887830) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 1008892084880637963) (lf 936857584882204704) (lf 3288473613)) (node (lf 97318390243469) (lf 9150404801462079504412) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8633941017687197483062) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 134703462678598) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458903) (lf 102263909990452) (lf 127557308825638) (lf 12416458903)) (node (lf 1387172460461588500) (lf 864791188308672552) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14094483606) (lf 9150485886046581620800) (lf 14094483606) (lf 14094483606)) (node (lf 3326223) (lf 1044931879700398088) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 900825487919087680) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620096901296) (lf 954857684640104492) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585320401457315872) (lf 1008922871475208276) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522875) (lf 792710504392294412) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 828747003763834900) (lf 1204357)) (node (lf 10625756950164884652048) (lf 954873077803057163) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 864785693166534700) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1117019159478976612) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217707533) (lf 3424627) (lf 6493992588950267789338) (lf 42334217707533)) (node (lf 26940786647049) (lf 136348502524004) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044945627757707400) (lf 918844280247222324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960551) (lf 134701180764196) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 105562444922920) (lf 792723700276658212) (lf 10134659219)) (node (lf 7449468967) (lf 7822338307344378200092) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8634058111277509328950) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 5682263782215928414216) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 136347495333899) (lf 1071964475802632260) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 981890277923356712) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 1116998268758032448) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 6272559594774731063308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 765693304674533396) (lf 2483101701)) (node (lf 2617548835) (lf 1053954470104891403) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 8486421102795223040044) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 134704134160392) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7453277323980437848090) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 954848888546983964) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 1008922871206674484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 24696963120) (lf 134705745018918) (lf 24696963120) (lf 24696963120))) (node (node (lf 46732801122309) (lf 126450682626059) (lf 999889283538681892) (lf 46732801122309)) (node (lf 4362477609) (lf 9150620974244193681436) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 7822320309438543102010) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7305604282303086018568) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1008906381418037302) (lf 999913479639646276) (lf 18143888187405)) (node (lf 12685107373) (lf 112156897542184) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 9150539933640156676168) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 999880487445659668) (lf 13221666949)) (node (lf 55528894275619) (lf 1053958870366240852) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106405347334) (lf 9150593961442522431532) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1044962122311188646) (lf 1103473178103300116) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433739) (lf 85765396856843) (lf 1044925284241145888) (lf 1433739)) (node (lf 1351106279510458404) (lf 981870486713958428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 136347495727156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 16443375800) (lf 1859763) (lf 1859763))) (node (node (lf 1252030385236402182) (lf 981879282806915083) (lf 101166210547750) (lf 1252030385236402182)) (node (lf 3959840803) (lf 102258474123304) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 1008908577824047162) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 828753600028393480) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 981886982677020730) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 1053965465221333032) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 981896875664425036) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 828752500785184780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152082650513412) (lf 3457383) (lf 936856484699471894) (lf 9740205152082650513412)) (node (lf 56628540153895) (lf 123154362826848) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 900822184887795764) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245323) (lf 134702523695130) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 9731940489) (lf 1035913685531148316) (lf 6494001601647080685604) (lf 9731940489)) (node (lf 130303739076749) (lf 8043618171436002656284) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8265042165009354391606) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 134704134701130) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416360585) (lf 112155286732811) (lf 101166478770218) (lf 12416360585)) (node (lf 34638307581975) (lf 981884780365135912) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 9150503900445091135552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 127555697967112) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 954868683447631936) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1035922479140732972) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 1053958868151599188) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 909828289194442764) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 7453376395475658784780) (lf 548869)) (node (lf 14966595743) (lf 1008911878976176192) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 7822239236948668891180) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942032) (lf 8634085152666482901082) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3285391) (lf 6051252716781923729434) (lf 1138699)) (node (lf 100617059360931) (lf 1053965465221333003) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595147973) (lf 1035930175722176564) (lf 128106595147973) (lf 128106595147973)) (node (lf 129207851638955) (lf 1103473178908606496) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 1044926384021225508) (lf 11879456905)) (node (lf 8707709974640019669132) (lf 8043645193033766928412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 918834386253217846) (lf 16040730831) (lf 16040730831)) (node (lf 136905574121656) (lf 134706148016238) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 101165137297544) (lf 119852807651339) (lf 891809487940730928) (lf 101165137297544)) (node (lf 11437512780695877238806) (lf 864793387331960872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956297288) (lf 9150539929242110165056) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293463) (lf 936857583271591944) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3424585) (lf 6125039689778361270292) (lf 1597575)) (node (lf 123708011454623) (lf 109960491728968) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336097181701) (lf 7822320301741961707564) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007363) (lf 1103466580228128776) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 1044925283838492698) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1117019159478976523) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 1035937872303685684) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 134705745002532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 116553870016519) (lf 101166076330020) (lf 12013723795)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 9150593966940080570422) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2097374) (lf 8191020976244990836744) (lf 2097374) (lf 2097374))) (node (node (lf 120409073885339) (lf 864791193341919286) (lf 13960151128) (lf 120409073885339)) (node (lf 34638576050203) (lf 918844280247222312) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 8043699260418551283784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 101165002588180) (lf 2483200005)) (node (lf 11476967587) (lf 981901273039798283) (lf 11476967587) (lf 11476967587)) (node (lf 954875284611965122) (lf 954857685714108460) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777123) (lf 1103463281961631756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385041) (lf 100064886702087) (lf 101165405241370) (lf 385041)) (node (lf 6862972516324592599178) (lf 1053928081825529884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1008926169741606964) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 134702523875376) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 94567060111404) (lf 828759099599880230) (lf 14295408787)) (node (lf 864788446912544912) (lf 864785690750451752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8633977048683239768122) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 6493974564656153624584) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 1053942375476805643) (lf 127557309087814) (lf 88521223397525)) (node (lf 35738356244535) (lf 1008922871206674472) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 9150566955237920948296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375405) (lf 7305604284502109274124) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3514795) (lf 6272631657866327261206) (lf 319495)) (node (lf 55528894341157) (lf 1008926172627337306) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 864791188308672564) (lf 13893181639) (lf 13893181639)) (node (lf 16644907238) (lf 134704134258708) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433759) (lf 864776899690758172) (lf 101165807681568) (lf 1433759)) (node (lf 97318390292645) (lf 6863008536317934354460) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7822257256844736544822) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 16443572286) (lf 958565) (lf 958565))) (node (node (lf 1499287) (lf 1035922479140667403) (lf 936856485773213734) (lf 1499287)) (node (lf 12550824099) (lf 119852807651368) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653250196) (lf 7527172407557188288576) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 6494019600652427411464) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939724) (lf 1035930178205564986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 1053968763756265512) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 1117004865827799116) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 7305658327697637818380) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 127557308612620) (lf 548875)) (node (lf 1318945) (lf 1035933474257109003) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9150404810258172526636) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214430625952) (lf 8634112174264247173210) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 614411) (lf 3441009) (lf 720660606935629850) (lf 614411)) (node (lf 1035923583015338118) (lf 1117015862219309152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 954868679756480564) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062978719843958954) (lf 1103490771094913056) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 9060122664) (lf 936842191987621924) (lf 14027202705)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8265096208204882935862) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 134706148212846) (lf 2105565) (lf 2105565))) (node (node (lf 50029859676187) (lf 9060515892) (lf 114361021169712) (lf 50029859676187)) (node (lf 101167352135846) (lf 981886979388424232) (lf 101167352135846) (lf 101167352135846)) (node (lf 1558297154224275530) (lf 9150566950839874437184) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 999913475613114376) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3375437) (lf 936836693355659284) (lf 1335443)) (node (lf 123708011454621) (lf 1117002668079775816) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 8486403088396713525292) (lf 55531042021381) (lf 55531042021381)) (node (lf 1053968771877191842) (lf 1103478674856214536) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 112710479126669) (lf 3539321) (lf 936839992293244954) (lf 112710479126669)) (node (lf 58827831894059) (lf 774704900767809564) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 981896874993221684) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943823) (lf 134702523793446) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 119852807553035) (lf 127554355183652) (lf 1220629)) (node (lf 35737416622125) (lf 9150566931048665137180) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 7822284280641524072506) (lf 5704933443) (lf 5704933443)) (node (lf 2105537) (lf 7305586267904576503816) (lf 2105537) (lf 2105537))) (node (node (lf 8043618172539944263818) (lf 954863182198259719) (lf 114362497417278) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 109957874253864) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 8633995070778330677320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 8191020978444014092300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 936857584076898324) (lf 10000343173)) (node (lf 12013854883) (lf 116554944118791) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 8265123224305089069100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 1103478675124649996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 85764591550471) (lf 1044942876024799258) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 9150359765465805717532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 1117012562409111604) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 134704134488112) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 864785690750451723) (lf 792724799788285990) (lf 14295408773)) (node (lf 105564995960976) (lf 981879282806915112) (lf 105564995960976) (lf 105564995960976)) (node (lf 46734814781461) (lf 8043735281518988918842) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 6493992579054663139336) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 1116992772475125814) (lf 1071971074080358474) (lf 103914386186389)) (node (lf 35738356211743) (lf 1117009263874179112) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312652513886238) (lf 1035937872303915080) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3506477) (lf 6051252709085342334988) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3424613) (lf 936838892513165334) (lf 1368199)) (node (lf 94569074278532) (lf 1035947767908483083) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 981884780365135924) (lf 15503777987) (lf 15503777987)) (node (lf 16644907208) (lf 1103473178237517846) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187857) (lf 981870486713761803) (lf 999900283084193824) (lf 1187857)) (node (lf 95119232770189) (lf 8264961085922410414108) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 7379562420672666271798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 134705745264708) (lf 2007253) (lf 2007253))) (node (node (lf 10134659209) (lf 100064618266676) (lf 936859784308146214) (lf 10134659209)) (node (lf 1387172460461703204) (lf 128649974415400) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966907031) (lf 900825485301841984) (lf 14966907031) (lf 14966907031)) (node (lf 3244303) (lf 7305703361494888349704) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1116994970222805003) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 864785690750517292) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 981901273710936148) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 6051225691885624573972) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1116998270033264704) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 7822284272944942678060) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1053965465221365856) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3539313) (lf 720660608680460314) (lf 1663115)) (node (lf 26940786663461) (lf 128649974808587) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 1035933474257109044) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 792723702222815268) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 100064886702120) (lf 7231916400593078714404) (lf 1812111379)) (node (lf 4228243499) (lf 900805694092541980) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 9150539923744552026166) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 6272523563778688778248) (lf 2007229) (lf 2007229))) (node (node (lf 50031738707987) (lf 128649974415371) (lf 1071984266475061296) (lf 50031738707987)) (node (lf 100617260679318) (lf 900825483422728232) (lf 100617260679318) (lf 100617260679318)) (node (lf 12765570287405265141786) (lf 9150593972437638709312) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 5903624713299868942348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3539277) (lf 6494001592850987663380) (lf 1089541)) (node (lf 123708011454609) (lf 112156897542155) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 8043699245025388494892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134604253569890156580) (lf 1103490769484300296) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552835717) (lf 3391869) (lf 765696603209416730) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 864776894657396764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1053954470104891444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1076488969238724782) (lf 134704134406182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465157) (lf 123154631229480) (lf 999913477492162596) (lf 29139004465157)) (node (lf 3288703017) (lf 1035913683048103964) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 8486367067296275890234) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 6051225685288554807304) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 981884780365135883) (lf 1044943978355015748) (lf 18143888236565)) (node (lf 846779546229620890) (lf 954875276826345512) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 954873078876897352) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7305586270103599759372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 999913476418420756) (lf 11074117765)) (node (lf 1351717) (lf 1035944471588290644) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 1008900881242652716) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 134705744805900) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 774704900767711243) (lf 6272631663363885400096) (lf 1433745)) (node (lf 24741897609229) (lf 900805692213329948) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1117015860944044084) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 134703329247300) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 954857688062918700) (lf 891813892429758502) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 1053936877918584872) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 9150539925943575281722) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 738665111585325064) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 954865381221548043) (lf 127558248693854) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 1053962166686400552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 9150639012831959007304) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 720652910354235404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3359079) (lf 747680007421476886) (lf 9740061023700435124228)) (node (lf 94569074278532) (lf 1117012563415990362) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 1053942375476805684) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 1103469879971020826) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 1008892087766876188) (lf 114359947427872) (lf 2214731785)) (node (lf 130304007577765) (lf 7084387479601361141788) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1103503967784779846) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 105562176487476) (lf 999890383050309670) (lf 12416376969)) (node (lf 1499191) (lf 900819985864507432) (lf 1499191) (lf 1499191)) (node (lf 14899789974) (lf 7822338327135587500096) (lf 14899789974) (lf 14899789974)) (node (lf 3178773) (lf 891813890416492552) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 918839886428602432) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901280) (lf 981879282806980652) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 193520556818464) (lf 8486511196778003169364) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162431) (lf 7305703363693911605260) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 693635710636474388) (lf 1335429)) (node (lf 10625756967207516225552) (lf 981894675969933323) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 8486367059599694495788) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913024035) (lf 1117021358502264932) (lf 6913024035) (lf 6913024035))) (node (node (lf 24740957888517) (lf 3473779) (lf 828752501724708890) (lf 24740957888517)) (node (lf 1333091880732508196) (lf 136347495727115) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044949476249747592) (lf 954873077803057204) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960527) (lf 1103489671851704356) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 109960223064104) (lf 1044931881579446308) (lf 10403094675)) (node (lf 7449600047) (lf 918820092602056732) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 9150566945342316298294) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153055660864929980) (lf 6051198663690790535176) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 102815008792731) (lf 136348770959412) (lf 114362498351174) (lf 102815008792731)) (node (lf 16711688377) (lf 1008911876090232872) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 8634112159970596012096) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 6493920523659648335884) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 936842190913880084) (lf 4630585349)) (node (lf 2885984291) (lf 1053954472319729740) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 8633995055385167888428) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 134699301928968) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 792718202718519322) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 981870486713860124) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 116554944118836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3014704) (lf 792727000757698602) (lf 3014704) (lf 3014704))) (node (node (lf 10182836931262867980292) (lf 128652189450280) (lf 6494019617145101828134) (lf 10182836931262867980292)) (node (lf 4362477585) (lf 9150638988642703196188) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 8043681238323460374586) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 693629115311538184) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 100064618643510) (lf 127557309071428) (lf 1279039888305635348)) (node (lf 12685107357) (lf 1035940071326973992) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 8265123239698251857992) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 6051225692985136201750) (lf 13221798021)) (node (lf 29140078370853) (lf 1117009263874179079) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 1053936877919043628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071984270166769830) (lf 1103478675661520916) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695883) (lf 85771235524636) (lf 6494001599448057430048) (lf 1695883)) (node (lf 11068262641749675245580) (lf 1008892084880834588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1053968763756265524) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 16443179096) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 981879286095626284) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 105557411659816) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653364932) (lf 8486511182484352008250) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1008908580172857402) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028272) (lf 1117015860944044072) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1008918473428697164) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 738667308863750156) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152083120300038) (lf 3359083) (lf 936857584211116054) (lf 9740205152083120300038)) (node (lf 88858040197222780681601030) (lf 123152013983755) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061188665412) (lf 954865381221548084) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131407546245291) (lf 909811794976522266) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715085) (lf 1053928081825431563) (lf 828753601907441700) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 8264979100320919928860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 900819987743703094) (lf 7449862223) (lf 7449862223)) (node (lf 206716307144792) (lf 134705745313866) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12416458889) (lf 116557292929076) (lf 101166478983210) (lf 12416458889)) (node (lf 65425170161687) (lf 1008906378532012072) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 8043735284817523802176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 891787497708175368) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 981890277923356683) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1053936877918650412) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 1117009263874310228) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 114361558466572) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254165532780d60144042458d8b1a47e2992c771019d4c8e2478084a643043c28180eca63f043c3c1c50501d91d263a480a88efb0c941a7476f910e1df239fc063019e018c3b788a10f061cfc0ab531d87ba086a98dc08d02bd4c6640c8754a62f225c98ac80d10160f8a989c4c50a454a0618a9280a623206c415c8b310554c3e04a832101d912fe04b84be8ed7018c067876b11621d5403d800504f14c36080930a8987025c261530b80de0c8c0765309a586087a983c1f901164c1a3dbc37d0f6d4c1e08c837d02bd4c1601c80a8a60703641a75301819e1dbc3ac807a8eeb1dd406752ff85a20d2a0acc06302b14bf608e8152a5f70354073834a874b0e948fc473f86ee0a321bfc0630e7d0de61bf837923f14be63b580ce84f309e4140489b9172226c36952f780c60a6401e8076a5eb1d643ea52b381ee0a6c18787b6a51b07b406a80e707b20f6c1a747b780c64acc42e87b704fe0044002928ca567018c3ae878725651fee44387faa5e70354073834ea5e34aa43c75295802e033c94a873a8f8b21743e252ef81d6149a409c8a110254bb6123830490471ffc41147498e92033a975c05705de091c137476d8eda033a974c03b00c603dc0db80790ef204fa973c101068d4b96961821aa5c7018c07880a500f24b863ac8764a5bf04640ab42b3874e0aca93ec06f24f94b7604682b2a5b70cd41f152d982160fac96847ef91721fba96bc06301ee07c410d815725521e9296ac10b069d1da63e2885d0ed14b4e08082f5068d4b46191834ea54b024408082f525494b3e4538804a59b0c8c14652cb8df622de38488a5117222da3dec7df11261ef293ec32324f9213645c884ca4cf0cf41ef47eda4ce1fb2453c8a9114d1dce3b980ce907322e441c52c98dd60d5c1b8475387be1d4c3f652c786ae0dba3bcc77911661d5a962c50701d94afe3758357257d1efe45887be8f6722843d952c38f4a1d664508758a56f019c14d92b6a58301940ac415f80ca057a95fc36f24ba0eaa95ec8c30fd949b6375836f24da1bea95bc03b00ed1d8e4598762a3f31b4c38491f911314a9602b80ba904302340338243256e0ad43d887c191661f023d7c067256d1d263b588b10ec11d1641180cf0e921dd239cc7af0f6e1ce43a2875510424a9240ec76f019d1cfe067876b0ede1ce439f8755103a4a96952807aa577228440e52b98f6e217441052b784860a0295ac40308bd4ace03b800302ad4ac6028921ea55f02941a0876311661f4a956c0972557140407652a7a54e033a954c8a10f054a9e3c188a10edd057e067876f0e7e1e0c0af47d78e8a1f5a952c00708b14a8e458877ea523019494852a180ca00f407b929f80ee49fe067927f0ea91e464438790a53b05dc2ba5289a5121eba94dc1f702ad4a6645887ae8f1b22cc3c648199162206294bc0cf0ede1cfc40e8456a52b22cc3b652938f4208720d7c093035d4a4608c928f819e1dbc39f878302b11e163c288870f694a360ab807725171dfc944c8b10ea94a1e3d1928591661de2914c09724514a0e3a287b6910322e444042798f6e033c3a2877284e309c400f82788367024c0d95281848609fa0d9c125036549fe458876aa4fb091414648918d761d3e3a78890a41f014c90748b5916a1c2293dc093036549e61cc816706c60e423f5c6ef087e17042af47518ea21faa92ed25d0fd91c163778704a4ef093c12886e0a4eb1bb43318702a4e7059c1c95271815e13c2937c193037d49b645287db91721f6a935c10d0471498638485f724c222da934c6ed0e660e6c3824801a45600d23a9c7531001499e3a9880107c149961f0838524c720043f2c8c30fc9498645c8860a4bf1bbc29b85c3029a158292ec8c30fb148b61b887dd8e1248b43ee525b87c24966401874b8e9622dc384489d913a1b4a41dc8a91075212e42588c30f29495e02d8272a4ab230c425474d8e9a1fa41c2525387660ed41b382c8a4a3492c370524f8f32493645487dca49700bc018862ea493095419482c8a48f0c9c16452458862005c40788b10e6d490e37c92418be614a645388a910c5147e28f80d90a51180e2088602a47f025c2848411098548f61de83b68fef22c43fb523b8e5e0f0438f5239903e48de4438784a46b11cc32486e0a467037c0728034a4631b9c31c922f8e1221bc916c8a9117548ae124824b0dc148a628584c2a44f16f427652258db615ca42bc8b110ad488e06980e10471488661183bd1a71487e0358497010948763768704a43717fc90cc5050a4d485e0738238a42b01ac0838084a42701ac24a80848c0b042c1f5834e8c07025c28484ba8bfb1814301871e8bf717f42fd871ea417025c205920aa423140c0388485081211ca904c5032411483e035810909260212906c06b0a061234239520b899e140425d5209891a149a903c70907be22dc45c8802a40b1a5c36b92038b8a0f1438f52018b8a1c7a8ffc4a923fb163c8fdc709109647e646188b4a3ef19fc165c329059547d612682c6a3e712a433c51f18dca1bec31a91ef914a21b645c886ca3db0b748f5c7090f9a224c45e51e98d2e16f438f51e78952165228bc5170a3a03b28f2c12b0359478e37285810dfd1bf637286f30df914f629d853d0069478619d86bea3bf0d6c1e383a8a3bb09341938294a3b70cec16e51d984fa0a7a37cc6e50df1) (ReplayFast.packedGroup 6 0x81c086878291630194458923902ad4fc60de80a487ab0c441ee83d4a7df189434453ed86220f743b987fd07a94fae07a84c7008a1d229f4c5bf03d54f9e01f847908b24f9698c8078a7c7013405e53e1841204940d553df8d2e13ba306c5a323c91826306870f0c114f76052939704394f6e083921380a6484a9ecc3dd03e64b929ebc1fd06fa055a9eac53f0b6617542d453d3823e080c0e381aaa7a3043c1a553458c5a4d129e7c62f0dc14f362e1871ea797105420986e0a793103c22443f183b64f241f4c3f107d21c7a9e4c1d90bfa0d3c1a880eb017214929e3c50308e54f1629b855ea6c30bec9b053c38a5a163a97bc23d25ee4a2413f53c1821e0d3a9dfc48708e54ef61f2871ea7771cb42ed8726a77301e49dbd2e1014d4ed6349868ea767498c1ef53b18d5e1c8a949d2a325254ebe1928346a75b0c941a553ab874e0f5a995c06d26554ea62ff8238a74f1cbc39253a58b821c7a9d1c3a7062e1e2c3df93a100220ada9d0c3a703f206629cfc5370fd54e761ff8456a7371a541835399843a029c9cbc7630f451d963bd8764a72b4b0c10e53938f16066a99bc03901e24cda9c8c3570751487e084921ea71f17042b0538d807201da9c5c75527134a8c1815387806609d29c2c36f0fb6200c1ef5383a45609d29c0d2c10f0a0a129bfd2370e814df62818520a54303fc950537b8206077c27080bca6f3083c0c1537786b60eac9bad2bd11694dce019844aa6e31a4c9af536f90524a4a9b6c55102814bc696092f103354c169828776a6d71dbc3a05369804a09ba9b3c85b0ba14d969158276a6c71444204847283c702f40f18238a6c3138c05f430383ee046496042ff86061c6c17f535f84de092c347535d8d261c7a9add22f0c6d4d6692a858ea6af048c37053558eca1d6403b53538206137c05f5351881211329a7c69506094cde052876905694c8e95492c0881f103c20686e089cf015c17e84e7017d4c86395921ca60f1cb42ed8722a60b4a8c96052f98fca1f62974c8bb25c721942f948c181ea010c16c88c0a56b1324959c83511754abe168933ca543149c0f18522a46b1ed491b929a91874ae422c473f80de1cfa460c089255d1d26044874884f3019c13c48bf80e248d239cc0690e7122f60f892a08567023415948b989fe174a459c31b260d22c627b92b49153045c97448a181124b8a44ec1f1266d224e0389322911301c4990415983e20562443c1f125652216044930490430c54410407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa31bc6e70c6d0666045819884ff019c13f40a9811202a2055c08901550ad604682b48337022c0cd419d8116067222dc06908b511660348458814b022405244b3811e12ca22bc06908ad117e034845e88bb01a422e428580ce0a12140c06705010a0e033828282b701940ad415d80ca05720abc06502ad12c604784b0814f022405343738dd60dca1b8c6eb06e10dd637583748ab31ba42ac45578dd2155a2aac6e90aa90dbe375836e856f023415b46fb8dca1bea37fc6e50dfd154e37485528c731b9c31c46338dce18ca31ac6e70c6921ee454889c90df22a443d48279152209a3f4c8a90fd1219e454886e8f9322e43e4479791721e5a39ec8a10e79211645088448f5722843d5477b91421dea414c8b125f11cde4588736901b22c4414480b901a202a3fac80d0fe91f8e40687e28fa320343e8479f901a1e7a432c86710c9214e4338852907f219c41f483590ce20d23cec8670f3921fe449888490fb224c43e4833912620ca438c89310e11d1e461874690ef230c43f485f918621da3ffc7ff10bd21263ff8848902f1ffc40b485d90ba22223d6c85d0f59216e443885a908f221c42347a7910e1e9a39dc8b30e75204645988108f5322cc3d4470991821c2245dc8bf0e11227e45e8708913322ec38446d3913e1b4a3a3c8990da5005e3a380168e871d0c00b47418e82005a39ec73d002d1cee39d80168e6f1cdc00b52e581ee018c972534d874e07e418b83d4a503019c940529b8232019494d534783de4d1a966c06f25994b1e37592c6a49302549245247812a491a9a5c05f242548260849208a437043490d44bb812e12ea061c091018502fe04880be851b01bc14644bd812e12f2260c09709810a560378294852301bc148428f80de0a3a149c06f05250b3e04a82ce858f025416342c9812a0b228fac09523e90b3604a82cc8e071bb438145618dde15828fbc09523ed11ce0388472817b024405e40bb812202ea060c0910181159e37785668ac71bbc2b1455f8dde157a2b2c6ef0ac9021603580848e0f1bb438351e5812647920d6c093035906ae04981aa8363024c0d8521580a24852958c1092561477603791dca6931cb438f52e5a5ca01da9a3c08b022e06dc0cc53458c5600d29a1c4df0a454d063ef87cd91261f3295bc0f9256d078e27185fc83c3078c38e81e0a67f1a5c180533d862203ec1ee8340a3d31cd41e091e8a5bf07e4033837d25bd1dfe08c81f70eaa22c43bf8158a6770ef41da47fd90ba1ff21fdc70f0e3a0fd21f9c3fb0e220fca3c5c8b10f154ce604480f505b2010c0525337822a055a99ac307266704041a753318062113a997c09304164c7a996c26323e14cae10280eca65305bc2ba477188d615d2067c0cf0ee2221c42d85cc8597)) (q (ReplayFast.packedGroup 6 0x1b94a0249d393a63d244f38fd193e2268478ac6f3204d279e399921c93a73c544f8839f13ce274a78ac9a10de625d41aa817702ea037400d802b0126246414690ed1e2a43ac0dd8f3521120a6413a90869e2b2464048801b00563c547e8829904ea3f3a876c97521da06dc87550ed923225d4048801b0056024c87581bd1f7a3c4c14c82751f7543ae1b890e98fc622bc37d50e7a03e06f47e25045836e06e47d150278dca4b2a4f3c02902e205d44d080dd012200ac04986ed12320a341b5872b0e4a4eec393870313c215ac10b86e10c8e279c13e8fd1211206ec8134f499e924c844f84f4993a6268404b80931e92063c7eac53f0bca16c27a4c1b501b603449dd823893bb43047fd81bb2089063e04894bb11920f1c0c789dc91933fec0dc90e6831f52ec0c788c9012e024404383cd2776278410b8fd521d606ec2c5902b21de05bc2b78f4921da43a40788581080613d494b54bb812642348608217078e52e69dd89e0a08f411ca5bd0c703764002a5ac327049a0a3aa59d28b02ad52c619194aaa95f2f245db8425175152b615688b5257a0ea212ac25304aa1b82a55c245051d52a6a1a83c50179529e0878524a94b019c11e8736a77f10249df54a382160fac1a354a1897a130c2db8966a93f023c27b8828a93b0a6411e826aa937040417580bea9330fac1a454978216525610380eca927140c29154918a5a16428f7c63923de1beaa41c06d2905523e30a8636a91b22dc37e548b8676481aa44c6bb0e9e22aa9f2c40309ea11ec9f28456a90f1a4434984baa90b161c424875ea90701c42bb54818a221c8aa3fc10d01fe3eaaa3ec58b09611da616a80a50ed24b72a3dd2e1014951e643288baa6db01249b65477a47e180ca3ac6930d1551ce23e85510b051de623e85510ef201e2a38c11502323e523bcc779028151be2ed8572a8db04a493d546b8e761d5aa34c80307c14a3e032928ea8cf017c13a546583ee4c8c3c78198a8c7017c01a5461847e0b5c96e545f8c4e1b82a2ec30d047e0b4c15a545b81d60364147801f010950f6284943ca54f07c4953815c86a3040405f434986a2035c1a45459a49a2012a2bc361076151562e280b903d5514e3098634a8a316fc305544f8e661c7aa26c5bb0abd512e08f81aaa8931b9c45d54478a72157aa22c6e9113d510e0818524a8831ccca1fc39f243950f62088472a877219c44144518dd6227a223c44700421142a1cc89f286f1d3c35f5435820602faa19c3550fc60dbaa18c83f117550be2da85390ac150b641c886d0c661b342a9542b8a721592a14c089011a2652a13c5370ac5506e44f887f0cf5503e29b8560a81b059c1c8540b858248f2959c22f07ed12de2db84b70b5139fe43085f2954f10742af4aa382ce15ca541c83f115a1be2537c84f14b320ec2aa4a3b914a1be2514c86110c620e447dc8a70aaa1b2437c46c58d8a23ec95e872b154e1b9445a49c58d8e18ca47dc8fb138a179453749c58d8a23ec2e4872b154e1b94045808f23f6164a47dc6c50e562a9c3968a830116023c47d8a6f145229649fe857d109e229c4e24a2991f629bc51d86c50e562a9c3968a830e1e022c0478aa3114a27142c0855f0ac228a40a385730ae2497c21f816502e2180c0d690c495471b143958aa713cb1b943a549c591f629bc51d86c50e562a9c37287110e161bf44e28e7f0dc24acc4f2872907621a6c3418aa3283e509a959c08b011a0eb436586f89cff022c046835306c2506a51dc6c50e562a9c372808b011e14ac8fd859491f723ec551853f0d8a1cac55386e50e1e023c04485a9096e28ec95984ca941f14e42d448fb8d8a1cac55386e50e5a2a0c3978a0f0e1e022c047808d117622d43ce8877280619ec47d86cf075a2794549c1a712cf14fc2d5493d8d361c8a362ce7f0d8a214443f8a930d8a214442a87f50f9a214ca05893d0d2a259aa05c08b01120234a07871f2816259c170833b281a283aa05c08b011a0ef4a05493d8d8a21443e68089011a0b8419b893ca84f023c0468678a84b0ef438f52cfa59e0f82a11c14d0ac1265619d82e08d8b1b144ca54218276070aa0fc87f113d1b163628a83283e022c04793fd0b26165452c85c90a5615c430392110abd507e045808f0b6616ec53793fd14b15076160868aa8370eb44f254198f3e1c22a0bc6eb116a0d5c95e83ac8d8b1b144caca6f106f179439346c59cfe20dc36288fb0116023c4ca871f0dc61bbc45a8a5924aa4ff24cac08b011e505c2ca885311761bac4ca54178116023436186d1116a1c2495e879f075a500c4f283bb141d1b1673f88370116023c36294158b26504e2e487268d8b022c046885524aa1fd445a86c50dc60eb438f83bf13c9504616083b0a81f1b8c45d4e7f8116023c39385c9281e29bc2db859b0b3228ec73f9407a566501aa07c08b011e164c4288853106622eca0386e91476170452c540d8776502e4f2899528130d5c1d64837a81220dca038a3b0d262a4e55193ff1525501e0478089099520de54988370fa2022404693ff15461a54a038966a7ff023c04693fea81321fc54986e7113d501e17182611279501645b86f8a807022c0449401842e07029ffc6150cf54ff62968594a7f7023c27c8828a7f316dc2d746d38c8621f436953f780b202f29fac05b04e94ea608693a8a7e7116498c807a8f07) (q (ReplayFast.packedGroup 6 0x269c4b88217202a3cd4848847b1e2524761e3891d04fa284251ac0910126422480c81bd1f79285e4e783c7142d2806397818f287e1c9434d8aa113ef1b9c4a8c89f0e9e1ae2478c09501260eb473d937491cf09d418343d391c224241e388e7298e50fa1a6ca7b13724d7c1e3921d073e28020c7c9d911c61b940c783d31f8e3f5c1a683a70326254478e93bb11e229348208a83065a227ca6187cd0b820b840518a3492a33c744af434d81b63f1c38786e501ba0344048809501264eec392869b208e0d3411c89f70b82499485f90bb1f9a425c16a83dd12a127de06f80d10122024c29289f721160f1c4a880a31f95422e4a689a720970cec448504781ba03441a59040a08b227c4388632a0831c7438783fb205b05d41fc501b812202540498fbf211606f480d501f90fe19da4fbc9f7078e26b2802c3051fe30374068834e9faf063c38c809501221c741838fd5803600ac13a4fc79e2a23827dcd41f0ced0f4e4ec88e302aa0f4c47086f306b60e143a8c7510df52246448889e87a70f4c4714983832629d21e9c3d31e3a0554372874b0e121f9c3fa83ab0326260c4dc4f1d812e024c7ea4a4d8e3a1c3c0b8816d07ed2776048809313b9260e379838491ef185431a48cb8122024c52688ca91e3533447b474d812623844d389bd0326085c84743d386b60d5c4b8418fa9962764471818f0e9a23c447b94cb1372503c4c193bb14ce530c54183d320452a0e0488095074e3fc40dd9040930702444c18a4d046a530c82581bb20092936822902d03763f5a4c1c0910126432c80f8fc5298606f411a908e91ef238c4ec88f113721bcc1ad8155012228041e39123070a41141d587ef0fcd1d360c7940f13b2238c3a688f72776036c0688239149923de47b8983277649924c1c1551306064c0488093203e3f140de912322f9260e379835b0dca239c1e383850e961f9a47bc6f306b6055447b88e7078e536a47bc193204605d4876474d8e9a1cd411a94c09197439c847474d831e503c4ec88e30122024c4c1817511ee1d3450390468e9b503c0ba88f729ba1bcc1ad819302aa1d341e9c09302e605d4a0780970122021c1e883d321da15f42c088cb0e5e1c9c2b78f3b218a3f0c80e90c3007603c403c84f524fd23dea6288f69307063ca0789d911c629343978982949b238450381932045260e1ed940f02aa0374048802b012642340bb828d291a064c8118983149a26342bf813b1f2a3c7497c9015007203c403c83d32611260e0c990230de60d6ca078a831196260c393856f0b0243ac789c0970122021c04a8093026e04c4a6b8fb91f923ef47898fbf1f8e0854a3554d7812e021c04a8093037a422c8498f3521124244078946b80f2090c201946aa047024404994d720452a0e2be8a8329b1523637288f7291a23b2846d4dd298a064c0488093211a3f0c0de901ca9bb024c47b8a4d131a064c09d901ca9b70e1437c87518ea222ba3a6c3ab0e9a1fc2a6cc091012614b42be855529af425c0de8fcca9a700a400d8152a9a31fd41d554c18bb6182a0c7c12f29961b94471818f13720d6c9168988831f063c471812f29a1063e47189d902e2534c0c994c102da04bc0c754c182e2238c1ad94c1025e1b941e0922d0126025485a80911f86006c015894b05ae09dc84f54d58a4e13b2a69c35b025e1b9491688dea98353044ec816d02e204bc471815507ee53440c788df11ce0f1c97c418f86b6532c372818f245a25eaa68c6e512e2533e1ab922ca99b05b40b889d9137223c40c78a00a6bf0f1c9af54cb812e024ca64c53f0b5d531e39788e6a98b23b42be917ea983025c0b6802902e2276400d809302a614dc2d794c112e2237c0c7872f12f553060978ffb11c54d7e3978a009ff70d5c372922c93fb00e403c92e11109276647181550122024c9af89d9298227f438787111ff54a5e4c1898d252e262297cc6f306b60dc497c8384a98729242be8a66951329742be8a8893fb27f41e1822b07ed530604880930e321c6c7fdc1e702da07a24fec6e524be024404a917f1ff60f1418294b9065a499490389fc940f26d42be89bc93fb27f42be8a06a973024404985bf045a079a7fdd17f24be52e47fd917d93fa15f49dd8a069ff71bcc1ad8091012a024c1e3912322fa3fec1c2820f0fce1fa40f087db100a04bc1ef837105aa252aa5cd25f136a15f49dd89bca4cb46642be89fd078e26d28ccca07078e26f28bfc0950126431c8bf83a72331448e379835b078e49924ecd35f11c6276438d8711078a0f0c891535f8122024c0ba817103c1448e04b80910036025490e89cf142e25b41e3917d1ff60ab416b8aad26be448a4ecd25f11c6024404989d9041e08ac0b6817503d21c3c90e89cf14ca285c37489e1878e496a4ecd25f0122024c0f081e7025e05c438785c50b7248745218a7b14ca267c29692c90fc220fc4e9c55708562a82471c0910126274c47189e102e205b44ec89f1243a1c3c38881e693b3274c47189e112ea26841aa812f24be27641b887e3115e1bf42be94b893c3274c471925f13b21ba44d08091012607840ba822d13c25304388921d291a27c2a60c091012607a438794c1243a27c2a60c6e9291b15f4a4654bf837a06dc7e554bd85a20374068834aa9771d3c44f52978afa14b452cca59113143bea188552a1db024404990469e93) (ReplayFast.packedGroup 6 0x170c0f4812f131a43a496443d38122024c1e985af122e0f0c1fd491787a63f1a476c4ef1e5613b22d7c5af11da17bc46c49018b8a13b2476c5af0de61b9454188ec91b30d6c372809101260f0c11581e703c216e4097922d1e6916be2f786e50122024c47083c30b5e281c4da88bb107e08ac0f381e10b7204bc4ec45af8786024404983fb8b8624721e9c34d0dca09bc0c78095012623641e989b50e12274c3cf89b9032614dc1fd85af21760ab44e445af8a6e1bbc048809501263f3485d80a305aa0b5c4d690bf214a17043f5869307d248540c443fb8b0226ac3f589ad0146070c0e0812f041e06121e9c8d90bde0d34372826f0e9622941fd85af0dfa3c74a61819307a516be0c7826f069a23641fd86e5122e22d442f87090fea0d6c37985af0756064c4e985370e5e24022d7c9d3031e09bc1a688d907f61b9448b88b510be1bcc2d7819326be14dc480c5750e4a114c34d86a914e2184c32045af84de0d3446c83fb07a70d341ad88f1031e0374048801b0056024c39787250d520a5413983d287f71b9448b835b0de617bc1fd89d30b5e45fc2c089008b5f22d443b835b055a1854a5688f10cee064c34d935f0e490fee38487d1116a025c0498a5d055a18544788747032614ac52493f90b5e28c41fd80a3065a0b8248bc6f30dca0244049874b114a1be42c08a55144e274c29b8a6d0fd6064c51c80a31f8524060da809101262a2451589d30a6e24043f589171f852366137857d0122024ca5b88fa869b09bc4a6834d12b6257c46c86f3012200a400d80931cf6258c4a58153027608d4815901d03723e827a6c5b31fb539ee3728a838afa50124afc6f3078608bc4b1857d0df22294456883910ca39ec10785f8869b2534137818f01ba0244015809313a6257c1468a83069a25341ad86f3031e024c0c9906321560df44c14a8393a6257c1ad86e50126170c46c819320c642ac384837d29a10d3646c83c3029a07a2137c39f069a09bc5418f1512993d1627784ed0a321132795c43f0a4d3c5e51485f49cf7024404981e703c216e40978a1712bd2a0e4ee832d07da1b943a5888d0d7628fe34d872493bb024404a8fd505fd268643887de92630d541b8426f873e0d341378931134108be1e18091012608ba49bc6f30df524c648c86f312ea097c496c35524d924962dd940e922f028c51f48d5a04a06e47cc474d894a129c94a426f873e0d340c78091012a024c7e5874d13ba09bc46a89171fa6534c4e985c1126224940c980a31f7d245e46a80dd00560a341f5817f122e064c49885b50b66534c49689371fda15f4541426f80560b4400d826f1e2e0374015828d05a20254049909b21f639ec7a691089cf7024c04a909b01ba00ac14694a31cf53c5e06e802b051a0b44068809504be3ef47e08f171eb60a741a5913e9e2f0374048809505323d9c7958f1729463da47a2837d037223827e0c17f02fa3f4c46f4fbd85a203740688091012a024c80a8fbe9e9b0a6c7a6817f1f81277606e82d101a20d2c4ee43d39f7a0b5c1e990a09f7b3ed47de837d1f893ce6379835b1307260c1d549dd85a2024400d802b13ba0e9c7eb826f1fbd2776168801b0056277248bc0dd00560a3404a809320c242a485990b71e720df448b4f6785320a5c7b349178536245a7f6c091012a40f48bc91431fda3da40dd829b11a93f5e16b82d31fe925c63ee92c68e9b0e7c1a68fcb12e21d327e0c09522123f5c19b88d49cf739ec7eb88e092e3532c81386f312e223823a6c2d1003600ac3a694bd13bb3f0413789dc8e9b037416880d1012202540498fbf0e9a426c80ac2d9069642ca7e0c09101260b5c1698fc09fbf3f7c16a91149ff70ab44784fdb812e024c2eb85ac9fa7025480d8fd3037206ec8144fd3a036024404a8f9d036e3f4a7ebc091012a3f6c0dc90d693071fc445386fa9203260c480422f8b7e08bc0f348fb8dca15f445d8899107e23ea7e5c3c30122024c11594b903c2079c097814d0b723fec79ac6e5252d3c4e1aa8a4d949a0dc273dd10d20ce0df487d4a4d8dd61f7251ac4a90b1d285e296855493b3155429689b893a7025c04985b513b125c60c989b8928b4f544dc434d831e27c41a6894512e224224a2c091012625142e185c50b7229945218a7b0dd250c44e9812f045607824e9c52d13a528462aa837114031f8c42049dd812202540498fbb21360b5484e49d98a7216ba4a2c3c30122024c48ec22b03cd1d3600d802b04dd0d364e7835b01ba00ac1a6828d128a267c375874d04ae23263ee836e8e9b024c550826307a742641be905e869b25144cf92bf04c62a820c7c9d9031e0d343a683d313ce232448448fd8e5e1c9a471c5c90b212326048809313ba43040b688c887a70e7c1e989088e9b0d340c789d911c600a40aa80dd01a2024404a802b0e9a0d6c48e83d3121223541b588df11fa0e143f387db06de095c12f88d9134f0d3c17f48fd8dda1bd447e872b0e4a1c9c381856b0c8e1b8248ed321123a24224b8c1931e3a29ea48ec0931e3a29ec0c990c091971bac4cf474d81b6034447089cf07a648743878731299608e43a689b887a705d40b888ca869b063c4ec88e30052036c06e80d10056024c78e834d07a6064c50093bb0472466450b86ed0e561c943938703243a15ac2b7817702e2408c146836b0dc2191c51a8067123a)))) (q (q (ReplayFast.packedGroup 6 0x4162830c7db06e9417e2e0940ea08f11d408d866ea083490437f503d88ea3d9a815c027003211323b2c1bd0ec940a61be831b254d408e34b80b909e11d163a2845ea03b100c258501b83ee4a4280cc8a51fdb1f6c1b74fdb84c64b1a7e8c2670c711d96053876502813a5e00a800527e52a461df8fd094af098c1b74a518eaa206422b4a0d873a4c82504c355270927ce3ed880313870cf41f1496f86aa3ae249cd25907c5247e1ff93e6912b01c4037806b1ebe440414e914a8237038c0698019004a4c84a20872b0e060e7408d891f112a09d449c898f13860d3c4b749c38a561cac3818fdb1fbe26c452b897f14a226fe37a86130dd6264e1aa91f8931f01c4036857492df01bc0358f6122060a748a649398e56247c381889501c6034c038806d069e24e44c9833d140615ec4f985750cc625bc506493981ca034c038806f00da453429389390ae925be31d80e301a60d3c3348939067a25dc504894786aa24ee1318eb89273006401282750a920394069806f0046453487e84910a4a263c8a48551206e054c9028946923f1cac381807100da24cc489890f06aa1bac4b7891f0cc624e449d86130dea15d429591f892df15ec7ef8928912b0064012827501c6034c036834f112a0a6414d8e9720d2446c7ed896f1346270c506837d240d268e9179452912b034c071834f00d600640128275112a3d3c7aa8fdb132609f419e8a0c93270cf44d1489580d60a5c7b88fdb112a098c4b7c9bf04fa2a4244ac96f04fa264a08dd321073a1cac381944101c6034c0358019004a4064331834f04ea046c44a8fed1ee70a5c14c8f72912b24cc44a893a9d73514c462c9a106dd2256489807100da2254840837d2361225631f86b90e6f4b8c44a411b8032009413a80d301c60d3c23a807100de01b403580611ec645c483b916d1d7244148a78491007a0a7407c916900f22314489890f127624e41ff86310eaa1bd41aa825d0e6e046c8fc4fed80d63d5c89a829b1fd9405603690152105406607280e301a601bc036806b069e149c7c6908322e2463c14d8913202b0df48d94ffb867a3fd637394389fdb038c00c8025278209d488e4fdf80e201b429b85749fb7039406986630a4d3f5e9e091949eeb0a5c7ba4fd3878a51527e8c5b9034e07927e6c72b0e053f2e07180d3069d25961dd83f8928f251c12f826312c93f1e2dc871e9f8b28049644fc180de01b41b083969f7b0a6c14c91129f6b006401282749ed3233473f4f6781ca034c2934f5b80de01b41ca48e78e2e239a1eac1f307a93d36945815c8e731ce41404f45a4c60f8279ac3611e570ef41d94f1d87fe11dc22b4aa9847a2a2618e82809507170c2af4a7b88b203341404a71a46611ca288c51108e529b6312869094ab1944a554a4989ae102c25d4a39822e06ec0cd4a31862603d440e45a38b4649ea515d277051928461df92008ed30c343b44a0781fe072405d44198a82106437049e78b4a180a4ecc3150509274e0fe8156939f03f404249c9823e49ea4dec50d0d02106425e494b8e5a2494a60816d129526e644f887f0ce926d643f8850935b0eeca2b49ab80da01ac11a8182931f26ac49c825f131d26ae1338261121d25c6037828f005603b24b1c8a510da18ca4afc84b0381256e29b86e0929b19a438149458d9e0dca48ec42911e3185431948ed8d921b2c50848e1884a18ca466c57b085250b2465c6e7099a48c43a582d9118f223435f489d8146133644f883309991d3634e861b0ce9129e1e2869701720c121fdc01d26610f4e02c80c28553095c117c6eb12e104e67ae915508f2455a099c867111d026e04d81391fa1028637288b6813b17242fb409b84de027439a921d013a08bc099809b04de25b448480a10b7a0aa47ed8a7a855325b4117890906b6064c1548ffb15590aa64b680970122006c04a802b01261a4c55092270d1e14643128665133e09dc13390a6814302440498a4301463d342538a7a813b026c09c826f02660d6c1e983fb1486274c53d896d119a025c04880870036025401580931542267c13b8267213e3f74892910b032a065c050809d054e0aa43a644a783263f0a1fdc0df01a2025c04885c107f62ab434988ec87f725b446582ad13a629ec44f88f10f9a1cbc0c9890907860fd4196899f1542099c16e43d3813604e44b6813306b6299437483d307f6227c43f84a7155a0ab439787250d3619dc30a8aa08da71bd430d91f8894f025c04a86930d1e184431291f90dea2aa21fdc097012614ac29693f914f50f4e06f80d10a4a09bc04d813914862994016801b1542113c215919a86bf098431c435d8dea09f4369434d8c261b9c8fc41398e6609bc90e4133813609bc4f389ce813f51e42fa409b84de063c04b834d07a60fec78a88e1137a25344a289b5118e1b940488087012a024c0c9852d0e1222d43cf925510ee4ff42c8809b135a028c2538fbf1f6a070c0e082a9027204cc9bf889c813713dc0c988c70122021c04a80930b7a24744e482ad095e3efc83088f10136027c0ff86cf06be0d7433b873b0d421db24a6c9d31372064c04b80910036025404990b51f860ab405182d7139226b49b8909e929714dca37493d8a32183a48ec097012200b400d86931e89245e2e4893c91b310ac31943fb845e26f41fd88d88b5f20fc2a943fb8de608bc1e180910126) (ReplayFast.packedGroup 6 0xf0c39783f695130c8c1474a4b811604640fb929492c71bc430989630df5060631f8a8880c301b423a8f2700c20604525847b21063d9c036818100c23c9c525847b00d6420c09790fb20ce4212525c06d00d604bc79984771e623cb4525948300da01ac0979066a01717140f55009837a44aa803c5c10ac93fde0e480bc9fd307240d64fe78a5a154a7ebc04123293f2e94182809f1351e42fc4f838b4a06b27bbc1f11eed3cf691c845e93f302240478fe891a324a4468813b121d06067938061025e01bc4fc847b1f0606048b889ab1f96463c07c829b061e3ed489a901525ed06067c18f2713f2045487d85db08ea018423d8479217e0604793812f23823f9c79e9047216643b40308f27007611ec071806f22ee40448e88fd70112100c95b8755294a3ed489e4f83a1f6018423a811b207a19bc8744f6fa1f6046a4fcc0611e4e04bc0358f6f08ee27e47c2909b149711d4013801914963f7c22449f99e4e3dbc09789f91f0611d407280d30a42292e038806d0aee417c2e4811b149615ec2bf8a8a9edf3c9c097806d00d63dbc0c14f7f8e5a183a7bbc0fb251d3dbe0358f891f193d4e1f185f910ca202279ec0e501a64d0a0c0d0a91f120602474c1f1112b045496043ef83fe4b02030c3ef00e20184474847521d63e0c7b3406191d20fbc23a80711ede3ddc030918900e246dc7fb80f100e201b483c806f22963ed444a91191e7a4bdc1be918680c311d47bb909111d23c9c1f7807100c23d4c8db905105360c3c95b875525323ed4899823d050218ec3344f5380e211d407280d300323d4c8e38f7f0a4252a42fe4fe7804e0064267920b1f6f50bc22440619f6e03e47b7803b08ea01c40309051256e1d543ab92a30ec63ed480480270032401c262844a80c304bc07280d3004e00640308521124a1122030c0611f6a2252030c4cf098a03e401d80770eaa1d5c95187631f6a3f9c187900724360182803d14921cd018603880612016401c0ff949e9f6f03e401d807108ea01bc0368019004a41cc14d907f00ee1d5c3b191b71f6e42ec26280a905a20b64139906ca36f424407280d300324a8426f94a8a2570b6405250e780e201b4836912b022a4f5a7bbc8e907de01c47c48f76a16b170c2b3505d86760f8a7c4d03d1f0717fca414f7f88ea01c48e3904721cd180617986009eef471423e91b49edf0fac7e54f5f83fa41da7a9d1c709be439a0ecc1d90e3d3cf6038830f0636461a0c0cf27025e01b403581809e5f175c2934895a16a01c444a829922313c6608a932291d327e4793460180324da21f7c07100d63c9c7bb83ef1f1113860de84e089cf0234121873a89c303cc05343ef87de1524038806b0aa241747c143ef80d601c4036812f01c2008c8db8f5f1e320fbc79e81ad0392060a1f7c06b00e204bc8db8f5f1e3238dc23a80d30032139c05e80bb13f223a4270869700e201b42bb905f148a064c4ea83bd0e3e0fbc300922289c301c403584e11f0d23a682f88e893f301ac036812f0305139e035807100da3cbc08a81f725821e049428f5f1e3204bc0da81410092011c7c18f5309ce060a4abc5c3281d139e06984e700d601c471b80e3004e00640ed81d90e3e0fbc9698f6f281e27e422480b912ad3d7e035807100da3cbc08a8f5f1e7a07dc98291b09ebf0104035807100da3cbc08a806f1ebe038401181ad036a05043bb92a31efd46de038806d285e15dc2e485d50236292e525858114c146c602081bb028146663bd878ea167009c00c85bb21653dfe9eb8f7ea32b06f49cc517f808203cc3b2517d8b82159a8bcc37702b945b61be8886a2d34e5403b514985b202a28a1c8ab0dfd44fe9b3881ea24b3f2c1f6c3ed2779448e11e827ea21701c403686db0af144063f183749e4f3c9c87dc5c9290543b639a871f07ce182a854c071215243ae8cf847b234d43a603590d71f21439e8db847d2391435e23d91d4a197099c861c3752183268431c50bfa1223bb23d7c3150f5d42ee07280d30a45411e07280d3208d42de14c92f693f30cec4fc4fe7a16a03e4038806f22023f9c01e82d926aa221285ac32d053622527ebcfd723a542ce2de8448a15301ac7bc47d38f521f4a1f2c3e52781429e29b944ca14343a44984f279e4e426e2ed9482a12f1aa43925091804e0064377844ca08f13742915041834e40ae1b083b29e4f3f7c820811b151611d407280d300d6292c2bf90472082046c5458a4b0afe3c9c23a902b08f211d407280d30a4e46ea847c4750cdd422e2e093c49e4f410479380e501a611d4293908aa11b1b2c1b8508b80e201bc035802522d63e1c9fa908d22654146038806f22d53c9e793807120a2413a82ec475205541460388f2720a2422c81e4f279e4e410423a905d1ece423c7da9034a11f01bc81d908d853224ca82ecf2708f6417482a908b80d601b4833c5ff03053c9e0358f2720ce11d47b38f24a0cf01b403581830bfe3c92831c81f257648dc40e800b258141062f79040a08f149c7c65041a08211d407280d30a4e411a7bac6db0ae93d967ba8f64a08f046c03590671f194106831847b2082411a840c6130c6541de18d87b6a08f418c23d904708ea046c07280d300de0094293917127ea44d414c8940a0c711d408d906320cf16042bd8fdf14c1418e07280d300e2149c8e2504788ea039406990470a4e)) (q (ReplayFast.packedGroup 6 0x5432a18c6f3286155fe40183e2aafb1bc4965557b8d361aeaa23c5b5288d55e63958722aaef14dc2b851f1a3e222943678fecaaeb1b2c46255738e1e1c9aab8c267286555be10b85f4aadb04bca07556ba8324d9aab4c9a128a5559e133826316a1559662a950f1a3d558e133954c8c5318a4370556184ce557e1318b58aabb40441d855598db65562aadc267169d506ea0d83b4aab30a2c330541b8546506aaabc6dd0761555613094ecaaa704bc0e1555180ba112aaa7c25f17b555363759432aa971bac6fd952b18915526926950caa8f099c1cd55458dd63444a958c06aa870d841dc5519865a5462504c263141155062d788f090e710a448e85af8b5e21caa9fc26704c62d1aa9ec4170ae149c62e29270aa7748bc4785539885610a46d755378dd247eaa9ac05f089954ce296951aaa6306341da552f805e0b22a96c57d1a4154ae13394ecaa531b5432c439b84be2f221c7c361135a0e6c808838eaa4f007c966552590be228a3a3c3550dea1d1aa91c6f118e954862be8cd2aa3f098c5a6551d93420dd2a8dc6e921dd546610783e2aa2f1b9c96555158e46544e34d8674aa231bc437d550f84ce54361aa836eaa171544a475101a2021c22a84c26706e950cea198708aa0f0eec81542e3a3d60b8a2aac57d02761552a82c0570179540e10b925aaa030cb418054ff8afa2bba476c57d0aab23b42aa54fd885604eca7dc8bb0fba0dc441f94f98da2155aa7bc103017953d61319452a9e7026418454318dd650122acd4310ab153c62088509097953be34d89b8a9db1854a75d22f0c6926e630a89b8a9d314042934ceba5920dc41aa8ceaa9cf130c28084f0a9cb00c426153e387824f8a441c88329c7219c47854e18dca1b9c66e54df8e561c9a516c0611459537637286eb1335536e19082cea9b300bc01882cf01d6130a73fc84d1cfd535e0848084a8130634a0454d38afa4cc2a68c6ed0e621c7aa67c22301d9533620e88f0a98f1cbc39154c58dd6533aa60c50d065253028fcd1f90d821b0c33d89b50b2947e645a941b24aa47e2a61d1fb27f953061678033098552f62a18034a973059c2bb54b782c200d2a56c2090df304940d645558df222943ed88390aa952a60868526a033406437f54a5914a1bfa846c74b11322294926908d0df5528e286949d8832130aa46c2170389521ea0c81c4a8df184c822546b911a1ae2a32c225073e0fdaa2cc217167d50a609d9428a8ab00d41b494518a861b82a27d42d114951360b5812d8a8604b2a14c217283f24c4a03d45907c54fe60108274a7e311ac88c53e7868a0c229f1c6ed289d14a62fc85290dfd4f760718034a7af1b943748cc4a7ab080c07653bd80be0c229d4c26324614a9e03292a6a72b15ec2be8b1aa70b15ec2be8dd2a6f70cf4a1c537184ea0c2250dc06114354da63739342a6cf085c0df5361849a0c9c167535f891619843335355840608e22aac5550da20dc29a1c61528354cc645b86fea64715ec2be8caaa613085c7c4516981ee45a2982c0f327b940562869014a01303ec8044fd781e63f5a473c71311cd1da607a8768a5f314fc5514a31811228c297bc0f7043922c60ff88b0a313042c8c44f2d8d2a3cb28d8c11723614526021914889cf019c27352e38dde256a969c22d28a14afe01e949ca56f043ca4952a18e5a530294bc11928c94a4602093f085670c5c15948b9840222e2450c039114146561279194a517082c7c144e180821382811c5c5204549b608194a8952716e45495265840e4ea2931c10326c1224e0838892910b03c4442524987760eca2d1c20b0b45491e398921c939f01344e7524184161832919c05526f548b63419248a4031cac39251f5864e47d251bca37240202fa913c44b0abd480600f8021059203ac25e47398c7e1ce28fcc6cd0b29474e2d586df076d4726045808d281128de06b80d9059200cc25e49978a260ca40764679932e50a216fc67905bd255613382e28cf319e437594069247091414642e1a3d60b8233cc9230dd61c3451b8693152e507c33c4923a392255434a8697147a4ffc30a888310ce20bc49151c9811a022413382e3132f1f44375870892ab2554349896927fe18544418867105e242a4bec361071d20be131863485bf0b7c417897d0d2e4722417c99105be023c04484cb105e21dc9ff89970d2a47264a4833712210b7e488870d147e022404691c90d76252444687c905bd4746386872485bf264413082de8cf3023c0468a3f0cf1472634a8991132e4ffc440888d0d7547061309452a36f0c8c14951a5805e007413a519587120a428c4c3eb0471461e1228290a2ef521c34543938dbe0e4a8a5c3ff08b544f608180c0a2570b4c99e4e978a1a0ca434286b68e733a5c39c49d98486276288cc53f0bca15c2876c5e512cd43ae3968726a1d3016c0a950e7a34a46ac3399180a1af16ec2b04de9a8a618d430a8de8a17f041c1a750b3a1663e4285dcca51b6e04ec58b50b3a1ae471a854c42b08522e9a848c639210b04cc35d45a38256168a83fc78502b941e60268497139d41ce11e831b04fd41b607e93e2a0cf14e42d550518416512a823c6e1081e40f631480348a23193428850158d0a5282808c24d248d3d9e09585a724f53cce7998f671596098c5664f6784be09845704f33955e2b0c1338ab09e5b0b041804f278456) (q (ReplayFast.packedGroup 6 0x190c32086750a6a14cc02384e709ea206c22b4a4f8dd63064a958d8a816b3f34395921d0b8a0efc05a44c989922ffc66d86e71f9a198c66f8b6f245e4702264c0170e5613240c681a7084e1c9c2e48a4f0dd2573460a4a4f997e2fd45b286e72aa928963ff8fcd0cc61adc9004a238c361bd434e88c984fa190a3ffc72b2402154e289872689931cac00b85c5077e3f3490e80b5952610fc31186df06ce0da42ba80710916118c243923f09d2024405a803488c3118420d443f82e205d40f24427887e562220fc5eb08ce15da00bd441002d0d7613388c8833330f4a4840178dda222c0cc801719b6317c69586eb11324934a86825f17c5005e0cc801706ba1bb444585530ba61ffc20f925f152637ba20fc6eb117620d445a84a92bb61324265808b083a109c20f9589188e293c688835526d51ffe3758a228ba7497c65f4553994a30b467f86eb0aa5066600b835d0dda222c0cc85d30dce1ffc44c924d10ce28942128fd124be312a512cc3f2a1e34223ffd25f1985174e3738ccc8333005c376888b0332174c21285ad8dce54ea0ccc35d002e0664373889910ce1ffc2d6952b184d1ffe5498ca083331b9c376888b0332174c212869989524ad22e9c6e71132493443385ad195a3414a878c348b5b5334ac441998dce1bb444583bf116a22649268c630952576c9a1818d05460ed200bc35d0dda1cac1df8d85002e37946e884230af654cc34c8e0a802f361462186e90dda222c0da83a3033228942bd85ad15261ba444c924d117620d43a588610af629ac68d8c5114d237741aa950d08460dc4132825b1f1217cca8d84c9026a084c27b85d30a5e1ffc00b45ad8b5a3322512c6ed111632946168cff0aa72264926950d04be2eba0ccc6e90a5a06642a98cb31447341c61d9091113106666528dab144a288c67f84a906aa47fc45a8a4d0b9221dc0cc95790d8e544a621c6e91ade310c2bd85ad1b1536163748d851c1e15ec37495d89c1f1bb44458ccc9b0b1bb44458d851bd31ba444c8867123936163748899249a219c6318d1d885623c234cc5b90d321c7a666cd01186255c46544cb789521322631cc2519f2543c64e4c439af635bc2a98d9a919715ec439435da8821bb4445872b077e3f3433186990e3e170c2dc88cb18c60d7465d8c432c1637ba631ce0f17ae333470589471a390d763748c1506ba57f45e9937b1b1530566648bf72aaa2d9a465c8cb182a2f346fe8cc31b0a312c1319584982b583460a86eb2a96571c1ae4c15997e2fd466086e70d3a412a465c6e9182a232c44c8867196e50e46318c5f0676366a631c42b1fa218cc3098c62996f2f046f282631bd1232e65b8cdb17fe10ac4654c158a5a1ba43958c152be60d761ae952b1132341c848cbbd249a560260ac52d0dd2305484895fd2bf62feaafec6e9085654ea848cb5f192a2fbc64b842b066e098434e9090982b57f460a560d9b06323c60b960b8dce54aab04cd9b2a7e326260acd7b182a54ac64656078dce53b2aedd25510ee576ab02c42b2a810b2690083290591580e3a78806ac0303a429055ff8e5657caafed5ef17e555eeabd9200abf7412c8ff95f98d3657de2e49578abeb213c42888a710fe1bec3638676abe7504c8ff55f181d21492af7d55d209557b62a08463083557ae19d8337173939fe73f858eabd3142c25f55e7866e1aeaaf2c5410dc1578e28084beabc34a1440d55cfa4aa164261ec84f10763f9a61bd5cf18850d763758c35187e301461b8b4b187a14b41aa861b0d3a0d72aefc33b2bbb0cf45a755db8952479c2c986cd0b9219d434d9578abb31d2caebc86123a617caaeac33d16a9571e25486eb116a21dc30d86752abb1a6c9004707873a1c1a8e9c5c929bd222e39583bf06c25574a2b8727240248b4ae3433990be222a197c339065e4c9251bca3718360cf45a84a3786760cdc5cf45ad8e9621840d385b9077e3e242f9820f0b92079c8e98a370b59574e28584bcaba322ac43e8642ab4b5694a4855158b925452ae7cd0d06aa0dbc12f8bc48c470efc1d94621a82616420ccc6eb11324934a86804706aa22ec42989930c4647fc43d91e703f6188408b8198907b56942c745538a5a12a42bd84230aa61324419883ca6d71bac38487e3149a0dbc12d82d723f2045c9b591b0a5971bcc965419983321e443a055cda3f65242ae5c167072d562eac59456ab9314b48f355c78ad61b82ae2c4a923f1501638487e306de1b2ca024a938bca2a4aae1c1672ab9570691f8570ab7f0cdca1c55bd866e0b72addcd270af6340aadbd5b71b0156e6704852d1bf14c8e9918cab19ae15ec6625323ab724c8c2c08c9eab73328c2bf8cbcab6f16046b455b59a1e15fc67e54d58122025c06880df29a956ceacf83b0a86f50dc45555b181260eca938c10d24e156be04c84ccab5b12fcad5c50b0a1a55e2ad4c6e52661569e1d983b5012a567aad2c5c911f9568e0498095076956861df959f006a068c1d9559f86ce0da401a559d812602440f45599876a0254acc54e7a9ce13baacdc321059156663979253076a565e1948724aabb0d84aae8396ab2b0ec491686e0a50f0504943821cab2722d492a91e6ab23102c25e558fa73e149aac6c25f06dd562e0c682a323f156262e193c4ab0f06342ca55858dd6226444f924d0f9a54348ed8d152b070a8ca2b558184be) (ReplayFast.packedGroup 6 0x316e392832918b60ed409481aca59f4b3c37d561987ea585e1929496ac2b0eec1fb561382ce061a9f3c0ad27cd584636f8390ac1f03f405f560d831e06229eec0dd27b958263c68756aa9314b42ab4cfb99f65522b01c5c3029a5672b00c20324f5286e50d80610afa288216ec2ad05b957f62ea8966abf714dc82355d98e2207aa2a3c0972bb106960d28546868f03ac1a355f386420c9434555df81aa5802aedc33505410d1e06c8346abb3102c01a55cf8976142c2bb55b7ab6e35042bf8d50ab6f15f4adb54b7830601b4a5b5597ab2e3002ae3c673056956d620b84ba99f756d42c08cfaa7af1bac9eb55c3839207340c555bb8a1e11ca67ec397074106860d085aa99f733ec67e857d1a053ef6ac286e09edb00ec03c4f519eda3d447de90fe853f097c14f55b78b0234f2ad2c25f258d565e64482ad19c556161b19584a6a701649a95565986631742bd8c4caa2714fca894f6daaca3db2ac2c365006955d62828520aae30cac1475565853a0a5c7ae51859efa461414d9160aac7150c1b286e0aabf170c29e803502921582aadc167154615dc2a08472a0330d5c80c555581722402aa5c16707295526add8d16aa8b55146ba8d870af6365aaa2d5b70afe15f46b64f6da28e3ef47b6552b86d6103a9abc12126ad533e11494ceaa3f17149ef55138b7216a220dc5410835049e37081270ae93b3676694388a8f151c2d5550b84fa31928ecc7bd23b154263758890a9df326c19e8b70a99b16fc9a4546b8f7e1e82013c019004e01ac038844f0935512600b85bf25414306860836e8cf70a8c251867a8ed301143b4543f8c2a19d2a02c26123b542162159084a54308b4950536b84ce547a969c7310bb64b4a9acc4a9262f1b9ca77930694df14b45378590a4a7573c45a50918e6250fa842c4291b6140f6214835e99ef10941af4cc3885610a46d34c5bab2e0ec2625cf151a4130262e185609537170c625435d8dce0d724dac675136a164a4c9d5750c69189e37084ad8c4e40f21e7c6d10b210f3609783cc802f497c00b43cd883a159a1c7c05f26c909962a0945e802f264c132801719a20efc1c795c31a410e3e372838f18ad099600b899304ca0e6e2be95a884cb0efc65f82652b863442132c6e5188e2264926839b2a19005e4c98017077e37fc37482652b3206340d38e0d23f65692132c01719ba38641df95c318c2387c3748a931c1a1d2c4018899249a22ec4298d9d153e2a6c5508d2d06aa5434526826504b604bc09a833b29160f8c1e683cf041e0864604818d095a4ff2604c3bf03ca494c1da870f2b2d264e6618cf71526421437383bf2122316c5fc8c4f0c2a14b4ae18c090de6264a848d085198633dc54983bf21223354ab195c31a49424630a86e70e962264452924d10ce4c5c663852d21224d0e49b8c70a62f1b9c13395092a1650128a1c6e7240d42468159457031a0a8c45d88b510a621dc2c88d850ced42166618cf71ed315f4707c6e7266133de3738017077e33dc6008899249a570c7b48c0e99ef383c67b86e720971d2c44691e0a03f17243944e0f9986383c29683bf2b3223f40c685c90b223f46429944899ef005c1df8c9b04ce1b9c44c924d2b86543467b4e0f802e2a4c1df95c31c1d3da6aaf950c9c1f1b9c66787dd2ac9382e92a94909c0321c48a14de58bd61c8a661c3bf1986570c6f28c6d2a8a34526f2c6e72595367e0aa87709107220c2574d958d921bea6c2c5c9199b1a6c3944cc38dce005c6268e012a563312631ca010aad317eae787d8986f10ac2148da891174d64435438f86aa2264926958d17b5005e376888b071e005c6908c371bea170c6688c4b86aa30f6ab68a4c986f0e3c00b8c570dd222649268cd12a9e54321c7c0170dce30dc62d8cd504ce30f41c794331a4930f600b8c371b2a316c66a83bf04ce1b9c44f954d0f9a3494ac191da986f510400b86150dce30dc5fc889f10e230f2621c33d210a23da61fc86d0a6930f64178b50986f1b9ca9595ef192530c6131955a9843099caa44bfb831a0792465c57b1ed1188e3a5880320b9132619e8a68895f185433b442784c612ba170c39d24390b2619d82e0802f510400b82c909921bac213862318422fec61646238dd63074a1c83371741109e21386230dd6232c5fdc74b28722184446833d0d721a6cabc85c90be615ec92f8b4c91971bac61886151132219c4178b488c470cec2e9c6eb2871109e61a925f084d13262648c9517f657bc37485d28993132431188cb24be2fd2311c6e72bdd132692f84c885930efc0d3862305920ed2257d50d134223da256c4ad095e4a52610c6eb2bdd231646288f6884f30842138c16986b1bac1338c15913249344338bff86de1b3c31a4a69a62e1afa52bc33b23c2580c1ef4a4f82661afa465cbff17ee2fc429688cb17f528963a58535911a55ea213cc191826109c60e4533919a51aa164c3670591139e19492008993322c64c8c91192a323c213c57b085214b4aa040b5913e185480f4017802e1cac376888b077e11d426484271f9a198c05a818d034e289490087270d360ca42e483b106a6139c29986eb1176227c429874f2922577c35d45338a66366c6cf96091d7114ce37595cd149d139e375889909ce49345e68a571bf9139e375954b149a226444f95450c364934437887f0da6543437a8677186e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5e3b184e09b6b07d47eb4b159b6a04ec58a4f039e063a42b84c5ef0a493c0e2f88f02ae0f135c22756df893a127cb6f970589be4fdab81c48509163bbab75c6ed2dd62ceab80c763014d5bfe3768cdd02762ceab7ec1fd11295bee0858308adf304ec58d52cf8de64b3ab7bcb35027637e2b23d6ed2dd21b5cb2380ecadeb1bb437793232aca099cb79cdff270a3862b77c57f2ddd5bc66e493851b6d5bbe2c08df4addb1b5c10382050ae55bae3778b250afa2cc2b73c6d90e2e5b9ab74c6d7131d5b9ead8818eadcb2da409d8ac0adc7144c2b856e18e2a1c5ca6780ed020207aab6fc10301fa127ab6ec7150e161474119860ea8230124a0849b5895226d2b6dc357055a0eb232dc65b0cc211ac33756d98d2a1894345427385820b1413948c98dea23223dec7bd053d57f63ff94df24020eec39795fcac330ebc920959490bf217c3ec55fdac3257f2b6bc69d0d715b5631286a90d155b4e08f928aaa030f1c8ef83df05465402b68c3c7240d12be19684aead9f1bbc1e293ccad9b598433056cb84c223dab64c4170b42130ab63d0510b515b161338992947750b451d523d857a48f2b61c69b12a15b063548658a2673d5423d9132a6e7007c9b956bf80aa030ab4cd699281d5af61318992ad771aa49d356178a26585ab5cc6a92af15ade5278638ad6b17b439356b384160ecab58c6a90cb5454629f95b49ecb45447b28f58a2a3454414d8299223d4546883829d22a15abe19e8b4ca27744cc27e913a8fa703e4186823f007a0b4c14e83410fa609aa872c0f721c95ab603180f9061a4c92460c3dd06222302b55c0330056009400f83bf2b655aa612293f4a5eb59dc14e92f4ad4f14dcb52c1670ae95a8e37785b50e3d4a1e08a81f1250d5a8638c871d060959362e1964cac1f0134b07543580ae50d2b4fc171281d5a7629b8aa2911714b430a842b0c6612a4445569b924a16ecb4cc05d0abd584e1ce9612ad2f1a5416083b507621b74094928b0d1d001e16c8015000e1ec43b187a9229209b430b8421208915962e18564ad2b1c5c38a81e48e7313f439c569387d61df2b48c0f100f5154e2a986b6ad1f0ca4167568d8dea09f44dd4753a3be0f1c3a94e778c0e04343054e4b8dd21d2a724ce4b1cee06f47244e4b837606dc725568b88ee0ffc12184fd03015a265f28b7104ce2d62605c25f04c233725f6cbed18e6097c6054bed84c609845f6568780a24d929cbcaa112da099c4cf422181e606f42709397044159de01e9676ad0b00f403c562f853658bab41c02d08955a0691593f4acff0954163567d849a193c147567b8b1206b297ad2f5068159e61be815cacef0a7403b56758eb6211c2c15673880613d422c5671807201e2b37c0d501d2148aac8c5012b2159b62dd860eaccf0074b33566b86b60eaab34c08d01163efab33c031089554ae01980312a5559960288274acc71cc43075661849a0c9c146565f820e4b4270ace151bf615f470e565d891a0212b2dc5370ae5596627f85f2acab01940338386a6ff0e1cb2a806526fd595e1958292a3e316d48764993a3e21b1c4c951f1a3e21beab2ac383070e07f496056538e461794b28c50b0975593e2e6819b0f1a2162099c6b9026618cab26c53d0abd592e2a18574895f1854438887f095e18d2ae0d2292b81592602f8546a8871354a2155138bca544a05ac6e70169473e27b84ff239d468631f91a0ac8f1e0c2818570ac8b0b0c15c8016a557080c049810d255507660ed81d8ac871a5c1a45641839a06b2980c063260158fe93b8290921b025404882ff121958f632893beac7700ec08b81b701ee066cb048078ac7307fc44a563789f63c72b1ac095064e03b2b19c4f50806115ab18c11703de066a9dcc47d098e4ee2b0ac5f103ea4bdaafbc12525151de601d8778a8230ffc23b855108614cb6081850109aa02f401084ba9eb70e647ad50678b6a419a2fad4130be93f060f9898a951703e403d4a8584c618e21e4c3c907bd2a06312919694fb0f1c4ef4a2189fa08f40c04a03827624c24efc3570755262e07b821b258601e22bcc07100da14fc2f285789267262c49949bb86b60f1c1c144af895e095c15183009317262c5108a8b14fa098c5018a850c2a23dc99688750de61f8c4dd92c71f82277a501ca810d52280a885c3bd282128860308a21150201c4037811b0cc61724885865c95032a044c58a7d0c26098c41788750fc64b1c4ef8fc12a1a26eaaabc6f1204d50768cb82c12aad465e34a941c94074e9c037807114061984038806d1ee9462e36f85749407280c54595f70235280e54080d301c60d3c501833d23161bdc333518b80e201bc8cb918b0c7e454232bc6572ae151963999464a013010480455fd8e5e5852a8fc0b92a3d508e2e19422a9831a14a604f2d877a3cb28a4c0f522914ade24592b6a52303cc94854e18b6657f20d2c5b903494fb637594e0a51b1cc417041e38206078a831c31f251940a60339028918707cc9f643f182060fc23b2c06520c513ae020876489d313ac38c84e8830318fc4618180ac5f1ed43ad962d80ee0014140501b8116406ab15c0511001501ea0392c88ab31ba42ac56298dce1d2ab13c345068603b24a5c5bb129558962ed8608ac471ad43925437a86e1beab10c33d240d587e09d92c8ac3b0174224561b821a4b12927d24f2591) (ReplayFast.packedGroup 6 0x591c07585e3028a03c407c8e511d8e0c94986935f0a4d05160da822102ea05cc718803b0ef201e400981170eae1d6c73e8811250a211cae18435028a161472896c51141178e3768ed7092219ba2ecc6ed211d145e110822902ea4eec2a88ee11dba3b5cb23849125dd13ae1108175040a4eec11c810d1db910fe379892c844304bc38a870b0dda1bbc275818b030601b4b8c85510bc610fc2f7860b041a059c1d096e707b615bc28b971d1d263bbc22384c5127a088472b45178e2a1c2c307860b0a0a11d4b6e85170dc60c2c1918e6d064a3a4c7218ef91d7a3c3c07b8750887f04bc275818302ce5c6421f85e31d3a1bb437793230aa204bc275818300da062c38b870b0dae0e84b7388a92e0605942b885050bb122a6b8c843f0bc63a747469719087e22a42be8f1518e122a6376843f0dde4c8c275849f025e060cb73818b2e32178c74e847504ae15440368b711e0605840b28299053a1bb41d087170e263a447678eb7115259847408fed060d3a763768e490afa33745b88261180139265b48cd104c22fe22f1c43f2e32154409784eb03061bb437781670bc609c47538e9f1c924c8c2488ea29c931c54385860f09225c722f1c12f09d6060c036818b0e2a1c2c37683a12dce178c307860b0a0a0834b1386e28df3017c9c3844c8dc71c2c38b83f88bc704bc27586ed031610fcb8c85510dde4c8c7468e9d0bc6335c6688c710de647ba2f1c1b5025e060cb7386ed03160e842a8806d0e2e1c2c36b857d2dfe05840b285710dc6392437c85e30bb11b8e3768b71036a5b7c78186e31d3e4a9402b82751d9209149ca46e38dda2dc40da805909221b8c74292a504ea3a24122829b1d0d1b8e0da86d50dda1b8c38981b71d023a8ca76928b25d61a3c6714f039c6a124471e4e9d8aa21bb474e8adf0afa2b9274ec6ed074204bc38a87170dde07ac7e980b31d3a00ec71a8e2b270e113a746c43f025e13ac0c186ed0dde4c8cb73818b074201b438b870b02ca119c2ecd62707f110feb8c8551025e13ac0c1818b0e2a1c5c376813b027a3f041d085d903d610fc7468f031fa602cc74e539585363aca74ec7170e163a7474f82f507f13a761ed86ef089e111c019847504ea3a72781c2711d3e4d4c7514e8d83065a5410481250e2e1c540f596e70dda062c1d0806d0daa1c2c36b83f91fda315c2be96f51e0615c49ca96e1261a0c2c19286611d1a199c9a9849ea72b1b5438985e30a16144c93d8689002d3c0e2b78f029fdb1c5436c87170dae589c17583b124f6178c2d485090ae13c0e62b857d1e065c0cb7a4c57aace553c62b4e8d9d1a3acc7788e351dd203dc23d875185321ce22eccfc10bb213acb8c8751277604ec7f696eb04c65b927f6c6ed0bde15f4b758b3d84c62b223a8c12f030605941aa96e70dda062c1d0813d0276154403681550db21d442f7857b0afa4e54b758fed0fce53fc36386f50c6e2cf443a93f10fc652b49639249160553fe3768ac907b61b5438b870b0dae0e1c13d827d07f23a74a7f8b3c8ea304ec097818303165b8c3a8843f15815b8e37693bb16691d46097818302ca0d54376818b07420f6cb73813d027601b40aa86d50e2e1c2c36b857f0de61d441c3827b04fa0fe421f8e9d16662c54a7fc27108d61984b7196269f8304bc2758167030524f638a870b0dda183c49e84df0cde3bba2ecd71909d61bb4097818b07420f6c09e813b03061c5438b870b0dde0fe4b93843f19f653fc5bf8d2108ea3f0221fc70b0e2e1bb41d083f902ca0584b73806d0e2a1b5436c860f0c16043c2ec85d5263e589c987930b064a196c1d8972524f610fc79957278e2a1c5c37685ef0af615f4a7f8b851a5a3f060f582631d3a0bd41384e9d9c563a147e08e9cae431b3c1b754ffa9fe2bd2b8cc12f09d6060c036818b0dda1b5cb9097192e4e059c1d096e702ca15c43778b7b1a22098cb9557278dde059c6365719825e13ac0c581832e4201b437686d706ee0e84b73971902ca15c4385871707f21bbc65f8b650bd61c94b1397172e4d5c6609784eb0306062cb9097190dda1bbc5e78dff04c605941bb96e7074201b436b85712e571c5c38583f90e4a5c9e28983252c4e4c7c1388ea2ae331bcc37d97271149551eaa386ef2e322d32b94c6ed0ccd551e3779546ae4f1b8c3a557258dda589c13886671d4d5c8638597210e4d5c8e245866eae4304bc275856f03055c7e1fc83a0aceb59d403c4e8b81ee01e2736c6d50e2e1c2c376866707f24c2c192866089d713ac2a88e6d1dde483c7824e6d89d6154436b971d091e125494e8ed6962b1bb4377932302764e5459a857f162913ae37686d709d63a2c74981770aea123c33744eb9cda13ac0bb8ee11dba125cb8e44eb8dae15d42b9971f139e5c7472b8f051cea03cc0849575022a1314275571f891e1234782571d8dda19bab8dc05104ea091c13887170e26273c90a8304a50f20644214e6d8e2a1c2c2f7860f2e3639b474992b11d0939b6084971d264e273c0428e9b1c9a00dc0bb80f3037a4a1c736571b8e2a1c2c30785ef0dda011cb8d971d139e19bc7708e5702ee03cc0de92871ce95c7623a84970b063b844218177254623a473a571b8dda3a4c24b866eae33098c623571784c22fd2b8ac46b0ccd5c4e26a81030a02148ab88c5c924c15c3e2e48570ae1b08f4b85c30f0501)) (q (ReplayFast.packedGroup 6 0x39c149975d01ce0a3400f80d5001e0214128977105254e6e9cd8fb10c9e19447d98fa72e870ddcb988f9701ce3eac7d1977501f63e847cf839927814e6e06a80e7051e007cba6428b89fa3eca007c0e71e22003ca5582931f320a74ba18f9f1f264e6c9e08faa801f3ec4788806303da0354073863b0c9e19447d98fa709fa003c7c98209040a3e8c7ca8f97063e022c07b891f0eda3e943e0828b051a598411d8f9d05660b4419b834b1f3d0a2e07080db1c8e0a2cba1838d02d2518c7cc400f9f62193c7d986511f4e13f4788800f1e220354073828d048a3e6414e8f9f069e4e6e7888fa1053a3e7c1f5939b1f2d003e7d38fb30c7607b41bb815d0f12208c22e845f00ea003c009815f2ef70c7c7d1577981ce5ddebae828ea27f44fcb1b5063a0c63e7a45ec3772cc23e7418c808d01ce0a341228f9904a2007c149869b01aa22f404297392ee33eac24b8658917b3c4445e8fb109fa19447d3539b9f623c4407b8fa303da039c031939b06ee248cb3082931f323e74328864f1f4e3ecc27e92890eb25bb4b42539b9f623c4407b8fa301ce391cbb88f99053a3e7c9cd8fb3063e5dd47d38651051e52d47ce96c1011a3ebc27f92a6a73703a406a80e70c9e4eb41a786b7296a0f049cd577583da0c7c27e97738eca4a9c046800f1f3a117c31d94b4aee33ec478880f701ce091452a94ab1f4e18ec3278fb309fa247ca338fa4aedf59dc7cc576dacc202347ce473f8232022c0f680e70e7d5dae1bb828cad9316848bb96c8aed30c4418f8f9f1f66043c283930a9e7b3cf40ae47b98f72208c8a55767a79611ca9c0c1fd00ca0df49c0881d02be1ecc0088284a703002c0069380a46b0c2c1918f9b1f46090c1be923505093cbe7d980eb01ae13f427f84f91f563e9c7d78fa908de11acbb386251e5e45dabb3c46b247e175490c576585fe0b4c14e8b48aec70f7441487a10ee61ff41bb838b07aa4d347c983a31f2a057cb4a81132e8d5d8611f831505320a02bafc10f1f555d763278fb0aeb73eacbacc48b1f615d5e32a86e0aeab0df47d1575380220a02b3ccf9303e241fc24b8fb0a0ff483c7d28109010a41fc7d396e5103e48dcb3c8fa2a0ff01447cc96e71f263e840bf8f9703e23ec411e80210a223ecc18e8fab278e3e8c31d837d20fe0a12ba8c48f0ca2516c239574f80360344ba6cfb1010a125c7d5574b80d6041c076574987465d1e0da81aaae8b07cc1888828a513023418b881c85074a24141574385323e841c58f9aa8c7103ca31574180de391cb3b80771f3200dc122803f006a103c7d2573f83fa3e841c58f92acfb0c2c186830f06263e747cd967d1f655cf61698f9cae77093c1269646ae735ce400f973b01095ce606c97392e77123c7d85739806611ccb9bc6511f615cd696a973387d63e82b98c17f1f415cbe1c58fa0ae5b13f422e5527aa4e0212b95c9231f315c9e28596c8ae4b12248f75719852e0a6c7d88f991e224ac47d55591899e5642b8bc5a5247d5c5610081f91f5e16947ca57079f2615bc7d747b78f6e3e4a805c3bf20155c0e14e8f98adff05dcb7acf112ddb11ec7d656eb83e63e8ab73c1771f415b9631f83ff09fa117ab71c2f526a55b862438510adbf0f1405681eaadbb46ec23c8f8caa4b36442be8d828c8b5444a928644ad8315a493b46458c261912b4ac0f70435591e1de83b0ab8715f4649857d02762c2288acd87161e04ec64d4c1b982e306c2be8c22a21b05940c341a18b720682884d053098e3eaa15bc3a7056d3b7e76f91090622443276fc30d062e4452730c16f1cc23b7aaccc02108e5553e0f8815caa8f017c22749fd81e227f2a7fc05502a553b602c86ef29d953e602e8152a9db102cb8354a9976a098c6554e61828a39829cac1451e114e1e0a28e22a6bf4a3c3b2801308ad4cee894916105323df2986c20b0b3606ba977c2571e594b865af953f1741480e08391ef80a60212847c01f00661132843c13b29f22932812c21724dd405e1dd95989fdb04ec5264fcf86763f0637289389e07024404a934e93731b9c4dc4e9d8d2e480a536c097012a29b246ac8d5202d3a467e7908703764092746c21712713a061b095b09cfb06e410e4e6d880613d422f4e51812a024c58a4cfd812a024c99d4b1587760ed249ec6252d8124b6019803106d5239e1de88e7057a56ca473c0350352569a454c2c1077a3cb4450c3070ea3040405e46e38bca1c8a2ecc35902620dc228bd2e1110908861108cc489d704ec5594221885632e204dc6d90e2e00ac04a801b012256c4473809a828b04bc36b81450bb208840c38ee1091e15d2110c5d9028a4eec110812f0dae13acb76857508ce145a275c4eb0bb2051437686d72e2a15d22f1c0f91d9d13ae110817f09d605147218e751da600ec07c85e28bb35c742ec45178e2a1c5c8c4810b2b3a145a2ecc221028a4eec2ec8f048bc701e43aa92a32dfa3b9a2ecc6d70ae615d428794a88a2f1b6437683eb261633f2275c1452776088436b84750aea15cc28785d929523c12114c6ed0cde3b820a2c22102ea3b741108145045605d477093bb0452154458a84911dad08a61108145046205d437781672dce591c11482711d36551c5b29717197d08a638b870b06860fd20a2c1672dce08840ba84eb1dba08840ba81731dc238c42ec8517045208149dd86d50dda) (q (ReplayFast.packedGroup 6 0x56e0ad81611f261cfcbaa8f9a8e7f5cdc39f4f2f82c23e4c014800f1e5d1cfe018873f2eb611ca797c10f1f464c2c1be8f9a8f0b150c0b0876b8b9215ca0adc15b0e7f140c7d5415b803a5d6c7d5815b29ae3c420adc76b1f3e05a4018975b08e618ec0f6815b246e58bc39f476b9f5600c4bad8473004600a4007876b021e222432f930f1e5d056e0b08f930226056a3b5c1611f26044c018876b06460c847cd8fa31f3a3eacbac84730c76274c3c289d88ed705847c981ed022600c40118029001e391c076974b01de042c7888f9703e2055c0af9237011600043ad8f9500f204a4095876aa8cb0c8c017976aa7a307b4089802f02be4e6e1bb8290825b0d9409653798f261ff43e2878f0f66090c1be82b304fe0cd49a6476b88ea22fc7d8415d8ed64c0431d803f02b94bfe34086e0a5cb141c7d552df9c8e1b8496cc64b1f6107b60f6977b1f6507b60f6830b005e5dda329c6530dc14b163338fb0a5730d8caac8628a50713f427c8fab1f4e3ea404b8888a5030c94076834f0a2623f21eccf9703e20ddc07780d11f3e0cac007807302223e8cbb483dd07b23ec43fc864f0eb252acbb751e983e2044c00194712e8e4b9215bc321056d41fe14d8a8aa0ef5cd47cb48bd892e043c007806b2e9e197c7d990771f365cc47cb85dd1f5e07d445e5077821e125cb2f952707323e8232fc32525890a161ff84fd08ee18ec22c88230ebe00fc7458f970cbe3e6c14297191f3d197e01f83ff09fa11dc31d845910461d7c32f8f9f20e703e403c465f88ee00fc74592d91f2d0a1631d84530d365cc4788810f1c8e3e6c32f831d20e60a647d08f990c0a526417b82e705e63e8c0758f9d0bfa090c293817509223e4c7d2837d050a4ae4b7250738d363e6c31d8fa10c0a526419082d12db23e74410968b0ce63e94ac88fa8a0c708047d150299f3a08ec80ac3192b8d256ea5a8f9a8bbb3eb47d881090a0a5cc47cb806b001e17747cf974f01da4c2c1928f9b1f463ecc0f988bdadce41fc7c945dda41e4ac408485050bba3e9c035800f1f4a0ffc23b895b1f52025c0768fa12cfa5cc47cb80fb065a3e640bb8f9303e22d1427e8fb306560ca47cd8f9d05fe0a5c45e4b458eca115a4adc5dd1f4e3e9423b967d2e623e5c07d808f09ea3e840bb8f9303e24d7a45ec2d3169117762ee80211f62487c7d545ddab76177439fd7371f3517767d5856f07ca3ecc2888fb0880f4a0c4ec43e5ae6259e47cb400f801e3eaa1bcc31b2701093e9c08fa283db3e6c18d8fa282bb3e949df8fb0801f3ec40ae8f112e623e5c0078f9b1c8e08147cf830f01f607b2102c49701d20354073834b2782149c8f4966e83db05747888497001e3e6c1f28faf040a093c045800b1f2a08247c98fa303da0df41bc43e587ca08347c943e584163e547d1800f1f360df496f83798f0a0de2102c4fb040a3e9a1bccfa3001e3e6c0ae8f1125623e6411e849701ce41cc14282970c763e847cf83e527825194336424f82ba3c44b738f9302ba3c44b988f97001e3e6c8148fa283db07b4960415d82ba3e8a126d23702b1081627f84f71f66101c7d4415d9f62003c7cd81ed01ce0c6c0ae8f93041208341028f951f5e3e5c04580f7049a3e7c1bc85dd0f42093a2eec00f1f36019c0f6949f10523ea427f84fb1f663e9c2458407882214421bcc3db278109360ae8f93040a3e5c07b820d1f5e003c7cd81ed05360f74126824f843e17c47d6424d82ba3e4c1028f9701ee08247ca808b041a3ebc0078f9b0636019c0f687a30f421f04414824f09f63ecc1268fa682bb003c7cd837d03da05740078f9b06fa0c6c0f680e70f0e1ff4941837905363e7c9e083b987b60f621bcc00f1f360df40f680e720ee41cc94080f91f323e747cf82b785ce4f42128c4cf0a45093e06480cd001e3e6c0f684ff1f5e08343db8fa2849b0324066800f1f3607b407485c909ee3ea420887b704123e54a5090150ce23e7412182b682d303ec07c8f972e623c42007c24d001e3c44b978250801f05a412682051f2e03dc1048f951f46003c06a80e700ee1d543ae87bf0fae093c1469661047609147ce8f9922560acc97f8f9e849f5cbc1264169849a039c07080db1c8e00f401f8f991f4a0914146838d02d2518a126c00f1f2609347d983791e22093c45e8406849f3e4c00781ed01ce3c4420380f71f5a057491b875b00fe01dc23d803d1f623e9c52a8f98849b5de41bc9379048a09347ce824f001e03547cb82031f2a0ee47d18fa1074e5a4c7ce8f991f3e0bfc1698b44880f3e5c7d182071f5e080c7ca80e7080e0a34bbc83771f664a6c27f831f0f0e1cfc3fe80f920c5101e7cb8fa304063e5400780e901ce038406d8e45049e09347ce83b9074e533ca438ab486f30944b988e47030a0e241bc93cb2ee10de6b9881851f2609441bb8f972a9e1e043c3878d0ffa15dc7d3825107120ddcb988f97001e082ca388379049a5de4ba18fb286f3082c7ca8fa31f3a0ee41d3934d2742085c2ee8b9084a3003c0f680d501ce39147238293051a598431d801f04a2093cb9c8f9d010a3e9c23a81651f264e6c1058fa31f2a51c41dc83a725822dcc3c4895b0bce208c5c68b8f08b614b42038378a737039c146973902ca15da007d39b1f265b9c007539bae9a4e6c007574d81ce0a34019800f2e9a5dc6ba88fb0ae9b) (ReplayFast.packedGroup 6 0x19b41f28f111c8e0a641a48f991f423e8c17b82f30bfa149c24881751f4a3e4c1ff837d03fa3cf215bcfa709a23ecc27e866d080613cc22c881b0f820d3c1a4832105a23e741219014830313f40c08a2104863e6415b8f9c89e70f94b7a4295a5a23e6a0d4cfa7035219b427980eb1f623eac14a90768713598493e8306852b0f9478880f7123e3e9424884db0a3e16ec22341a981d60a541a584f301d60f947888063025a003c16887f90e360bb417b8f9d1f32023411f82991f363e843028f9703d63e8c07b81f303520c5c3b992cd0f8a5cec15983888ff303ac1a783ed9c8e0fb214acfa7052a3eaa1f6c3ed1f410a5633684f301d6039406f8fb1001e134498f85011f660d2c7d78fa905a24f0414a8f9b0ff23e6415b8f9d0ce6208214ac40308be206c40f87c10ff60a54966966120510a56831977b05291fe620182d1155208f451087b108ea1f04337901527c60bb47ce466d9f6219b43be8fb30ff23e6c31f8fa70c765d6c334466d8ff23e6c31d8fb111124eb47d9863f1f4e5d6c900866c849f3a2c12748898ff23e6c1a188891f551eb63d6875c911318ec7d8800f09a23ecc31f8fa70a062224245802d08e51fe631d8323236e3eac9e0926925890f961f28fb08bbb0214a2d959887ab0f540d543e59f560f9445e8f9e87cb17742688fb32dce125c084808500425d441f245ddacfa05a42688fb3092e5b9c7c997311f2e17747d784ff03e23e9c90f801f00a61d947d296e507fe3e6c22f863b27365dca1c4c1ab1f2906a67d083891f3e0c5c04680f706ee0e2c7c98fab254e043c191800f09e64a0c98581a91f650e2618b82a3011a5bac07b837700de018c096800f065a0e2414e8fa11f623e64bb1824509e61fe4538807912323e9402f895a94e313cc037812d006e00fc7d2895b8a8e58f47d484f51f4d1fe61ee87550ff21fdc1eac3a307a9246623e8fac8ff304b400787550eb61fdc3d3934d2d2a5d1c7ca4389add60ddc7cf8169025a003c7d183dd12321fe47d0838b07123e4cba091e9296524667d18f9d01263e54aa183a712311fe61bb8169025a0e8c1b083d50ff21d64ba048b381ae52ac7cc875d0fae3e8c4ad8f93071622ca4adc7551f46035ca558f990eba1f5c95181fd22f222ce8ee8f9d28fe44ac7cb47b79f463e4c0fe87b68cbf13f47d6831302d211ec32f8f9d011a22cc7cd97190e7122ce7d6847b230e3e8c1c58f9303fa4d7a32fc31302d2197ca5a97191f3522c623d847d1f4e3e9428193be87cb0f947cd478589fa11dc1ff8b448e7f00f418981690e7201ec7cd875500de1efc39f47759f3a07cc944473f801e0c4ca2e87391f3a58d47cd465f88f61ce44ad46018c9a1992268c69b080f39144a843d988125b821dccfa1021e4f041f6869706950e4629185bd0a4d0a561bb93c107723e8a127d7331f2d07b634a8308833b07d4a4f415b821e197a066cf971e22056c0ce8f9f1f4601c47d384f51f520324066806f1f363e8407180d309e6391c1be90b71f320d2c30082f7224a17ec268852482b706a4007815b064a4c7a0d4c12d0056006c01680971f523ec427a8fa70c9a122c538419d80de06720adcf971e223e7c0d484f3001e03b40ad8f9b07b23e8c1ee8f110352032406689231f623e6432792f523ba5cf20d4c32b033b3e6c0add16d1f4504b6723803102b63e9c0968f95025204ac0ce84f309fa13ec27a8fb31f5e3ea42d292ff098506760968f9502c23e4c0f68113004600a400787851f5e0e440d48fb3033a144c0768fab28fe4cbc7cb8f771f3d06a61c887851f5e05847c982951f3606a40f6815b049e3e9a1c8c2951f36056c7d381611f2607b42038391049e3eca203c0eb052a3e6c0ad8fa702c23e4c08980c502d23eac7cf8f2f064a0c840ab8fb31f3a1e1c31f840687230a547cd81611f2607b408983291f463e740fe837d2635093e31f824e852b0a540968f95025604a496f4295852a0c8c7cf816902c23e4c7d181fd064e3e7404693d0852b04b47ca812b006200740118029005e391c146828f25b23ef20d4c0230052003c07780ed0a0a3eaa0cec12d1f2a00c4017808d011e3e747d4850d0d0a0b3c0d484c2825b04b414a8fb3004600a40078325033a5d7c076419d852a4b947d9412d9f3e3e8c0ce8169025a3e6c0b08f93116605847c980230052003c27980ed1f560424a3f8f1122da3e5a0cec169052a3ecc0968f9b02c23e4c0fb815b1f4e07b4089803101d60ca47d18f9d06fa0e9c9bc8775033a13d42c48fa90d62130a14ac12d1f3605847c982951f3e05a41c84295852a056c7d3812d1f3618fc0b08f93064248d47ce429582b63e9c0968f9b0c7e05847c9873f2eaa0a5239fc1611f2604b47cd8391aeaa056ca328fa6852b056c7d381611f26044c0118029001e03bc0768fab0a0a14047d788b11f5104b60178391025a05a45448f9e825b06341c8812d005e4e6c3ba412d82b63e9c0b0802f09fa3ecc195812d05290e460b0802f1f621cfc0b48fab1f3e4b3419188bd27820d941c88f1107d603dc7cb473f8c763e8c7d8864b0c9e1cfc0ad8fa71f66519627e877582c23e4c04581f7022607b40af473f82b63e9c7d984fd02c23e4c0fb808b00ca07b40898031005e0ddca328f9f02d20a34b30876d0eea03ac7ce878d10460e9c0ce858922ee130c7d4840308bd)))) (q (q (ReplayFast.packedGroup 6 0x3e94908863b049a58ba0abc157000a035cb9583e51e2205747cf800501de59dc3ae87d703023e748958fa28303055c00080cd1f4e5cdc8ee400b82ba3e7c00083e51e22002cb81415d802a00141f2810b0305055e000837702ae3e6c00a8f93000a0f947888fab28fe043c7cb88871f3d055e1bb80cb002a3e4c00280ef07ca3c440058f991f56043c7cf8f4d2ced033600a8f93000a0f9427e84fb1f5651fc007cfb3019a3eba005c245000a035c1478fb114aa193c1458fa6800300140ae800b07ca3c44000829d0536055c7cc82451f35000600280ef07ca3c4403180151f263e8c0fe8001103a1ecc954800f1f360df40b4c1690022274a007c00b07ca3c44007803d1f320914002812d81ae0a32007c0151f263e8c0fe83e51e22018c00280ef00024a7a006c3e51e2200fc096400180163e8c00a8f93000a035c0468001001a3e740078f99048e055c0968755253205a44918f9a82d30df413f4157800a035c1f28f1105360a347cd412d800a03bc1f280771e21003e00580151f263e8c1f28f11053a003c7cd837d1229003ebb6800b9f4600140ae816901163e540058377002a3e4c0fe800507ca3c44096800f28fe3e5c1ee815725ae1e1c0da87fd07a905a61bb80151f2607f400280ef07ca3c440318829103a1e8495480151f2607f400280ef07ca3c44031812d001e3eaca3f810f1f2e3e7c94d83dd11863e54ba4969482bb5d7c7cf4015800a5d7c1f28f111f3e05747cd829b002a3e9c2b68fad02d21d547d88fab000a03bc06980d107ca3c440968e4700fe59dc03b88b11f3200dc237880082d33eac42b80151f4e15bc7d78fad1f3e05747cd830f07ca3c4400280ef00c604347cb81f50be206747d485d10b9e13fcbac85891f6650f4354923e802b3e7c0ae8f9b061e0f94788829b02d21d5440c929909e60adc140801508b505a61f28f111f3e05747cd829b000a03bc7d6847b00fd057600280d71c8e059c0ae8fa70ada28aa0aec1671f3e001407780d707ca3c440ae87552cee5caa0aec1671f3e001407780d707ca3c4440c8fa12dfe248c7cc829d2cee22cc31d845d09fa5d747d940059f5613441428fa707720e447d4808f000a06040d48f9b061e05a41c88fa9011e0f94788837f050a3e9c281829b02ba3ec431d88b11f5900161bf818103523e6c18783e51e220a6c0b4806304f2001494f43b99f4607f4100970687230a147d383910c7606a41428fa703023e8c1bf8f9b061e05a49c08f930ade1ca21c8d75928790dfe0c081a91f360c3c0b483e51e220a6c3db82851f4e15bc7d784ff080d0bce28087f8856f18fc203428587ca3c44b76818103523e6c18783e51e220a6c0b48739080d093e2cd81ac83533eac0d48fa3064e3e741958fb3061606040b483e51e22093c23a82951f320adc7d88fa1091612447d38fad1f4a0a1432f42b788ea0cac7d9816907ca3c447d8848b09223e9c7d284fd07fe00fc528807a852b0234031803d053a0b4c11f807b0eaa1d743df87d728ba4b741a083cb0d3e20a2127cfb11c8e093c7d38651278e1054af291951f41093e0d483271f3a02347d1832b1f660c2c0c0816907ca3c4403184fd049e0a547d495910816133c905867108965c5402f87731f321f14a2e429583520c9c7ce832b1f6619cc12780eb03020f94788829505123e64279873e852b0f94788829d1f320a261229466849f0f947888fa508f2093c0d483271f3a06041968289230e5d947cc428987ca3c447d28479007e093c0d4832b1f6613f41938f9d011a3e8c185818105120a747cc865f1f410a260b483e51e225cfc980424f83520cac7d984fd064e03ac0c0816907ca3c4431d864b05120a547d487f91f4a00fc1ff8479049e4fca14acfb31f3a0cb41f28f11094619cc348824f176611e47d294671f320bfc1698b56849f0f94788829d1f323e84a338fa5050a3eb20d4c06f030205a41f28f1100c6003c7d592ad1f52023c1278fa7035213d4201829d09a23e647d08fb32956248c1c583130c763e8c7c981fd0e89093e7d5806f001e140c076802d1f62194424593c683533eac037818107ca3c4400781a91f5e1414b1a80ed1f3a13447d98673049e11d439f8f99295629b449f424f87ca3c44b76892083530f9478896ed09ea023c0c0816907ca3c442688fb30626418c1bf93010c7600f4a558f9883033eac7cf800f1f620604281824f1f3606a4038930f1f3a090c2458527072213447d992b70cda0d24b2182d11f460a543d887b50f82216c80a82b31f523e54a1e8fb30c925b64a3b97170b1222e47d7429586920f94788976113b23e641bb82f31f4253441d0424f864619444b841a99f620604281848b09a23ecc0078071261e3e7418c8391256e131433683ed09a613747d48fa509f219cc20084b3105a217435341818cda3ec47238fa703523eac2688fb30302093c2918391052a0ee426284fd07ca3c441908f9d07da134c26e8fa91f4a19cc23c84b32622116214ac40307fe3ea43fc8fa4849f12447d283ff07ca3c442488fa5007e11d427e845910461d7c1274181852a3ec47d581a91f4e0f9478882b71f521fe47d284791f4e3ec40d48fab056e3ea43fc8fa507fe13447d984fd0cda0f94788806308b2060495d8605069e3e8c7cb832101ee1dd23fcc49104a118167d38fab09a23ecc27e8fb10352) (ReplayFast.packedGroup 6 0x3e6e208953c94970194525462986c618a27ccc27104ea091cb504f9781fe4fda7cac6e50dd6333a7c9c48526f928e651c919923613d4e07f8ff69003016c4004e7d81e639f20b4d2a90f6605a2128c50104a1093e105811f03a2093a7a3c5a524513d0e7a196dd08f611dc7c24f43a38a46d423e8f86829305440a484ac9e831b9479ec89f0e9621c445286fb0d8e1b2c3198a4d083a04bc2b14a3b885615f451d4f2f8dca15f49744f118dca22647a488670d8e238275cd44f0dfd338e3788f488d470ccc35186ba99bf085c7a94a0f8bca16d488c94f1141d336e19686be99ab24843824c999422005a5b7c5b721d923264648c9916de0cf466a4a118d2e284266acff519b532a632686b6919323246718c77a74e1a6c37289509193557466a926918ee3ae465486b906721ccc93a8cdb19be23245b74e459e22531a66ac72f277633547228861111a17cc2e487231e231a6c35c4eb9a77633542c0944119c50b963e682e49cef053c22185629c8f52d41d84e45ac52336a703c43b0abd36262de9348989f064c9294c47a9121bea5fdc12f17f5309e3098947928e1ae260fc46b2aed306e34b94249193184c46446079cee148c303424b84964fd20dfc13b037d26861338eb886e718d44d083728263141c2934007852e08f403382d9008602243d880070ec61ea439d933904d60d640988a4c8bcf179c0d04c17814647ac1724c158d524fbc348869523e9301e37386e91b6d2ffe2e0855e96af24b49e546e3a2321b8c1ec944686e70d5c1b9460f8b7e183a5a3c2632a3a20ba5a2d141074e454a544c33d2629295630988d8924314dca07855f00ba112c20481710ae9230e49088c313a71ba4a1c493f8d262842461c93f1186309c3318c47169a31243098bf5105e21c4228494586c25032422c84511f924fe4a286e5127d251662686e9127f2484a1c492384c61ba444f8899246221c49268551128a20ba490c8c3124624fc2be85ef2aca274c60d8a55181e0e640b389212c221dc252ac8c3124624fc2f789d3183615f4600872f14a929c62f288fc94ab0d541968a4d02762b3c1e1822b07f1288613188c093a7248c2be88c3127e0cf45ac49718bca4be204ec69b013a1ca249fc93f0cc65104609833d169124fea20893f2baa307a49fc93f067a1ba45a99321073a2d0c5a0922f06aa184c319895b8aa2293225bc5e50a7e12da49fd441183a2d1c49f9320928f223c43788c8927f51041ce8c03128e2fba491d6af182e510448a492187324e9caa592792ae1246634d93a6922b311c6268b4d2d7a2fd2461c5ef08ea15ec2c095652882305cb57857b0bde160423a956526420e746038bf5169a311c131950d0d7e1d3c3ef48c18dd6305245ec26710da1f6c5ff48b985c2361a459c1f1043922c61ab90c09113193cb2b48878bbe1ace3598722908b1cbc1fb83f52c2e1c921e7c7ef109a0f3c1d544d18a161342416c82d108a2ef242dc1f122d12116a57882d08462eba416d0a9295d03262c18843108a20643d284570196032410e47fb89f617c422b92870b051fe640d875708ae032403c47b7853a4f622e6c4f70be217323dac47d2c2a4b0c7454775822e1de23b9c4f728f914c602d805703d1036e06880db047114be2bd86eb0852233429992312a363e24a1c88612cb20974134852f0a620864109833325291cfeb6394c88e7350649374735823e06b235ac05529ed19b608f82030359197e07f864b80aa02f231bc68f060e143452446058c0a18dc7a3829921bd18de14e82971e85181686c8f41053643522e7c69505820ef4183459b8dd6481a279ccc916ce2fdc8e08cca89d3541c4d68125296a0e5a269c445200d11e61f28bd1198e5af470144158a6e503cb53855f029e051c2379585208d0f961f2930683cb0f140f243ed934218da1f2c69b0de64eec68c84791b7e0f9439787211b12105445586ff0afe5a746f643e587ca1ad41f693bb0d66381c34d84e909a63622274d6b50de6346437284e888f30f941f693bb1c0e1bcc68c86b30d6a1a6c37284790e4217b42698d8909d3227c533893301da1b1c43f874f0cee1aec151832d135a35641568c4f078208c41fc44d38dca105444f44d18816130a23cc3e5277611ac37994b91a3110563a786bb067a2f42119c2330c11101e808839687cb1bc41f243ed8de21aa41f2d3bb1c090f5628084d5097d0b4e04b850b2929002e0058ff91fc60b4c7f943cb8e1a1c6c1fa43b9841649ea1c8d5710d150dfe39a83c325650b8e31595e4856f1a5c29141338c2604ca145c10f24310a161ab82672db60ab44aa81bb06e50a0605182e284ff098c64142798fba5602126c11925e1091612b948e83531a54160868e833b034c938810d2c9213b20c0c6930d2e005a0aec3bf0dde4f320abc6e92b99033634b9554802b047cb20400f837a2302006c3c307f1002e005917b05ae447a005c2d905aa4442002c70f2bb1000e2748697247e16dc2784001802a0f940c18001000a042c7cf83111f450006002800328fe0002001c15d1f3e0f94788829b00163e6a000c00107ca05740028111001a3ea47cb80cd1f4e00547c98f1102ae3e6c001875525464a64bac943d0c765d4c0ac400d802a3e4c1f284f909ee003a001cf9702ae3e6c00a8f9307ca3c440ae800502223e7c00080cd1f4e03bc03b800d0006)) (q (ReplayFast.packedGroup 6 0xf041de83c5038a19142978b0315ea0f1c37592d7240d14be388871d07820ef41e2864524ea1eb455a83570a5d22b65108af08a5f2ae446988cf158614bc526956d15791eb6375937a8c8b2b54314cab714422c2a10ac537042917d620483eda15211ca10ac55f2d4e0854b4e43ab8a5a18820e2c1c507da0e16372908c842b1024add41c587da1b9496883bd07821c7438b8711070a08546418c7b12e625d410b83ab18fe14dca0781470abe17d42c08c7d0876418c3a5870910061e7c1f181c5100209548da45f592ea25cc57d8c650dfa22b439388650b9255ba1d5c57d1452504cab742158dca22d489292d107820e1410a8c930756331c65e852d03261b9492a92bd0b2245e42e48c71116e18a42fa94b88c531bdc99186fe8beb11ac31443ab870a4b448928215198e064c4c683c1192624cc38e87170a6e503c0a3855f029e17d41d588a50c8a4a6c9a14645931a24cc2568629aa22334a1d5c7ef109a59ac1d58c710da2238c55145f5931a24cc1e38afb18e108561c292d1224a0f141e0871d0e2e085464882170c8a18a465085810be918a629b855f083a503c4c489850dca10ec664906312c6332c92d8629078e31ba322d125042a0fb447d8cba842b0e141e083ed0e22064c457821728260854647857d14dd08561e083bd07da0e1489283c5115e085c4bd8977042a064c38e871705a214dca0781470abe06c446f8afb2a56418c40092770c8a15d4b4f816f218e427c8558f3b0b024afc3d696848c8b1c5c29b83c112f61c74a0789770abe0f1457d83bd2a561c44393872518ce44940a381b1029e4b44229856f07b232546718645192e11ac85b46458de619141be906499c710744bd8977208e258c64b4afb829e14dcb53929b08121b748e2906291bf14dc38e855f083a0f044bd89770dca1c5c46f8c67082a325ca378c9491bf0e140c98f38915f1b9439c48a38afa285a1c2d2d1078a0f0437283bd0e3a1c5c56a8ad315be237c46d88a30b0215f456b8adb281e051c9e2843b15c2418c3a587e7083a14dc73b88db11be258c57186290ee23e84568815506a61bcc1e383849147529438b871d07820f141f683bd15a6449456e88a311b6237c41c8a1715b610546718ae291472b5455886f715a20e8437983c70dfa229445188af10721f944058a1713760f7c56d82970a6e503c89388ab829e4e0a43ec4a30c831aa49f7454d820a4c9a1f6c54d25a21bdc7e083ed264656a22facc91262a331a2a6c5f51f824b4489283c507da0f0457d86e50e2256a49c68641197a2b7c2a68551032621f4a888cd319a254ec98d88c890fb4064452464182ce15f46478adb16ca1c94393869b273614ac36686c91b2a15d43b888ab08a6330443e8640a737172410b81930b222a2442a538d998e15f465d5315a62a2b722fac3ed1e2a0f145688fc118da0f049688c6718e2085c2be85f4a703561401a862d25c5430600d9682a033213431043ed87da2bec96883c507824e042a495c30276430455b826320314e069c08fc1825e3f029c0c3c107da360cb5e8b9a87db2bec09786e525a2449438e940f07da04ec9bc92ff032637bcb5e8bc4a6174c2c4e153799bea28845e3535f842e270a1f6c3c50e3a04bca0783ed157a0f149a6ca2116490fb696883c515f60e6c56095a90aa2279445286fb0d8e2cc413183ed258d4c6e38890968beb1bfc45688650e2217d298ac711042e1bfc45688650be94c2e10b880910ca17da97fce8d045e1c24a0b832d04ae1e7c15182ff013250027e0c71d281d2beead4871d07820ef41e28d2f25a204bca0792f91aa22bec10b8b8d067a3f0297cc57d15fe04ec6414d2f825e2bdc63d813b281e34ba978c19317894b965bd8b7d22322aca96fc33d16f94b6604882fea5af0cf456452d18bb64b163888726a4df333c9378ae4a56f288458052b3806200840a952a78d9247fa91ac019004601ac91a529ba5c64a0cac24f75ab763dd2941c4092d4d49f66c1927194422e6a88cc1930276446262fc19318be4b2290fd21f0f4949a66728a0318f5493e30195b50ae922e645c8c9b1b1e44547e24ae798ca2b9c09d8ce6a46b054c0c3521fa5520c0a8f5c0f1271947a629b92e30c9215d28eec47500f53f167e28a1693c3085c4f0517ba49a45ea8e2d2772b9546d604c832d05fd45ee88a92c9193502a607980a8a2f30f1cb3545599c96218437484230af615642fc81bd099923161ab8263118945b609d94c4a2d31ba43758b6499bf0cf466f512b99a22b8410b8c94a24b1c4441b5119a49e06fa4b3c53f0bca259a888c7052d3e15d2872c31b062e450286fd40f21b33f7c831496792ce43569f08572a1832c2c09d8d829aa732146a98d5d160215546b250b786a604bc0a78a4d2b0a1b943a588a52b521bec3798c710b0231a2854c5eb290141de09481b0a0c7051c0a780349cfb07bc73e4c158c4a305264cc93f193113a61b284e8a05307bcb1d47b5807e1ed280ec3bd2d2d401e0f896949ff30234b564ff787864f9a28ec4f5203904c608781308467147411943e58bde0f927f9c10f275d3ece31296b09f6303e48724faf81e259c27d6c0392d213eae28094429f5306dcb1848878e5a221a32fc1d70cbd19b60e3866c9f4f0224b344fa58a6e5a6a0d9c20903653e8e08197049f431bbcafd4f9f80d658aa7cec6e92569) (q (ReplayFast.packedGroup 6 0x14bc1ef83e10c3a085c30f87f11aaa2e344eb82e119ce09f4392887b0d3606444e1827d0dea0d5440188050fb61fa443789312a1a190c09b8259131121eeb5a87250e4e06bcb2b908924ca42ba3f8c711077a0f148928199079e0dcc38b871d0a5e0f7c1f0861d05c2085c0c987ed25ca18a639385c92615187e10b91190dd61f7409d893106ea0b845b9826319d518761f08373078a1c4438b871d077a066429783cf05c2187c30e88ad1565187e9a68abc8c3b0d54296861f0c52187495b462994422cda30fcac50dea0d3456143e186e644941e28711077a06641f08afd165a2afc1708aed0c3b0f1cb4687e9100a499a1f0c3df0e221c5c38e83bd033214bc1b9912507c2353c6f88bc5042e1c4417088e31a1917466f78a2117890f861ef8373042e449438883bd079e04ec17085d1280e587c3ed8803116e0f822e8cce9171e0cf4a1443dfa24a4b441e287110e2e1c741de81990a5e0dcc1e782d107be38146ac8bd1165237b4b0f87d90fca5a341708d1887bf1c4438b871d0a5e0f7c57f8d511abe04ec5c88d5d0c262d1a1efc7110ba22c8c599852d07be0b8457792c915821f643f2968c87bf23d447983570dd604f409a82e115de1bd41e38ac12d1a1f9c3f487db0fde226c402950d23be187c30e861b0e7a1f0ca2e83de8ba31c440c985d11bee0b846878a7d0fe22f1c3f4968c8ba3064c296813b2232587c10887d90fc249543ce883f27fa1644a10855709ee131c02280a90ba2215c3b04373879e06640e292d1078a0ef41e0871d0e2e1c443148d331612365c6c9852f1b0204ec6c8861306e62e7a314d12507820f141e78199038a0ef438e87170e2218a46c78b071b1a34c42978d7f0276362c5ce861306e7098c1b9462987820714314887b1b0e14dc0cc8da10e3a0f3c3758d9d154e51ba43dc6290e221c5c38e83bd033214bc1e0927d079d18a629683c1078a0f3c0cc83bd0e2221ec45c898512ee18a24c2cd3705c233944df8d3492ef064c88c961f0be2382c3ec48b9878207141689221078a2c3c0c985490e22504ca48917b109d21ee1e78199038a44941e283bd07820b4443d88b92442064c58748b985a20f041de83c5224a07140cc83cf10f61c4438e88b903260b845748b0d0dea0d5c296834d161522e6170898490f7152438e871112ee1f9c43d82e11172488243dc52d0dd626141ab8fc5027604f409a9413161a2ba447294910dea213c55b887b04fa187c4c4c61d26fd261657b8d2f24d225ee5008a1692ef14b480c43cf833244941de83c10e3a1c5c38883cf0a5e25dc6478c91192e31ec29682e118ce0d6c37a834d192925de38887170e3a0ef40cc83cf0a5e4b44892897b12ed14be297870292f71c444bd82e116b62da45b38b5d042e064c3f6497b8e220b844c2452f85c214dc9e291110a5e54ac4bd4985867a26144c4880307c60f7c10b83c718e126263f796291312331c638819322f1262619e821707c620143f48c732d1a33624c2c33d190631fc10b83e31c96200a4bdc4872b7525de1de83c515a6066457183cf0e222ac419e82e115a223ee1e393b32d19238e1e38f452d19234e6488ad5032631ea297c53711a50f3e9689125078a07141de83c10e3a0f3c5728c9b19ae085c29788610bed14be6448ae5199e064c64d8cd7042e1e5c426926f292204bca078cc4879f172496241998e22504c0e28199077a238c644852f224a333c0c983c119364b4466b821711f60f3ca344975841606ba47dcc89199e064c64d899f13360f1c63c8157119e331239cc52d0326055c52c85f10e71238e37587110c435b0c39244c9926249748bc4481a6ce3824adc8620833314bc968871d03321204a62812f0276503c9bc871d078214bc26481990902238c1ab8a4d025e04eca07927c91c7064c37592fe91a71c14b4f8572890306641de83c1090234d45108b868903066496883bd09022e445108d5c8903066429782170dd6237a0ccc3bd0782066463d8b5d1ff632120ccc4c90a5e064c388927525a20f040cc8ca31916085c3f682e118d10666264852f25a244941e283bd0782066464a83c1077a0f1489292d10a5e1c442648193033244ac3f682e118e506660c9871d0e22066424088d3042e1b9c46fc74b12a2218404e48d38dce2da43e9c33d14491206381921d0dce324c2bd8c8f0e961c2444c94390a6e4f14888969f23d220943fa8867083a114c1a9863909021f4c1d641998e22064c38e88d31926237c647842903321724391869b0a65237e3738537278a444438187052d3e47a420e865120ee48c48588b5f052e50e2469c1930e221c7438b88d311be14dca0791110e061c14b4f91e92d02194483b90a521620a640be8f3e91bf1b9c46f8cbd0a5a10a487748df99be234e0c9871116d2085c3f682e116b51fb61e387ed22f1132689283c109923244322cb9d1442362a264d2d10e220ef4892852f0c8a0b842648d591a322f4470188af878e22ba264c6eb042e234c2648b8e91a73a34a8188b7878e4b7a322c7111902331c1708c6f078e332437395028a5f1c441e083c5038a191429788b70dd6234c96b943891a71c44170852e919f1c7438b8414916f0b84572452f87820ef41e292d10c8a14bc57f8adf15de0f1c5608b31115f0cf4504452f87820ef41e286450a5e2b4c56883c715622b8419e91428a5f) (ReplayFast.packedGroup 6 0x4ad21d3ca1b0ae10e961d2869100d60e9434889b10d22111c1d389ec8d2318943548690874f199430889d50856460c4cd90cf14360e9c8d64a1b9a9235143788a3b0bb635024d8cdb12aae36b24b9cdd32aae373a1d2c3a50dda1cac90082550d6219fc4b982c6874b26ac1d286219b6236946d686f11cf64eec6d443a5874a18844d5c6a923a21902310c61113aa10ac5999231185e099c65346119b6e374c6e786f11cf64eec6e443a585460e944d883a50d2a19044f686950c8219941518447180e26ac09b8610874b1a543208665180e18846d38db11a7636946d58b111b5a14b41e286f10c26286c74183a51dcd286e9a48e7b1b51188634a86410c4227b66e08db31b86330c59946218d2a190409b8665088e301c31086118d2a190430889d59b7a555c6dc46118d2a10ac777899b0e3e1c843448611245e2362310cc071b6e374c6e78b170de20f144ea870b0c4127569a48e7b1b9126c66d38d3b15f632724d5cd4315f632924d4c42b1665266e8e191b90b16433a4bfc52d06ae1bc41a64973826e1c7a4a0c3bd170d24ceaf992e692530cf461f4913877e3f1a487c42b026524166de90851ba523e637088ed80324d1246dd6f91b7923462f286428bbf1aa454045798bbe4ec208dc6b10e490396354872281c71794a6f40e18d2a1c7a069cc3311861c0a04fc2bd0b8a02e4036840d082e4f7a036c0192b4101ae3348fcc80c310f45ff4025858206a4011c6dd2c8d006684d8f6f004a046c036806b003208ac0c481831282243c1cc812f122601848504019804a25040128fdf0032008c0a9811b135624a4499890f11a223b2030c6f3122500960128a2d21363f7c012811b00c2027c7ad89a8813f286ca4189330de6172492140718b921a6ca6340259fbe0092013c2971c590096a41897f0b92009484d80e100e201b40358023003215e401385750a56034c0a98fb50306083c8c488f929ba24cc46d80e3189e027c53b857d1489038e4f68ae713aa25cc97c943081a701b40129234804f03840118579035a046c038806d23164922012c11b045600944cd802713da2a74131822e80df097c11740278236426c39780e501a65ba464c8026804b046c84d872f12fe0034392869b065a24cc012857d18ae26c2012c11b0786039407180d3004a0fe41a58e9d004d0096037806b0032009413a8e3f1d760a6475248f980de01ac63288f91e420a5c79148f985320a7481b48db920a23e4b5e88da98cb01bc03590311e3e0a6c8194b298b6a50aa530c3bf2081272e2c484ba931f16240cd411b823625fe037806d072e1b7c4c7414d878a0532013c525004d053605c86970611046e08d814c8727031403c414d874231940a68a61139601c4037806d165204bc4bf8575072626c437990a0829b0384069806d00d62ca40c4814d047131967ef8c6494c3272c9908a6100d601b40c48b29029a252c91149cba642272c4cd8c7b126615246324c7b98f615f4038806d0aee2ca42e4812f1e2d31ee1078c7a939701b403589cb025e061a632c06d00d631924e5d32100e201bc0368c850aea0e4c78989ca990b520c47685db12653196632818898f701b4035818898cb08b491a4c578de6311a622c6132ba1046e87d909b023530f631286a90cc12e3e14e8f62970f0b041da4b338dce51ba596c3bb2b462112594c06b00da061a591c6890d1e0ca4b3f433994460ce435d4b0d91e250eca1f4b0985fe04dc0f6936095ff013c0424aef98ae392246acaef11a92bf657e81bb037240ba57ec001036e3f6257dc193282d2bde04993d495df3a440de81b71f752bb63e882dc900b2014ab24ae98a124542570c70b0e492b5627f84f923952b4e0f881fd21e12a9e044808f1f9116862d0850b2b6929f62dd856694df15443fd4a29a0c6158a21ac551009210d2512c7710a8252f2504c17d2351280609190e889cb13949fb49f3835214348cb499780ae09d21bec32d25dd05a61be933d062205a43ea498984860c5415a49859f52582430e49778d2a18b415f868a91eb01ec7d6803b000123ce1de82c1269d177624797510ca200cc2ee80d7051d238e04a8996917303540748526916f443c7f082d5223522b6315862d20c5226e37793a490f73dd491248058afe15f461547f18fe243e2096c12d01091fc62f891d48fd3014c22746438a7e15ca314d1ab2342458230fc7252c2e1c9a30ec03b01ee01da2ebc8c3188912065bf8b850afa2dea1f0c51d262258ca006c72f00190f3e2d19051261a15821b9ccab1a9237545da82632ad23f6a0e2c263116106662eb90ea832317248ff4137826e0f140e28191079e2cec5108ac883234b440e29125026e0dcc1e783bd0322358c38e83e1033237e21f0ce0903261c442a4813b2c3e1f643f092550f3a12020c8c1c5224a04dc1b983cf077a085c0c8861d07c227cc5ec461d8c3a064c1b98217038a04dc1de8b9513e60f3c1de861d0326071409b8b95032204ec2a492d1078a0dd41318d528c3b0f3c0c88373042e07148928137077a1c440df87990f2a493492a83ab07c3587c6ad43df81ea4a3a0c8c19107be0ef409b81c513e227b429b83cf0e3a1c5ca07855f07c20d5457d8cec87c31c7461e83ce87bf1c741e7819986ae30f20c8c373042e071409b87110c522f3a09bc373079e066489283c5077a0f0438e87170e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac64593a9172d0c6600c80d313ea35bc451872b032e322c9698b0502764a349238fcd19de2e5c334842704c62d1c50188871ae61b3430b86190fbe1f6408d85df2d721aa40cc88710f9a49546098271069217242f08d6b06be0cdcade90330b2203b40b8858f085e41a4890831901de13e452540d381a64eec4518c0711b22264926862111b626e409d8a2112624c841ce8b769373085c3a5880313862d8249ed2612bf2254246dcca314422eb246cc0d311461cac6038ca5217622649268931127912de10b905c855f0cf435f40d391461bb40cb872b11b2326425b83bf0dee301c15788990e1249343e889b90856236c9188aef28720cec06949b9993a3094133950f23b6560c67c42af91461bb40cb872b11b2326425b8c0715261c0c33485df137210ac4ea8ca1055e23224eaca212a762eca4dccc9d14422e9a46dd5ef137230aa25bcc070e96223425b48d9a5a6228a445c5c91115228e60393bb114623646ba48a3980e228c46d493f9e2a31a246dd37b1769184647691968b63306c49f9448874b095cb034197832e1794a6f83a4896f184435f43a5832e301c1d285b111b612da4e2c697247512de2f288b510ee16dc29f84b70b52375c2518615199a19d246dc19714e2236a4c1c32d0d75236e4e281970b6216dc46d89d52a8a27b4876835b0de60f1c0c6898293ab383c1d245b18b6229c40cb45b1832e301c2d88dbd0332286a2d8c3a5138a275446d8197180e22d495e8a1d1b6224146e692b50946544c29f85e5163616c4984818d22f227b250ecc0714373c5499889ed92e233ea4eacd671aea55142d78d6c938b06640cb43a5832e29c46db8c07074926e6215942d2bad16be2158a3b0d8e1b242d78632936308b4b314973a70a37224a6d68f0e490dce1e280b92a3e07a42519586832f065ca208372832f065c264cdb7193e28845d4419786e6065c60388db099225344b98c13186a322a4b9c7090fc657bc5f88fdb169125366b795ef18591326376872b1d3a1324650916d16251326376872b1d3a1324603894d0a5a474c627494d8dda3a7431044c98e5635bc85d8ca5162e064c264893d85c233fa1d3c3a711ed236e6a18c7d14422e22422cdd70d5237523b5ccab14422ed2310cab914422b5a1b9c373180e5b0c9d3437386e610b66db8dbd193e5af45d44373980e0dcc6e08dc70c4232821b9cc07032e0dcc21683a51146375cb03953b083a1dac655960b1866256c655852d14b204bc42288db045a3f4a491c69701720c1a257c74f095e1aea451cc07074a1884b619331260e4c8a310c89f10e218844e290268c430e142a89330874b35bc3108dd30d360e94ad44621913e1d3c35d8611867a2eba216cc071a92254434d862086e7301c1b98dc72aae370c354842d29a611e2216ce7b260e36fa1b9c52d180e065c216869306e6228c3088dd49147301c4518d710d524c1c46cd5452661228e60388a3260e227c438933126460e1481385511389228e44f874f0d361aa435d833d17610dce31d957d06e5211612b8cab04ce236c61990232a3e053408794e88ed70d5c6554691867a2ed2308c6410d52128c3084621927a4cc2216cdc1085a373c349864109461aa42968611a03e47f2216cdd30de25b0c1d28f48874f2bb443a43a5a70a4c1c6e44197874a065c6d78dab174e581c1318c9c856300644224197874a301c15881971b66330c30841978562065c1d384a92aba26e21d3c2b1074a36eca9c852d1766546c49188c885630e940cb8c071b6e37446e0852d2bfd0abe21584a9111657e45864197874a301c0cb8db11b5e36946d5953b12a21a6c983839b186d065e1d28c07074e36cc69e8a1d1b7628646db84a9032e35a44dc869b1b6636ec25494c7260e57a428f866f2399065e25488b52a764da44dc9255084210b415882af0d361a7c3108197203e164a0cbc195032e4a52310c33f28711846a9d8dc4874f301c1d283a70c22227c44c8871114e10ac47888d91bae1b1c37d46119ba2374c6e084a90a5a564c44f8899117647fc0c68193106620ec43285c9162e43ac6e4857d114617e4265812f041e078604c81e0874f351c6a18d3f1a9212a4215852d161a581434d893c874b0e941d3806b0dda5ae431285a3041651b437043a78d2218844ea83a50cca111c4b981b3085606341d3812b24f659bc8df43a79666370c3b58156874b0e941d3872b0c2226ac4a6499b8326028c7dd494d80d60e9e1d386918cde1a4249ed3072b6d1a4649e8fb30c0630521d3c9b113aa0e943328447074e1c3c4b986910c2356d42d093b0874f0e9433283a70a56111c308842b219e2ccca8d8dc31baa15f40c98dcb25422c621d3c4471a8634f469f8d491a8a10ac3788a1b1476266c6a095b50d5e4c1a1d2c3a50c0e01ac1d2c3a50e1e425c4d883a513aa19942238a2d0946180c522842b219e27b421583a703262ccc4a64a45980e3704296970f23f928b6332844712e61a46215869113db2ccc6e146918856433c8dc899b0b16286c0c98690929b2c642df851f237d1a462158b331baa2c642df8f2f1b950e961d2872b129a181e3549200874b0e9430184a3180e1a446d38db11b4a181c37889ed1b59181e2968e7b23fa28b46d485c90d5e1cb43034a2d9cf64c1c6d44691874a180c34889ed8cde24f2348c3a513aa128c60386110856) (ReplayFast.packedGroup 6 0x32ae131950c994f0c1ca6d8308994b09f464b4ca1a046151c0664befaa7e4b841308bee993f336c0a64c8b9aee12a46bf4b118bda2c42642c0ad01d931a60788c688b5f15f42d745b18b8a16c261ac50b186926c62df89b0954f022c5534c7d8dd655f220ac6ef082918de31b868a98f71b9c44c4c5b80c64a7a0cec0af03390a56186829481cf039c62d4c69808a4ee2632c1fb2c9d318e2118f9c8f6f00f43db45cd83ea173262bc0fb2e8930d620b96c8986713ec89f48a98d2a22a257cc0f925e91d1e375874691cf33f44734a1bab46286a33dc76b0cf6547a39fc73f097a03a4a258af8985f103c616c05d089d0dce20e837298571c34388830086a30bd41a84c258b92307a60dcb4d06762e6a60acb690afa2d92609cc710afa31b211ac2350315301e6908d1118e615545784bff9bfa385c2aa8b3897e34c64b394bb58ac2381c86c4bb399a215f465f4bb18de61bc46944baf8de6548a51ac52d14692eb6a908cc09757348c2be8d1297533e8c1844ba786aa3fb25cbc73f285d2e2634b889a8d231bbc3484b778202192a5b0c6af09752d1ea5a8b469693015c02d81ea91b7236c0f54b47851e0c8c180439581ae03ac2924391a96a0e420b1c16307292c6eaef926a8a9b061c2a68184847303640748238962f492cab148d98876236257cd0670a161cfa2f3c53f0bcd1cfe29c85b50e7d2bae6188b66880f0d8400b9507135a52b42034ae78326564a56bd69900692ae62608441016e539a2b3c137060d10f62e085670ac2157c21e90d88acf170429d842f21b211142b349978602265c1824a2f9f4a112c8534a2787323c9a4c5c46b2d4d260e1de941c8c4f150431349738a5a318c96446ad878a02e42e281e686e717141b946ab8d561ab4076485b807a216a4afc3052456265a48bc255059922bea568396908b1b9c82247d1877623f49d3961913590fce20e828b825e509a142c1371135065e4af859481a70a2ca20828b115e1b9c44f88710e121f8c3e888b5257a262c0698b1b032e340c655835529520dba0cbccab145e4e9c1cc8ae7127e35241e08c33032e0a14a29884481a7034c14583f3115d233e854857087e71b9c44f874f10e2409c36386f30c66245c20e93a707321a6c46786bb0e3a0cb42af856707e605b4b08493f87320ac248bc7ed18d1233e39793a707ea1a6c4c145538aa61c92457cdd305161b943a588a5144e034c37d8f150de233fc6e78399119e0ac2145c28b115d1f4e349889a8517245c7e6866901a61cac170828b0fa61b9c55c8709113e1f8c3a7893f16c224c4a87812f1692177c5d9953b083a509a49fc33d2af51f4e6528baf0dd61f4a48bd3ed15d62b5c14580d30dde252c48b83610a6e572cb4e96a727965d5cadd49178e12202c44c924d127e230412b82670fda28bc6818dcd186624c410b812f07c60cb448b83bd0e1a1c3c180830912e6159c15e8059085d245e44f874f0d72245c930493f927e32aa575cdd30516034c3778f15204e33fc37883611b9e14dcae597572d4d2b5e4c580d316362e9c58b428b851622be6b78b971442322a3f6c5371e811a4629b86268517262c348828b01a61cac1708fcd115e2d1c3f686e315ad1fb66528dc919fe2ebc10b833d0fda507c0c9812f285e370256bc6e7116a4af455c83c722f258840c98baa957331a45108b76915f2be458b8ad715d622bc55c4b479a863fec5c4469193160a2c5a386e7175237343488b1a97532d1c4c5828b01a62e9c29b86e7113222ec7a0902710ce1e743638633083a509ca23812f194631f48128ca0974f14dc7a08ad6968f262c14580d31a862c5c6e98dc90dca085c5a38cff0fda06340c991f11b812d1e06997112d39085620a8214965b565439246918d223a3258cc0d7242d2c4e0cf89f4962317ac0764b0d8e5e187a582cfff2346131c8cd4a818bc243aa359c5eb0d65262e92f80d2900b04bc40249738ac23d0409789311a05248e2e18cd491c754ac22548059fa654640a64197832e32aa3b5c3c5124510b699a83008517252c069419784ce30ca069c19701a60a2c728839f15010a2e216819701a639441dd872f27761dac4b988fd2d6a17ac2f293230cde238c62d80ed04620fe414589f5100a09c4133913891c7034c9dd876b032e19bc99188fd0bd61cbcb5a93a712e639441dd83db036a08ac1fc832513ea5d2c00b880504e2238c13390dd1eb23f8c89781f30072262a3b5d5a90ed6374a57bc66f1e11238e397810102360d2a00cc01911c52bb600c8af695cf00645964a29803228a2512c019144922b600c88ac919f00644674a9d80324e02400c0191001187e00c861e95030064afe41498032052220ac01908290b4e00c82d2895b006425646278032189a53bc0192559296600c946294970064b24415b8032056a522c0192501239e00c88e6947700647de4a2d8032515250ec0192c99286e00c95b293eb0064b1349ed8032586a4eac019255526e600c961691b70064a6745478032151a46cc0192abd228e00c959e90f30064ad347838032411a310c019261d186600c94968b1f00643c1453d80324cba264c019263d03b600c80ec806b006401a442f803214f21afc18d2ad50c66440887881a7132460388a30e56034c18c8b05191604ec44c924d05c224c4677431981a60c646b788a30e561bb40cb8c991ace)) (q (ReplayFast.packedGroup 6 0x234c4a5898b15c5234e6408c87184a47fa25bc6e50b5a409c2158d6b0d921bc463f8adb19824fc45738cba875b0e344648c77075a323c37285ad204e107421286c90de2034c64b9447183e064464843ad919234742d7886b192649540cc88d2871b0e34b5e84b71b0e10ac3f686610d2a2e3463e8abd12e22f2cb6a82a325e2505a1c6c661071a0eb43728d87083a10ac21280d316262dcc81387090f3e252c57186a90e4a1c3c9e24b73a04e1bc44c58c869627361c3728adb0e96200c45295111982348c9af8cbc875b0e3425b8b7316ba1b946c390270e121074365879f0fea511c4a58ae30d525b6415183ad1562064c5b34ae3a88e1bc45718cd31996509c0979024896f0e3425b96bd17365af43728d0d0e123ccc405894b1386085c5894b9b9a1a361c130842b17e912de25b87ed2d8a361c2158b4c896f0e343728b9b0e12202c5588b41096e2da25cdc94b16e7361c2158b649477085c534438d8cc231dc5b996bd1b0e409c21584250de2323c0698c970a6e28ec2358771071a30f25b9cb7318ee361c20e8b5f05160e125b9cc771b0e10ac5cd466196e6198478a96bd18d52ebe2c4860296e719846c3842b1a1a5af478a8c77013a1bdc5f68c6d0046409c69b8bae8cc3198478a8b788cc32dcc6c38385083a10ac78a812f2d8a31dc04e8b7b16862ca4011866118fa2e0a6c3c6e52a2e1b1c8224c9d993a15f44c58cac9b0316047884b1395be2bbc5898bf89aef41b49fb849a9aeb1bb4af24c358db630d2625c62b1895018629d80608a5f1bb429748dbab3a236a55cc021157135563779756833b17140ce409f812a027a14ac0f905292ec680e872696e73c545ad4b1586aa0d5c5b94b13866e305a454cd231762409a011c2c11152355468780211652008c4f9c1a913e612ea286c2c1004a2c544c1850d162535ceae488c89a1b34348134d718276430a660ccb5085633026b7c6cb111a1f6cac64d6d866e1afa6b5c42501a5354e21586389aa30efca2b4b479aa62d1a646c0551aa1251629b8a2891a7323446995c91921245e39785528caf4e9c1cc816724f2552cb0886570ae91cfe5cb942f288e102c39f42cd87322512165d011059a0b2c48b8253257215b41cb47d18fa2541a6b3c3f90686154a6afc13b0709101627d840485cb0b943ef4c9d9962160464e45178a2e47aa6acc543024d355645480590b9d354ea5a828708593546450864b01ae0b3a457c8af1e55353e06a95f08c6f0afc31b400b812a024400549a78d3602d2486c0950122034406e89a68017002c7b2890c805b00ac016862e9a930e549e04d47a3ca52b42b94d299a52368a6a2cde71c1a12a470f4d439e56093c3934d41a4564f3a684c6b10d5e03b251fcb1111f90ab61568a3f1f710d4602b83508cc3189434a86a91a12190430186609a7734ecad44d3f84aa253269ec72f2c4534ee5d59026863312a418c4d378c4a1aa432d8d098d525984b6c8d089a5f28fc35c446984c233aa232c46508d10c663a68319144534ae70c8b3b042e3672694d4591c35311e19b8c469a4b37e42158de09a471aa498344ef883213ba68dc52d23f933be19694f2920b33bc4824d198dce4d6a5b0cb610d1d34562a192509a270b2c3924d11835e082c3934d0f915201542e74d0d8d8e33aa684c6250d5247d48e8868a97571bc43798baa92cf1794ab989669a0716d44b34d018e961c2440187f52a012b46568860a99ff53a42774cf9ade25bbcb794cf5a3aa46fc23b91c6914322841804cef99de37fc21184291bcd33be21284291bb533ae37394ea99d31abc6f24c4b896a4ed2603c43b08c61272234c4690c4a45da5c7d3cb0ae92bce9b190b295a3141429146278c4a51443138034949744248264a3b8c4a4b8a4d7d1d5237e11f47c848f180621132350c6a1234d23b67a180d2858f0ca416348cb8d161a3404b88ec914f229c7b98f5705364472453d14f171e4412432c05d08991f562238f4285af43fc7f282d722811ece7b0847b22d51d1607c830f06821f543ac87b32c591ce637487388e6f00ec01c80008d433de423d919e8d3f1cdc35f4699864a1ada299c6e9113e21c421486330d9a546a038c53300e2232a256d45f095a28ea2e5c14d094e408c0668247012a017c2058a4b00da0694a6c440580d210143a2409da7761a6478a809d1a4a172c5798cf51192155468a869f0b024e7c680469f842e14a234cc09d1e2a34246928d2b0b5e345437288c90a6e3cf22e5d3bb1e2a0274692925f0736345204ed3bb01391206b5e8480813b02741b7cf150dee56a41b78c131442120204ec09d1e2a56a42e58d210b5a107484545cb8b024e7c069436faa5a344204ecf1506de0274ad48c07182616b451083850aa22dea04ecf150dca33a41b7889f0e9e21c445d8865141e172c20e9427025e0e145688c71042e027435c45cb91e2341c34c8d1a86df33a478a86f70dca497c45d889f1132214c3a7924d114e1becad486c90d961bc46098cfb149a2eac1b7804727e2312c4d78d051366343c6888d0d0d7216b412e91ff23ce50e4350869f0842172c08b833f2529312e372889f10e215f42a888f1189533a678a8cf318ce5af45ba4ce7812a02448024a17939e0c221b9ca171fce04bc1b94ce5812a02441834ce3878e499a66fc3bd2b62436466dc367057a591a661c2bd1435) (q (ReplayFast.packedGroup 6 0x494068856b08ae0ff440045d5890a043c8a3831302123d740818fe50072022408690e11d5e351c2b79071189e13e48ac84cf2416175428f4c4f83e2102407780d118b63ddc7a8811319b2313a6a3c1091eba0434870915d021e451c189806302063f9404480ef01aa457c2f884ff03ea4dbc06781b5037216246a390aa9b971b9c45a4dc99cd21c7a3e4c6ed0e56326225bc7c9096e1a2a1d3c33704c20e9a066c2d30b1e0332677c1e9054650221f1c21710161e7c1f18cef291925060d3894099c30af4162944891531bac45a925b0e124af410788a897d32fa46704dc78e4e1c942e4869b24c20f7435e4dc58e1e1c341e280ad2df65b7a6e1c6e929f522a63f188a89b831cbc5d84dbf865a50e2172c3372b02097c1724be99c3a28845f44dbb81ee4dba3eac7d501a52bce57989ae9b6346cc6d88f809b73193c19594aa9a2f2bd409d8d16865f1694b2842a58ece13dc04780f325224c9410d825b054a0cbc8f64c1f8dce307a6dbcc9306762fe2622c6f1188a54426d9d0f51e9611ec87b4db188f646ba3d9c7b322e125f64be801688bb4e7422e919d0c7e45526d7c58b18c936b65ff8c0092fb5aec1dd83611c8e0e644be4dab84e23a9c605cc0b2d1119fe33f87249817369c60595611801369e5f28c0b18c135be37b925f26451ef619b827d0f7a56024f9cae313e5311e6238d6f2bcd20be19b82dc8d9f098cade87cb249a219cac686cf105d0b7612f82dd26825692646cc8d1b4d36a689991349b4f2e8419b8c1c9b4704149094da181fe54126cac069011e13d440e4d93861e0a5c8914007847a001c14b970a97df2fbc9708c9504be30726c6c7110e1a0d249798621060d360e44492009abf017c02c8ca69a9731dc04e4d438122025c2764d379c22347c13e8bd8987715a445f450d8e5e14345d8467b8dce16b4b03889f083a095c43f867a90ef30ec43b91ec9a5f502c36e81a88c6718548f3884f10ce18ca68ec42b210d12be34e84ae9a0f228cb234cff8dd6440242fca2310be24c266cc56924550bf602b926d286a0bf42fd4cc1a6e6519a65fd25f20be4fda65ac2bb060d03ae075930291e30074478442f885e158a659d657240132768ab84fb22bd323619e833b16a5305e19a8c1695fb2bf484a8afd297e4082645d571240132069158b9a98ff5a9c23190d898fb1a744a84c6d8dda1cac74e4c6b86ca5132627c05f0069312ea55832b240130eea5d95e6986310242ba4c258dd62daa60fc6e90dd632fa609c13b179d2ffe626813b159d2fee2e48c4e97eb098cb034aebaa361b3442248d995d630c41308bf6897333fc28f415191b20544221856488c312e421d8460976b4e3c22585629767099c6754bab8c5621ea5cdc25511412dce1b0910a8d571aaca3a4305812a02441824b318a8200d250ec09525b1236646c8a1c965b10bc5da4b2580a6113251dd3bb147512d625a8034963f40044fe8f7a94770f34ad4925f18ee027434986f7204e1bcc51d8baa963b539493d4b1386960c949d34ae795c62002286c50d11e52b8e01993f895b334244c148a9a5922fec4ef40b7877a0b042e780b71896286a3a3c2a32da91abe1a9910a8903184c3a343cd91521abc24085c1079922a645484810d5e409c379939f18e2034c54ac5812b5122a64a584819e2a22a49dd86f7090256a251dccfb11a7189435496d508d65b32454d3bb1e2a304cad448778d360a8ca3a47ed806206b2357c38d04ae34321c6c191071a32cc3f68b1f0d5e377c2aa8dd9204e56a437885811bc6262c06947ed83220e3463b8d7b163e1abc6ef8d07013a15546ec8217259e0f1c6a580231f9e30ea357c38d032232cc58f8385025e04ec4928dd8846709f466c4191832208cc1c2812f0dca227c3a7940f0e1e34ba318c21711bd08ce11987ed071a31dc89583ad13862daa119c94b03234eec1198c77013a0e3437b86e50c622ffc35795a9204e357c67c86c90de237ec4b8846b1bde0644a5c4631976656a2119cc77071a1fb411983ad0d5e18c41c2813b1bea085c4e18bc88d5f0e34598839b164918c6668912b176614a2119c38d11524c1c2ed8d230e5a409c357955b04661bc454a86308fdb1fb463b838d10ee02746cd969d0b921b944b88d8b254e409a43bc38d18ee1fb464a8385025e503c38790972aae36623f6cc77071a2c2c6c18d5f192919866468ca68c632a0468487248aaf10ac2ab44b7854650121d6c6e524b10e361c684b7075a19843f68cb1204e56a43788c9d196912de4a583ac879b361c1e68384875b4eec1c68d87075a12dc656839b196112deb5e838502762eda1d6cad9163a0e142a895a8871b19846c3841d075a0e341b093c5096e509c3878d42896f1bbc1b08537278a1c3c38e8b2c875b0eb433096c52d7a0e341b08c770dca361c2158b4d1e56591c885818d054612dc9dd8bcd26d21c24263879f038225c464584a9042e37b225bd6bd15790eb61c68c770dca34346c3842b0c62323c1d688c90e96409c45a95a9111a21dc25b82af18290eb656d83ad14764eec65e43ad865a0cec7968bf4871b0e343f683ac871b0eb4b5e838d0dca361c2158d6b171a409c63e86c9179a2f2c9f88abd15ce2f1225bc6c90dca17bc396819908f212a4a8a91fe875b0e3433088c9075a12dc37285ad204e1c2420e84250d921bc43cf80d3288e) (ReplayFast.packedGroup 6 0x78c757915705fa138c2fd837f82de15da17ec24d22aa0ffc8ae806901963f940eb90e1039a42ac0f7808b03ba01540da81e302123abc05f82fd24c60bd4a4d85fb21fe45048af804b047e58dc40d873b02de28c217ec5ef0212451c07d821d0f4a4aecb1b915f0a0a315c291424d81963f940eb90e1039a42ac0f781b503c604248ad84df0c1e0934177d20f1eb909368ab85ef01ee08743d287a70eb2093487f968505ab11ec8ae424da6a6137c75796e305de0bf48a39141193a3fe2065d15b08ba42ac0e782d521c209347ae80cb22aa078c8ae80f1036a17bc084856b0c1e455c23d8faf06fe1d6a307c485292515ae01c80f11d5e131426e80a70bf61d9c8af87a72c29117616a90e1049a3d7401c80f10132078c2df81b50bde04240c68e7d03ce1e943d187110eb21d8c7d780a708ea1314568860e85ab08b40f1424da2b6032c8aa8109092605bc0bc8dd68197032c07880f3189e3d72065d15d036a093483880cb1ba6071e855804503c617bc23e8df118d23ebc262915b22b21d6c28087a71cfa43842ff915129c2180c2b840cb849a41c420e81b503c617bc75781c7039e438416a915708ee15ac26284c722b645640b78f5d0f6a3ebc8af87550eb617ec2d288190f4e578c10e867d019611722b5c0451be2374a16ac1c721c209348388045036a078c2f782d5098a029c3b387a7043a07d46ef42d5838e438402281b503c617bc16a80a70ece0dfe3d3821d03e6454a16ac4c722b622cc8ac424d83c60dfc02281b50ad6207c3b382d5014e455c8ad84c5098e45643018589116642ac0fb824c9167140c0da810913ce071c8af90e10f6a3754291456b836a078c2f792370f4e0c0c45990ab038e438216ac3ff08ee01142f7963708b6115cb19915b22be18ec06584fd22b217fc8b190e1260a0b447f9914705aa3a5c8a041e383c611d48ad8cfb22aa37642b581b51ba2131426a8fe5008a37946f8cfaf01e24eda6e8d15b1ba237622b5cdd922b604242b584d50c9515ae8ad81e30ad6379662b8f5c9a8f13f478e456b9fca15ac08f90ab03c611d47d78755254604746a3456ba2b6376428081e30ad643a423a8fe51f5e1d5c3b1810921fe149426289fd22920b4416b914725f618826eccdd922b9377e2b7915e9bb345846ef816f1eba45648ad81e308ea122c8ab8dd922b2078c8ad848b22ae13d467d91550212377c0b78f5d007e018c0478475012237940da81d7039a438485580f71d161ed40f7875522be20a4282820d1bdb0c2c0764de580aa15ac97e8ddfa2b233ec8aa915b03c611d4084907122c2122c24b915d22ae3d7401f8ddf14a258cc7f2881f1046192c91b875f098a0c0c74583e1215643842c482030029378e7ae807d1f5e461499d92a51fc9377e67d9155007e078c23a81b518d23f940eb81cd21c242ac9c58e8a9bb329447f24cfb83c6456c248916095ff144c076401390324a8c22b8013258122e624791608e6701cc0c4465f8cde45820f1c56b03c64574991812f0ad6078c8ae8a4d1e260d4c9398cfa83c7078c084921922b5078e37b8109243a1c3438787110e66078c25ccaff1eb9078e8af915d0cbe45540848eaf007e11f46ec90e122b612e445c805503ae078a6ecc5f1290a3a2a32fcdd922ae45746ef8f5d0cbe456c26f84cf1fca316c8ac465f9bb2455c23d856b02125874205915918b658cc7f2881f0cbe4fdc3d390e1036a58548af957522b5377e02e81090109376602e856b26a1375e8f781888ad715ac8ad4dd382de3d726a3c30320e115ae2b5851f1a8e374c8ac847522aa10042a493c524663f9402284c70862203c40b88190ebe58cc7d791571bab12347ae4dd38ad637460848dd09a8f15ac0848d471ba314042924d479a8e124c7ae84750ad604247c9915722ba15248ac8dd122be14142924dd188061fec62d90e10cbe3f926e6d2870b09351e28f856b821215ac8ab85032b1d15ae845915d09be133c7f291590ad627e60b78d468ad7133c8ac84f509be27e47f28dcd00d213148b090e1021206249a593db21fe451c8a4856b0ec1373e18190aa9b9b457484584df099e3f948ac81791a8f3d7462dc47b14a3100c27a8a511f5d315e24b9160989f05e4870432986524502573cfd515cd28c608c9070824b06f40929038900315bc83846498622454a084c10922b517560de929311d1084623e847b22aa45841ec9156824b06d40dc90ab023e3e0a084c1091d5a2542084d15d024a45540879147062604247ae806302063f9401c8089021a4384077847d1d161d54108915f09fe07d4414421181de043c08481031fca0434870812522aa3d7401c847d1d161d6c3d39147042242ac0dc81ef04360f748a942118eaa043c8a381091eba018c0818fe50112043487082110ad7315c8a9421181de043c08481031fca0434870812522aa08443ab876301a23abc27e84f922ae456420889e72e2e131428d84e1287a40e42b48fb30c924d5c40042118eba1f5c3ab87630eb2451c1898f5d00c63d4487f900922924ce416c9039098e06d40dc834122b242ac108811f14624a2c27f915e824b043c8a3831302123d7403181031fca00e4044810d21c203bc75785d522ae13f48ae847b1d161d543ab875d103220a43b187d703ea07bc0f8915f215641c409290ff26720b641088f5106810496084810d0316)))) (q (q (ReplayFast.packedGroup 6 0x2fc68491968253457402790390212026409490e1043a456c8af850103c642ac2d2820b241629dc8aa855103de41c408a917f098a493a0f7c5a52bee114c0d983bf27d20e520f1c12921c208748af804f207206f48ad915d022e07bc1f0820d02f21dec9b6824d22aa1e8c905878d131d05e63d284e282534574027903902523d74078817922ae11ec7d781e3215606ec3ba81f922b610cc8aa41e382523d748ae817922ae11ec7d7875b108e1d5c40887551032128c128915f009e40e42d2915b241645542a883ff1e3a452c2c2843509fa31120bcc4a3025209448af812b809e15bc0c34129a2ba013c81c81091d5e078c208834b22aa15448ad848d241a05e411a817320e204a48558329236104a691f8625012e080c4ea81290d560b0cb004129a87a025c017801d025604a42b986272e2d0d2e084972483c7013c1a5915503c6456a1a5d15722ba0d2c0b99071009e40e4179915b0a33486c8af434b98ae456a179d639247258da10ec4a304a2013c81c804122ba042407981f5037a17c49cc915b043a13140f187a522aa4aecb1b9157091a05e211ac04f207245740848179099e45542a884c50a12128c11a915f0c86149c2f7825102e636d487042519eba03c403b42358b12013c81c856f0b4a41c485581f7147105e62848522819f0154b894077a2b2456c8ae8f5d0212140403b85250a02013c81c803b0212131426a84cf1fca455423e80791be21d540da81bd03761fdc95190e1215658e4576935520e20c2c1ed93e122a60e8c10083d680ef457402790391eba00ec03b84c50a321354267917d1fca455423e85511be227f40de82351ad20cec53440778bde457402790391eba00ec06780770eb6211c0bc947322a905e608482f322c1033e7ae810906960bcc1289185267612141a891571fca033c0bc90aa869717bc8ae804f207200ec8aa847d0aa259d2190c04f207200ec280850322b24f948ab42d785a243fc16c914701320b5c1908109069517562058fb70c0515ae26b810927ee013c4ab84d70816016422744e18112013c81c8109022a07fc947889506161e04576876309c243820fcc04f207206ec08b87550f16066c0fc915288a752b480581b2889341c4152c1f1009e40e408a8065037a03cc020808f02123ab447485d50f024aa491b85ef0ec64a143d284e1028204fc26284c70a9245540298493089255d41fe915f054a1d02126c04f207206dc08b915d08a64db41268f5c89c70424280804f20721e3c9a384e3228e18845a244e3809e40e408b81ef0f1e066c2c4810914ee12e48b180fb043a45749059155009e40e408b83e126da17c43bb915f103215bc6a3915689730c948a3818922a5114e027903922b60f8407b96150eea457c8aa856f2416455c2c4847b205110ce2c4920a87c3083c027818486534e243bb418981f64c72067c5010bde04240c490e115da0c2c067820122a5033e8ae8089009e033c0788f5d186609368aa81e38816482c267942f0fd1033e27d8069103a033c95d85892c6e482c8aa4189811213ec034804f207204240fa80f3037a4dbc10e830b0f4a29dc9548209112a41c20bcc04f207217bc0dd915d024b013c81c811709f631942c4920b22aa032eb1b95e126d9013e8ad80cb049a45548ae804f20e205bc7ae811988fa034a065c12522ae01562459160809f04948ab824d22aa032c757804f00620484091811f2156015408c8f5d007e456c0bc938b1bc505e6281848b117d046608c81e302f2589208cc04f00aa04948ab848d01a501560918121006204948ab8eaf08ea0462027c24d22aa4574084804f08ea11f425c404f82aa093406581e300aa1ccc7ae804f214e054a02ac055215645740f185ef06061e2491b88490eb6160c2a4818902f23d720c4c0cb1f5e53fc7f2405580ca0f848af81ff0312456c06593d3049a19b4a2381791eba0e8c2c4812522ae04242818aed02a60c2c0f185ef00aa016c7f290ff01123ebc0788755019e1efc27f94610652458a0c4c3e102aa04948ab81e3021218240c4804f2cb90f860aa812522ae04241f08189009e22e404243e183c617fc8ad41c7807e3a2a092c1e3024a09348534125824a078c8ad8519049a45748aa816388ee034a092d15d019604243258fe5024a45640b189f920e1058e092915909ea0424065864b1fca09348aa84c7008a0ffc8ae847703c617bc9ce83e11036207c2c48811246e211c21983030b0e42ac1e681630e69049608480cb0c963f948ad845303c617bc092907109c632742ff90e1038e5b4c85541c7a43e39f2092d15b22ba09348aa84770196078c0b78f5d1f5e1d5440c963722be17fc10695f721c204940e344e381964574126915508ee078c2f7939d103e48dc42383030b0e42ac1c6811f21d1117662d915c849b456c126915722ba483c7ae847b22b6483c7ae80cb1f463f9402e8faf0eaa1d6c951884708ba15240a9811d023e373c838445da2ba078c2f78582849b078c8ad8485248e197a08cd15b22c2140c45f40cb83c6032c7f2811903ae16fc7bf4119849a45540658fe503ae43840e690ab03de078c0da85ef02323d7401f80f7043a1e943ac807905fb11f48ae411981963f940e690ab03ba06d40f1810905fa140c246816f20e2148c08c85ef1d5e135427191590bf6457c2c584f718c90bf60658fe503ba) (ReplayFast.packedGroup 6 0x6dc2c5936d23323ea205fc0bf041e013c0c540bf80ee45640089155080200240279039017e11d4246915714de457205fc0bf20e2013c81c80c7022e42ac1048184818f031c8729152818f02fc8388649228e02540bc807722b2002427b804f2072056c09882090bde42ac0db8dae817f01dc8ac801122aa013c81c800911d2031c7ae82a51fca273c0279039022a01dc8ac84f708ea123405f9156818f48dc3ad92a90f4a031c185804f207200448aa8049001207d4084807300f2187409c84750a06149c2f78125043d004600481f5009e40e4008812920e223a495492370f4a1d6c065830b018e086c1ed920f1eba033c30e40cb801204a4838804f20720454065847500ee456427b81f5011e4a3c7bb80f7228e480c7ae41298022483c7ae81292156024c104814122b906160498109061603b42838179a2c60c7c8a9414181ee018c03b9159001213dc0fa808f021217c41908ded1b7504a67ae80f7009e40e4031801100ee456400484f703ea023c2c589851f521e443c593250f420c2c10d812587b6033e19893c1228d032e8ae8011001207d402790390be20bbc01d8e8b25864bda008c04f207206d40de8fa31fc900268af807722b2002427a91570ade0f82004d15b0012458c8ae801104223d74065920f22a9032e004916322ba00441088f5d22be01dc8ac847722ae04947f2856f08910046004916322a607cc8ae915f00ee4564047804f207204240658f5d007603dc74581410eae1d6c18890e50ec61e9c8a380190022082c7f290ab05d6456c0db877526a64552065c00922c6454c8af81091d5e033c09480cb062243948a3801922b608148b04129a2be01a48ab80651001032e004916322a607cc03b9159011e1db43b188290f42032c008c1f3009e40e40de915b2522062410d82d1228e0f6c7f94009a2a607cc03b9159011e013c81c831f001245540088fe5008203cc8ad812905de050603181408253013c81c80111fca03cc8a9831f03e645748af807722b2023c0948f5d00c611ec40e91571e322002094c0111fca456c027903901e6454c18f81f322be083c03b9159011e06142b7915700d21db48b0876325620b5c9484011801245548af81091d5e04a423a915b0a0a4d4c7d184df002104a68a9831f03e601dc8ac808f009e40e40948f5d00c600ec07b8141a4fe3a2a094c00922aa457c0848eaf22b614149a98fa309be124c008c3c5056e17ec2904009a2a60c7c0f9915d00ee4564047804f207210742a880c91eba0044032800900d241c48ab81291fca04940a084c520da456c85a848d1431050603b91590802013c81c80490862203c40a880d0ede12c40a08589036a06dca5690aa8253131c8bf401180ee4564047915d22a607cc18f80c91eba013c81c8011024a3f9407984c71fae1db2092c475139d004603b9159011e45748a981f3063e03247ae8011019f03cc065d15b1fca41e48b0401180ee456404781f3063e03247ae8401009e40e42a88049103a1db49fd877b10261f043d08431098a131c7f2804d20da583c0da82d103124db48a38011293640548a040c980c611f407b927f038d03164e78fe48183162426140bf87de1e24411939c80ef013c0948fe500ee013406280bf22aa135c24485d4817f032c0da80c50822142406490ab017e457c0fd804f2072045c0948fe522ba4db43bb878b0336162406084ba819704a47f28077009a042406540c582523f9403b804d02120314065c0c10179031605f915f22ba455c0279039019242ac08b81291fca06d4065856b22a901de05f915f019242ac0948fe522ba128c0848f5d00ee03e48ad91470a021354067835122ae11ec06281b52e120492062c04f20723e8c1c691550aa23734b1b40bf82523f9405f80c189aa456a05fc50b009e40e406490ab022e04a47f2915d021206848aa8179018202fcb0781b500423d749b6877509761ddc0628589272505e6027903903424554024850b019242ac08b808b02523f948ae810905a205e4010804d00ae12ecae98f5d21fe1624338806308fa40a487082d306160aec8a0823f056a1f0c39e83ff22b6033c8ab417983424554285804f20720324855811702523f948ae8109017a06d49b687770f1605e487081db03c612fc2c4819b018a07dc3bc907102e63d720bcc04f2072457406490ab022e4db43bd915b02f208341f041e38ce206d4855804f0212079416982bb22824e8c8a941a1825215ac7f240c9a2b604a47f284a302123abc28084d503c6457c0f7859f019206d483680bd227a3d7403b802101f203dc25e914721c21a541f482f90bfa4d52064c1ef0b4e04240948fe503c6457c26a915d01920684101906d1f4643847ae87b522a903260f7859f009e50bc08481291fca078c8af84d50a024574251903914ee032483680bd227a3e8ca828f5d00ee00740109155071a03e40d584bd0aa22c9c8a383bd0d2a5344a5340c983de04240948fe503c6457c26a850122ba025c25181c9034a43840fa80c9097a07e47ae80f700ed07e6338830b009a583c01a82d1057608ec4bb9141056a51ac25c40c98be2013c81c83fd081610448aa91570aa211dc06441ef821204a47f281e322be1354280915d009e40e49968a490c0612ec0e4915522ae0ff4870855108ee1fea0f1c4d5012e1694105832f07aa00c4010862b24f6)) (q (ReplayFast.packedGroup 6 0x14dc0a8412787b60cf463888c90e561bb41048bf924021a6c35d888d111e225c725886f101602ac5118fcd0a6e334c3268647024e07ec67181c883f75ad472580ab11920ef40fd82a31712283c0d683b484130cf461f8205ad9633420ffc3612b2a183481541fb910219dc360874a83f31cac30a88e124ea034a0f7c8fb0395078e49682e283b71c9447e86a90bca101a0e5cd5d190628845c841c9aaba357469986071ac209fc62141b78fb632aa078c0f128f623d20d9d3ed12a1068666b89312592349c79a8d6283373c4c69341899a1218420c3c3c101c10616397896482f30d8445741739a2e31e20a1cbed16b62d0c1338b8082832b9459f8b3b15ea109c564413f9e662bbc10b8bee8273302c894406180c22b5a095c1451d4904a611b82271a7a221c0764125a7ae3ee208ac1370dde4b8c9ab893f1b820daa084c27d0011033e2968372819717141e280b919de1daa064c33d2a11031623e96b6817f1bac13c40ab978e32f45108df4814f1a7419e833880cb0cec19b8b5e80ab015c02a8d0d00c9015e02b93bb15dd015e5f7807706760cf45a0805500ca3da402b4077a7da50e2032d3ed113e01943a78c611ada2f92032cc0b27da227c460804f0e9e478460040579b0e1074b5e838505162d3202ad3ed191a50e2027cba5193628846ce40499e6e426414d909c808f2c541b840418d324e9a009c7f123ad0026004801300aa456a004c0411eba011c8aa82fd008e4554009800921c201dc8ac804f207204248ae94270aa2012426284c71fca015c9be915a80af1314923822d1b7a36840c84049809e011c81c915522ba1544020818702c2443403b91590092457c27b84011eba00ec00490e10862203c40b880d0ebe12c43b98faf0b1242ac7f48fe4809301040958012808f456c00981090a06148c75781090026011c7f2850300ee45648b083d922c613e400490e1009e40e426284db09ba0124838856f0ada457c2d485270bde17f402b90ab039652b202bc117037636ba024c1090026011c7f2850300ee45648b083d922c613e402480bf22bd01260208f5d01e2013c81c803b03fe138444a90ab0f0206ecb80404789be524a020d15b241e0024870804102e641c2020d15d22aa004c2468109264e43fc062804f20720454032807722b21004024800921c2023c023873b0f020102023c07722b21004263804f207215440248057086e045400490e104ba050c023877680af013c81c800921c2203c023d2a3008358e428c401380124384009817322ae3d7416a804f207200ec8ad8041036a01dc8ac9157080601a400490e1011e3abc52896330ff23f94411928503921d7c855807d1eda045c07c873b027e451c12c83f121fe015c9314041a2b60024870801300ee45648ab8403009e40e408481731eba00ec8ae8c5b08f63f94b1987f91f46207c4089155108e50442a884c50b0a54140c840138192004c027903920e2045403b915922ae100c27a80690012438404780cb0f0220ac3b1851d096619c4023915f0b1642ac06781b503923f9402080a701ea02ac39d914705a208ec155959b2281033e00490e1040607fc0279039022a01dc8ac84f5011e4574179915522b645849ed8fa3030a451c1ef8fe4808f455c03b915920e2004c0658781105614742c487870ffa1d8c3c6800921c20424103804700324504067812922a6049485581ad12ea007401883bb1435049618b83db03ee4eaa067c1b5024a033c8554125836a0024870804f2072024c0e489b91fca451c02080f5014d033e00490e1040e042400c9141009e40e408a93a122a5011e8ab807722b2100c27a90710026033c22f80cb0f0220ac259861b0a3a1e1c3fe963308ea03240279039022a01a404781091d5a458c352863d264e43fc023873b048204942c690aa8253002409c90e0824b01a403b9159011e013c81c81150806011c39d800921c2081c415851d0b12454c0fe8125025204e6932915a8253013c81c8047250a1d8c00490e1036a072409f8fe504b602aa092c3db07ae0e8c11581ae819741c402780cb2071033e0279039103e48dc065d6fd22a50326838915700ee456402790391eba00ec06580c92c65032e7ae82d522ad02fe004921b21c1004e027903920e201dc8ac915709ea131405f9155098e3f940098f5d027201249ce80c9903e208c91b875f07262252009c04f2072045403b915909ea0024870804d20da3d4c0da90ab22ba07dc23b936d00261dda05fd15b098a455c00490e1021202fc7f280c91eba124c2bb85ff2ae9032603b845d22b102fe838915b00ee45648ab84f50012438402790391d5e3e8c0e490ab03ee02fc8a3920f1eba00ec07c915d018f11ec03c80130ea902fe7d1805924c60fc2008c24906d500268ad80bf00ee45640089155001213dc0fa808f22ba03247ae80cf01a611dc8ab920922ba00448aa807722b2013c81c8009018e42ac04784f703ea02fc0648f5d07c2032c2c494ad036645841df820f20f24fa2067c07722b2023c0089155001213dc0fa80bf01923d7402790390aa2100423a848d0ff6455a065c01122aa00248ae804f207215442f880cb1086033c23a8582819f45740658843009e40e403b9159001200448aa84f70aa217c420081090b9a160c42c84771056455c25885032625032e03b91590012215c2e640c7822e) (q (ReplayFast.packedGroup 6 0x2ea1d3d3ed17d22ccc6a292b51bcd00b601686e083ff4e7c030811f026e14dc377940f03fe509c9718c090e32110c0148ce50d220e9a0a4c137281e509c38c844319ca00d205dc13719ca018429b85750ae61024add85370dde4b8c256814901750d961b28660879f1cac38f43a78c5e35041b2c01f17350d8e38782e080c30d8c29b806115050d8e030836506c60d8408f81370a6e1bbc84594270abe2b9c38c866080c30d941b183a700c202441e74061874e0d8c1b28061079f4a0c01a4061823e0d841b1836500c2430406e80d1023e14dc0b3877113ba245c1a74061826e14dc2e0869700c23f5465343a786c60d8408f8021003604dc29b96990e32357c4a241278e3209d467240dbac06036a08fc11f06c60d941d38127012e00d420896a682d718640f34127823e1b741b1836502d60e9c34a81370a6e1bbc344868f012a00d4093855d081203843908570824f1a5408f86dd0d1e02541d3836306ca00d4af686ef024e0b840b5841b08de429c34483cf01a6147c3008a0915e50f3e34a83cf0d1e025421e43cf812e12d21d3c14f02d750bcb53811f02d61b7429b84d30d2a04dc30186890d36509c02f805907b20c24092832d27da22421c8cb610d1505ae08f836506c61a5409b816b19ca00d49418390826304c45d44391823e0d8c09b869502d6339421741ff8876509a0b5c11f06c609d208fc11f25c618b434a81370a6e1bbc0b3942724be0814014844304ea339447c411fa5c6051c315862d0d2a04dc29b86ef15ce339486c402982d60fbc2a18573017631ac018801d005200bcb2583a7090a047c38986ef0e2a0fec0ff8f4709da0e44503818287231c543898c6b00623d1c27687170e16082c0b58029016203b446880e71a2107fe08f816b005e150c3b883650daa1c4c1c88396823f05ac2a18771017631ac2b9820b162e047ca0783cf0e1e1c745d881ff0e49047e0b5964b090e047c1fd91a502d6150c3b88b170d260d943838055026e0f7a1f7c4892c95047e05d8c6b0a8605ac2b9877109d229c44ba40bb806200a401790d911e200bc00e827502d6592c2438707005200bc00e8a25023e0fbc1cc83f1051e52d406b83232a8602ec584805487e30d94ae543ef86ca50321f4c29922610f863848a4d0fc60d5c1ba8b9504be304207ec0fd09350f7e5a395ca87af184c23443d591fa4e9c3588b10874f119cb258b310ae90e961038afe87272b8caa34373acc246dc180434b86962dea1a8cf1316f10d2e3ee8930849f05c412785728673542c64343318a7e479205dc0bb017a04dc99f43298a7e2ba4ae74321888e46ea137d5a304dd0c7e017801d249628b208ec11d10f64d5a17ec30900a23e6217cc4dd0a3d0a96152966685e71baca7e42ef9f0e36547c542e38dce309216bd2c903950b5619e8b0a843f087c5bf42c3864a480215dd05f1982509a15bc7091a321f8cb9042ab8dd25114903874f1b8d0a960178029087a23c2150c091087a41b2142c613176509fe46688c684f31074a99425b878a038212cc6e52871094629c87eb0e7d093621296b684832c44a6f4237a81e1c3c38242358dce1c22116c6150cf5089e2bf8eb8843f2dd410b8ab2843b55dc1ec9578842b25ec49842118d2a32d2104c53b08c108163128baa838f11f40e341fb8d2a18da0fcc541171d076e14d874482a304ec296941318bd049e3878214824b503c3878702818b0d9c4cb4023804631dca208cd6804733445b481270046334c09288c9018a32c4649833d187e07e2093c1251192031466b809d02a23342092c0c5024a049c66b838d04ae343466841278046181c6694125a4be02ac3748c9326f62da2067c839109a033a062c0c50d2e324c0928cd70e562da419e828503f5049609286c7204d049637b812719a2076c09281cb024e3344373802319a60314813874b19d61b244b8888d04ae059c2358cc7193e15dc5fd8ade824b1bdc0938cd10dce008c66980c50bbe0ef479a9457119206341518205273e02ac09288452b521a6c4b8854b0e52331c2e49252840b334409386f703b70814651932303b5049e66881271476335a093c0c50046334c3038c6d1926049c5b442058b82008c669898d082907ee0558e4b0a69072605b82571345008e011955719ad008e6688c9326420e745b48c71067a072406283bd16d20cf4373863b187e514c8408257083a008c0558a5519621a5c05b81ef919212bc44f4023877a1cac5c494472b12008c0738552839307bc64940c5841236dc5fc80c519a6072466b8b69187e470466840c583f61aa40e48cd70c4a08143318ca3018a08260e48cd704124c82102c1c91f9a335a062ccd11b6e324c0fd81c919ae2fe45b4834915de09c4108911d2226031438082a1040a1eec38d84b6842336dc1a48aef04e2447a104c1c9073e335a102cb6903f62fe46688aef05421eec4368cf7207a32c43e980aa83f707ec5fc8b69066e232435d888d10da08120fdc1c92aba335a0edc533015507260e481db18ee31c43798db7286d076e37b8cd117f22da402a81fb0e5e076c46483a7039507ee02a8cd72d760726aab8cd28323107421595890155054637389510d3648046588cd702a232c41d2819082a31a74669869b0c2a26340e4846b02a202ac4b894b91116331a0a8c46b0dde4ae40a841c9994635bc70088e082a3) (ReplayFast.packedGroup 6 0x568c120894b017a15d40bb80d30e320454a3381310f6636c418d81751b6607cc6d480ef0d3617acad686b70c76043c196810905320bbc7c58f87257639b2087c10f05c62542087cda90f660a5c14c8f7082130b8ca1c4103826e2e240208cd4817b3f349908537043a15cc0b8942680ef01dc016925f013a03fc0844077a4be04dc03b95a300ee03fc05e802d022a10f45078103065a050408783a11db650e20a0c115026e14dc0a0816502da5a6438780e71622233c076414181fe010401681370a6e15cc2f685eb1622039c0a08d8d0742053c2a6410380ee045421e8a0f017a04dc29b8105020605b42b985ed02822c420b6c13702ca058401a8141162203b4236857082830ae406d4103817a040c4a5814102da07fc020871905f2503c0b7811083ff02f403b8115020a04dc9b8416d80ee045405e8105026e14dc2af871926e1050605e8077022a041421e80410a6e15d40a084090895050629b857500ee045406b855f14521c3c2378552820701dc07f894b0a6e08e458c81410216040a0a0cb11265615ca081c0bd00ee04540828041028200d40b6870f020505b629b940f0abe05b46184105826e14dc0109699128a1c649de41038e4a1a6c08280d500ee045421e8a0f01fe252c11c84bf00822c6c05e81370a6e036c15180d3028200d408181ff081215d40ba86a083ff509c0bd8b048207379c05a8dea81ff04dc39788fd0bca17b42f595a301ce27d45888231030902f603b8091022a10f40a48751017a03fc0c28077012204540a480410282040a0a4c091004201644a2414180620a944a24103812201dc08a843d017a040c02080d3054200d40a0840908de19ac4d7414180ee024408a82a1087a252c05e8103006a0504387871901fe010406981371e8636cc20e855d1a560aec45082a30e4a1a6c4418d288283010406985370abe248420486a0822b010429b801f00660d9c66f8bb480ef00b409b85370dde04540a48141003e48ac640933f065a01da0a0c02d0292050404880410a6e1bbc150843d03fe509c51486b516ae23b20ffc091087a0a84377952b00b23e5c86c94b6829314dc377809504aa34fc387855f2a56437a0a0c115008200b437785670292509c82f8140822b1a5c08a4109808200b409b85370dde1cbc5c48d3f022a04242b388ab0dde509c0a0c05f11c5042609b872f17120454084834516ee32fca134115808200b429b86ef0e325a64471855e821304dc29b86ef01fb257c18040db94361fb41da40bba5da0c22020d39f026e14dc377925f01764f14a138719028e036c020830501fa251466d8ae706c903f638c813708c62b8c184923301fa35da020c14108d6119c06d80410a6e39dc9cf925f0ea202ec9e28719005a04dc1c481ff028211ac2319427288e036c08a81470e1e1bbc04e8109243a2b9c1278ce700c20d92084c3a117d22c145e181091a1505060a081ffa73e02ec85381f9a94e35242838505298d050629b80bb284e4ca424d4115abc6180caf4837f0935036e05d9447273e036c019814081b702eca1381370a6e39dc9e280db024e22b492f811481b702ec853802d026e07e40ff8093012e037478180db1a5e42fcb0641ff8176511c9cf853703fe050451441ff8176509c29b8463265202ec853939f08c6509c4568209278a051c29b8e77005a1bbc24d9233294e23cc49688f883f302eca138147278a1c6429b8e7724be4e7c016813702fa05c43b88ce7115a07e468788a1057e25141b58c071aea199a0fcc0bb284e05260a385370dde2b9a05dc5371cee497c9cf802d087602ec0a4870f0b6a05040d08575090e06ce7e687250d3606ca0d0c161295a00d42a38d2f031d050634a862d02810526a0781470dde04dc05d80e10d2a10ec29b8e7724be4e7c0a488ad21be0afc1c888e712cd052634a802d0126025404b8d2f1196063c390965a824f00ac0934141857e0e4205dc5371cee497c9cf81370dde07e40a09441029202ec0d081ff0e322e6a0ffd40f026e4e7c92f85371cee07e40a48141288202ec0d086ef03fe05ecb4f877104aa22843868d6683ff04dc9cf925f0a6e39dc0fc81490282510405d81a10dde095409b94410176228438683cb07ee0d0c1a2816d044a107c07641a1965a1c640ff88a08293497c21d85371cee04dc37795a310f2286c45188e7295a0af43b88d150069050621d85371cee04dc0a48cc30a6e05043b8925f04a24e7c0a481f9083a39dc09b86ef04aa228438687190a5e0e341d34141a4be09449cf894b029200bc0d8802b03f20e3429b8e77005a04dc377825511421c3438c940f2d3e04bc38293ed0e121e7c3f182cf0d220d4c027837103420504667902519110b3e1c6841d074d05260fc843b0292243486f414983f210ec29b8e7724be4e7c09b86ef0e32157467288a1029205843b8831f03ff1c6465382cf01ae13920fcc5371cee1bbc9c140bba7da36fc50e4061806a228c91e402d805a018405d81f92d4e11bc29b86ef24563f548d28a59128907e6b4e96a70a1e1bbcbb340bbad4e059c0168061023e14dc377877108c63502016c11f017614dc0b383df0ee207fc3778061005a471463f40bb8176497c0b38061026e14dc37794270abe053c38c8ce5114207e412a90d887bf5a74b5380610a6e1024add8d552b9502ee0b38537273e1a5c845938f088a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc00a808b011e23bca6188ea81c704bc04040af81c6021e043800d142a005448380af11761e74a018199151902be375899c809b0224046804d1329021e00a8907001a2854045808914f2021ca018a8d038604bc057892514c502be00a8907011602240c88087801a2854045808f011202343cd87950f9a49544ca93fd010e25aa040c5bb2cda29f486b8fa32416182c9208aa6809b1f1c92a808b011e07ec3618594802b00544ce804d14f21bac040896b23f6022c04793fd010f02dc531404d802a01344e6808714c227ba043c015133a1bac9ba91c8810300544ce8015001a19e450a404d802a267400a804d12d60054047808d01022aac9b48a9e8103005404089ef06aa250454f8a790bbe1b1437a834d16662934295852d083a04bc2b28a62810300540068a150dd6022c1e39376809b00540068a15011202340b681b70fbd0056006808f2776020405780e9002a1cac3e4804d12ba26dc4c38a3305be05745238c63143e49d449787bd0d890136057872b002a022c04782df02ba021c375804d298626ca043c08b011e06a44c0404d815e1cac04082df02ba01344ac80bf12550136375808b011e530a00ac081015e005c0a081d9011e022400a839d1ff90056057801505be0efc37681d5079d0056045808f002a0e7486240158116022400a839d1f8500560e986ed015e0d8420c8081002e05041628087006a0054026961283a7005405781a318d5005605780e903a60e74045808f011243147fe819f0029074e04080af002e050416280870dda0d8420c868726ae052c01a41419aa202ba074c0af077e0502057d4df2402074c04080e903fe3e9cad5872b0dda021c07196b5141a02bca51892d245102be68481e3015e12ea0ffc72b1a260766342920083a703a4ad586ed29be169410585a328da2c743708681240103a604080e90e561bb4045808f011a48040e990b9219247d468982c723ee48b4856824703b224cc8519093217a0a5c1ee891a83a70204074872b0dda074c0ea81fe81d31cac376808f011202347f78aa71a26537c90085a323ee48b45914081a9be089c102808101d2082c103820d154e1ab49274081844e0204102808b0112023463682092ca200c41dc8fbf29824802104c6ed011e02240468fef154e49eca3685a3005e1b84395894d0d064802040c7c9040a02240478209011a3fbc15e82c1154e0ebc0cf82b9010e1bb439587ff2402154c076806b0e0649d4132864d0a3e01b404087d48413089c10282392bd2082211cc5cf130626f44f94227878a0506376872b028108161e286ed0e560504113872b040a02e41e286ed0116023c04682390482170cb6780e105e256b485c424181160234120824f13b6505c4c3424f8116023c7e893fc8483022c04689d7282e260211cc2270e56022c04789e314d626448e482df0fe65b3c42993fd14a5089e37682050e5608e41e28b870116023c046822714d647e454b4239878a244c17883b4844f0f145c3872b0172022c047808d2b5a42e417896cf0dce022c047808d116a4da492a8a5b27fa29ca10ec9d1239225e2102c72b040908267cd84c0840b07541e286ed03ff0b7c38f41fb8112023416441b78f9a26520d4d53727f906869fe884b28410646a10899c831f255461087ca801b021c045808f011229c4a208a79031e298c9fe884f10aa49343cf819113de0eec49f899d139a5084483822b001a250cac0896b03370d141a18a3e8323023c0458a71288229e40c78a6327fa21543fa91c91339063e538944114f21cbc045808f282a510439782df133a023c044885110aa20cc3fa91c913de0eec44d84cb148105b6ac089428293193cab8414185be3f1a093c3cd24be28ec0a080ab024e30dc11380d28283049c06981410afa10a475c4141824e28ec0a08da51a0a160437e88a51a0a32b40db8bb68283360409380d28263477c4dd8ce31041049e37b8c771a96049c09880411a7504c651d811d02622fcc602843f04c62d2a098c6f718ee352c0938131023a0f34aab8bfd028216bc624414195363032098ca3b079a047461c8c590322258a093c8d30d2a015208ecc7705a2045637b8054821f18fc00341098b6e2712082c2d70045040e0cd8022817b1024aa840b7a4be1bbc29b8137017a041405b81091a06049c081802d03c60104087811d0229049e915862d03f504560f1836b03420814370410f82061bbc01680bd016e078c02085371769042608281030dde00b405e80b703c61a5402086a914da4fbc3128977006a4d5c21e85d51ab1041601680b7017a1bbc0f181050d5229b44bb8944820b00b402080bd016e1bbc0f1810525c6040c34a81370a6e422ca138c81023a0daa082c6250c5a25140c7887a820701ac9f68dbf003e052400f801b020903f600d8126816f02f434a894b008214dc37780fd0b8202dc91594d5087903f692f80bd0582010409b853717621c3c2b0855f0762554436e840b035101ae05e8607008201aa05ec94b008204dc29b86ef00ee51043958b89017a17b42f581030e32042428f872b1a7e3f3409b8ce701a619a407e87252c461934ba593331e8633042b3410980ee1cac05e85eb1f9a1b8c99081371712010429b892301ce1c94084942702e232a42ba4109805a1bbc29b80770e563f34371813700822e2449180e702061c941ec8a2b2642) (ReplayFast.packedGroup 6 0x11ac06594b90b920714006857d03a606bc0ead37b17b506be37f86fb0d961b1c0d741d3835e5492006c6ff0df6071436386cb036e00349389524801b11d4372800d022f4dec5e4400d8df61bc436586c90d8e1b944c98a212c52372c134825d124e47f45268845111a49542008591022e00340a086bf0d7212a4252885d06661a9a0e2c6e5004630542be937b191d06de37b9323036e33e20e0d3bb0df61bc436586c70dfe1bdc5d68e15144206bc5e541b781a606bc2c080aa835f256c42241ad8dde48ac1c792570ac506a61688054803b1cbc1dd88fd202e29c400b80e70bda06b4a97801c8343193c3924197959e2b945818b3f05ba2b22006c00d248906460068404831f0034980416d801a4c920afc00d10510576006881c828300343a1411f801a1cf2074c00d02bd038e9ee828e81b7461c1b9408d8dd656fa038c0e900e2174465d4071819601c413f808d1bd2036c5108bd081b7032c23a8fcd0cd228846918bd680e301c419e80cb08ea37a406d8bd71f9a348c33440db819614cc2bd8bd0811b01c407180cb04fe008c2148c3f123a42044648d23199501c6a20807101d2023413888d901961cac37684751afe32441a480db0852445c08f84470b620572046d441173901c60468b9d01d22f14065807121222f42046c0e9011a032c65d8c9100e24244011408d8196023413184290c7221d43f18cab02822834678415d838a34c20a0c0cb00e242441cf83c114ce0ac208fcd71160d03a605b80e911b22302074c0cb264251046488b67067a02dc1a488d904e230fc31c824d223a1074657847d22fa05f47a740e3867a2d9a065c0e90196047c07180b71c060e6c6f740e381c65af45e880e32d7a383c2be80b71789022e0458dc08197032c071812797b2288470640e981d2032c02a40e981c6032c07480d2823f0f94813411da77625f43e840e981d231545ec8e0d066e1b3c15188bd0f760a7c13d811d1a3e34dc2138e130d52119461e411d8d9e0a8c4d68d5b06ae20bc49d8e132d762fa2074c0e911b2264a074cbd318a2246462340e38196333c5b380e319220cf412c40e3999e3e5432b92cb18dd032e06580e301d2510464840e996ce0cf44e98cba81c7032c06980e30e564c8493a839d0f5a2f145e98b7d17aa0d544d08b4f13523fb45dc8c6d157d038ea20864481b757acaee8c18819702dc39580cb17ee30a493a8c512882314c5a794f512523062065c0d30e5649d4a2095eb019630fc27940cbabd6174a057c2170c45027605d9664811f304c5b8408d944237ba00ec1af035a007406d408b87861cbc28682c10e4e260c05683b504163422044c6af1fd9021e09794c48103333435e406b825e032a026c33710ed005665c8ae501463002006c015023a003200ac00d009a229404086fb0de21b1437f801500d6348c4b0857d0b0225644c5895280d7003402688a501021bec37886c50dfe00540168d23010e008c2be806a810f003402688a50dfe021c2be8a53144224aa043ca7f144224d2040c04d114a003449b804d114a005400686fb0de21b146918127138101ae00a811f130100569dd806b010e022451e800d002a0f6c04e811d150e25a42d7808081130224035408780d6021c044c08f011a4da2043c08727762a1a043c00d002a0f6c04e806b11925b144b4808711fe15540404087801a01ac00a899304ae0eb44028384810300b452d406b80d6003400a83db013a1bec37f86f10d8a4eec040800d01a6478c53f4081801a262c53f857d14a50056006806b0df6003404080150116023c04686c90de21b140438987274e23f4b5d869b0b9202bc4644087801a1bc436286f30d92020400a808b011e023404389b711fa17249d385970d361aa4afa89c6810f021c00a82cd002a022400686c90102022c047808d13b627a49d388fd0d361724057d5f50b2d022600686f12d761b12043c0870cae0052043d1c90fe6214c00686f30d920204045808f0b2a26da040ca71002901ae452804d93ca003200ac979002a253c00696c51415005602688a511021fbc00a821d16e6284c9ff8a0a809b003400a86ff277600b4502857d13f500564bc89a5009a253c00a8a0a809b282c00689a50de60274045808f079a1bec45287ef109a08744a089ff27fa02dc4fd4015811202340c7400d802a003448d8015001a25e402689a500d6253c04482e4809b2834043401580d600544a4806b002a242c026806b002a02040ae89608103021c00a804d00d64a340cc81411296256200ac04d0112023405780e3041e085c49a8015036e1e6a00ac04d0116022400a892b2842244200ac0870e62013400a808b01120664aa9808081c70cec026957f011602243cb81c0815f02bc12f8261132102be19a8089011a0b6c0718679015d038e3e6880725b502be02683350112023416d87cf0f3a500c3e39255010e0054045808f041e008c3988199130e4ff40e180e3130101360358015001a235c472804d11d61ba40fd404d802a021c02688ef0e560b7c89296a2809b003400a88e500d6013446b406b810e01ac9dd80af002a0034045808f011203a44c3897911ba008c4c0852d042e065a074c0870e560b8407493bb015e00340b6814181160224a1081410f3226dc9268a0282db02ac4fd892b02bb500c10b879d1012270a0a0c08b011e02240d040e98dd6)) (q (ReplayFast.packedGroup 6 0x26e00e85e31e0e059c7754097803a1c5c3898289061253b47518efd007a2fc401d407b801e007476740578dda1bbc106404b8aa2531201dc29d1515003e04b863b0076037c0c78475001e38ac7538ea10922012c74f819b003a41cc74c400f812e0074385800f1c5e390c02b8297034238b202bc00f031e390c2488e35012e037c71b801d1c5e11d431d80571c5a1ee4b8640578e160682007c18f08ea037c04b863b003a1c5c38586ed007a003c7658ef91dca0a7407c831100f61d543ae92990fae5c3475a864f1df60a5404d8ec31dee0254193858f07f23a3c9578056801f00f404b80df031e06a423a863b003a1b5405d84911da63b9c32e9529053a03e4188800f065601ec080810d0eaa3c3440c82d32ce63bfa05dc03d012e037c0c781a908ea18ec00e849d01763b2414e80f900f61d5440c92992e1a3acc327972d1de104061008100817700f423a863b003a0ffc0eb819705323b1c755864f1daa13f422c88230ebe3a2c744817b0175065e01e84750c76007403e875510324a6422c819709fa3aac3278ed480fb11d403e41d787fe00f423a863b053a03e403d87551032116a0d4c4750c7600747848e3f1da23bd4248803d053a03e4776807b07fe1d5440c929908b213f4785864f1d76065e11e8a7a831f037c01d86ed01a6063c57b80d3003a1bbc0cb8e2f1c6638dc188806908ee38d422384cf09be131471c8e2109ea010c07a82d90e9207cc1008e29243639020cbc0d3003a1bbc23e847b1dd23b2c22384df053a131472982d90a2d063e7158ea108f63a9206fc09701be1bb4b9140df9c863c2423587150e2e1c2c38980d301be078c02e81451b91040623d84fb031d02ee0a28e5e812f1c2c04b87268137080427f818e812f1b5438587130136025404b80dd0d1e154a04dc5050076007405d804b2e523bbc7218ed31d4e03e414e809b021a486c2c785ff0a4a11d4262807b0eae1d8c40891491cae3eac77f84010862007438a87170e161c4c78485511b92075c58c817b07e9026e00e97291da6390c01d8ea7053a3b9c05d8eef0e2e1c2c3768e9307f2026c3ae87d703524cf204dc1c71e11012e04d8e35009638aa05dc6ed242202ec2488664817700ec00e8e431da63a9c7738ef901f20a7401e800f2436163c2ff8475072a01ec26284df0eae395c3b19148801f390c01e801d1da60a7418887150e2e1c2c37787131d2607cc05d84f51dfe53b420584cf1cae30b40078dc88177390c00e8ed301f202ec0c7403b83b200ea05dc47b1e1100ee0f381970e2a1c5c38587130076122c72180bb1b92007476981711cea5aa475e829b01f23d7c77340bb83ce00ec24593948077079c05d849d03ce1bb436b86671b3e1bb40cb86670c7609c4168801d00765aa40b8817b1cde39c473581db07ba39ca01dc6ed032e199c31d81e708ea007438b870b0076398c72c803f020240b41d04101803a397c1bb838b0202397201dc6ed032e199c31d81e708ea1b5c3b8803b003a05d411283770716087475981011d91089600e87170e161bb4b8f421d807600741bb838b043a3aec0808ed0843b0e2c1bb8175007609c4168801d0aa208747448eab038e1d543ab92990ec627649488ec125d6393a10ec1750dde0ddc1cc838b020206bc75883dd1d0d02ee0f38475032e1bb471b8e351c860ffc3338e3f0c7602ec7128171270d02ee8d28271003a1c5c3778713028a116c711881f27ea43a491b80bb0606073471341e7ae3a034c72180df1e11065e0cb81d91dad078e377848526a1076602f801d0e2e1bbc389827115c609d422784df0175065e00e86ed1d8e38c401f8ee10cde199c24584750c763b640cb800920fe066e3aa88192295065e00e8ec701f236e4771816789fa247a080c29b061e0a0c83f40df88fa3bba04dc03f007a3a7a00ec01d02ce026c00e86d9072d026e0ec80df03ce00740ec83991dc100760ec809b0336076437682710416302c74d83eb04e21bb46058e8525f6076406f832d0e2a1c5c38593bb274e20dc58986a90202007472681e31a22065c0dc8e7883b3076410e87130e2e339c97986ed0742037c38587272c46132476e421d8dda0e8437782711d3608360068c0a83b31b640ec83232b95076606f93c10dae076423596a483b31bb40adc66f1e09037e37686670e165ad40ad820b041a037c38581d8841b1bb46d5415b81be4bcc570815b1e09082e377800c81bf1c5436a86d90e2e1bb43778713012a025c06e80df299656c43478ec51dfe1adc7878673154a2ab452e88c913d629d44bf8a9884130cf41554207a4b24d7a102c0b7001907fe296834c833f03d416c834083130cf460f9438822f00346ff9441035e307c08b40b3877e024405680b3170e068c0cf8188801b4eec006836e83f716fc12d4185830a1cbc41b8231045639441dd872f11fa1c9407383a483cf193c9d34139ad7651040f381fb03fe31dc39783f51dc204e40c380fd161907fe63b83c1027309c409c41fba882199a0f3d3a707ce0e64112823104de34220f1c1e7139207aa0ecc9f50e4e144c39241d3881e13ba094c129038b0fe44fa85e111f9070663c827d16e102862c0857b1be50036050800c836f4eec05541afa4fa323a08acca518cd011e3f18046801b195c006802d022900360e086ff277625c432b86fb0d961b1c37281b708ea) (q (ReplayFast.packedGroup 6 0x816102822a87730814b7b4087840a021a0e0c20503810056102801482e708140b943ad840a0f82081c2050205013e102804e874f08145f443a5840a302a1cfc2052b2d0e6e1028bfe844308141104397840a34921c8c20512090e3e1029114871b08149cb4389840a53ba1c2c20514850dfe102899e86e708144cc436f840a240a1b5c20512110d961028a8e869b08145324341840a161219ac2050b0d0cae1028d38864f08146cb4323840a376a18fc2051a150c6e1028c408623081465c4305840a35f217cc2051bc10bc61028ac885df081459042e5840a2cd216fc205159d0b761028c9a85b7081464442d7840a31e2169c20519890b3e1028bde8597081462e42c9840a308a163c20512d90b161028d4c857f081460842bb840a33b2158c2051aad0a8610289f0853f08146074295840a2c3a147c20516050a2e1028b94851308145e14283840a300213fc20516b109ee1028ae484df08145b84265840a2e12130c20515e9096e1028bce833708145934179840a297a035c899116a493495e806a81cf4c1c540872d03320d8479580e702f247940cd855283d308140438205119228845f541e5917620d41e2818d03d2079404c820f099609662c59260834b06940134255acc25aac148409d939e485404e4251867a300a102c6f7040a31dc02a414b82963282127cfd51219078e1e185c503c509362d4802684830ccc1e4422b967a2b92113c42301a506861ed8054810f089c043824f0456021e538872f010e009c550808b078233749f68899116a493492a80b71bfe14b441e8d45127e06846968a031675021e66e8d6506ae4fb4126824102122cec0438fed1bfd09366b2824d167633749f68899249a02dcb0f8dfe849b009c397814504a2351405b9413049909466b28cdd15421a5411782571fee0f52120c5e719ba16e45508a930bca43b46b2818d06ae0904526822f282e04bc12b82a3106e1ca46e28a451855093e1208d64849b37fc9eb8d1a848333746d3822e84732a4401341c38dd622d2043cde7074606d40e1808709462e5a043ccdd256a10740438b288387379c384879f004e064c0e1889d0471070e20e81c3014608e605b8c6083870a2c0e142318e722dbc013422b99ba318408e8d2d017e2f92114c0b30b9d089e6ce93ed0e9622341578be4844b156c432406584ce019210ecbef16ea2e845af896f174508367a1849b01a503b627380ec81cf0ef4073406ba58e4b2412b806a83a70664013400f801e074a0fdc00f03f504260078108823b003c08e4187801e061a105c00f187508060078cd881c3003c07041f3801e0b2a0f5c00f11f1079e0078c2e83c7003c9ae41db801e53320ecc00f1b11075e00789c48353003c64c41a1801e28420cfc00f2d81066e0078652832f003c9a4418f801e5a020b3c00f2a55056e0079686828b003c74e4141801e58fa095c00f1f3d049e00793c8821b003c9ab4101801e5272078c00f0f05037e0078a2a8197003c12a40bb801e4f2a050c00f081d026e007922a812f003c38f408f801e1b82046ccff1e26050a03dd64504ea1daa038c00f008214dc9b2405f8b6e009a01bcfcb0281009e01b8cc900e2009a01bc02700e200dc92f80cb08ea009c01b805f1c0637bc2bd807b18da377428f8447084646ea03dcbd3011a314202fc02725a600da013c02700aa08140938cce80af36149744037a77600da01dc42901a500de02b803b006e032c54a8d8f00e2362a01dc05700be2b7410b80cb0076333ca6f85c90bee2d9c544886880bf015c02f80cb00f62cbc2c08e0f165501ee02b805f00e22caa02fc217019600ec02f86eb042e24f202fc2170dd602bc7c48c55016e028202bce0300e2382423c9026807716042944037a882009e9d3869b1f2a254200ec2612bb5003e0138145003a003c78484971e01009e00e8027001e1b5c01b848f253900de013800f0e2a1c5c385871302fa372200ec00f003a1c5c389803b142e00da01dd71b001d00de00789cf001e009c0be8177006e082c38a871703d600ec02f80570255017e00e8e5b1cbe0b64000403b81a6003c37686ef0dae31846268dad0852398c02993510ae900de013817f001d009e114800f1dc2123c00786d71cc215d2007c03b001e007437680970c7600dc03d80271c5e3b0475585e30f5e4a643aa807f08ea19bc76940278dda01ec01b80970c7600ec007801d0e2e1c4c0138271132e08ec02f85e31d6e5c2c94c8755017601fa03dc03b001e023c03d4037801e007476780370076003c047c05f05363ada02fc00f1c7900de04d92eb001e091c13a805f00b600dc13882d11c7a1c4c38a84f10dda1bbc72a8eeb1cce20b423a80f1001b0034047409b803a009c0078ece804f003c71e803b001e3adc04b803b004e026c01e863b2e1a4a643aa810120fd026e0078ea2804f026c0138e2b05363a52013c29d004d026e00e8e2f1d320a647554097801e1bb404b403b801e1bb401d80978cce3c1201dc00f1c7a037c080809700f6003c01d809a8203003c37680bb88ea056a01dc0bb0dda01541ed82710c763c1c7798ea306260a7401e803b0eaa1d7440c87d72ce6067c77e94ed1ca9026e06f863b001e3c14327809b1de5037e00786511e09025e0078e3d001e3bcc00780970177193c782409780f618ec00786d50dda19643378475012e) (ReplayFast.packedGroup 6 0xb3a025c157031a227c3a792e924c2083c025828b055e0caa025d4c5009604bc0f084cc81730b4c01182dd07120aaa05ac5c50e1e0c4418287250d36032414440ad8b9255ca007c227001d020e510828a80db15a4106401780da00149dd80172d764eec002897d04aa0e9c1d28271010e020c3339107050a070204ec5372d32489a045c0050d265122041d3bb000a005c004870d010619fc6a84083800a00240c0831b002e021c14186eb0e321c3404189150856046c6e1812f19d20efcad788da8107001400487192ada0f0a004c00500120e9c0438613077501ee164828505b901b60028054801300141df81db002e5aec02a4005801200141df902b031a069c6a882a300da022c34d87290b9202dc041406d801208b4043402781223212007c39f2a65001600288fd030a0d0c1a28cfd16210016004807b05460ae415e800f05d6001401385c9016e01b40c681a70107055cae2832280db0efc03d800f19fa0a8c15c82eb057a001401380870012185403b86e700da506c2548bf5051101b6105827902d5009e0418728800b33f40438009000a269c3944005828a009c3568005034614f40a5402782160332007c07b057a0ae467e80090ce2027434b80b9029a009c00780ad0bd602d4588400f8b8a02e434b82bd19fa0efc3568b49075e003c03640b58b1e06744808031018102b62e582b919fa1ca411189ec804f171434b82bd057233f41df81a707661ab42988369033a0334013409d80f60ae41518cfd001201dc04383bf01061ca43928b1107921c34056830904ae55349b484a9063d020e04380090c2a01ec151869b0105022e04380b50011020e3738fb880f7021c0048615077e0ed41d8818d034e01ec25380830e1a0312041c7270e4a172434d89b5065d01ee1df83b5034e063404380090c2a01dc03d870d0d2e1c9c39285c90d3626d418f8427051101eeb5592cd077e0ec436e86df076a002403d83a1085a42fc96a818f031501ee33883250e520e8432d83a70cce439cb8b862880130b441df81b503d21a542ef822916e60b0405980db0cce3f54479808b25e60e84004918120060c5412193371efa0274041807a804f0694013822500c10eae51082ce865f02dc0ab8322855b0ab41b840a3857e028c16240f581ea410a178c25b056f2884043400d801a0bc20f9c6e7056d071628089ca825343ac067828304f6008c10b874b100607ca067c27b02520b743a58803038a43ac06741c584f604a416e85c9076e176c01140cf819e008a094c129113e1d3c1e48e4482531cbc0cb831100ee0b6c13d8193065e0eac2dd82d3025223242bc837f02720f0439781c482530f04397837f09525724428887f0e9a0e9c4438128875701dc16d81930e5e061c4648087016e0c4416982210a5a18ca197c07705b609ec0c9872f032e0c4445a9255016e0cbc16981871ae5065e03b82db04f61a5c45a9255032e1cbc1e081d71136017c16981930755065e0cb827b0e96200c01182dd019f085c06743eb82de0f2401341978d2e16f40cb407988ea01e203fc47500fd0d0623a8340866b11d419a43e788ea115a069c47f01a50f9624180d287c3115406943d788f6034a03ac07501a50e7e2bd80d2865f16242e341b18b1206c2013c5ab004d0ca62ce802684f317a401342458b32009a0d3c1a7004d08962a28026841716e401341d98b6a009a0e4c5b3004d05be29f8026817702ec10540e796e6039a076c4170651025604a80ec81fb0f0407e4109881a0892080d3bb0f91027e37389a280f733f456c4077877a01dc0ec802300f6042405b82dd05a6027c13d82171c96200c067c9c304dd027e549807b877a01dc0ec8697039207a41bf832f05a6033c99182790b8a02e4043839f157201ec811841d08721344ae0816f013e21ac122856680f7171434b8ab9247e0ef40ec85150a36040436f83670ae201ec588439faa3e10e4220806d11463384b234279877a01dc0ec8023065e4f5c07f819984f60b7410b8389127105be92a8027094648fc9fe8571031a1b7c79540cf819e09ec19793d7077a01dc0ec8023261203fc16e40cf804e0cbc16983bd00ee076401181c9019e09e4a8f40cf804e14b40f4808710e6033c43080b9098a0b44251923f1cfe17e42e4820f0aee3f4c0b8816f163d01de0e48087033201dc18881e9004e088465b94e3106106661cf819900460c4405b8a9305a609ec2ac93f101a50ede10b9260873f07240f493ed18fa0e9a0ccc311039207a40cc802709524c5c043432f80ee07262ef8b73074e0b5c0e4869b065e1b044a3826e865f5b0c0e4c5df074e0b0434a83bd232e1a3404393ed0db61b7431583b703920cbc5998723083a0884387855e83e74b6c137404d809a0e9c04383d704dd01360f982d10c4a4fb413783a500990cde19b826e83e70f9434d93a707ca07a434e83a705ba0cec168839f05b60f9c8ef82d703e60f84a1c43e78fea08d404343e585a20e7c0f480b5010d0f861a48ebe87bf2234af3826e8207040c1dc8022879f097c16742f985f20c121e6cf13063d0be617c82ef06bf0d7c79a401d803a58a43dd43cb95e22b0c13e8b368577126467a80d282cf059c22642ad86ae0d5415d427f855a09fa1e4c5e5004d0f0e1418f13053d0eee1d28cea83b31a5c0ec422b8622099c18d40c5877a03120cbc137032d)))) (q (q (ReplayFast.packedGroup 6 0x1c4016807b27ae1c243cf88b5257a277c8bc808124c206fc2e480ad04c102069eb889f0e9e0f741e4808080f70f24002807100964f5c45a92bd113e1d3c419816f07d62a8c126818d0946505c8bc872723c2132c151829f0e1a1c4404c82a9060d01c60388221010d01c601693d703320b74188889f106601ec65b81e9013e01c203dc08905b901de03b81e9010e0e442d64077805a01dc191839f010e0e445754077805a17bc28f93d7088e0e448df92b50cca128c4d5404d879223f2016c02d03d201340e9808726b2001418888c5051101c60d082dc805b00b4026c02300930eac043402d8e5a00b40fd80b90e5a00b402482d1002604dc03d80e0809300b4397818701fa04e41e0804187aa0d141fc402d805a4eec011402da7760b2c1e7822f000b001400b800505b60afc145825f1182021a002c02d000a006a014c09911b50016014800501fd00a60098029008253c40b783c90ae101060b783c92ae60932014c0770dd600140f48049009a12a401482f90081013600280770dd6227c43f83bd01060104038804c81070ef4ac58f3480e31a6c33a91f30d9a0a8ca989592809b001403b86eb203e22ec42993c3020606bc1db819a8093001403b81e901ce021c9ac804180520f32016c0410bbe021c1d3861300ee1bac016889e80830b1400982b105b61bac34a8087006310ac4d492b510fa0e9a016c8710e9e18d41be86be8037021c04182da802f005c02a811d003600b400a4029864604ec177401b802a004c0b9839b017e003200ac0150506004c9eb93a70d361d2c1ef4015802609ec14193d705ba04a42ed80af0045004e05b82710026005484584cf09ba252c00d85c129aa10f4014908b083a503c04385ad03d222b4347825325c50056009801b1296147a009c013005202dc2e0940f025e006c84582a5083a14dcb4c80870b5a07a43498d43087a07ac1b380cd0099004e0098029003619ba009c01b00260764a0793c523aa02f48e383d714123e42009c01b00262ebc8e391d505760f5c205844b00a63e42009d1cd227200a4043804123aa497c0098031227200a4043801b1ad612a48df81e90812471c1eb8f9120da005409b920303d9005692f91d50036471c1eb8f9120da403c01480870a6e005413382df00924ca482c40138026006c04e4013803644e40148087002646fc6b58041816e08aa009d25f23aa006c51780290aba599c225905900a601647c8900f07ae471c02482e50026083c0204013830615bc0094041810e1b9c87c804104b2434a024c1bd037643e48698041840659ea00dc537003601240208029074a0154043846b1a7a037c61e960703d101260148041074e021c30980290776021a016c6eb0fba0dd4498829f04be0992014c01b0a6e5104014940f024a08dca138c0920be076420e802d0082198c2218487092201c41e981410aea05840b281752cf6012457e8f32809323549188349191a0f2c87e402d80520494334802920be509cb33940f046e33040ec870f0a6e302449294410a3e00b42ba816502ee05d4b3d80b70d660f4c1a48afd02223ccc04a88b715962abc5108acc805b00a4a13812507b2503c3878724805314dc01493210e563f340b886690aea19343924029825e510400d85370a920104a11814706924eec990872b1f9a05c40bd817d24ea15cc2ba8cb3079217b4243967b00520b8c10e95ef011a2d02014c271114e18141a08843108e4a8c3ad813f00920c0c83581c71e51006e064870f05c200b402a801b005e007c29b80c9005a17042e180c30136032c04381d9135a06c404880a2803700b429b81ad0192170c0ec871d01ca042c1b0969d00365accb3d401b803603242e18031128a00a4152410b8b864c34b4e40e58192170401685c301ca0f4cb5f94268147170c01680a281cb032401685c3010e0394051c27b01460b7a072c02d01230e9404840a384ce028a048c0c90b8200b42e1808703b21c740488283014733fc1f981f281234fb4048902b01460b147ee83990516305c195409183263eec1178014803703242e081d90b861c7401680930056006c0488e8104ee039416382a1070a0e344cd836a81cb0d8c064ca0d0191033686594c5057d0326064940f028e4f14b538409029e00b420e80cd153a07a42d68086819b021c150838d11620dfa064c02d059a0152062c33705050136026828281830a0c1d1804c81134f5c1ed83c90252012c04482d7015b05bc551409f85a64f5c1ed804b078a1a540ed80230a5a027c09781e52986128c32083a71352021a04fc2d327ae226441d8557010d02269eb88b5257a0fac0c681a722f20b6a03dc07b27da021c0258709013e1f8c17783230636587c04482c4813f012c0e1889924aa20ec06280ad0182027c1d340c585be347448a40c184ba09a402587090fc6227c3a7887103864954338870f015a0e9c84089a90d4610841cb819b02f207242ec811f0f860ad457d8bb1056102b638787190c8203942ef84a30b92091405693c3056101ee182804b052a4fb4043871901820b24133807b05021d1c1d340c1860a012c14a8087016e0bcc0d740b9819e02dc9eb40b5851e04ec15840ada786164c0c9819a809716fc2e193d70e12202c44f874f0e1e012c0d780ab04b6371c933404b8e1e16fc2e1820b016a02e49eb80ad0e320024025832726f6) (ReplayFast.packedGroup 6 0x13c821802d0086000c003866300b240ec0008f2502fe40bc07d848f209e125482683ff061e13d40bb901303e21d941f3405998960012000c04f208603e4021802105a200b400380031cca0a6c03f87570ec6000402c903e8003001457186630e024bac123800128ce221452584c51d2e594a02cc2430eaa1efc94c898918fa5c2a027c0050012010c01082d10006001c331802d0e023fc497982e705ea52c481f80012076090c18a861f0586469481790bf01e63c9439b80790eaa1d5c3df876325ba02941d181b503562bf2021c0431cca50e2021c0050006001c021903500420b44331802d0e02013c79280f9007a47743aa87570f7e4a643d48055207652d46598c8b207e0a1ca2e86710aa501566c98f13257d013e00280430006001c01082d10cc600b4027903b02ee05fc809902f02d24122029c39d0009013e0028045873a32ca021c005206a000c0038663005a415414e82971e4a40ec2478495296a413c826903f061a05fc0bb902f073a404c07d965703e21e1482d40218012001c82a80130692410c6468271206a00845f7833b1682230c9dd95668043002419e8bee800f3f34002400380260014016905920aa008482783d71e4a000c0bb90131b4640bc0f8921301de273c000839d27b6410c034841d1cca011481d830f0df240d40218297021e0b6411e800707c205743d5813304d90116029908f025900860028003004200b482c87010be90086009800920b2194481d863b0006008479283d920b61024732844d2a6a111c02c9035098a000414c80071552410c3d883490ec60b4444240218812004c5924003805a416482a904d02c6413c08c8f250bba40ec0229043061e273c00080f500ce00840bf8177205e404c0f88003082610448298a4b009e416c3268668809f4fec27c876127d64524168815b2069000e002802d20b2415482681191e4a05dc809808501b2035406b80d102c6413c2ee903b008a410c18789cf000203d43808e650a2211cc82d863b000e40d413891a504ea3e6409b80e10256080446d800301da0cc456a901b204100860028045208600b482c9055209a046479289cf0002058c82785dd20761c04732802100a240d4003863b07d90116004904d005a416482a81191e4a273c000804502c6413c2ee903b00ce041c90a817f112605dc3be902f0042404c82d81f101e60c740278349069e412431d8471026e084400184bd06f213e4829404f80120004a1e84732b76292c56a834705a21d22026c01915790046002870104960434008810d00b6054c047806d0097079c90282708093006456d4031807a01f2016d321000900a60028009077a1cac1608695023610b200cc117003206da00dc13701c100660048005035e085c373893c802f283400240158c361a744a3400d87ca50b44124009a8820016009800d001200140608014801b0024006800503ae4f5c2e2819680131bac3ee800d0036006400b82bf07820a8400480b5127e0ab200bc017001203fc006401b85a2006400486eb003602d41d6401b85a2005a00cc0090dd61c243f183a3001a001400d803107821a5c01685ed0bd627d4026825706120c040588019274d006e47e800c80131bac00680050e5e078c0a2808703d2185400488c504fd0026006800500121cbc0a282bf03c607a4b058086802b005c16d400d80364f5c00680cf0029003600d8029056e0032020c39f00762baa014c02919fe006c102808680534f5c00d804f0e121f8c3cf874b100600a4024804b00824d7c812828a80934f5c00d8029009e1c243f189310e96200c024810326be0992024c01700520d7c024401b800a002400d805505ba4f5c9bd826e80ab4f5c03580548013022c004404da58e02d41ba404b87720412020c00500be0f240b790d507d500b63758029000a024c1b58365069a0a8409d823080535b0c9834005800a00a41e0872f005a061c09c80fd008100b60168013010e2884144825b03d211444198029085632dc026402d80264f5c1bf802d00520f04397804b0b9217ac2f6926113ea083c1fc404b91fa00a2002c01327ae00a40258283113e1d3c00294c70d36031435e400580520dfc188801305a6001401693d7116a4af403881e907aa03bc45d885306e60f6c2e483c902ae49849e181950326086c252827b144e1e8416b815f06b60a9c1e883a880e3004c9eb88bb10a600a439787270b9228d41e4404b800a004c018d3d7113249341d292c68053004c0388029056e0a22014c02905e201c2014c04b000a4f5c016807106ae2934014889f0e9e20cc03b81e9010e0d74018870d0e321c6c34a8dc711520e6a025d3d70052227c41981af009607a403bccb70856021a025c1af000a4f5c44c924d00e24b1c043803104ce1a541644029800a01c41ab807727ae227c419807b0102012c526812f02de0f242b8824d0e4e1ca423384a329e21c44358802909950206038800527ae2264926838f259101ee002807106ae00b49eb8709101601ec040819b149a4d7c006408180f60014038835727ae00b4384880b116a4af444c924d113e20cc040808327220a8c04482170432084c1b78a4d258e09042cd948b027a04d47d48257047e0cb41cd878f0f261e4417f811f0f8a05b404c82b50956132a044d3d724b6020e040818d005a4f5c44f874f1b8e1c3c1f54081800a)) (q (ReplayFast.packedGroup 6 0x29404b81dd039e028a052c02d02e2420c0ef81d101474034868877f23d50286001802d002645a4029839f06962d9204fc003005a00040be870d03660184029807d013b083404ac64d00ed01f602e88f102a6111c045816680c3000c38686690365016e1d181b5077e4a5c04b81d12199002e0058064803f3e141f49166801700ec1138058800b0dc4011400380e2002c04e8013000600040168005003e014c789806a803f004c001809d22d2002c000802d03863c4ca1c8a4d12a2495419f83330da20d6434d807b0b920f240b891fd0b223cc427c81f701d1001603e802d16ca2dac5b6805302e2020c5ad8f3100363d841bd838103fd000e0098001005a05f404f801f0002002c0168003000e01cc01f8005006a025402d80290aa5016e1de805b15c6469417b90e900c2074404b40039ec20e8c0168f911ee20a5c7aa805b27ea2b8c8d28fd504e2000c87480610476091c7c281b5039a3dac3b48f1a813f002c04e802d0002007c0298f61000e027c7b882971eaa004403c409f9c7636fa04ec00102fa00b200fc001005a05f4005801e8013002451b40058586001204dc00904a10266004824e812b00247f840938012306a048c009043d023e00482d4811b181c002408b82020012044cd830009021e00480ea810b31b4002408399660012040c9b1000901fe0048bee80fb49d4002407baaf2001203cd4df000901de900800480e71c0400240718e560012035c00916e901a60048d9a80cf00245d04065801206ba031c0091af1017e0048b9880b300246bd405580122ada028c0091615013e0048d908097002464b404780122d7a022c0091929010e0048d98807f198c002403d8012319a01cc00919e500d60048348806700245cf403180122e8a015c009183900860048d34803f3e44002802d0cc60112005c0051f9a00140058001005a007c1ce80050012198c016870102e205ec018914d20ea438c979834901ee07c4019818f0026008401e80790eaa1d5c95187630056001407b802d0e0200d4a7f81dd03be0bec04b403585a23fac05480a5036a06e495994f9215e459ca2584c70b9e15cc7a3916e806700248a6834905a203dc091803305ea3fac009803921d201e40da947a806700248a6834901ee03ac9798063004200f403c87550eae1d643df876300660b4417582ed05d23fac04b80a5036a06e4857967b065100ce8b286df05a24514b23823f062e4a2415982b5215e19c42d18f670d32473c8b94031800a198c03191b72d5252d444481410526446c83d8fb123260c2c01e8ad300f21d540af93fb09fe463461a91908043440c8db911a803f002c000801f0042001400482990cc600b4017824f002e04540bd80312d6e1afc446889710da202ca2988f718ea23240198ce300b62b8c19c82731a0d00ce00488c9022a0b4414c913521b6071c3aa87bf13121d4c88782c1067100c61198c72805f00241a482712235008600f8299001600ba00fc0050cc6002c00f8021005f4184463402196da2dac5279452803f007c3d487570061007e004823d007a002c010801f04d900860058ff4803f0b441a48ecc801703e4005829b003e00f411e91dd0eaa1d5c94c87a90042002403280548043002413682d11919007e009800b00020014039802d1f9a05c400f93f50006083410094de803f03e414d906f1ebe44b200dc3c902de15ca005c013000a0004016801b003e0174005802f006653e41ce80211f9a0014004841d065a198c227814d191a087419d8b3316a90086002829d2272440c3318cb280170014000801f00ba006c07c832d005a002c14e91392206198c2438149296a4654148913b225a3b7c05083770716038c837811303fa03a2005c0050002007c00d800b0cc6121c645805d01f200b4881917122d600f48ee8755254605c40bd907521c607c496080c7022613d42a3916e8017000400f805d003603e41968073005a0084881800b007a47743aa92a302e205ec24f907521c6102401a802b82260562010c00519160014000805d00e600b41ce828d093e03742048655021a00d200fc07309420014004801b003e008407c8001005a198c0159167220645c401f91dd0eb6211c1ce817b21c6010c026854b008e012c5af8f1316e9012e10b8334808f2b145618ab1137e2aca021c02d02f6438c0da87b722c900ae64580048043001407c802d053a44e488191310cc600fc148912d06ee0e2c83781fd1e9a01e200fc02f003e006c0398001005a054c0bd81b5041a008414e9135220644c486d87b5033e44da010c00500e600042508663005e007c0a9802d02f605c41ce801b01f201fc3ab875b0ec61ea43d38cb3036a08ec019802f0056007c0009167220641d48719171007e216c99c87b7200e3fac52b81cd04d609b4461823500c2011a00dc073000200b402d801b27ea5aa48d2817b22ce438c0a9820d22e206d43da820122e5006e000802d2d5245d4001c0050e024fd40c7824900962802000c005009e010c0108003000e198c01690550e023f5457191a500b240ec0008f25091e1254095904f209a014440d963720ae006c02f905280375c9c2d08695003604dc26c82fc80a300140218003000e198c02c903b00023c940288275048e40fc11d8ae3234a3f54095804f20860c3c01082d10f820ad4338805f20a65c9ca6f405f800a) (q (ReplayFast.packedGroup 6 0x9f4008800d003600042a881b30dd6459c24a8f61003a440c14e9438803b004c1c9401b80e2016401c83c503f20e546a7801d004e1c9c1e4831900d223cc0f682a9004100569dd8023001e00a4004803900361a5400a8068803701c40078023005200640a280590c76002401c827d000e00441e2800d01b6025c8b8820b03f2125c18c914f114e3d8c034829d15c608bc0e280250041006600980710032002413e86f5001a0d5400780650052008c028813b14061f643f2838702aa217c0348bb10042054400d40198046003c00b8038801f4eec0388017003200240148023001e2bc404780a711f62ce45d88b00801f008c00b8009005218ec006801f1a42020c19e800f11f600b40e5401f802601c4011811704120022007c27d0c760cf4007801f00ed00b611480b304ae23cca86832d23b1006600b80130032003409d800900464eec78986eb040e3482014c0170012003401487bd001a008c375904b007100a6004800d0dd600a404d94388053002431d8083006a008c015827d067a003a011c00d14420022006c00d001100463348006801b004c0c4800c801f3aa4a1c400d8026011c022800700ca003401f800f0095003600393bb004600ec334839f285a18ec046800d104a218444688c900ea034c2f985f90d721afcaa081f506260642007c017007a309c34d80768013000c0048b41000e004412b8b6b0026005c5ad93bb00462d940239169001e00ec215803f16c62db40428697156227845ae83bd005207ba007c0132776008c5b2800f073e00fc5998b6c801f004c5758b648013000c009804722d2412a001c0170005001610a802e8007004c01891690022001c004800f0006001401f8143209622d47898b5516a62ccc2a78480800b004c8b4800300920012001c013009a022c001400f802645a4018800927760044007802d26d6045a016c007009200fc8258b53169626a45aa400f95de0042004c0130022095c003802d0012013408b8b7b078a05145db874b111a003c5e680290d2a34045c6400f802616b4b6b8d6b007e2f2a004c00f000e004412b8033277600b4a1c803700820f140a28b791716002434a8d0080832acc55a8abb0d2e04dc6804037a776227c0088257000e0ef40148009010a1a5c5618ac1158e12bc020803f158900260038b79177a0d440048bc106aa01042d6803f0a9e1b4c5df400f800e004412b93bb001e09a42158dc30b5a0db409a803700522f744d48041007e2f9a01bc2d12776001c21585ad002200b43a588b5287226a442287e71006223495e83330d8e185c0299655026200dc0e58dc70705014e5bf8b83007e0102007c03317022b0c1e28f13025e003c5c983c71a021c64454400fa7762f6c0148be318fa237c5f0820f007e003c11c4033a77600cc179805d17b500ce09d80331e262e02019d3bb02762e9c5bf8b79026e1a5c1f182348063004c9dd8011000e00b4032806b06aa015402b806700a6004c01980650856243c35c8031111a00fc1cf942c80af015c03540539fda014a02bc0130d3601ec2e48355277600cc032916900ae00fc0188067149a2ccc2a892e880af004c1688065005a0e7c34f85f3062621844318af90fb6209c1f28a03044e014a02ac07f002101261cf805712a1004602480112a9a011a008c04900224eecaa680228023015402d808500222ac402f801322d251e202fc2170bee172403d8b6b0d3627da008c05500b601241bb80850021017600991690c61016e024805b009255345b1405b802645a4aa68b651132219c6a98b6a80ab004c8b48049209650cc5a0405380aa051402f40498092005c5ad4049802e23045c0401180260134375870919fe1f8ca868010806f08f401b402f879201e2016c0730059007e0438698803b17ac283807a801b00ec006401189d62d6a004cbbb067a018a002d3bb16a2412c019400380ca2dec5c680932da100069dd80810002000c00880230dd6007420e805d000a018408482a500120264078835306e21f7c4388a8503aa013a004caef001200ba002c001003a000c0388005003e004c050401f8416025c0e783ea800b000c0008071003a017420e80110046004c05580a112e655240e5884103521f8c093835300090076001800100e206cc334802d02fa0272008c003005a00040be80710366007c0488011023205ec7a585f11f1e01b404a801300ca020408b818f1ad600747aa85d704c632b48118048803f004c01680030002014c03e4011812200b4000817d00e206cc040817b041a43cc2f891bd00da00440308651031e007a008c001000600b40be807103660834048817b21e617c48de850f012a004c05d812100ca085c0b8907d0102014c2f683c900220e8c02d92972cf64332008c02d0112004400f409180260004016800300e206cc040805301210256001802d000201c40d9808100a615241cf8091805a05f47c68091041a025433440918df244d414e8299231e45c484792cc81030004016817b00a6000c0be801301024acc02693bb00e206cc050809f041a0e7c288807b21ee46ec1e48091007608545b5409fa77600b40298b7f004624c49268c7b013d02869598864813f4eec5ed408180260004016817100a6000c040809f16fe02ac01189310fc220fc00d954900762f6a04fc013000200b404f807102e205f40508f8d2106) (ReplayFast.packedGroup 2 0x2400687ad001a000c0008a210019000600980650002010c9dd804f000e00fc1cf80050a3e002c190400580264eec02780010086001c01f8065073e002400b8039001a003c028813b0009003e038808b028a0084037802a8003005c31d808300e2004c0078065002a008c0148019028a00e49dd863b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35983 : (runProg 6 (evenMask 217) (s35983,get4 s35983 0) p35983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R (R Z6997 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4440,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5206 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,Z5784,Z2490,Z2490⟩⟩,⟨⟨(R u76 Z178 76),Z3803,(R Z7274 u108 108),(R u76 Z178 76)⟩,⟨Z940,Z4654,Z940,Z940⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5332 u90 90),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z2757,(R Z6274 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z4108,Z7494,(R u71 Z363 71)⟩,⟨Z1124,(R Z4973 u114 114),Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z5450,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R (R Z6674 u40 40) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z593 76),(R Z4275 u90 90),(R (R Z7650 u28 28) u52 52),(R u76 Z593 76)⟩,⟨Z1361,(R (R Z5096 u84 84) u114 114),Z1361,Z1361⟩,⟨Z2259,Z5610,Z2259,Z2259⟩,⟨Z3424,(R (R Z6851 u40 40) u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7063 u40 40),(R u65 Z23 65)⟩,⟨(R Z784 u12 12),Z4486,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1718,Z5243,Z1718,Z1718⟩,⟨(R u57 Z2524 57),Z5954,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z266,Z3854,(R Z7311 u95 95),Z266⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4688 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1870 u108 108),(R Z5355 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2829 56),Z6374,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u84 84),Z7521,(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5010,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z5488 u114 114),Z2078,Z2078⟩,⟨(R u127 Z3245 127),Z6735,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z629,Z4316,(R (R Z7752 u28 28) u52 52),Z629⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5121 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,Z5645,Z2332,Z2332⟩,⟨Z3469,(R Z6891 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7114 u108 108),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),Z4547,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1751,Z5266,Z1751,Z1751⟩,⟨(R Z2634 u52 52),Z6018,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,Z3879,(R (R Z7353 u28 28) u95 95),Z297⟩,⟨Z1058,(R Z4914 u84 84),Z1058,Z1058⟩,⟨Z1922,(R Z5377 u90 90),Z1922,Z1922⟩,⟨(R u57 Z2935 57),Z6450,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4182 u84 84),(R Z7568 u28 28),(R Z462 u12 12)⟩,⟨Z1203,(R (R Z5057 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5525,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,Z6779,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4347 u114 114),(R Z7812 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z5144 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),(R Z5681 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z6921,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7176,Z88⟩,⟨Z877,Z4582,Z877,Z877⟩,⟨Z1792,(R Z5301 u114 114),Z1792,Z1792⟩,⟨(R Z2665 u123 123),(R Z6130 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4064,(R Z7413 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4946 u90 90) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1965,(R Z5410 u90 90),Z1965,Z1965⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z6562 u28 28) u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4227,(R (R Z7595 u28 28) u52 52),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1274 121),(R (R Z5076 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u108 108),Z5568,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,(R Z6813 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z699,Z4396,Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5178 u84 84) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),Z5736,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3569,(R Z6954 u40 40),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7017 u40 40),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),(R Z4446 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5215,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u108 108),Z5821,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,Z7294,(R u7 (R u1 Z195 1) 7)⟩,⟨Z956,Z4660,Z956,Z956⟩,⟨Z1848,(R Z5338 u90 90),Z1848,Z1848⟩,⟨(R Z2766 u125 125),Z6306,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,Z7501,(R u71 Z367 71)⟩,⟨Z1128,Z4984,Z1128,Z1128⟩,⟨(R u71 Z2016 71),Z5460,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6694 u52 52) u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4284 u90 90),(R Z7713 u40 40),(R (R u76 Z597 76) u108 108)⟩,⟨Z1369,(R Z5103 u84 84),Z1369,Z1369⟩,⟨Z2295,Z5625,Z2295,Z2295⟩,⟨Z3430,(R Z6865 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z7070,(R u65 Z28 65)⟩,⟨(R u76 Z795 76),Z4495,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,Z5250,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z5970,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3861,Z7320,Z270⟩,⟨Z1028,Z4704,Z1028,Z1028⟩,⟨Z1879,(R Z5359 u90 90),Z1879,Z1879⟩,⟨(R u127 Z2862 127),Z6405,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4150 u84 84),(R (R Z7529 u28 28) u52 52),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),(R Z5494 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z6750,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z644,Z4322,(R (R (R Z7761 u28 28) u40 40) u52 52),Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5128 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z5656,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R (R Z7140 u40 40) u95 95),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4560,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z5272,Z1760,Z1760⟩,⟨Z2642,Z6038,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z306 7),Z3918,(R Z7364 u95 95),(R u7 Z306 7)⟩,⟨Z1072,(R Z4919 u84 84),Z1072,Z1072⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5391 u90 90) u114 114),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6502,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R Z4191 u90 90),Z7580,Z473⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5061 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z5530,Z2136,Z2136⟩,⟨Z3328,(R Z6783 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z680,Z4356,(R (R Z7828 u52 52) u108 108),Z680⟩,⟨Z1555,(R (R Z5151 u84 84) u114 114),Z1555,Z1555⟩,⟨Z2401,(R Z5687 u114 114),Z2401,Z2401⟩,⟨Z3528,Z6926,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,Z7204,(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,(R Z4625 u114 114),Z884,Z884⟩,⟨Z1797,(R Z5315 u90 90),Z1797,Z1797⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6162 u52 52),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R Z7446 u28 28),(R u71 Z331 71)⟩,⟨Z1104,Z4953,Z1104,Z1104⟩,⟨Z1972,Z5423,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6602,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z531,Z4239,(R Z7608 u108 108),Z531⟩,⟨(R u121 Z1280 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z5588,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,(R Z6820 u95 95),Z3378,Z3378⟩⟩,⟨⟨Z703,Z4407,Z703,Z703⟩,⟨Z1646,(R Z5185 u84 84),Z1646,Z1646⟩,⟨(R u127 Z2441 127),Z5743,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7031 u108 108),(R u1 Z15 1)⟩,⟨Z761,Z4452,Z761,Z761⟩,⟨(R u65 Z1698 65),Z5233,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5830,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7300,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),(R Z4674 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1856,(R Z5344 u90 90),Z1856,Z1856⟩,⟨(R Z2771 u125 125),(R Z6330 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4127 u84 84) u90 90),(R Z7510 u52 52),Z386⟩,⟨(R u7 Z1137 7),Z4991,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5467 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z6713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z606,(R (R Z4291 u90 90) u114 114),(R Z7724 u40 40),Z606⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5108 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5632 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R (R Z6876 u40 40) u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7082,(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z4516,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1734,Z5254,Z1734,Z1734⟩,⟨Z2570,(R Z5990 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z289,Z3866,(R Z7328 u108 108),Z289⟩,⟨Z1041,(R (R Z4905 u84 84) u90 90),Z1041,Z1041⟩,⟨Z1893,(R Z5366 u90 90),Z1893,Z1893⟩,⟨(R u127 Z2866 127),(R Z6414 u95 95),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z446,(R Z4160 u84 84),(R Z7541 u40 40),Z446⟩,⟨Z1187,(R Z5036 u114 114),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z5513,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3302 126),(R Z6759 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,Z4330,(R (R Z7778 u95 95) u108 108),Z650⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5133 u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2347 u125 125),Z5661,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R Z6899 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7155,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4566 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u114 114),(R Z5286 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2649,(R Z6062 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),(R Z4050 u84 84),(R (R Z7388 u40 40) u108 108),(R u71 Z318 71)⟩,⟨Z1076,(R Z4937 u90 90),Z1076,Z1076⟩,⟨Z1952,(R (R Z5397 u90 90) u114 114),Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z6518 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4204,(R Z7586 u52 52),Z484⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5066 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2151,Z5544,Z2151,Z2151⟩,⟨Z3339,(R Z6796 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z685,Z4371,(R Z7837 u108 108),Z685⟩,⟨Z1564,(R Z5165 u84 84),Z1564,Z1564⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5694 u114 114),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3534,Z6933,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R Z7217 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4632,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1808 107),(R Z5320 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,Z6190,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4092,(R (R Z7456 u40 40) u95 95),(R u7 Z335 7)⟩,⟨Z1112,(R Z4960 u114 114),Z1112,Z1112⟩,⟨Z1976,Z5435,Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z6626,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4256 u90 90),(R (R Z7623 u40 40) u108 108),(R u76 Z575 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5086 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5593,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3386,(R Z6834 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4416,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5196 u90 90),Z1652,Z1652⟩,⟨Z2461,Z5763,Z2461,Z2461⟩,⟨Z3593,(R Z6978 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7055,(R u65 Z19 65)⟩,⟨Z778,Z4473,Z778,Z778⟩,⟨(R u65 Z1704 65),Z5239,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z5841 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z247,Z3833,Z7307,Z247⟩,⟨Z973,(R Z4680 u114 114),Z973,Z973⟩,⟨(R Z1865 u108 108),(R Z5348 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6358,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),Z7515,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z4997,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z5481,Z2067,Z2067⟩,⟨(R u126 Z3207 126),Z6724,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,(R Z4305 u90 90),(R (R (R Z7737 u28 28) u95 95) u108 108),Z620⟩,⟨(R u76 Z1426 76),(R Z5116 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2323,(R Z5638 u114 114),Z2323,Z2323⟩,⟨Z3454,Z6887,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7097 u28 28),(R u1 Z36 1)⟩,⟨Z808,(R Z4532 u114 114),Z808,Z808⟩,⟨Z1739,Z5261,Z1739,Z1739⟩,⟨(R (R Z2586 u52 52) u54 54),Z6006,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z293,Z3875,Z7337,Z293⟩,⟨Z1051,(R Z4909 u84 84),Z1051,Z1051⟩,⟨Z1909,(R Z5371 u90 90),Z1909,Z1909⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z6433 u108 108),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4166 u84 84) u114 114),(R (R Z7559 u40 40) u52 52),Z458⟩,⟨Z1196,(R Z5043 u114 114),Z1196,Z1196⟩,⟨(R u121 Z2115 121),Z5519,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z6767,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4340,(R Z7806 u52 52),Z654⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5140 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2384 126),Z5667,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,Z6917,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R (R Z7165 u40 40) u52 52),(R u65 Z68 65)⟩,⟨Z866,Z4571,Z866,Z866⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6102,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4056,Z7400,(R u71 Z322 71)⟩,⟨Z1088,(R Z4941 u90 90),Z1088,Z1088⟩,⟨Z1959,(R (R Z5403 u90 90) u114 114),Z1959,Z1959⟩,⟨(R u121 Z2953 121),(R Z6542 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4215,(R Z7591 u28 28),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1245 57),(R Z5071 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2162 u46 46),Z5559,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,(R Z6804 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z692,Z4384,Z692,Z692⟩,⟨(R Z1578 u63 63),(R Z5170 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2432 107),(R Z5711 u114 114),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3563,(R Z6941 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3786,Z7241,(R Z163 u12 12)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4643,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1822,(R Z5325 u90 90),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z6238,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4098 u114 114),(R (R Z7481 u40 40) u52 52),(R u7 Z340 7)⟩,⟨Z1116,Z4967,Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z5443,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6646 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4263 u90 90),(R Z7634 u95 95),(R u76 Z583 76)⟩,⟨Z1353,(R Z5091 u84 84),Z1353,Z1353⟩,⟨(R (R u107 Z2241 107) u123 123),Z5601,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3413,(R (R Z6843 u28 28) u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4430,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u95 95),(R Z5201 u90 90),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5772,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3609,(R Z6990 u52 52),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R (R Z6999 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4442,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5209,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z5817 u114 114),Z2495,Z2495⟩⟩,⟨⟨(R u76 Z185 76),Z3805,(R (R Z7283 u40 40) u108 108),(R u76 Z185 76)⟩,⟨Z942,Z4655,Z942,Z942⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5333 u90 90),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2758,(R Z6286 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),Z4113,(R Z7496 u40 40),(R u71 Z364 71)⟩,⟨Z1125,Z4977,Z1125,Z1125⟩,⟨(R u71 Z2010 71),Z5452,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6678 u40 40),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4276 u90 90),(R Z7665 u52 52),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1363 u28 28),(R Z5097 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5611 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7064 u108 108),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),(R Z4489 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨(R u57 Z2525 57),Z5958,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z267,Z3858,Z7314,Z267⟩,⟨Z1023,Z4695,Z1023,Z1023⟩,⟨Z1871,(R Z5356 u90 90),Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z6382 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4147 u84 84),(R (R Z7522 u28 28) u95 95),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5014,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z5489,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6737,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z631,Z4318,(R (R Z7754 u28 28) u40 40),Z631⟩,⟨Z1447,(R Z5122 u84 84),Z1447,Z1447⟩,⟨Z2334,Z5648,Z2334,Z2334⟩,⟨Z3470,(R Z6892 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7123 u40 40),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4548,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5269,Z1753,Z1753⟩,⟨(R Z2635 u52 52),(R Z6022 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z298,Z3881,(R Z7355 u28 28),Z298⟩,⟨Z1064,(R (R Z4915 u84 84) u114 114),Z1064,Z1064⟩,⟨Z1923,(R Z5378 u90 90),Z1923,Z1923⟩,⟨(R u57 Z2936 57),Z6466,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4183 u84 84),(R Z7569 u95 95),(R Z464 u12 12)⟩,⟨Z1210,(R Z5058 u84 84),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5526 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,Z6780,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4350,(R Z7815 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z5146 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),Z5682,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6922 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R Z7178 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,Z4583,Z879,Z879⟩,⟨(R u107 Z1793 107),Z5303,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2700,Z6138,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),Z4068,(R Z7418 u40 40),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4947 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R Z5413 u90 90),Z1966,Z1966⟩,⟨Z2965,(R Z6566 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z525 76),Z4228,(R Z7596 u28 28),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R (R Z5077 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z5570,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,(R Z6814 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z700,(R Z4399 u114 114),Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5179 u84 84) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z5738 u114 114),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,(R Z6957 u52 52),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7019,(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z4447 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5216 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u108 108),(R Z5824 u114 114),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,Z7295,(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,Z4666,Z958,Z958⟩,⟨Z1850,(R Z5340 u90 90),Z1850,Z1850⟩,⟨(R Z2767 u125 125),(R Z6310 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4123 u84 84),(R Z7502 u28 28),(R u71 Z368 71)⟩,⟨Z1129,(R Z4985 u114 114),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5462,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z6698 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4286 u90 90),(R Z7716 u52 52),(R (R u76 Z598 76) u108 108)⟩,⟨Z1375,(R Z5104 u84 84),Z1375,Z1375⟩,⟨Z2310,(R Z5626 u114 114),Z2310,Z2310⟩,⟨Z3441,(R Z6869 u40 40),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7072 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z796 76),Z4500,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,Z5251,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z5974,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z272,Z3862,(R Z7322 u28 28),Z272⟩,⟨Z1030,Z4715,Z1030,Z1030⟩,⟨Z1883,(R Z5361 u90 90),Z1883,Z1883⟩,⟨Z2863,Z6406,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4151 u84 84),(R Z7532 u95 95),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5030 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5495 u114 114),Z2083,Z2083⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6752,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z646,Z4324,(R (R Z7768 u28 28) u52 52),Z646⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5130 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z5657 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3491,(R Z6896 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7141 u95 95) u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4562,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u114 114),Z5273,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2643,Z6042,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3934,(R (R Z7366 u95 95) u108 108),(R u7 Z315 7)⟩,⟨Z1073,(R Z4921 u90 90),Z1073,Z1073⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5392 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6506,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4192 u90 90),Z7581,(R u76 Z477 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5062 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2138,(R Z5536 u114 114),Z2138,Z2138⟩,⟨Z3331,(R Z6788 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z681,Z4362,(R Z7834 u40 40),Z681⟩,⟨Z1556,(R Z5152 u84 84),Z1556,Z1556⟩,⟨Z2405,Z5688,Z2405,Z2405⟩,⟨Z3530,(R Z6927 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,Z7207,(R u71 (R u65 Z115 65) 71)⟩,⟨Z885,(R Z4627 u114 114),Z885,Z885⟩,⟨(R u107 Z1799 107),(R Z5316 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6174,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),Z4083,(R Z7447 u28 28),(R u71 Z332 71)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨Z1973,(R Z5425 u114 114),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6610 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4247,(R Z7613 u40 40),(R u107 Z535 107)⟩,⟨(R Z1282 u90 90),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2228 107),Z5590,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R Z6824 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z704,Z4408,Z704,Z704⟩,⟨Z1649,(R Z5188 u84 84),Z1649,Z1649⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5748,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3579,(R Z6966 u40 40),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z7048 u40 40),(R u1 Z16 1)⟩,⟨Z768,Z4455,Z768,Z768⟩,⟨(R u65 Z1700 65),Z5235,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5833,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7301,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R Z4675 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1857,(R Z5345 u90 90),Z1857,Z1857⟩,⟨(R u126 Z2806 126),(R Z6342 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,(R Z4130 u84 84),(R Z7512 u28 28),Z387⟩,⟨(R u7 Z1139 7),Z4994,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z6715,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,(R Z4294 u90 90),(R Z7726 u40 40),Z609⟩,⟨(R Z1391 u123 123),(R (R Z5109 u84 84) u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5633,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z6884,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7084,(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4523,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1735,Z5256,Z1735,Z1735⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5994 u95 95),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z290,Z3868,Z7332,Z290⟩,⟨Z1044,(R Z4906 u84 84),Z1044,Z1044⟩,⟨Z1894,(R (R Z5367 u90 90) u114 114),Z1894,Z1894⟩,⟨(R u127 Z2868 127),Z6418,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z447,(R Z4162 u84 84),(R Z7547 u40 40),Z447⟩,⟨(R u56 Z1191 56),Z5037,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2100 57),Z5514,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z6760 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,Z4331,(R (R (R Z7787 u40 40) u95 95) u108 108),Z651⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5134 u84 84),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u126 Z2377 126),Z5664,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7158 u40 40),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4567 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨Z2652,Z6074,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R Z4051 u84 84),(R (R Z7390 u40 40) u52 52),(R u71 Z319 71)⟩,⟨Z1077,(R Z4938 u90 90),Z1077,Z1077⟩,⟨Z1953,(R Z5398 u90 90),Z1953,Z1953⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6526 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),Z4207,(R (R Z7588 u28 28) u95 95),(R Z491 u90 90)⟩,⟨Z1235,(R (R Z5067 u84 84) u114 114),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z5545 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩,⟨⟨Z686,Z4372,(R (R Z7843 u40 40) u108 108),Z686⟩,⟨Z1565,(R (R Z5166 u84 84) u114 114),Z1565,Z1565⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5696 u114 114),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3546,Z6934,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3782,Z7220,Z141⟩,⟨(R (R Z913 u84 84) u114 114),Z4635,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1814,(R (R Z5321 u90 90) u114 114),Z1814,Z1814⟩,⟨Z2735,(R Z6198 u95 95),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4093,(R Z7463 u40 40),(R u7 Z336 7)⟩,⟨Z1113,Z4962,Z1113,Z1113⟩,⟨Z1977,(R Z5437 u114 114),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z6634 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4258 u90 90),(R Z7624 u40 40),(R u76 Z577 76)⟩,⟨(R Z1312 u28 28),(R Z5088 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5594,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3388,(R Z6835 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1653 u95 95),(R Z5197 u90 90),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5766,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3595,(R Z6980 u52 52),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7056,(R u65 Z20 65)⟩,⟨(R Z779 u12 12),Z4474,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5240,Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z261,Z3835,Z7308,Z261⟩,⟨Z976,(R Z4685 u114 114),Z976,Z976⟩,⟨(R Z1866 u108 108),(R Z5350 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2825,(R Z6362 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),(R Z4139 u84 84),(R Z7517 u40 40),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5000,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5482 u114 114),Z2069,Z2069⟩,⟨(R u126 Z3208 126),(R Z6726 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z621,(R Z4306 u90 90),(R (R Z7743 u28 28) u40 40),Z621⟩,⟨Z1427,(R Z5117 u84 84),Z1427,Z1427⟩,⟨Z2325,(R Z5639 u114 114),Z2325,Z2325⟩,⟨Z3455,Z6888,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7102 u40 40),(R u1 Z37 1)⟩,⟨Z811,Z4535,Z811,Z811⟩,⟨Z1740,(R Z5262 u114 114),Z1740,Z1740⟩,⟨Z2613,(R Z6009 u40 40),Z2613,Z2613⟩⟩,⟨⟨Z294,Z3876,(R Z7339 u108 108),Z294⟩,⟨Z1053,(R Z4910 u84 84),Z1053,Z1053⟩,⟨Z1919,(R Z5374 u90 90),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6434 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4170 u84 84),(R Z7560 u40 40),Z459⟩,⟨(R u56 Z1197 56),(R Z5045 u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),Z5521,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6769 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4342,(R (R Z7808 u40 40) u108 108),Z657⟩,⟨(R u126 Z1530 126),(R Z5141 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),Z5668,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,Z6918,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R Z7166 u40 40),(R u65 Z69 65)⟩,⟨Z869,Z4575,Z869,Z869⟩,⟨(R Z1789 u43 43),Z5294,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2661 u123 123),Z6114,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4058 u90 90),(R Z7406 u40 40),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),(R Z4942 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1961,(R (R Z5404 u90 90) u114 114),Z1961,Z1961⟩,⟨(R u121 Z2961 121),(R (R Z6549 u28 28) u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4216,(R (R Z7592 u28 28) u40 40),(R (R Z517 u12 12) u43 43)⟩,⟨(R u57 Z1248 57),(R (R Z5073 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5564,Z2171,Z2171⟩,⟨Z3355,Z6806,Z3355,Z3355⟩⟩,⟨⟨Z693,Z4391,Z693,Z693⟩,⟨Z1606,(R (R Z5172 u84 84) u114 114),Z1606,Z1606⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5715,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3564,Z6947,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3787,(R Z7243 u40 40),Z164⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨Z1827,(R Z5327 u90 90),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6245,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,Z7489,(R u7 Z342 7)⟩,⟨Z1118,Z4969,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5444,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6650,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4264 u90 90),(R Z7641 u52 52),(R u76 Z584 76)⟩,⟨Z1355,(R Z5092 u84 84),Z1355,Z1355⟩,⟨Z2253,(R Z5602 u114 114),Z2253,Z2253⟩,⟨Z3415,(R (R Z6844 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4431,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u95 95),(R (R Z5202 u90 90) u114 114),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2482,(R Z5774 u114 114),Z2482,Z2482⟩,⟨Z3610,(R (R Z6992 u28 28) u95 95),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R (R Z7005 u95 95) u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4443,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),Z5211,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2500,Z5818,Z2500,Z2500⟩⟩,⟨⟨(R Z190 u84 84),Z3806,(R Z7287 u108 108),(R Z190 u84 84)⟩,⟨Z943,Z4658,Z943,Z943⟩,⟨Z1845,(R (R Z5334 u90 90) u114 114),Z1845,Z1845⟩,⟨Z2761,Z6294,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),Z4114,(R Z7497 u108 108),(R u71 Z365 71)⟩,⟨Z1126,Z4979,Z1126,Z1126⟩,⟨(R u71 Z2012 71),Z5454,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z6682 u40 40) u52 52),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4282 u90 90),(R (R Z7695 u28 28) u52 52),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1364 u28 28),(R Z5100 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5613,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3427,(R Z6858 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3653,Z7068,(R u65 Z26 65)⟩,⟨(R u76 Z790 76),(R Z4491 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,Z5247,Z1724,Z1724⟩,⟨(R u121 Z2544 121),Z5962,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3859,(R Z7316 u108 108),Z268⟩,⟨Z1024,Z4696,Z1024,Z1024⟩,⟨Z1873,(R (R Z5357 u90 90) u114 114),Z1873,Z1873⟩,⟨Z2838,(R Z6386 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),(R Z7525 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5015 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z5490,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z6743 u40 40),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z632,Z4319,(R (R Z7757 u28 28) u52 52),Z632⟩,⟨Z1459,(R Z5125 u84 84),Z1459,Z1459⟩,⟨Z2336,Z5653,Z2336,Z2336⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R (R Z7128 u28 28) u95 95),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4558,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z6029,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3903 u84 84),(R Z7356 u28 28),(R u7 Z304 7)⟩,⟨Z1067,(R Z4916 u84 84),Z1067,Z1067⟩,⟨Z1924,(R Z5380 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2937 57),(R Z6486 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4184 u84 84),(R Z7573 u40 40),(R Z466 u12 12)⟩,⟨Z1222,(R Z5059 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5527,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6781,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4351,(R (R Z7823 u40 40) u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5149 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z5683,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z6923 u95 95),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R Z7186 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z4584,Z881,Z881⟩,⟨Z1794,(R Z5313 u90 90),Z1794,Z1794⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6149 u40 40),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4071,(R Z7439 u40 40),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4950 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1968,Z5418,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6574 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4230 u114 114),(R (R Z7600 u40 40) u95 95),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1277 121),(R (R Z5078 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z5575 u114 114),Z2187,Z2187⟩,⟨Z3375,(R Z6816 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z701,Z4403,Z701,Z701⟩,⟨Z1643,(R (R Z5181 u84 84) u114 114),Z1643,Z1643⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5739 u114 114),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3572,(R Z6961 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R (R Z7027 u40 40) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4450,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5217,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u108 108),(R Z5826 u114 114),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7297 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),Z4667,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1851,(R Z5341 u90 90),Z1851,Z1851⟩,⟨(R Z2769 u125 125),Z6318,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4124 u84 84),(R Z7503 u95 95),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5465,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z6702 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,(R Z4288 u90 90),(R Z7718 u40 40),Z599⟩,⟨Z1381,(R Z5105 u84 84),Z1381,Z1381⟩,⟨Z2313,Z5627,Z2313,Z2313⟩,⟨Z3443,(R (R Z6874 u40 40) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7073 u95 95),(R u65 Z30 65)⟩,⟨(R u76 Z797 76),Z4506,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1731,(R Z5252 u114 114),Z1731,Z1731⟩,⟨(R u121 Z2551 121),Z5978,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3863,Z7326,Z287⟩,⟨Z1032,Z4716,Z1032,Z1032⟩,⟨Z1885,(R Z5363 u90 90),Z1885,Z1885⟩,⟨Z2864,(R Z6409 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z436,(R Z4152 u84 84),(R (R Z7534 u40 40) u95 95),Z436⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5497 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6756,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z647,Z4328,(R (R Z7774 u52 52) u95 95),Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5131 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z5658,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3495,(R Z6897 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7147 u40 40),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u114 114),Z5275,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2645,Z6046,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z3966,(R Z7372 u40 40),(R u7 Z316 7)⟩,⟨Z1074,(R Z4931 u114 114),Z1074,Z1074⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5393 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6513 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4196,(R Z7583 u40 40),(R u76 Z479 76)⟩,⟨(R Z1232 u120 120),(R Z5063 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2140,Z5540,Z2140,Z2140⟩,⟨Z3333,Z6794,Z3333,Z3333⟩⟩,⟨⟨Z683,Z4363,(R (R Z7835 u40 40) u52 52),Z683⟩,⟨Z1558,(R Z5153 u84 84),Z1558,Z1558⟩,⟨(R Z2423 u43 43),Z5691,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,(R Z6928 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,Z7208,(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,(R Z4628 u114 114),Z887,Z887⟩,⟨(R u107 Z1802 107),(R Z5317 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6178,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R (R Z7449 u28 28) u108 108),(R u71 Z333 71)⟩,⟨Z1106,Z4958,Z1106,Z1106⟩,⟨Z1974,Z5429,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6614 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4248,(R Z7614 u108 108),(R u76 Z573 76)⟩,⟨Z1296,(R (R Z5083 u84 84) u90 90),Z1296,Z1296⟩,⟨(R u107 Z2230 107),Z5591,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3384,(R Z6829 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4414,Z705,Z705⟩,⟨Z1650,(R Z5193 u90 90),Z1650,Z1650⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5761,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3589,(R Z6973 u95 95),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,Z7053,(R u1 Z17 1)⟩,⟨Z773,Z4463,Z773,Z773⟩,⟨(R u65 Z1701 65),Z5236,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z5838 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,(R Z7302 u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z4676 u114 114),Z969,Z969⟩,⟨Z1860,(R (R Z5346 u90 90) u114 114),Z1860,Z1860⟩,⟨(R u126 Z2807 126),Z6350,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u84 84),(R Z7513 u95 95),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z4995,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z5469,Z2057,Z2057⟩,⟨(R u126 Z3205 126),Z6716,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,(R Z4295 u90 90),(R Z7727 u108 108),Z615⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5113 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5634,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,Z6885,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7090 u40 40),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4524,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1736,Z5258,Z1736,Z1736⟩,⟨(R (R Z2582 u52 52) u54 54),Z5998,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z291,Z3873,(R Z7333 u28 28),Z291⟩,⟨Z1046,(R Z4907 u84 84),Z1046,Z1046⟩,⟨Z1903,(R Z5368 u90 90),Z1903,Z1903⟩,⟨(R u127 Z2869 127),Z6422,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z450,(R Z4163 u84 84),(R (R Z7557 u40 40) u108 108),Z450⟩,⟨Z1193,Z5040,Z1193,Z1193⟩,⟨(R u57 Z2102 57),(R Z5515 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),Z6764,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4332,(R Z7798 u40 40),Z652⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5136 u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u126 Z2380 126),Z5665,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6901,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7163 u40 40) u108 108),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4568 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z5290,Z1771,Z1771⟩,⟨Z2655,(R Z6082 u40 40),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R Z4052 u84 84),Z7398,(R u71 Z320 71)⟩,⟨Z1079,(R Z4939 u90 90),Z1079,Z1079⟩,⟨Z1954,(R Z5399 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6530,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4211,(R Z7589 u28 28),Z493⟩,⟨(R u57 Z1239 57),(R Z5068 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),Z5546,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z6801 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z687,Z4382,(R (R (R Z7844 u40 40) u52 52) u108 108),Z687⟩,⟨Z1574,(R Z5167 u84 84),Z1574,Z1574⟩,⟨(R u107 Z2428 107),Z5700,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,(R Z6936 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3783,(R Z7222 u40 40),Z160⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4636,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1818,(R Z5322 u90 90),Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6226 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4095,(R Z7469 u40 40),(R u7 Z337 7)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5439,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z6638 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4260 u90 90),(R (R Z7625 u40 40) u52 52),(R u76 Z578 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5089 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5596,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3390,(R Z6837 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4424,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u95 95),(R Z5198 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5768 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3596,(R Z6983 u95 95),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7058 u28 28),(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z4475,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z5241 u114 114),Z1712,Z1712⟩,⟨(R u57 Z2521 57),(R Z5855 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z263,Z3837,Z7309,Z263⟩,⟨Z982,(R Z4686 u114 114),Z982,Z982⟩,⟨(R Z1868 u108 108),(R Z5352 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2826 56),(R Z6366 u95 95),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4140 u84 84),(R Z7518 u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5002,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5484,Z2074,Z2074⟩,⟨(R u126 Z3209 126),Z6732,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,(R Z4307 u90 90),(R Z7747 u28 28),Z625⟩,⟨(R u76 Z1430 76),(R Z5119 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2328,(R Z5641 u114 114),Z2328,Z2328⟩,⟨Z3456,Z6889,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7109 u95 95),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4539,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5263,Z1743,Z1743⟩,⟨Z2630,(R Z6010 u40 40),Z2630,Z2630⟩⟩,⟨⟨Z295,Z3877,Z7347,Z295⟩,⟨Z1054,(R Z4911 u84 84),Z1054,Z1054⟩,⟨Z1920,(R Z5375 u90 90),Z1920,Z1920⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6442 u52 52),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4171 u84 84),(R Z7561 u108 108),Z460⟩,⟨(R u56 Z1200 56),Z5049,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2119 121),Z5522,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4344,(R Z7809 u40 40),Z663⟩,⟨(R u126 Z1535 126),(R (R Z5142 u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z5670,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7167 u108 108),(R u65 Z70 65)⟩,⟨Z873,Z4576,Z873,Z873⟩,⟨(R Z1790 u43 43),Z5296,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2663 u123 123),Z6118,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),(R Z7409 u52 52),(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4944 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R (R Z5406 u90 90) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R (R Z6550 u28 28) u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4223,(R (R Z7593 u28 28) u108 108),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1253 57),(R (R Z5074 u84 84) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R Z5566 u114 114),Z2180,Z2180⟩,⟨Z3357,(R Z6808 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z695,Z4392,Z695,Z695⟩,⟨Z1614,(R Z5174 u84 84),Z1614,Z1614⟩,⟨(R u107 Z2434 107),(R Z5726 u114 114),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z6949 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3789,(R Z7267 u40 40),(R Z165 u12 12)⟩,⟨Z926,(R Z4650 u114 114),Z926,Z926⟩,⟨Z1833,(R Z5328 u90 90),Z1833,Z1833⟩,⟨Z2748,(R Z6254 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z361 71),Z4104,Z7490,(R u71 Z361 71)⟩,⟨Z1121,Z4971,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5447,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6654 u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4271 u90 90),(R (R Z7643 u28 28) u95 95),(R u76 Z586 76)⟩,⟨Z1358,(R Z5094 u84 84),Z1358,Z1358⟩,⟨Z2254,Z5606,Z2254,Z2254⟩,⟨Z3417,(R (R Z6846 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),Z4432,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5203 u90 90),Z1659,Z1659⟩,⟨Z2488,(R Z5775 u114 114),Z2488,Z2488⟩,⟨Z3611,(R Z6995 u28 28),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7016,(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4444,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),Z5212,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u108 108),Z5819,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z194,Z3823,Z7293,Z194⟩,⟨Z954,Z4659,Z954,Z954⟩,⟨Z1847,(R Z5335 u90 90),Z1847,Z1847⟩,⟨Z2764,Z6298,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),Z4115,(R Z7499 u52 52),(R u71 Z366 71)⟩,⟨Z1127,Z4983,Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R Z5458 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6686 u40 40),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4283 u90 90),(R Z7698 u95 95),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1365 u28 28),(R Z5102 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5615,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3428,(R Z6864 u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,Z7069,(R u65 Z27 65)⟩,⟨Z794,(R Z4492 u114 114),Z794,Z794⟩,⟨Z1725,Z5248,Z1725,Z1725⟩,⟨(R u121 Z2547 121),Z5966,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3860,(R Z7318 u52 52),Z269⟩,⟨Z1025,Z4703,Z1025,Z1025⟩,⟨Z1876,(R Z5358 u90 90),Z1876,Z1876⟩,⟨(R Z2851 u63 63),(R Z6394 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4149 u84 84),(R (R Z7527 u28 28) u108 108),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),Z5492,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z6745,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z635,Z4320,(R (R (R Z7759 u28 28) u40 40) u108 108),Z635⟩,⟨Z1461,(R Z5127 u84 84),Z1461,Z1461⟩,⟨Z2339,Z5655,Z2339,Z2339⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R (R Z7133 u28 28) u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4559,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u114 114),(R Z5271 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2640,Z6030,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z305 7),Z3914,(R (R Z7358 u28 28) u108 108),(R u7 Z305 7)⟩,⟨Z1070,(R Z4917 u84 84),Z1070,Z1070⟩,⟨Z1931,(R Z5390 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z6494 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4190 u90 90),(R Z7578 u28 28),(R u76 Z470 76)⟩,⟨(R Z1229 u84 84),(R Z5060 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5528,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z6782,Z3327,Z3327⟩⟩,⟨⟨Z679,Z4355,(R (R Z7825 u40 40) u52 52),Z679⟩,⟨Z1554,(R Z5150 u84 84),Z1554,Z1554⟩,⟨Z2396,Z5685,Z2396,Z2396⟩,⟨Z3527,Z6925,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,Z7203,(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4624,Z882,Z882⟩,⟨(R u107 Z1796 107),(R Z5314 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6150 u40 40),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4072,(R (R Z7444 u28 28) u95 95),(R u71 Z330 71)⟩,⟨Z1103,Z4952,Z1103,Z1103⟩,⟨Z1969,Z5421,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6594 u52 52) u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4235,(R Z7607 u40 40),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1279 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u108 108),Z5587,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩,⟨⟨Z702,Z4404,Z702,Z702⟩,⟨Z1644,(R Z5183 u84 84),Z1644,Z1644⟩,⟨(R u107 Z2440 107),(R Z5741 u114 114),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,Z6964,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R (R Z7029 u40 40) u52 52),(R u1 Z14 1)⟩,⟨Z758,Z4451,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5220,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u108 108),Z5828,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7298 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),Z4668,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,(R Z5342 u90 90),Z1854,Z1854⟩,⟨(R Z2770 u125 125),Z6322,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4126 u84 84) u90 90),(R Z7507 u40 40),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),(R Z6710 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z603,(R (R Z4290 u90 90) u114 114),(R (R Z7723 u40 40) u108 108),Z603⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5107 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5630,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z6875 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7077 u40 40),(R u65 Z31 65)⟩,⟨Z800,Z4508,Z800,Z800⟩,⟨Z1732,Z5253,Z1732,Z1732⟩,⟨(R Z2556 u114 114),Z5986,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z288,Z3864,(R Z7327 u40 40),Z288⟩,⟨Z1038,(R Z4904 u84 84),Z1038,Z1038⟩,⟨Z1888,(R Z5365 u90 90),Z1888,Z1888⟩,⟨(R u127 Z2865 127),(R Z6410 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z440,(R Z4159 u84 84),(R (R Z7537 u52 52) u95 95),Z440⟩,⟨Z1184,Z5034,Z1184,Z1184⟩,⟨(R u57 Z2091 57),Z5511,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6757,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z649,Z4329,(R (R Z7777 u40 40) u95 95),Z649⟩,⟨Z1490,(R (R Z5132 u84 84) u114 114),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z5659,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7153 u40 40),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z4565 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u114 114),Z5285,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6058,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),(R Z4049 u84 84),(R Z7375 u52 52),(R u7 Z317 7)⟩,⟨Z1075,Z4935,Z1075,Z1075⟩,⟨Z1951,(R Z5395 u90 90),Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6514 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4203,(R Z7584 u108 108),(R u76 Z481 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2145,Z5543,Z2145,Z2145⟩,⟨Z3335,Z6795,Z3335,Z3335⟩⟩,⟨⟨Z684,Z4364,(R Z7836 u40 40),Z684⟩,⟨Z1559,(R Z5155 u84 84),Z1559,Z1559⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z5693 u114 114),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3533,Z6932,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R Z7210 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4631,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z5319 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6182,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z334,Z4091,(R Z7450 u28 28),Z334⟩,⟨Z1108,Z4959,Z1108,Z1108⟩,⟨Z1975,Z5431,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4254 u90 90),(R Z7618 u40 40),(R u76 Z574 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5084 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),(R Z5592 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3385,Z6832,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4415,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,(R Z5195 u90 90),Z1651,Z1651⟩,⟨Z2454,(R Z5762 u114 114),Z2454,Z2454⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7054,(R u1 Z18 1)⟩,⟨Z774,Z4464,Z774,Z774⟩,⟨(R u65 Z1703 65),Z5237,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R Z5839 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3832,(R Z7303 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z971,(R Z4679 u114 114),Z971,Z971⟩,⟨Z1863,(R Z5347 u90 90),Z1863,Z1863⟩,⟨(R u126 Z2818 126),Z6357,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4132 u84 84),Z7514,(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z4996 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z5471,Z2061,Z2061⟩,⟨(R u126 Z3206 126),Z6719,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z618,(R Z4299 u90 90),(R Z7732 u52 52),Z618⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5115 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2321 u61 61),Z5636,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,Z6886,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z7096,Z35⟩,⟨Z804,(R Z4531 u114 114),Z804,Z804⟩,⟨Z1737,Z5260,Z1737,Z1737⟩,⟨(R Z2585 u54 54),Z6002,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z292,Z3874,(R Z7334 u95 95),Z292⟩,⟨Z1049,(R Z4908 u84 84),Z1049,Z1049⟩,⟨Z1905,(R Z5369 u90 90),Z1905,Z1905⟩,⟨(R Z2874 u120 120),(R Z6430 u40 40),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z457,(R Z4164 u84 84),(R Z7558 u40 40),Z457⟩,⟨(R u56 Z1195 56),(R Z5042 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5516,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,Z6765,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4339,(R Z7801 u52 52),Z653⟩,⟨(R Z1498 u125 125),(R Z5138 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),(R Z5666 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z6910,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R Z7164 u40 40),(R u65 Z67 65)⟩,⟨Z864,Z4570,Z864,Z864⟩,⟨(R Z1787 u43 43),(R Z5292 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,(R Z6094 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z4055,Z7399,(R u71 Z321 71)⟩,⟨Z1082,(R Z4940 u90 90),Z1082,Z1082⟩,⟨Z1957,(R Z5401 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z6538 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4214,(R Z7590 u28 28),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5069 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z5549,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z6802 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z689,Z4383,(R (R Z7846 u40 40) u52 52),Z689⟩,⟨(R Z1577 u63 63),(R Z5168 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),Z5703,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3550,(R Z6937 u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3784,(R Z7223 u108 108),(R Z162 u12 12)⟩,⟨(R (R Z915 u90 90) u114 114),Z4642,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1820,(R Z5323 u90 90),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),Z6234,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4096,(R (R Z7479 u40 40) u108 108),(R u7 Z339 7)⟩,⟨Z1115,Z4966,Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6642,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R Z4262 u90 90),(R Z7627 u108 108),(R u76 Z580 76)⟩,⟨Z1341,(R Z5090 u84 84),Z1341,Z1341⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5598,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3412,(R Z6841 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4428,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u95 95),(R Z5200 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5769,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3606,Z6985,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7059 u95 95),(R u65 Z22 65)⟩,⟨(R Z783 u12 12),Z4483,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,Z5242,Z1713,Z1713⟩,⟨(R u57 Z2522 57),(R Z5858 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z264,Z3839,(R Z7310 u28 28),Z264⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4687 u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1869 u108 108),(R Z5353 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2828 56),Z6370,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u84 84),(R Z7520 u52 52),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5006 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z5486,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6734,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z628,(R Z4308 u90 90),(R (R Z7749 u28 28) u40 40),Z628⟩,⟨(R u76 Z1439 76),(R Z5120 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z5643,Z2330,Z2330⟩,⟨Z3458,Z6890,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7113 u40 40),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4540,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨Z2632,(R Z6014 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z296,Z3878,(R Z7349 u108 108),Z296⟩,⟨Z1056,(R Z4913 u84 84),Z1056,Z1056⟩,⟨Z1921,(R (R Z5376 u90 90) u114 114),Z1921,Z1921⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z6449,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4176 u84 84),Z7567,(R Z461 u12 12)⟩,⟨(R u56 Z1202 56),Z5052,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5524,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z6775 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4346 u114 114),(R (R Z7810 u40 40) u52 52),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z5143 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),Z5680,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,Z7174,(R u65 Z71 65)⟩,⟨Z875,Z4581,Z875,Z875⟩,⟨(R Z1791 u43 43),(R Z5299 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2664 u123 123),Z6126,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u90 90),Z7412,(R u71 Z326 71)⟩,⟨(R Z1099 u54 54),(R Z4945 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1963,(R Z5408 u90 90),Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4224,(R Z7594 u28 28),(R Z519 u43 43)⟩,⟨(R u57 Z1254 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u108 108),Z5567,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨Z696,Z4394,Z696,Z696⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),(R Z5732 u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3568,(R Z6950 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3801,(R Z7273 u40 40),(R Z166 u12 12)⟩,⟨Z938,(R Z4651 u114 114),Z938,Z938⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5330 u90 90),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2749,Z6269,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z362 71),Z4107,(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨Z1123,Z4972,Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R Z5448 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6666 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4274 u90 90),(R (R Z7648 u28 28) u108 108),(R u76 Z589 76)⟩,⟨Z1360,(R Z5095 u84 84),Z1360,Z1360⟩,⟨Z2256,Z5609,Z2256,Z2256⟩,⟨Z3422,(R Z6849 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4439,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5204 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,(R Z5777 u114 114),Z2489,Z2489⟩,⟨Z3613,(R (R Z6996 u28 28) u40 40),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35983 ok35983)
