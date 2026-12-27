import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874315) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 136350985551978) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134467) (lf 1130514566540247052) (lf 14430134467) (lf 14430134467)) (node (lf 974903) (lf 6124985642184786214924) (lf 974903) (lf 974903))) (node (node (lf 352267) (lf 100066027552792) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509781) (lf 1130507971080994852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 81370840432660) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 1117010363385823256) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272048) (lf 954875278302806092) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 16443179112) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408215) (lf 8781415882289246978086) (lf 3408215) (lf 3408215))) (node (node (lf 4228112411) (lf 117658213892182) (lf 4228112411) (lf 4228112411)) (node (lf 58829040083011) (lf 1080987063388209242) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584211051) (lf 7010438362724686807048) (lf 7584211051) (lf 7584211051)) (node (lf 1105944) (lf 999907975907491910) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1204359) (lf 125357211287563) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1008911881861857334) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237781) (lf 1130507970007253012) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 675616915288408076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552835717) (lf 125355869110296) (lf 112711552835717) (lf 112711552835717)) (node (lf 417829) (lf 125359358771296) (lf 417829) (lf 417829)) (node (lf 1558295504352788506) (lf 1130507971215212582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 792716004769005590) (lf 3408169) (lf 3408169))) (node (node (lf 954848892909928580) (lf 1117024657037197336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 9150666036628746534988) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616163) (lf 1130514570432561222) (lf 61029942616163) (lf 61029942616163)) (node (lf 3490145) (lf 7453376409769309945894) (lf 3490145) (lf 3490145))) (node (node (lf 15100797085) (lf 954863188104085558) (lf 15100797085) (lf 15100797085)) (node (lf 44535388872717) (lf 8855473108646722584676) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 7305649318299359805448) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523928))) (node (node (node (lf 4630618117) (lf 1026937272601968724) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 8486466144289054965814) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 138001058545686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 15033171992) (lf 1695889) (lf 1695889)) (node (lf 135802102669463) (lf 1008918479602712652) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087631) (lf 138000118448170) (lf 6376087631) (lf 6376087631)) (node (lf 3211583) (lf 6493992588950267789338) (lf 3211583) (lf 3211583))) (node (node (lf 118209782210711) (lf 100066027847734) (lf 118209782210711) (lf 118209782210711)) (node (lf 14295801989) (lf 8855446078252865290324) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 138004682096720) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 101166881767472) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 12886311002) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1103473177297993736) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931)) (lf 126455381057638))) (node (node (node (lf 188423) (lf 7114276875) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 1572954) (lf 11879702695) (lf 11879702695)) (node (lf 9076770979996205891734) (lf 138001058578458) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7969741118750436147220) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 1035940071326973976) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 12885770330) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 1130525564072607792) (lf 15101321437) (lf 15101321437)) (node (lf 3195211) (lf 7453277329477995986980) (lf 3195211) (lf 3195211))) (node (node (lf 10404368998033136959498) (lf 116561118724180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14430101703) (lf 1117010363385856086) (lf 14430101703) (lf 14430101703)) (node (lf 8121098345) (lf 7453115184498247565320) (lf 8121098345) (lf 8121098345)) (node (lf 3506553) (lf 999907981276201030) (lf 3506553) (lf 3506553))) (node (node (lf 1026915284114751620) (lf 1008923975818674262) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843434573) (lf 137997836943368) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 8191246156226359771144) (lf 2056403) (lf 2056403)) (lf 1035927978913873974)))) (node (node (node (node (lf 155659) (lf 1138794) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 116560447045686) (lf 7046750245) (lf 7046750245)) (node (lf 48933972369429) (lf 137998105378828) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400971) (lf 117658213859352) (lf 1400971) (lf 1400971)) (node (lf 132504104607889) (lf 14362034262) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930391) (lf 134701180911652) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293463) (lf 7010456384819777716246) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 131948912263192) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 8486466156383682871372) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 1130511271360757822) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342681) (lf 8191147093527231856678) (lf 3342681) (lf 3342681))) (node (node (lf 6375858207) (lf 117658214023254) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 126450951569498) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 8191029983444245594120) (lf 7584211023) (lf 7584211023)) (node (lf 12885098507) (lf 999917870841004112) (lf 12885098507) (lf 12885098507)))) (node (node (node (lf 1335435) (lf 12885770251) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 7822338321638029361206) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406036) (lf 137998642053140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 6494001588452941152268) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046280383705464964) (lf 918834384642424856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 999900282413105174) (lf 3244331) (lf 3244331))) (node (node (lf 47830433718291) (lf 112161730035788) (lf 47830433718291) (lf 47830433718291)) (node (lf 11953940561512599404548) (lf 8486466160781729382484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808365639) (lf 138001997692998) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424613) (lf 7969903258232626429990) (lf 3424613) (lf 3424613))) (node (node (lf 15101075613) (lf 13691617356) (lf 15101075613) (lf 15101075613)) (node (lf 121509793849485) (lf 9150666049822886068324) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 6272640657369000624136) (lf 62129856716849) (lf 62129856716849)) (lf 12886179851))) (node (node (node (lf 10000343173) (lf 1117009264881107028) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1080963973643976758) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 137998776270870) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 6125057704176870785044) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 16107044888) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 1035944475413495892) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 138000118644778) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419851398) (lf 1080963976596946998) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 1103512765085892696) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457393) (lf 972874283515314224) (lf 3457393) (lf 3457393))) (node (node (lf 12013854883) (lf 136352328155256) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 792708308187611144) (lf 679987) (lf 679987)) (lf 136350985707640))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 1572970) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 1130514567479771162) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7969786154746709934100) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 1008922871206674456) (lf 11879456909) (lf 11879456909)) (node (lf 1432179319744348190) (lf 123158188081248) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 972878685588357156) (lf 3457357) (lf 3457357))) (node (node (lf 85772310036618) (lf 12886179946) (lf 85772310036618) (lf 85772310036618)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 6051198663690790535176) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 999910180299456586) (lf 3359103) (lf 3359103))) (node (node (lf 3691307043) (lf 125355869110362) (lf 3691307043) (lf 3691307043)) (node (lf 12396644407632502292496) (lf 1130485979237498892) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691)) (lf 13691347020)))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 125356540198966) (lf 3288637449) (lf 3288637449)) (node (lf 1531272257522515988) (lf 1103472078591655956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781943) (lf 666609716033650700) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797105876965343236) (lf 126454307012632) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564880016) (lf 131955757547606) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885013) (lf 134701181108260) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 828752501456273430) (lf 3195163) (lf 3195163))) (node (node (lf 5704458261) (lf 1080987063388209176) (lf 5704458261) (lf 5704458261)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1130522266477199422) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 882806693175001126) (lf 3473755) (lf 3473755))) (node (node (lf 1826975) (lf 1026943870812586080) (lf 1826975) (lf 1826975)) (node (lf 927853687049044106) (lf 1026943867457142880) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 7010456377123196321800) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9060433944) (lf 999917871512141912) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 1597603) (lf 112159514902604) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8412634131997808754742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 1103512760522489876) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 792710507210866700) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 1026920777309929496) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008927826794610844) (lf 1130534359494672422) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 84022336846697872777953286) (lf 123156846313568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15369543875) (lf 1008922871206723668) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1130525565817438282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 8191327237512327004198) (lf 3359079) (lf 3359079))) (node (node (lf 123158188507292) (lf 15033794656) (lf 123158188507292) (lf 123158188507292)) (node (lf 1062970472097464516) (lf 1117024657037197418) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792259289136) (lf 7453232278088559411208) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 10469851147))) (node (node (node (lf 11074117765) (lf 1035945571099918422) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415255) (lf 134700241584150) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 1695903) (lf 123158187999256) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1008923977160851542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 1130507971886301232) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 7969741127546529169444) (lf 3342661) (lf 3342661))) (node (node (lf 48929945346057) (lf 14362574934) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687883331) (lf 9150621005030519259220) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 134706147213416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473779) (lf 909831590682116158) (lf 3473779) (lf 3473779))) (node (node (lf 8338730055520019054755) (lf 1080976072298594380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 999900281473581064) (lf 2007267) (lf 2007267)) (lf 105565330522123))) (node (node (node (lf 1677795333) (lf 125351439925259) (lf 1677795333) (lf 1677795333)) (node (lf 16040583343) (lf 13690945612) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 137999044902938) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 1080980466318344216) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 1080989267780304996) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806307) (lf 138001998348358) (lf 6778806307) (lf 6778806307)) (node (lf 3342673) (lf 882795693897973796) (lf 3342673) (lf 3342673))) (node (node (lf 14832345243) (lf 963886878959517780) (lf 14832345243) (lf 14832345243)) (node (lf 14564237449) (lf 8855464093750886432854) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 8191020976244990836744) (lf 16175177957) (lf 16175177957)) (node (lf 3506559) (lf 118759604682840) (lf 3506559) (lf 3506559))) (node (node (lf 6912663591) (lf 136350985551962) (lf 6912663591) (lf 6912663591)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8191327221019652587528) (lf 2007253) (lf 2007253)) (lf 1106010)))) (node (node (node (node (lf 1204357) (lf 117660630179926) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 918839889314283574) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510599237843) (lf 1103478675661520916) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988264484952) (lf 8781316788803793485836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 95118293082253) (lf 1409048) (lf 95118293082253) (lf 95118293082253)) (node (lf 417811) (lf 15435874394) (lf 417811) (lf 417811)) (node (lf 50033349713947) (lf 1103478676869480486) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7969741119849947774998) (lf 3211559) (lf 3211559))) (node (node (lf 85771907383428) (lf 1117018059967332376) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 1035940071595622476) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 1130534361105285182) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 972878685722574886) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 126454307045478) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 8191047997842755108872) (lf 131957436235950) (lf 131957436235950)) (lf 126452897726488))) (node (node (node (lf 2483101701) (lf 963886877550231636) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 7896161326730020814902) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 999900281742016524) (lf 7449862207) (lf 7449862207))) (node (node (lf 1187979) (lf 13690830872) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 16107044970) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1130507971483648042) (lf 6510338135) (lf 6510338135)) (node (lf 3506485) (lf 8191327228716233981974) (lf 3506485) (lf 3506485))) (node (node (lf 84023517546408279781031942) (lf 12215091254) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295867589) (lf 1080980466318393428) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 138003205521488) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309929) (lf 8781541985277836836906) (lf 3309929) (lf 3309929))) (node (node (lf 2617548835) (lf 16107536496) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 8781397851398063046664) (lf 132507124990128) (lf 132507124990128)) (lf 12886310919))) (node (node (node (lf 13221798021) (lf 1080981567373705302) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 1080963973644107830) (lf 4228243495) (lf 4228243495)) (node (lf 122609976533143) (lf 1130494776270176282) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 954875276826345496) (lf 1140957193) (lf 1140957193)) (node (lf 12886417590) (lf 1080981571198910550) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457315920) (lf 134701986218032) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 7969759141945038684196) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 15436316774) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511622) (lf 1026938369496268886) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121032807) (lf 5682227753418909384712) (lf 8121032807) (lf 8121032807)) (node (lf 3408249) (lf 909834889216999492) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565667) (lf 1026937274816561236) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 137997836746760) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8191210127429340741640) (lf 2023651) (lf 2023651)) (lf 963870384875814966))) (node (node (node (lf 79174032212100) (lf 1117019160754192486) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703057) (lf 136353133035596) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 1103478676735262756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 882786896194338836) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 1026938369496236056) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 954875277229064268) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 134704671424600) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 999889284209819684) (lf 3473749) (lf 3473749))) (node (node (lf 14832345229) (lf 1035944472997576788) (lf 14832345229) (lf 14832345229)) (node (lf 14497136776) (lf 9150666042126304673878) (lf 14497136776) (lf 14497136776)) (node (lf 15906676909) (lf 6124994647185017716744) (lf 15906676909) (lf 15906676909)) (node (lf 10470088728) (lf 107759119499332) (lf 10470088728) (lf 10470088728))) (node (node (lf 127005875364007) (lf 1117018063457157220) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 134702523580428) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1071931485487693832) (lf 8121147479) (lf 8121147479)) (lf 15301640199))))) (node (node (node (node (node (lf 155653) (lf 15436177510) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1117024660526923888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 1277976) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 14227947604) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384981) (lf 1103489671851704356) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 972858890352525332) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 123151745499160) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 16845832296) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 828759099599880230) (lf 3424599) (lf 3424599))) (node (node (lf 6375596059) (lf 1008923974744932438) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 1117015860944044122) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 7231799291609604079624) (lf 7584211047) (lf 7584211047)) (node (lf 196619) (lf 8781650087062056714310) (lf 196619) (lf 196619)))) (node (node (node (lf 1335431) (lf 125357211607140) (lf 1335431) (lf 1335431)) (node (lf 1342130966160039946) (lf 1026926280371372086) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311307415701) (lf 1130512368053829652) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437720) (lf 6493992581253686394892) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112711552966797) (lf 126455380754456) (lf 112711552966797) (lf 112711552966797)) (node (lf 417813) (lf 126458870415456) (lf 417813) (lf 417813)) (node (lf 12765570287405265141786) (lf 1130512369261789222) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522857) (lf 855785094336987158) (lf 3522857) (lf 3522857))) (node (node (lf 116558702747780) (lf 100067102130230) (lf 116558702747780) (lf 116558702747780)) (node (lf 55530505150469) (lf 963886874530332756) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029942616135) (lf 138001997496390) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795))) (node (node (lf 15101075615) (lf 1026920782142144566) (lf 15101075615) (lf 15101075615)) (node (lf 1495239061920104516) (lf 9150621013826612281444) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 7969732104954111623176) (lf 1974385) (lf 1974385)) (lf 100066028216374))) (node (node (node (lf 4630683653) (lf 1035944471588290644) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 8855401025763917086774) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 1130507970141470742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 15301640216) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 112163071803468) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087583) (lf 1130522265135022122) (lf 6376087583) (lf 6376087583)) (node (lf 3277119) (lf 7969732114849716273178) (lf 3277119) (lf 3277119))) (node (node (lf 819742003734659206) (lf 1026920781068402742) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369543813) (lf 9150593983432754987092) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 1103503968992739416) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 7969903263730184568880) (lf 3342703) (lf 3342703))) (node (node (lf 12013838499) (lf 125357211877476) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1130494775062216712) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899)) (lf 11543592971))) (node (node (node (lf 319495) (lf 131950724382810) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 15033958496) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061472918) (lf 1130507970409906202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 8191102047635353419796) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 1080976068271767576) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 131954281152602) (lf 16644571321) (lf 16644571321)) (node (lf 15101321433) (lf 134701986414640) (lf 15101321433) (lf 15101321433)) (node (lf 3244363) (lf 7969786163542802956324) (lf 3244363) (lf 3244363))) (node (node (lf 87421711769747) (lf 117660630351958) (lf 87421711769747) (lf 87421711769747)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 630578719991365640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3187075) (lf 108864000032838) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 1035945573582946390) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192781) (lf 1130534357481406472) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 891787499989942280) (lf 2056371) (lf 2056371)) (lf 1035927979182309430)))) (node (node (node (node (lf 548875) (lf 16107044875) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 117659958689846) (lf 3288653833) (lf 3288653833)) (node (lf 46734814781461) (lf 1130534357749841932) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 1663115) (lf 10469720088) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 123159664394326) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885015) (lf 137999715794980) (lf 16711885015) (lf 16711885015)) (node (lf 3326231) (lf 8191048005539336503318) (lf 3326231) (lf 3326231))) (node (node (lf 7748434236364146507923) (lf 1026943867054456856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1130512370872401982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 792724800862027814) (lf 3359067) (lf 3359067))) (node (node (lf 1302683) (lf 1117010365802020950) (lf 1302683) (lf 1302683)) (node (lf 99740291179273090748661770) (lf 1080990361923141722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 675614717875765256) (lf 7449960551) (lf 7449960551)) (node (lf 112159246352408) (lf 118754235842640) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1597579) (lf 131954281152523) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 7896125297933001785398) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 1130525562193559572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905573990584) (lf 828753600296828940) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7527046286980976582794) (lf 954863182198259736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 126459138850916) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804045) (lf 1130525563401519142) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 101165136936982) (lf 3260715) (lf 3260715))) (node (node (lf 30238650343447) (lf 116559776546900) (lf 30238650343447) (lf 30238650343447)) (node (lf 11953940565911115702276) (lf 963886875604074580) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 56631493189671) (lf 1130534361642156102) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 8781559997477323096102) (lf 3457381) (lf 3457381))) (node (node (lf 15101075601) (lf 14228488276) (lf 15101075601) (lf 15101075601)) (node (lf 130305886871693) (lf 1080990361923174502) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454063665) (lf 6494001586253917896712) (lf 62129454063665) (lf 62129454063665)) (lf 116558702633044))) (node (node (node (lf 11074084997) (lf 1117009265149542484) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 135804653084887) (lf 1103500666028621846) (lf 135804653084887) (lf 135804653084887)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 16643981336) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 116561118314580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926440472734) (lf 1130534359763107882) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178821) (lf 6494001601647080685604) (lf 3178821) (lf 3178821))) (node (node (lf 7896026205551422750854) (lf 1573020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 1130534362850115672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 8781623053369664536624) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 954875282731991116) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 891813890416492552) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12214255623))) (node (node (node (lf 1368199) (lf 123152416636939) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 16107700336) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 137999044706330) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 792714905257377812) (lf 3293453) (lf 3293453))) (node (node (lf 1187977) (lf 1026937269984591896) (lf 1187977) (lf 1187977)) (node (lf 106115691372719) (lf 1080987068757049440) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 138001461477438) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 999900283352629284) (lf 3178833) (lf 3178833))) (node (node (lf 86871821664394) (lf 954875281658249292) (lf 86871821664394) (lf 86871821664394)) (node (lf 14564253893) (lf 9150593984532266614870) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 6124985639985762959368) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 111063023288394) (lf 3383707) (lf 3383707))) (node (node (lf 6912532515) (lf 126455380754522) (lf 6912532515) (lf 6912532515)) (node (lf 12396716465226540220432) (lf 1130488178260787212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056518695862450) (lf 8191264170624869285896) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228217940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 126456051843126) (lf 7046832165) (lf 7046832165)) (node (lf 12544182333624451366932) (lf 1130493676355878932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 7969660049559096819724) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797105876965343236) (lf 10469851160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 137999715991588) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 7969732112650693017622) (lf 3277083) (lf 3277083))) (node (node (lf 10182981044251920580612) (lf 1117015860944044056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 8855446073854818779212) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130525565012131902) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 891813892429758502) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 123155772162144) (lf 10671579287) (lf 10671579287)) (node (lf 113263389532298) (lf 8855464099248444571744) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507192058063) (lf 7305604282303086018568) (lf 132507192058063) (lf 132507192058063)) (node (lf 123154362794008) (lf 1071975465952804952) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 7158066364012550996100) (lf 1035940073810214988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 8486421108292781178934) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106587207) (lf 1130534358286712852) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 385035) (lf 1035927976698888216) (lf 385035) (lf 385035)) (node (lf 11437512780695877238806) (lf 15435907174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 882787995705966614) (lf 3309873) (lf 3309873))) (node (node (lf 84023517438318590189256710) (lf 125355869569124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747289283) (lf 1026937269984641108) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 138002266128458) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408231) (lf 999890383721447462) (lf 3408231) (lf 3408231))) (node (node (lf 123158188507280) (lf 15302230116) (lf 123158188507280) (lf 123158188507280)) (node (lf 990904631520952460) (lf 1103458883646619656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107185) (lf 7969741112153366380552) (lf 132507192107185) (lf 132507192107185)) (lf 136349911965816))) (node (node (node (lf 13221601413) (lf 1035945568885194763) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 137998776467478) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023))) (node (node (lf 1695919) (lf 125357211287576) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 1026938375670366294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609909481630) (lf 1103489672657010736) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 747687705076613156) (lf 3162439) (lf 3162439))) (node (node (lf 48929945329673) (lf 1278042) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 1080980466318524500) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 138004682096744) (lf 7047274597) (lf 7047274597)) (node (lf 3506547) (lf 972881985465417790) (lf 3506547) (lf 3506547))) (node (node (lf 1351717) (lf 1117004869317623884) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1130512367248523272) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 101164197412872) (lf 2007251) (lf 2007251)) (lf 918834388870463542))) (node (node (node (lf 1677860873) (lf 1117018061242564708) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959783715651750) (lf 125358016593996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 1130534358689366042) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 101165002719252) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 1117009263874179096) (lf 1543675923) (lf 1543675923)) (node (lf 105565935485086) (lf 126456722964582) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 138002266783818) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 90166933454884) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 116558702264404) (lf 86322065875085) (lf 86322065875085)) (node (lf 14497136836) (lf 1035945569153761366) (lf 14497136836) (lf 14497136836)) (node (lf 16175177933) (lf 666607518621007880) (lf 16175177933) (lf 16175177933)) (node (lf 100064618266635) (lf 1071975470918910040) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 88859811120685952352403462) (lf 1035951071141085280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1130496974353940492) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 972852293282758664) (lf 2023543) (lf 2023543)) (lf 737291)))) (node (node (node (node (lf 1335429) (lf 12885639179) (lf 1335429) (lf 1335429)) (node (lf 1333122666856742920) (lf 954868686333313078) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 119311307530437) (lf 1130500273425743892) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161192) (lf 828744804203675660) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112710479126669) (lf 112161729380376) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 868442) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 1130500274633703462) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 8191102048734865047574) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 126450951569432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130514570298343492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 999900283486847014) (lf 3375457) (lf 3375457))) (node (node (lf 14966579351) (lf 1080990364876013670) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 1080987063388291168) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 6125057697579801018376) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9060565016))) (node (node (node (lf 4630585349) (lf 963886874261880843) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 954863183674900534) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 1130496975025029142) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 101164465848332) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187975) (lf 14227767320) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 16643981418) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338127) (lf 1130511270018580522) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 972859989864153110) (lf 3522869) (lf 3522869))) (node (node (lf 100615985488019) (lf 918834390011314230) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369609413) (lf 8412724220483030745172) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 138003608223824) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 999892582744703018) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 16644407416) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097415308) (lf 1130488177992351752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175186096) (lf 7305676339897124077576) (lf 16175186096) (lf 16175186096)) (lf 12886310923))) (node (node (node (lf 7231862348606289805445) (lf 1117010364392734806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 13691781196) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571270) (lf 1130496975293464602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 738671709728833556) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 112156226453528) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 123158187999322) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556818520) (lf 138000521101360) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 828759099465662500) (lf 3293511) (lf 3293511))) (node (node (lf 1270031589404983306) (lf 1278058) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 98531217821735768159698950) (lf 1035945568885227606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 6124949611188743929864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424633) (lf 107764488208452) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565637) (lf 1035944474071318612) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7453367386077380771848) (lf 2023635) (lf 2023635)) (lf 100064618561590))) (node (node (node (lf 1138699) (lf 136348770959466) (lf 1138699) (lf 1138699)) (node (lf 1369155862660497424) (lf 117661971955796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769369) (lf 1130500274499485732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 8191246162823429537812) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 1035945568885194776) (lf 10403094675) (lf 10403094675)) (node (lf 12953575609) (lf 8265096220299510841420) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 138003206307928) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 1071946878650482724) (lf 3490133) (lf 3490133))) (node (node (lf 990878240020267148) (lf 116558702395476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14497120392) (lf 1026943867054456922) (lf 14497120392) (lf 14497120392)) (node (lf 15906480301) (lf 6272568599774962565128) (lf 15906480301) (lf 15906480301)) (node (lf 10470121496) (lf 8781560015069509140550) (lf 10470121496) (lf 10470121496))) (node (node (lf 819750800901554310) (lf 126455380787302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 138001058463756) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 1106026) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 12886392886) (lf 3288653861) (lf 3288653861)) (node (lf 963886882651390098) (lf 1130525561656688652) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798647) (lf 6493920523659648335884) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 12886179864) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043093) (lf 1130512369127571492) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 999880488116797460) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 125351037190168) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 963882476483821644) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 134706147819630) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 7305703377987562766374) (lf 3490135) (lf 3490135))) (node (node (lf 4228112407) (lf 1026938373254447190) (lf 4228112407) (lf 4228112407)) (node (lf 58829979639883) (lf 1080989262411497562) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897103) (lf 7453160220494521352200) (lf 62129856897103) (lf 62129856897103)) (node (lf 1138712) (lf 8191327257303536304202) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1597575) (lf 126456723202150) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 1035933479626129462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330671253) (lf 1130514567077117972) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437688) (lf 828752500785184780) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6346382602072256233604) (lf 131952938975256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 303125) (lf 15033253984) (lf 303125) (lf 303125)) (node (lf 15101305045) (lf 1130514568285077542) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 909828289865531414) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 1409180) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 8265105231896812109908) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 1130525565549002822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 8191246172719034187814) (lf 3375461) (lf 3375461))) (node (node (lf 12953297041) (lf 1035927981396901942) (lf 12953297041) (lf 12953297041)) (node (lf 1495239061920104460) (lf 1080989262411546724) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 738665112659066888) (lf 62129856913489) (lf 62129856913489)) (lf 1278087))) (node (node (node (lf 4630814725) (lf 116555346771975) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1026920777310224438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511405016791359471638) (lf 1130512368188047382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 7969669061156398088212) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 15435874328) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 116561118183508) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1130525563669954602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887))) (node (node (lf 963857191810515078) (lf 1035927980323160118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 1130525566756962392) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375473) (lf 972874282441506864) (lf 3375473) (lf 3375473))) (node (node (lf 15235063971) (lf 126456723505254) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1130496974085505032) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7969786148149640167432) (lf 811091) (lf 811091)) (lf 11543863402))) (node (node (node (lf 581639) (lf 136348502523994) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 15302393956) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 1130511268944838682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 747678908983590932) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 1117004865827602456) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1026943873228505184) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 138000521297968) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 792723701350400036) (lf 3293515) (lf 3293515))) (node (node (lf 711654513434574986) (lf 123158188490848) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 61030076801067) (lf 8190984947447971807240) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 1080981569856733270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843418129) (lf 1103463281961631756) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795)) (lf 1116992772206690358)))) (node (node (node (node (lf 286739) (lf 16107266160) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 12214550582) (lf 7046832167) (lf 7046832167)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 123155772080152) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 126458199326806) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272277) (lf 1103500666968145956) (lf 15101272277) (lf 15101272277)) (node (lf 3522841) (lf 6125057705276382412822) (lf 3522841) (lf 3522841))) (node (node (lf 1220629) (lf 1035951066443415576) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 1035940071327088716) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 1130514569895690302) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391835) (lf 8781442903887011250214) (lf 3391835) (lf 3391835))) (node (node (lf 1302679) (lf 10469851226) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385788735498) (lf 131948912394330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 6125012661583527231496) (lf 7449960527) (lf 7449960527)) (node (lf 116557292929048) (lf 1071975465952673872) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1335443) (lf 136352327852152) (lf 1335443) (lf 1335443)) (node (lf 95668988559498) (lf 918834385582129206) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 134700107366420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056429) (lf 7305658327697637818380) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 963870381587218456) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 15301689444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 134701315325990) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7305766419586253045782) (lf 3309867) (lf 3309867))) (node (node (lf 47830836387863) (lf 117659288174678) (lf 47830836387863) (lf 47830836387863)) (node (lf 13758931139) (lf 8855401042256591503444) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 138002265931850) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 972868784883367974) (lf 3506533) (lf 3506533))) (node (node (lf 105563720745104) (lf 14362706006) (lf 105563720745104) (lf 105563720745104)) (node (lf 121509793800333) (lf 1117019159479009382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662138960) (lf 828753600028393480) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 116558702665812))) (node (node (node (lf 13221568645) (lf 117656804606038) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 1130522263792844822) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 112163071557656) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 1080980471687282772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340830) (lf 134702523875376) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 13745439023113) (lf 13691486284) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 1035944469642133588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 138003608305758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 1071953475720249392) (lf 3359091) (lf 3359091))) (node (node (lf 12013887651) (lf 963882481986748492) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 909828288926007304) (lf 2023669) (lf 2023669)) (lf 12214951990))) (node (node (node (lf 1630343) (lf 1117015860944044043) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 16644571256) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 1130522264061280282) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 855785094202769428) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 1035944469373550616) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 1035953271506518116) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 134703329247300) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 101166076461092) (lf 3211601) (lf 3211601))) (node (node (lf 10537361557) (lf 1026932875696308300) (lf 10537361557) (lf 10537361557)) (node (lf 13356277897) (lf 8486529212276024311894) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545428901930) (lf 6493920521460625080328) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 12348883024) (lf 3408255) (lf 3408255))) (node (node (lf 3691372583) (lf 11543593050) (lf 3691372583) (lf 3691372583)) (node (lf 101553901350691461298487312) (lf 1103472078054785036) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040053) (lf 972852292208951304) (lf 2040053) (lf 2040053)) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 116561118552148) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 12214681654) (lf 7046733833) (lf 7046733833)) (node (lf 1531270608053633044) (lf 1130494775867523092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1117028512710705334) (lf 8191020978444014092300) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86321394720901) (lf 131951865233432) (lf 86321394720901) (lf 86321394720901)) (node (lf 450611) (lf 15033172058) (lf 450611) (lf 450611)) (node (lf 1117015867454570708) (lf 1130534359360454692) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293467) (lf 6494001593950499291158) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 1035953265466703896) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 1026932872340865100) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 134702925938750) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211615) (lf 909828290939273254) (lf 3211615) (lf 3211615))) (node (node (lf 12819095707) (lf 125354795417700) (lf 12819095707) (lf 12819095707)) (node (lf 112163810721930) (lf 9150612004428334268512) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192058031) (lf 7453178234893030866952) (lf 132507192058031) (lf 132507192058031)) (node (lf 123151744958475) (lf 1071978764487688286) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 872488965) (lf 112157300195339) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8855355989767643299894) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 1130488178931875862) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 909828289194442764) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 1080963973643681816) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 131956831289446) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 134702523826218) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 909809593470238742) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546404981246148614) (lf 131952939335792) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907840311491) (lf 1035944469373599828) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 1071947978162110502) (lf 3424615) (lf 3424615))) (node (node (lf 123158188490896) (lf 15436447846) (lf 123158188490896) (lf 123158188490896)) (node (lf 1062962225558880396) (lf 1130480481410842632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175186156) (lf 8191102041038283653128) (lf 16175186156) (lf 16175186156)) (lf 1409031))) (node (node (node (lf 11074183301) (lf 117656804737110) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1035927976967716918) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 1130534358420930582) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 738671708118220820) (lf 3514795) (lf 3514795))) (node (node (lf 7600842271574581133446) (lf 126456722931736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 1035945574925123670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 8781397866791225835556) (lf 3211591) (lf 3211591))) (node (node (lf 1261056275853262868) (lf 15033663584) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12027664488512300269574) (lf 9150666041026793046100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3252619) (lf 999903583229689918) (lf 3252619) (lf 3252619))) (node (node (lf 6778298403) (lf 963886880033259604) (lf 6778298403) (lf 6778298403)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 1071957875511640072) (lf 2007219) (lf 2007219)) (lf 954863185621057590))) (node (node (node (lf 9739988966106397196292) (lf 126453166194790) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1130494776941264932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1071957876316946452) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 117653784674328) (lf 1812111379) (lf 1812111379)) (node (lf 864796144030826654) (lf 1080990367291932774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459491) (lf 16443179088) (lf 7181459491) (lf 7181459491)) (node (lf 3391829) (lf 8191327236412815376420) (lf 3391829) (lf 3391829))) (node (node (lf 10537312397) (lf 1008922875233304660) (lf 10537312397) (lf 10537312397)) (node (lf 118760544960648) (lf 8855473100950141190230) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177901) (lf 5682272789415183171592) (lf 16175177901) (lf 16175177901)) (node (lf 1138695) (lf 122058139566174) (lf 1138695) (lf 1138695))) (node (node (lf 100617059360931) (lf 1080987067414872160) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107603027) (lf 1103478675124649996) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 999873891047030792) (lf 991351) (lf 991351)) (lf 1138778)))) (node (node (node (node (lf 1597573) (lf 123158187999243) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 963875885588070454) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 134702523645972) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 7231799293808627335180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 116559775957016) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 16107044954) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 134702523793446) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 747680008495218710) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747794) (lf 1080990361923141656) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 1080976068272013388) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 134703328591940) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408225) (lf 101166210678822) (lf 3408225) (lf 3408225))) (node (node (lf 14966841503) (lf 131951865233514) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 9150666047623862812768) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 6493992579054663139336) (lf 131957436039342) (lf 131957436039342)) (lf 9329000472))) (node (node (node (lf 1409392645) (lf 116557292978260) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 8855392018564662329398) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1130500273559961622) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 8191327223218675843084) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302673) (lf 14362001432) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1130512369530224682) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 999881587628425238) (lf 3359031) (lf 3359031))) (node (node (lf 118208171532435) (lf 954863187030343734) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758931077) (lf 8486511196778003169364) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 16442523728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 909828291610361904) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 116561118855252) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 16175169712) (lf 7453250292487068925960) (lf 16175169712) (lf 16175169712)) (lf 117659288002646))) (node (node (node (lf 1105927) (lf 1117010364661170262) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 14228652116) (lf 7449600047) (lf 7449600047)) (node (lf 8191327264458147414166) (lf 1130500273828397082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 1008918473160097816) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 125357211287642) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556769360) (lf 1103500667773452336) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663))) (node (node (lf 10404368998033136959498) (lf 16107405424) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13893165251) (lf 117654858448982) (lf 13893165251) (lf 13893165251)) (node (lf 7584161893) (lf 6493884492663606050824) (lf 7584161893) (lf 7584161893)) (node (lf 3449251) (lf 999906881764573252) (lf 3449251) (lf 3449251))) (node (node (lf 94569074278532) (lf 1080980470345105492) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 882780299124572168) (lf 2023603) (lf 2023603)) (lf 1008906381149601846))) (node (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 14227816532) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691792317210438565912) (lf 134702523777060) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195157) (lf 891794097059708948) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 117654858416152) (lf 12013707411) (lf 12013707411)) (node (lf 12953575601) (lf 8412670172889455689804) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 134705074077790) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 828755801064947750) (lf 3539285) (lf 3539285))) (node (node (lf 1302559) (lf 1080980469271363668) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1035951066443415642) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6493929528659879837704) (lf 1957999) (lf 1957999)) (node (lf 100064618266648) (lf 999907975236288582) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 1035923583015338118) (lf 1080990365949755494) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 1130507969470382092) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 5682263784414951669772) (lf 974951) (lf 974951)) (lf 15301959780))))) (node (node (node (node (node (lf 548869) (lf 868363) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 112162400469046) (lf 2617548809) (lf 2617548809)) (node (lf 1744981) (lf 134699570495500) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 828743704692031500) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 116558702215192) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 136353669906516) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272279) (lf 1130514568150859812) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 1071938082557460500) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 7114276888) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 8412679180088710447180) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 138004682702958) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178841) (lf 7969786164642314584102) (lf 3178841) (lf 3178841))) (node (node (lf 6375596055) (lf 1035945572509204566) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 1117018059967332442) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856897071) (lf 675614716265152520) (lf 62129856897071) (lf 62129856897071)) (node (lf 12885098503) (lf 999910174930747466) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 1204363) (lf 126456723234918) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 105565330948150) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 134700107169812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7969732107153134878732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7526974222789667537028) (lf 105565330522136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328146415636) (lf 131956428636256) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305037) (lf 137999850012710) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 972878684648833046) (lf 3195179) (lf 3195179))) (node (node (lf 30238247673875) (lf 12886311068) (lf 30238247673875) (lf 30238247673875)) (node (lf 11953868503918561476612) (lf 8412679184486756958292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273252903) (lf 134703462809670) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 8781541983078813581350) (lf 3391845) (lf 3391845))) (node (node (lf 15100780689) (lf 1573036) (lf 15100780689) (lf 15100780689)) (node (lf 112713566560397) (lf 1117018059967381604) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8781388844198808289288) (lf 62129856913457) (lf 62129856913457)) (lf 1278091))) (node (node (node (lf 9463472261) (lf 116555346771979) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1035927976699183158) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748119) (lf 1130514567211335702) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 6051225691885624573972) (lf 3219847) (lf 3219847))) (node (node (lf 1695883) (lf 868376) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 1026937276158738516) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 134701583761450) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 101165405372442) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 100066027978806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747289221) (lf 1026937270387376212) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 134704670769240) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408241) (lf 8191327243009885143088) (lf 3408241) (lf 3408241))) (node (node (lf 11476983971) (lf 12886311018) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1103478674856214536) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 8191147077034557440008) (lf 811059) (lf 811059)) (lf 131952939196528))) (node (node (node (lf 1122439) (lf 136348770959450) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 15436611686) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1130512368456482842) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301))) (node (node (lf 1187981) (lf 963886874261880856) (lf 1187981) (lf 1187981)) (node (lf 4228309039) (lf 1035951072483262560) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 1130534360165761072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391821) (lf 909828290805055524) (lf 3391821) (lf 3391821))) (node (node (lf 86871888846986) (lf 125357211746404) (lf 86871888846986) (lf 86871888846986)) (node (lf 127008023044291) (lf 1008923971389489238) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 630578721601978376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 111063023091786) (lf 3416479) (lf 3416479))) (node (node (lf 125355869642884) (lf 1117010366875762774) (lf 125355869642884) (lf 125355869642884)) (node (lf 62128917192721) (lf 1130484879725854732) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 909801896888844296) (lf 1859763) (lf 1859763)) (lf 1572875)))) (node (node (node (node (lf 548883) (lf 16644104312) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 123157516910646) (lf 7046750217) (lf 7046750217)) (node (lf 1531272257522516036) (lf 1130488178797658132) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206973497100812292) (lf 125354795368472) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8855301943827497320592) (lf 14362165334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395))) (node (node (lf 1677893651) (lf 123152416636952) (lf 1677893651) (lf 1677893651)) (node (lf 14161584323) (lf 112157300310092) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681061) (lf 138001460625470) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440987) (lf 855785095410728998) (lf 3440987) (lf 3440987))) (node (node (lf 1564831) (lf 131951865233498) (lf 1564831) (lf 1564831)) (node (lf 927853687049044106) (lf 8486529217773582450784) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 6272586614173472079880) (lf 7449927759) (lf 7449927759)) (node (lf 117656804573208) (lf 122052770775120) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 1597587) (lf 136352327884920) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 8265060179407863906358) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 137998642249748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 747674510937079820) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 1008906378532012056) (lf 385041) (lf 385041)) (node (lf 65425170161703) (lf 131956697071716) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832738461) (lf 137999850209318) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 8191210135125922136086) (lf 3326251) (lf 3326251))) (node (node (lf 47832447000599) (lf 11544002650) (lf 47832447000599) (lf 47832447000599)) (node (lf 14295802051) (lf 9150548947436481200212) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 1130522267282505802) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 999890383050244134) (lf 3539301) (lf 3539301))) (node (node (lf 123155906789520) (lf 1409114) (lf 123155906789520) (lf 123155906789520)) (node (lf 130305886822541) (lf 9150666050922397696102) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138928) (lf 7305658325498614562824) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 117658214260822))) (node (node (node (lf 10000375941) (lf 1008923970718318603) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1008906379203444790) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 1130525562327777302) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 12885639192) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 117660629811286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 138001058758704) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973))) (node (node (lf 48929945346069) (lf 14228357204) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 8855473099850629562452) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1130534363252768862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391859) (lf 891817192172601406) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 1035940076024807500) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1130507969201946632) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 972878683709308936) (lf 2056437) (lf 2056437)) (lf 105565331185718))) (node (node (node (lf 1122313) (lf 1117015862219309152) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1130525562596212762) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 972878684514615316) (lf 3162383) (lf 3162383))) (node (node (lf 1450129) (lf 116555346771992) (lf 1450129) (lf 1450129)) (node (lf 105565935550638) (lf 125357211336804) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806339) (lf 134703463465030) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 7969849213937586257956) (lf 3244369) (lf 3244369))) (node (node (lf 10537361549) (lf 112160655884364) (lf 10537361549) (lf 10537361549)) (node (lf 14564253833) (lf 1026938369899003990) (lf 14564253833) (lf 14564253833)) (node (lf 1630361895557480490) (lf 828743704423596040) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 999917876880851032) (lf 3441023) (lf 3441023))) (node (node (lf 6912598055) (lf 131952938975322) (lf 6912598055) (lf 6912598055)) (node (lf 12396716473473078771728) (lf 1130493675819008012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 74773770665992) (lf 2007269) (lf 2007269)) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 116561118134283) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 131953610063926) (lf 7046832137) (lf 7046832137)) (node (lf 1531272257522401300) (lf 1130496974890811412) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 666609717644263436) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743109) (lf 136349911810072) (lf 95117487743109) (lf 95117487743109)) (node (lf 417827) (lf 15301640282) (lf 417827) (lf 417827)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 1080989262411497496) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 138001460822078) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277151) (lf 101166210482214) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 1080989265364385892) (lf 14966579355) (lf 14966579355)) (node (lf 113263322349706) (lf 1035951066711900256) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436235982) (lf 693629114774667272) (lf 131957436235982) (lf 131957436235982)) (lf 125353386082328))) (node (node (node (lf 1409359877) (lf 1117004867103031372) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 9150503894947532996662) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1130493676490096662) (lf 52232775720983) (lf 52232775720983)) (node (lf 137455329968348) (lf 101164465651724) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 81605370723245044590002182) (lf 1572888) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338139) (lf 138001058709546) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 82470352060438) (lf 3473717) (lf 3473717))) (node (node (lf 84023517546408279848181766) (lf 136350985846904) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125908377182403) (lf 116555346821204) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 134704670638160) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 101166479114282) (lf 3457383) (lf 3457383))) (node (node (lf 1335331) (lf 1409130) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 1130484879457419272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 747672311913824264) (lf 132507124990128) (lf 132507124990128)) (lf 1409163))) (node (node (node (lf 13221666949) (lf 117654858416139) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 1130493676758532122) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 7969732111551181389844) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 131954281152536) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 117660629942358) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 1130514568956166192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 6494019616045590200356) (lf 3227975) (lf 3227975))) (node (node (lf 10330573011789929414664) (lf 15302099044) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12027736546106338197510) (lf 1008923970718351446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161895) (lf 5534653800828964536328) (lf 7584161895) (lf 7584161895)) (node (lf 3375481) (lf 104465953521726) (lf 3375481) (lf 3375481))) (node (node (lf 827429) (lf 1008922876307046484) (lf 827429) (lf 827429)) (node (lf 16040714443) (lf 134699301863432) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 7453340364479616499720) (lf 2056439) (lf 2056439)) (lf 954863182198259723))) (node (node (node (lf 9731907717) (lf 1117019160485757030) (lf 9731907717) (lf 9731907717)) (node (lf 7583703087) (lf 13691076684) (lf 7583703087) (lf 7583703087)) (node (lf 53332287332377) (lf 1130496975964553252) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1008923970718318616) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 7896161338824648720460) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 16845832272) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 972867686445547556) (lf 3424597) (lf 3424597))) (node (node (lf 14832345237) (lf 1026937273742819412) (lf 14832345237) (lf 14832345237)) (node (lf 13289160840) (lf 1080981565830152278) (lf 13289160840) (lf 13289160840)) (node (lf 15906676941) (lf 6051207670890045292552) (lf 15906676941) (lf 15906676941)) (node (lf 136348502523915) (lf 130854232637544) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 127005875298467) (lf 1080989266438127716) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933395) (lf 1130500272888872972) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 8781650052977196253192) (lf 8121147495) (lf 8121147495)) (lf 15033491552)))) (node (node (node (node (lf 1138823) (lf 125357211287559) (lf 1138823) (lf 1138823)) (node (lf 1342097980609806346) (lf 105565330817078) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 117112149942421) (lf 138001058529300) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307046488) (lf 7453160222693544607756) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 112710479093893) (lf 123156845821976) (lf 112710479093893) (lf 112710479093893)) (node (lf 100067571941522) (lf 16643981402) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224209946) (lf 138001058676774) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 7969786155846221561878) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 1117019159478976536) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021443) (lf 1117004865827848268) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993))) (node (node (lf 12953313437) (lf 12215222326) (lf 12953313437) (lf 12953313437)) (node (lf 42336231399437) (lf 1035953265735155812) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 828752500516749320) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131950455947288))) (node (node (node (lf 2483134469) (lf 1026937272333533268) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 963870381855916086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 134702523662358) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640521278) (lf 6051207677487115059220) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433745) (lf 737304) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 954875284074168396) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 1130514568553513002) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 1071939182069088278) (lf 3408183) (lf 3408183))) (node (node (lf 118209782145171) (lf 963870386285101110) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369674949) (lf 1008922871877861460) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 16845176912) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 972878686393663536) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 117660630483030) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1130493675550572552) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 8191120055436793167880) (lf 974947) (lf 974947)) (lf 125355869397092))) (node (node (node (lf 73735) (lf 123151745499147) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 14362869846) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571222) (lf 134702523695130) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 1026932871938015256) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 126456722931802) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212121) (lf 1130522265537675312) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162443) (lf 7305703376888051138596) (lf 3162443) (lf 3162443))) (node (node (lf 1270064574955216906) (lf 16644276344) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 15503777987) (lf 1080981565830021206) (lf 15503777987) (lf 15503777987)) (node (lf 8121032805) (lf 7231754255613330292744) (lf 8121032805) (lf 8121032805)) (node (lf 3473785) (lf 107764488405060) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642914) (lf 117659287634006) (lf 125355869642914) (lf 125355869642914)) (node (lf 1071978770998051014) (lf 134699302060040) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056419) (lf 7453376393276635529224) (lf 2056419) (lf 2056419)) (lf 1008906378532012043))) (node (node (node (lf 221195) (lf 11544002584) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987498008) (lf 138001058660388) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3227925) (lf 909808493958610964) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 1080981565829988376) (lf 14161191059) (lf 14161191059)) (node (lf 12953526449) (lf 8486457149184428113996) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 7305676356389798494246) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 1117009266290393172) (lf 2080595991) (lf 2080595991)) (node (lf 58829174317131) (lf 123152416637018) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 828744803935240200) (lf 62129856929895) (lf 62129856929895)) (node (lf 196615) (lf 108858631127110) (lf 196615) (lf 196615))) (node (node (lf 1035927981061849222) (lf 131952938975338) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 6051198665889813790732) (lf 974935) (lf 974935)) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p35554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2359c0f101ee419c62d427ba1760bc484390b720fe09b40c782f305ee0b2413d8bfa8d63038c1e286b28c9f193c05b427b988201ac848817f04f5190e85683c517b109ee03080db04ae020485e89ef01aa0ef405b866f0c861ac484b827a93df18b406081ab0b7233dc26785a919fe27bc25b89f4a17b022c3e2856719e542460358c61207641c400c802d034a01e40ee9090a17742dc66750b9809201e285bc26d20d9421e0c79086a16342c405b50b58eaa1a12859c6850eaa19ca858c675215f3fa40985093a15e2f32843c26d01ce424c0df808500d603540fe85df0bae421a857c2171a0542b612890a317b21ace05b85a90c9f19dc13d864f0d6542ae8548c6f030e30d2854c17f0306313a853c567188d429603f808118b5428e07180df17b1428602881dca127063c849509f98ba05fc61e509d98b605fc61d504d810a05d482646818ec61a02849c26d05ee0ae484980472121426e0358078a09f413c32c5099887a04e284bc5a919ed4256136806b057207ea349c7410d25424e136806b05ee0ae40738079212331fc66782111799423e0e3822ca113147c1ad506385f20ae417742f185e241cc67342f1a0c60bc43168275048209a48368d06a0c7063c831508584da0b42831d08505e208dc673908917c6418c179826d211b082c658508b82de41c2844d08500a23f32843c3630a851a5e3b18696a10b0bc4841d07320fd42063b28690a0ff18b41218247011209a47e0507d848e3f060e0822c9a3f0e647f883a71a56347c6a0806507820c1483c8d4f07aa133c26984d508623f0283dc7630da541e61e08065030602dc33786730c86192c37586d707d212d41aa50778d2241d63b28670a0e7063c13182fd05e541c60438166a08b178c2eb806900d60b44822506f817a0a2a836c18f05f60bca835c0e500f1419e0ca903aa0cb03e40a1467d8eca19f2178d0671a0e0be4673818f05e2077c64a820519624194834c2b905ed419e0c782f320cb0bc413682631962339c10281df1929418e17d8d06a0c31dac3a641e78112079a7f0c08b1fc1417e327869ea0bb3fc4232505b808e01e282cc76d20af1d9c39d50558576050a0f3c2690451077e0ef801b03cd414e15d905185f60bba81cc08720a10bc6178904520714146080816aa09f1d8c337504d809e0292825c3cd079241266958ff11a69411606480cb05ed40e61789039209209b41318cb119ce082c8228be2a0930bc40c782f6a08f1f1c64a5045940201e281cc0bd017e0bda7d2c06b04da1f1e0df81fa85e318b42ef85cf05e21f1c5f183710a291f1e3e385d70b9e354c31282b9041e32c23a4c06b04da06fc0fe46538ca61d22500c62d0bbe173c025804d0a3527ae2fa863d13a73e9430c47c785e218b42ef85cf0a2a274c4f585b50f8d27ae6a985cf0c5a177c28a85d70aaa27ac1b585428f8f1f1c4ff89ef06760cc481c89d093d71f044fd89eb06760cc481c89ce93a7177c2e7862d13a61452178c2f11401410e00e803103b9280631685df0bae173c28a862313a70cec1988a0113e21f244e99039872a0e0c69a42f185e240e281fc62f0bc2173c81f504181d601e281fc33f084d40ee043816aa07340e46a5862d0bc617842ef85d70b9e315416885170a2a354c2a280592076117c230819d1fe234d46a085b506760bec17980bf018a098c0548ce7181616ac1ce89d0a07740ec21b84391a9e34ac0ce903d87b2134a81dc55913c53ea62fa8fa8a0730ae468342f18576341a177c2f1019e0bba81bc5f1067212ac21350358392072c2f550338bda12443115031882240be37d861d0cab19543b046578cae1da2816c09b077540ae2fa863ea0531d6435ac7670d69195e32b87570c39409e30685ed05ae189a812c5f50c39408e7f28032a043136c1f9871f203f1bdc20846bd8ed61af280ec4d90dea1d9c38e501b87ea104280cc3f32011405e30585ed0916188a37bc75d0ded1c2e3b5870aa02b03bc14550138bda188a808c441201f1bcc37fc76b0dfd4036144828101a9402e016802f0a0140263038471025e110a803c5df0ba23ed2802c267044d400e2558577068a0ec23a2c63b0b5a1da43b58744a00318647ffc4d91ffb1d6c3ae871e9ff717bc28a8635084d3fe61f9840e9fef019c7fac0ed00f13fce07e8118871f0c4c1c74ff181160f4c18983969fdf03e408c4fed823200b40f14feb818203440d74001800e000c00083c108720d5409986d91fd31d043434fe7818e03340194fe5838607142f54fe381162f747f0c3d5072d3f7e30584c89fbb01b431186090c160da27edc0eb031a06b27ecc5b50b7a09947ebc3dd01a93f5607f84049fa7064426546298c1218a27e8c0eb1f9f06340d74fcd81d63f2e03380789f9303e408d41b5894e0eea0d8c1b5017a06c2315c4930c553f1e2bd86369f8b17b43154fc381de0bfc1484fc186aa3efe1f48fbd8da63eee3b186ea88c709942cf438f81160f4c1c7445d88c6176c22e44cd97aa125c5ee44c9899a03442644fb98bf611ec30e4fb78bc2174c7dac4af0c6d3ece13582289f630e0c2b64faf8c3614247d6c7590e4f1d9c3934fab894e18da7d4c61b1f4f18f47d2c7571f471dac3b44fa18bf211cc30e4f9f9f3e2d042358b689f3f11bc23a8b2c9f3b0ff41ff80329f37071c13382029f3312d47cbc3f90935) (ReplayFast.packedGroup 6 0x8dc86e5139a0e63172899c04b1f9944a68948c6105c644e48998bbaa273123c463814d186a0af489bcc59041e31c289ac14d118d44ce086862f0b9e17848979127092210a2897c0670c5e05ec869906aa25331848948c5705fe31741098c70a25344bc8948bbaa263071c133822ca25344a47e6512f891e3184463814d186a0af417f912d98b2082c62e5129821a18bc2e785e100b20144216817b224f224c088897aa237313c31c8c54a21f09840fd504f816e31fe827807498db02f406490b8900b0c241aa448f900a31fc2478c3518da03e484ec18d028531b663f848f186a29a431785cf0bc2443c637909d154a1324226842918da2a0c23b88c6a21f2a6c53484b7154a42760d4895a891f2024247818b02cd123e0b68c7f13e218bc2e785e1213a10a424782df2241123e54d8485091e2a3c264910ea13b2a0c4f88c7f181a0444463503187ea11e481846558caa1bea828c2610f8d31fe50a8c7f055a20145349051224e31846078c5905fe446c62e826f213a07ec5dd81bf0422315a893c809224e03ec0b68168a24f414460a880510122a6c0c5816b02ce00b40d481fb154a034c25b84cf1855414650a88c7025e2a3c31785cf0bc204340888a83090610a263fcc7f18c633ac16c82ff0c5a3344893818b2116091c4db4c7f85de44b40ca82f704da098c8289129193e333c1028c7ea25b0bec630512b8bea186a894cc61031e41cc833908b005a006483f81dca24f021c3168275031605ac0b3908b005a008400c81a503ba01e41218bcf045a082c1338ca093ff27fc64d470d8ece1c327fec4db1ffa18723adc75d0eb5449633b80b6a247318c4f88c42a243310488fc9f118c11bd63b386f4a23b08b465c511b98e631743168c6b0b7244662d48ab8a22f316463185e30bae30d416a82ad1429445617c8c60a15717fc25c863ea12743b4686504d9a1a0f2c68c5045810e08ac114802d019e40ea815c18b211534a62a88fae93e3064c81c4173810e05ca4f5c087006a00dc5fe8c2102e703ec0b9816893cf039c82647698ed61da481549e598b6159c634464784ea279413d8647193e083468149e58c8e09d413889e5193e08141058c7f179a012c88444cd899a2eea4f2c271031e0bdc323904503ce0b9416489e50b3216840fe85a3077a0f740169067214a42ac17b82c91882018465b8cf70496038c32749e58a7e310413a911319fe424c2f085d708ca173c312857d222a164c4f289f1097e279a4f2ccff13d61584678843d13c927ae3178d291a7e27ac21e846709ae139c4f0511581d6035400b9108a22718b41ee9106a223092c1268c96a1330f7426746b380c2331465e86b3030e426284ec0492211191e3238275213a27fa87dc3cd079243ea887c4bf189d44360cc82bb05ed31d61088c74a1af039486b510b81f6419a884c0670c5a01e406091078b7a167282ac06903324152871c5990b42168c1de864e8c8f191c84ec27120d9191e323817d213a019c871903b220b006482050e382fa3f3486990af85f603ac0d6509d84164272323c2750c8d163e85780630cea1a7405b858f03e51a963b186a4a13b08345f0464b997e3fc465e464793fe0bc4871818f20da0bec05f81ad0c8e0f141e583cf21da34b2323c2fb05de0aa4836826901a6031403182510c8e0df41cb90a3005e419c85280b70ce6192c34d820b178a42fc829c1bd0a5a07ca323c64704162f52323c2fb05de0aa4836826901a6063c82982510106427484590a304162ee45dd80f700c602dc87b8671041610c43238bbb09a61a44266815ca13b020c0c7806304a243e405b86710ce6191c32586a70d0a441461d86b3213a05b4880510581060944881c1bd0ace0882880cc3b182e2f1487ec14d026143e606f80db176943c6102820b177d438e033818f05f603ac0d6807921a6006481d465d8eaa197285fcbd51fe22f4a4ffd05304f642fc87182f10c5a30e4878817d02fe316483680872076422c0698269005e41fc2dc8ca7192e0e5c2d48ca50ace27fa85fc07b00fe020462c8c97032a42fa878c27b187243c417890f904a218b487e8c97031e41b417d80d305de0aa487b843121ea134c6518cab1fe232942b385b9194e16a425f8b8ca1ff159c65250fd811209a4114822d20fe006c01181c118ea08448358bc2a1f732947f88ca2a1f30f1465350f780c202dc8598138a1e303c407b90f0a1eb10c421e84d3195543ce07180b6a1e3419c62c50ef81a20bda876cff11a454276041909d18b602dc33886730c8e192c348868502ba04e424b843109a6331252cca590b062952875c5e30bae063c83682d105ed43a6652852d1a41439e3b28664a1cb3164634852d1fe2319a871c0e3194d43867d18724a1bf348c86d8d3aa0c314242e590610e49437602880a4a1b70f6485d50878b02421a86cc66f0ec6198a86bc085008e029286ac5811565434e31790d1808e01240bd49fd8b0227f2867c3cb079e3482328c6dd016e194433c50cd8c96432e33980b6a19302dc1ab8673218f1d5436b50c580c6019465150c3861210f41ad50c18a5a0d5a85fd03b04d242f6016822ca16f0aa485b82eea177116426950b785f6333a856c3cb079e425e66b8ff119a942462b38309092e0e32843c9fd0b1627fa5fdcff11a4927d61ce88e284f7421c83f81e7216e09ec65b49ef8d0a)) (q (ReplayFast.packedGroup 6 0x46ce1cc8392a363053403a51af87320fa28d6c14d026546ae10082a905d146a607b815aa34f10f462351a5a0ba453c0c591a382ce46864f28c72a2ff159c1c6516f8c7233128b1c25522dd42b633987550dae0c0c018805f22da0d5a361c2a903f519e60ae82e7879e0f046a0415d869e0344061806f02ba0f1c1e08d2d072e0c341bb415d82ba034406785a10a3e062c82e914f0186017c33c82e706b20d5c21e830306120e5c0c68c4685cf42940be86d70db21d543a086730d0e02dc12a8c5b031a30ec07b843d05ce04e233cc05f018603440be905d229e062c85280cf0b42147c0ae86c30b3a168c0c88cc51a7609541f780b709aa19e48af805f06b20d5c21883090992468a361c6ef0de21d5436386d70cf20d5c05b8303061209541cb8cbe82bb1b0c82e818b02ba318c8318c6082bb0344067859d0b46168428f818b20ba453c852817d0186017c844818f1a1e063462180f7087a0d6436986d50ec61d94375869107d60e641c98d0d092e0572844c191031e344a825d06319fd1f1e32e86ee8d871b0c3e3818f19a11f1e36180d1019e18b43e390ad220e339a3e3d05d229e1b0c6598255031642940be80d1019e017c05b86710eca1a9c3e38cd51fe2335c8bb8ce7208f159c1114ce584aa003c0088161070e08923e3c18b20ba453c85286c3196609540be805f016e19cc3aa86d701a2030c67287c706ae0c0c18491628f8f0344067851f0a4645fa361c0d1019e18b4883818b20ba453c852817d00be09ec8cb86c30322318c68c8d13031a1f1c62180b701ee19c48448765092e1a440b046c3a0ba453c13d9197208e1b0c3e3c3cb23411b0e0c8905d04f6453c8cb9047031642940be805f016e19d43a086c30c720ba415487c70422323a823c18b20ba453c852817d00be06446a7904b016e19d43a086c305d2084482351a381a2030c02f8d311fe20e5c692830306ad46861e883cf03222fea849cff11a6142260be9093016e19cc3aa86d71a1a42247f882a91a16467e21e90f693df1d544f750cfa19e34ac1e38d34a33b344c0cd8c42a33719bc05b51998c5a16f28cbd17b049e32e282ec18d20b946568ca825b04ba32828caccb104b234625fdcbfb1a6143ee31c8cb8a0bb417487d8c38a3270384624518f8ace2a6a87dc20f18a541762f185d7024a41748c782e505aa43ea8c8c639199543ee1568191231643ec506518fa0ba0494067820f21d6345a3a7c7670e9e172a8c5c20f1a9946260de821ea1f712cc09285d70bc212dc25f8a0f1416121c22f505d832232ac87d80cf024a43ac650818b18b201fc0be80d10186017c8c48cb10b3a168c82e8c97045a08a40188397194a125c53082851936037c127864ea0bb06446558125031631642eb85e12316298424b84bf194a417452f518b819e04948758ca104aa03448c48cb10b3a168c0c88cab21f6462c64d918d85fe327a8c5c18b18b201fc0be805f01be193a8c4c1911956033c09290eb0c7232828c3c20b041e339288ec0cf018606dc0de911ca30b10c426a84c8a307147c2d051819996453464a517f8b42339a89ed13d18b945f602f8074a2f709541258cd0a2f3034406783c7079634946a791778a7e16828bac5671a6105ce01a803717e205cc60a517380be00ec03a51718b4214fc691516f84ba332a844c0d1019e03240618d0d1fe20e5c6858031060610f484482028f8f033c06487c6a08f0aa406780c9208d45b628f81fca2d70f448255169841e345a849c3c907860f34849507599a20ab461e4fc1802602dc83a86448cef19dc10f86ad8e321ab263dcc7b196602247e0516785f20b8a8b2c2650b4145360e0914ca2c70e5c66b46cf8eaa1b3a8b0c1c10485457e36386dca2bb02141188228a2b705d47f75159a1b202da8abc671016d41de05b907702b5455617f82e2a2a702dc1f78fbb0cdd454613285b4a29f0224898514d811208bc115514b85f20b5284ac1bf2129451e02f80d9228d45260a68c1ea28f023c03a91458cba199a8a1c3f9096a127289ac0ef226941460359050a283098c1795135831640ec010802d13e2021c2f185d720e644d416a506787ea103a609c081043d059e247822102ce304c83389f1010e178c2eb862d031640ec845802121060b3c16a9131048603bc17f913584c20a4406a81fd2253164c88ac62d0b69304e0b38221010e062c81d908b005a3fd20b3c22113e244548948c37010e062c0b3816d226a304a894c221091e44a40ee906793e2178c2eb802d037e419c16a4c0d82a605446065129810e00640c5816aa22b088404381d30316422c81d802d136e3fd63168247048a303e12f822c844344a460782211776188e0338049208108861108c5d042e31c2110d129181e088403380491fe908865dd8221222a188a88bc6d706ad188e110848f0bc6175c31182ff059d08861108623a26e123c15e8c608443188c83988c700e201cc631805f2252303c88b826101de0a442d18221036606b426a84e302ea31ac6378beb07860fbc03e808f227f1bc4847c6c70cd9088661a81850bae17840618191211e31bc62d90a504aa08846338465087a2b5a110c48f05523fc463483c9016e19c433987650eaa1a9c370868504420044006838d097e04e2335c6ad0e3219aa89ecc57227703a411b828a8c47173c2eb862305c6318286ec08501d2) (q (ReplayFast.packedGroup 6 0x18e4901ccb12403082c67351ffa122464268fd09123f6347c8a79190a3fb16d414851fb81be03640708cc119b645746014d1fa1220b948ca91d722d6060c03f805f016e19bc3b186630c72347a8fcc035012547de5f8820717dd347e045807f02ba332c116803103820e5464a83991a3e00e40498c0aa3e30bfc67951d7a122125c8f891d71a1a09b413191cea3e3125c8488d3523e2462c68691f5a0e609ea8f8c15d194a18e468682f323d7082c67982f919ad475e24b918b8c7234d2848d0912316022c7f883d707260e5c6928399060634ec8eb83c101c216742d085a30a3e0fac7de91eca31742448c591d784ca09bc8ea518ba12234ec0ae91d723d633148c581812152344c17b907305924756670820b1955462e2d0851f212234c48f88d1323aa462c8f9c3bf00be0c241ab51f18b42147c1df80e100fe017c12a80b70ce219cc3b287550d221a9c36b8ce523da462e6929177231632aa8f6c05f06ad47ae8488089191d475e8488d311a76031c1ed8d2523da344c6478cc523d6475c85451eb82ba0bcc8488d3106120efc070807f00be47541ab851f0b32168c8f5824b19c247be17c8cfea3d70efc05b866f0ce21d8c3b286eb0d4e47aa8eacd31077e038403f805f0dae1d5433980b7049647528f6d09107b6349418480c7077e038403f805f0302323c6628255016e19bc33886730ec61d943aa86eb0d4e1b5c1ab851f0b32168c8f5c3eb04470e0c1114c8fa262323a88bc05f079a433488b51df81be03645fb511780be445a848d09104de099412480d3018a125c8e78ff107260e5c1cc830323bd47a605b866f0ec6479e37583eaa3bf477c8f2cca723c7082c66d51dfa0f2474e65191d1841633528e7ccd72333082c652509182ba18bc31691cf0b3a4244045839323a20e5a848d1cf0b3a424424b8d0d20e646628e7d09123be125c0c1807f02ba0ef41ed83d71a4234348e78d2d05ee470407082a901ee10f487b824b23a5477e24b815d0c5a477c2ce91e3011647341cb8cb9004a0bcc80685bca3c705746868cbf05e602248988229194a0a141058cd6a3bf031c1eb905d997e44c482e51d3a0e6335a848c15d0c5e18b4848808b07ae0e4c1cb859d23a3009418691d101a94246848825523a6125c0c1807f00be470469680f701c20f0c83b5091892e46a4848808b07ae00941cb51d380d20574317862d212209548e991dea3a347441dd51df892e060c03f805f1a5a03841e180b70cde19cc3b187550dd61b5c8ef859d0b42168c28f91e11a4245dc652820f1a6547861e180e100be0fbc25a8358a3bf01fc24b8d2d01c2060c02f83c3016e19cc3aa86d70ce21d94353806907b634848b6d16d043d47761aa91db886205128b6c05f036e00440de835722da3292848c49723524734848864aa3b3009406a51d7a21a33fa8ead07319c1323e1168cab0382081c64751d381160f5c1c9839701aa0c3407383baa3a303a42de51cf9a1a09c48868cf2a39b0224135822d00620f5c1cb5091892e0574317862d2352022c1eb8393072e0e640188303061a0eec84880e720f203541358cc0a35332fc044913104d64172849c5490b4141e603f80e120f14246124824f01aa08b40748cb2a0bb08b465281c1040e321a0aec18b02ba0384635815d01c2417406880cf0322424c87691a922e247348488d31231e353a848d1cd23520574070909321da063c54d91cf0c7242428e7c0cf01a241740ae80e1212645c46a051cda0ba0574070914f198146a6849815d01c243b4696849702ba03840c88d3aa327353c21e8c54a12717840c885d7031a0d3c232815d01c2464c8498d3b234b10f4544509382ba03440c8834f01c20364061806f1a76300c24b8d2d07260e9c1bb415da0ba062c06880cf02ba424c6338ff122ee4692849c15d031641748a790a502fa0344067805f2352063c0c8919d2126472e05b86710eca1a440af51c9878a43b28e3cc43188e33948bf51c5a0c632da8dec05f000e01d28bac63922e946d68db8cb8a35305740c5905d229e42940be80d1019e017c0c6818f03222d748ce9093016e19c43b28691236a46f47f891a92381470e31c8d30a383313c24b8c46a37f353c24b9048a37b34ac31c8d24a36b062c82e914f214a033c068815d031e46740be805f0322424c05b866f0ec61bac061859d22ee168c6928d23092e0fac8d98d20a33b467412a82571a1645dc68c519da29e32e465e917722c545e61df8d408c931d5432450ada2c64672849c0d1019e42b48b58d2522f2424a856d1771a4a0f0c6914b5d9a16344c7f884971a1919e63258497198905760c5905d229e42940be805f02ba19e45ae8c7318b646d412b80b6a123159c6864b5da12246f40ae834f20ba453c2eb85e1031e06448448cb91a3242b46218465087a34342b3849716b9467665c82571a3142468de867902ba062c82e914f214a05f402f81250332467465c8d1904ae02dc33887650dc242b48488d0ca15b062c82e914f214a19e40be805f237a057468c8cb904ae02dc06880cf0192030c85651bd8cf205740c5905d229e42940be805f22c602dc33887650d221a9c8da819102b646dc8ddc00d043d446e852816101ee446a8dcc0d1017a030c317862d014a02ac00e8053072e0ec28dbd16f199546d633c815d20ba034406780c901864694856d0ad072d) (ReplayFast.packedGroup 6 0x1d8c37583ed19ca330c0ae805f05ce0d541c18431044a134c0de83dd1961330e0ae805f240219e61ee8d4085cf017c1aa918507d104de0c083ed00fe04dc1be8679198647341738cdfa3924122661c37d0c960f04660467982ba0f54269843101160e5c18180311fe20b9402f867922624734116919504be02dc33987550dae474c402c05f06a919e60ae83d5099e1354045839706060e4c1cc837d0c96337c36987630dd60fa46604137900a04dc1e283cb1a5904de402825d03020fb403f815d00be02dc33786730ec61d5437586d70d0a04dc8a78cbf0cf232f486d83d91876134c07b8431089204cc0a88cc299bf057402f92008cf30c248a7805f198247cc1aa8431099213542c183ee826f201412e818107da430433c91e307da060412e807f00be02dc33987550d0a04dc654c15d00be328c86d83d91872134c07b8431089204cc0a88ca8826f097402f80b70ce61d5434282e502ba487406984d30862474486d84490416017c83a8cdf187a054409b521d811205743168229045a008c0e0824723a20f6490dc0e701a9478e12e81812303473c03f805f016e19cc3aa86d702ba0c248c08c9b23c6034c900c4d308620d528f1c089045a070463a518180be02dc33987550dae14b48f991e28cf345348ae8678a2070f645f7c0ef01a919e603f805f016e19bc3b186630cf200e4103808f17e119e633787630cc601fc33c8beea183097403f818100be02dc33987550dae057465f8c97218232f486d83d9220630ea860c52d23e63302402c3ed100a332c044913119624304900510389a603dc156843121ed43066658089226232c41039180900b05741ee84cf09aa43048a7826f22ee167465e92150b46201436987630dd60fbc66050c182ba0f7486091032433325c1058cb2a42b48346909213877e348a906c3c7078234b28ebc24f04b2326a881c62d04d6441a402c15d07ba134c218805f100a46a2860c3dd09a610c40c0807f0bbe175c13285a10a9201b486d80ef01aa022465f8c97198230ec12c83bf212303dc825c2ad21ed0fb684883ed2182475c9068d132206412a906d20d00fe0604909921519c1485e31685a90b72162c55c5215842e3532909cff11a9e34941e7825700be02dc33787630ce61d5436b869b242601ac33887650d4e1bac1308d3b242a47b428f81fd036e162c112521584ae022c1818011072a08941cc858107d5484e6a782571a4a0f3c0ae805f0bbe175c655854d037a14b40f987ff06b20aa415684310292313a8ebc3ed2182331404591311956475c045825f191d43061f690c1241b038469d51f59956353c2ef85d71a4a47be2a691d98a5a2aca8aec25f22b9430684883ed1a62430468991d9209732ac825827aa3b30fb4881d1d702ba098c8f782f2a18342441f68d4f079601fc02f818104ba02dc33887650d221a9c860914f198a159c112800d02b5430684883ed1a9e0f2c03f818100be097405b86710eca1a9c65590c122063312860c3ed195642446a783cb00fe060402f825d016e43048ebc20b19c1430633787630cc60fb403f825f22ba301433cc035011d0fb684891d707da43048ec867901c247d4687467987da42448eb90c123b2346412b916b030601fc02f80b70cde19cc3b187550dd61b5c906827b16ba19e4687520da12245ac03f818307da475c86091d91a32095c02f80b70ce61d5436b866f0ec61bac130920d242147fe045805f235e15fc8ff51af8116017c8d752119a1e48168318cf6a3ff0fbc1f584b507320d541818394a35f47b41ac8303096a445e8d78394a183475c84891ff240a430406f80e11a1e098c66d50c1a122475c8ff92051a32022c0698397060609247f8916b030601fc02f80b70ce61d5436b90c104c6474c88b852d13fd43068488d1900be2d748608ca0a40b022c0698397060609247f8916b030601fc02f9205016e0384907c6391a81481631c86730eaa1b5c8b5805f1a5612fc1aa51ffa3fe4814903c0df01c2343c8398cdaa40b0fb484891ff1a32095c8eb8ff122d6060c03f805f016e19bc33987630eaa1bac903920523a527fe4ff8c9ea40b1a6c36b86792409481e848916b00fe060c1f691ff1a32095c02f80b70ce61d5434d86d70cde1d8c37591d71fe2481c906cff102ba19e4905cd0b05e6482617c8cf0a40f481469150cd99424334179520584ae057402f8ca71a1e06f429682f7055207ca8ffd09123ae0fb48ecc18300fe18e48ec51fb861a03a41dd51d9a3b203846a051d984aa45ac02f80b70cde19cc3b187550dd61b5c7f88d2b22d619e46a04d1fa3b20e5a33cc05f011612fc25b835507d20c0c1cc839487db424468f83ed229e47d465c43ed9a3e19e41f6826904be47de650820b19a10fb633c90911a3e34648eb815d23f60fb48ca825104b60bcc64d90cd85f2327a1f6c08b045a00c41ca83990382175c7f885df0a9a45ac0c1807f00be18b405b866f0ec6198c37591f923ee45742dc84b720f22ad41f68ca70a5a348a83cc58321a934661788d188cf3347c8eb8ff1212245ac0c1807f00be332c64b8cb904b619e48fd90cd23fd19e68488ccb192e096c33c91d70116034c1c9839707320c0c83c51ff8d0a057417b82a90d6630ec8868cb69a3f475c0458d1f01a609241c9839707320c0c8ff914f0cf241e683c8cc0a3ff347c8ff825f2122)))) (q (q (ReplayFast.packedGroup 6 0x43561f6808d212643548f1c62d220f09c488350d5815e47da849c15d09a602c413283650b413ef604680af21aa3ef484991d104f6343a8e8c62d23c5424e7de90d5015e424c68c85d7069e177c2a6862d194e46062dc852d1a71424e7de834f011a02bc84982711a1d424e2ef85d721253ef686a83ed02ba023426784d509a610c4057805f07823ef48238d1904f633442d483ef0dde1d5436b921706b1411e13791809f7b43541f6815d011a133c26a84d3086202bc02f91ab1a32175c1a785df0a9a411c7de51ab80be460413891f6a1ab02bc86a91ab2421471616482f6a35743540ae83ed011a133c0da80af235641cc68651ab80be02341f6815d09a610c426784d521aa0f0418483550da61d8c37583e9070620248c2c0ef100946061e0859d0b42168c67bc51f19ed435605790d5223341cc68750ed81160e5a86ac0af069e02340588d1921aa14b48398ca0a1ab017c04683ed02ba134c21884cf09aa02bc1a780b11a32175c2ef854d1f7b0f3c86a8cf786b23ef41f7408d815e0fb41ec83dd011a342c67b8cd504f643361058ca299ef057406980af07da0f64905808d815e0fb41ee808d1a1e33dc66d827b20c7082c6534cf782ba034c057808d1a1e0bcc17c8cf6811b02bc1f683dd1a320f54316808d20c616e4866827b1a1a334486fc567223143361f683dd0c5a418c86f4cc38ce61d5436b866f0ec61bac02f830923e60d542968431193613242d48cc2a0c702bc1f683d5219a43b4686906319e543b605783ed07ba346404683d90c5a159c8768ab30b0616d455c50ed8bbe175c2a150cd815e0fb404683d501a605748668d0d05e60be467950cd87da0f742eb83d90bbe15340578d1901a605742b38ab30a5a4332046c3ed07ba02bc04690ed229e09ec65c50ed87da0f74316808d21bf16e40578d1907b2177c2eb854d1a72411e2969217193534e686a8ab49a5f460412dc25104b6326a111c20b192d0236057808d229e471465c408d815e0fb41ee8d1907aa0f6406980c702ba177c2eb854d04460234697915d20e632e2697c0af20e62ff2046c62f0c5a02341ce83b7026d088e65f90e91a1a08a486a82f3050a2ad209bca770b1629d206bc03506120e7404886670cca1d543b286d70dda0b9a057c3ed02ba04dc06b80df01b2038466d86c1180602140578223100a43b411182e50966178c2eb8d231a5a437c90e8ca700da0b54156916d142a159c6a0422387b2348a057c3ed026e03640708c03010a037c66d86c101ae0574037834f015e133c402822307260e9c2718374900b01ac13080d4815f0fb41ea80ae84470d3c0588d2d1a82159c11146c198064574660458d9996457460540b18bbe175c8c240af826e038406c80df016202bc0c083ed00be033406983dd0cf234b466d8c03061245746608567044616343b286d50d820d5c28f91aa8b1b1a9c8234223869e177c2eb91ef194d04de1f6815d04460df41ea84cf026e163440281b521da337e31683c523c64122402c08b07da0f541cb8ff102ba0094651880522da4742402c37d19bd163609b83ed02ba088c1ea84cf0c5a0f3c1e08d410b1a09bc0da91068b1b022c1ea8397004a05748b691e4836b022c1cb830d004a0e4c316826101aa03a40da41378446022c1f683d5072e0574267839307320c0c2698431026e095403f818100be02dc33787630dd619cc3aa86d7100a13541f490ec844704dc0c083ed00fe057402f8223077a134c218920d1a72348403690db0892311c69780f702a204cc34387410d5616348bb8d35078a34b28bbc26f22ed163662383bd04aa0b940ae85e30bae329416a81bd055a08943e6858d041634d48b68cd69a730fb4111920d077e0e140ae83bd09a612cc0ae8d230892231c90e81511a7145b62ef85d704ca16848818548844704dc12a818107da01fc0ae805f016e19c433987650eaa1a9c342822322da411c69090db07b2311c26980f70862112409981511a5d45b6111813704aa01fc0c0805f016e19cc3aa86850cde1d8c37583ed02ba44c426984311a964804654916d2122348486d8c46a403057426784d504de487c8894d4b82ba44c4269843100be34ac900844901ee04cc0a88d4aa43f09848b8859d0b460fba8b6c3ed026e095403f818100be02dc33987550d0a19c43b286a7195206f4112838322d9487686f8c48a40334ac86d8c54a123060403f9090a2db017c05b866f0ec61bac8b691c9841e34fa8b6c15d2262133c26a83e8a2630f641ee8d2a844704dc12a807f0302017c05b86730eaa1b5c338876507da057411184d308620d54348807f001e056a111c13704aa01fc0c0805f016e19c43b286a70446411c898806b0ce61d5436b80d322d944c6111857d069e04dc12a807f0302017c05b86710eca1a9c2ef85d70a9a411c65290e90416335c67982ff14cd411e12a807f208d088e1f6862d239244c41118d3507ba478e1379106a263472489891ce8e771cec3b3876d0c75472609b825500fe060402f80b70cde1d8c37583ed02ba472413082231a6a0f742ce84cf0b4634b4661c4d507dd088e09b825500fe060402f80b70ce61d5436b86710eca1a9c348866f0ec61bac1f68ce51986088c17351c9869e0fb42ef85d7226234d41ee918584ca424a898c13704aa01fc0c0805f016e19cc3aa86d70ce21d9435386910cde) (ReplayFast.packedGroup 6 0x33141ec8cbc996f32dc057808d00fe057402f9093030205fc68b8d1918860f54686830923121b8c3aa86d71f79424e057914f196e42b484950b7a37605827decfbd19d5424e03f805f209b02dc33887650d2202340af4fbd84c201ac15e910f040200b428f814b08620d6265bc0af229e023403f805f07ba0f6c68b8cb71a1632f46a5c2552395345e0c081831a2532de03f805f1a9602dc68b8cb704aa33aa65bc0af229e345c65b4d4b9a2e0f5c1ee80af04c219bc1f687630a3e1bac2cc85a307de33fc67584b91f79345e1eb80c1015e09848a7806b00fe017c6a580b705fe0a442c981fd037e413412a8d17042a3202826ccc9042a31da6a5c0af04c2057433783ed0ec6147c37585990b460fbc26a82ff03650fb633987550dae19c43b2869123e647b41f68d0c815f41cc05791c9194d34469078d3a85cf149c69f40af815e0b9c1de83c1078a0efc849904885cf0b9c65080af011a01fc0ae805f1a96134c2679093086213548ca8d191a22177c2eb834f191e14b42a686d317121d8c2c090b69a97023403f83d907ba0f546858d191a1a14b418491f323121b545ffc7650dc10b9e057808d02ba0b9c1de83c1078a0efc826904885cf0604057808d00fe057402f82e709a610c48269195016e19c433987650eaa1a4435386e10dae1a146478bff1a9632a40368ff121b642448e390c101de4356044825f01a92ffe0ae84d308620234826807f0302017c05b86730eaa1b5c64786710eca1b8435386910cde1d8c37584cf09aa328c69583e907322ffc6908c8581160e4a5ffc08d00fe32141ce917f17fe457465e4c8f80be323a826c0b104ca01b436ec7f522050b9e0c080af011a01fc02f83d907ba0f548ca80b70cde19c433987630eca1d5437586e10dae1b746518ca519620c2488b82e68dbb01fc0c0805f016e19c43b286e10d4e1a442eb83dd0bbe0f642a683d5019a023436e8d21209a32141c446dd80fe060402f80b70ce61d5436b86710eca1a44046815d02c22a64078800f01ee14b41aa91db18a902be36e8c93015e45a46504c9387860efc5fd40af815e324c8ca807f0302017c86a4c938302023403f815d00be02c4132859d0b4201b47f885a3233a324c6558c9704aa02dc33783650ec62a2437584b907dd324e0c0807f04b2302602f80b70cde1d8c37583eb041e081c6998d0319260e7460482ff22754676044822923170a1c06a4ce581de06ba057c6dd011a01fc02f83bd19ca344c68581831fe20f6c68691951a3202dc33887650d221b840579189a2fe0e2465c839d22ba2ff2672c3bd0dba023403f805f030233948ca90d5a1aa02da8a9ccab223718e465850d58ce21d943488181011a01fc0af4ce583020ef403f83d707b634846518259016e19bc33887630eca198c34886a70dc241341c4800719ca32f48ae809317fd413612c807f073a2ffc8ae9189197932160c0807f19ca32f4103914d19091b76046807f00be177c2eb834f07821b7405891950a9a41346898ca11a32060c29680b7171219bc33985810ec61d5437586d707de12e4647504d869e1b7405891950782023403f815902ba017c0c080b70ce219cc3b287550d221b5c647843101de41340458397004a00bc06a825f028a446a826c6730eaa1b5c33887650dc20d3c1e0808d00fe41348f690d521d214b41c49117a2fe0e7464b915d17e1435633987550dae0f0482691ed213f32c4847c5271aa54136184918b1a61323e1a7835506b20c0c18490ed21d234d236ec3c1069e023403f805f0bbe175c36e8d131942060c6478d19232a153429680b7171219bc33985810ec61d5437586d707de12e41ac4c8f8782023403f805f07ae34341848c8f23e6149c68b4c8f8daa1b5c3b287550dc219cc1c480b7073a094c61bcbfd22ba32e236ec3c1069e01fc0ae805f03021b748ca83df016e19bc3b186eb211e10c461b80cd018e0514826802f09aa445a61bc07f0302017c05b86710eca1a4406980c7011a056488d8c8f229a10f461b82071871423e33987550dae19c43b2869103020f04046807f00be02bc1aa46dd8302034c06680c7078201fc0ae805f0dba10c484780b704aa09646558c97087a08b461c802d0289423e36e843101a60f040ae866f0ce219cc3b187650eaa1bac34886d707da47b428f85990b460fbc62984d5209b030406685e30bae05240d982ff05991b761eb8181078201fc02f8fbd016e095412c91a9192e0c248ae835517e21b741ce908f23f13ef602f86710ce61d943aa86910dae0fb41aa4c5398a6149c655843d1871314e6a6843d18a50fb60c0808d00fe02be0078160811b02bc90383ed011a3ef486a826d222609ea7ded09f015e4462046d09f23ca41cc046857d1f7a02bc685920b1fe24132046d09f011a02bc68c911923c643560578d0f213f3ef404680af213e435468c83c522a609ec66882512401454e84f826120e602bc0468fbd213e435468c83c5233a480286ac15d0c5a09bc8bb859d1a160bcc90485bca13f3ef41f6815d011a133c26a84d3086202bc86a8d19078a482c839825b23a6436c84f915302fe082c61c51538b520f1403f805f22a542de37583eea13f01fc0ac909f187a03dc85b90f6a4174654900cfbd07da057404684d3086202bc03f805f1a23342c86d84491886344407b817f02a247be05b90b30265)) (q (ReplayFast.packedGroup 6 0xb248e88c492352463c07b817f233d32de0da80af011a2a6c31685b9196e3502359c6b3229e06d466046dd836a1b7403f805f049a02bc359914f232e4132654d0ff196127fe105824c8dbb060468746b3849a06d4831424d836a02bc66d41b5815e02340ae85e30bae06d41de83c1078a0efc649904919be478c84b86b31fe2436c686824d19491ace1e090cc849b0b546238223855a28320dac0af044606d413d824d04b7082c4ff41b5815e18b411185b9011a0934661822304b6453c856807f00be02340da80af0c5a16e41268d23030202dc33887650d4e1a44667425b8dba0934057862d044616e40da808d02ba1acc12d818102fe33dc68b425b849a096c111919500fe017c05b86730eaa1a1412681b519e218e41058ca9195533c6111908d04991b7612680af0c5a088c2dc81b5011a1b748a790ad1a4606046784d239a32342c65c85a91fe2348a678c07f00be02dc33887650d4e1a448a780af0c5a088c2dc81b5011a33c41ec91690c72333e6678cca99e334ac661c5a915391b76126825b011a06d411180af0c5a16e435983d90416454a359c5df0bae34ac2a686dc849b02bc31682230b7202346614223836a02bc0ae822304e20bdc12691d1057233c2126c0af049a1acc8f1424d99aa0f6c8f14223836a02bc046807f00be0934111914f23a2465c1ee83db1a2e32f405b86710eca1a4435390b6844706d4126815d0d66088c0c0817f1a2e342c67bd0bb1885088e0da824d04b602bc31685bd0445218e297874f0e65088e03f805f036a093412780b70ce21d943538691199e06d412686b30b3a09ac11146b387b64332126c0af19aa0f6c8bb9187193506d6057808d0bbe175c316834f049a16e40da827b05e2153436e869b193614b42c08b88836b02bc316824d0b7206d4046815d00be330c35981811a2e346426984cf0b521b7421884d519ed1ace12686b3229e42b404680af0c5a16e466181b500fe017c05b866f0ce21d8c3b286eb0dc234bc68c8cb90b52445c43183eb23663432697c24d0d66453c856807f00be02dc33887650d4e1a4433787630dd60234057862d0b72330c0da815d199e332c2d483ef0c7213542678cc48d6702bc316824d0b7206d41a7808d00fe017c2ef85d7232a153435980b70302346436e8cd08d670d3c2eb85df0a9a18b42dc815d0ce61d5436b8c8f0862134c359908d0dbb16a434d46b399a20fb6673863919c109360da80af0c5a441c05781b523a2057412681811a2e134c267843109aa46aa126c0af00fe017c126917b016e19c43b286910d4e333a12dc20b19410936057825b07da475c1268ca087db096c0da807f00be02dc11191cd04d6460c1f6425b815e334465991cd04d61b720dac0af011a18b412d914f036a09ec2dc8cc30d66060468b8d1919720f542d48d239a1a159c5c646b3811a02bc12d914f036a09ec856807f00be02dc33886730eca1d5434886a70dae1acc667c08d00fe42da661cce7153632de2c08a9c8d6718b42dc8cb91966332c2d48b8d0c72162c66291f307aa32fa0dac25b01a605741ee81b51a2e471485441b587ae0f7412d914f01a60d3c057808d02ba017c2eb85e1036a0bdc15482b9059211943598cb7049631ec5444cb7815e01fc02f80b70ce61d5436b8685218231ec67f9171234d31ee670843d18791ace1a78cc5197e30ec18486b3087a1a2c8af8354836b0f5c06980af00fe017c3168c7b22f606d263dc3d704b6453c06980af00fe017c3168cb91966093c0da425b869e02bc04685df0bae18b465b85b90a9a096c0c081831a321a6c2d48c9b19c2348c29683d51712159c8e7469b971a162c5c5425b815e32dc12d80d300fe057402f80b718f619cc3aa869b19860bdc17882a920a627fa661c0af196e096c03f805f016e0d3c2eb85df0a9a18b42dc808d199e34bc1058cab19620f5466190e91a7134be1a785d70bbe153464d8ce70a5a2a62667c0af199e082c88d8ca0999f334431c8ce684b7465412d82f098f702bc06980c7196e48641168031069e01fc02f80b70cde1d8c3758c7b199e0f7c697908c999f0e541cc83eb0b52480a65bc0af07ba32dc0c191d4996f0f7405791d5015e446410e8cb72222094c64d4cb782ba034c65b82f307ae02bc03f805f016e19cc3aa86d7199e45c48f58ca4a2e301fc02f910d816e19cc3aa86d723e6147c8714ccf81a6017c66b830906aa333c21e910d1879446606980c7015e01fc90c822d038244648b8824d18e945c606980af18f5446606983d700be02dc33987550dae348c871851f041647cc6524d2381a631ee64d820718f532de1eb80d3015e47dc36ec0af00fe017c31691d7036b02dc1f6851f0b7a1662057c15d015e01ac8a78261196e0ef46a581b522e245ac046815d22d21b7469141b59a960ef41e383cd1a7634b40da84ce9a970ef41e083c5077e324c82484cf22ee06d46904cb7996e352c0c09118a3530f6c6914d4b996e02bc9028d4aa31f0f7469d4d4b996e02bc8a7808d00be01fc6878d4b1981462626984cf22ff121c23051699a4a33146a78ff1231e34c2823c15d00be134c267843109aa411a418c39d106132de0578261196e01ac046815d01de1fd406a4cb7a0e632da678c3db19e1445e184917ea1830d5400783090272311a849c4b9151132de65b90930302345c1ec8d0a9f7b) (q (ReplayFast.packedGroup 6 0x3fc43258ca3188a308c04082ad029a42c2825c3bd011a059c02f8beb010202dc33987550d0a32dc2b38ca5188e313c6124cb780be31546198c4f19612fae1de80d3018e017c037905d192e30ec04182ad016e42cc88049e581c20ef4046816700be319c6398ff113ca31a48a6915d0106315c5f580b700720e7486c80928b1f034c06680c700ea02340b3815d196e27c40b5802d01f608b48b182e703fa147c2c783d51a5e411e07083bd01a6031c02f824d20ba352e6238c251a73020401b814d209d163e2f185d700ea32dc4f882e7019a031c0ae816b005a0d3c069910f059e08b48b1802f01c20ef4046805f0dba0f7c1ca8399236a020405b866f0ec61bac1f585a31f850b9e06980c702ba05ac016822d01f603c44f8808d02ce0b9c1ea858f1a5f061462a8c471953159c61d458fa2c603841de808d02ce017c2c78d23010202dc33987550d0a32a402f852d18aa30cc627c2ad21f9163e07083bd01a6031c02f824d1a6a329482e8c470b1e3092173c9f10bae0d3c06980c702ba05ac016822d22c603ec078802f01c20ef4046805f0bc21b741ef8465072a0e6461582e7236a020405b866f0ec61bac84983e89817422c6054c2b811a1b748b1805f1a9e33146558c4f1856163e04081bd055a05342c742e7a2c60384046816700be0b9c6918081016e19bc33987630eaa1bac36b83e923fe12d462a904b1961348e665852d192d0b9e8b180e100be464404082e6996f02340b38c73196e453c6914cb7811a31cc0b38c59196e348e4f28cf787aa1aca65bc08d181345341038c5697df31cc359c63918dd0b9e05b866f0ce61d8c3aa86eb0dae46ba03ac08d02ba09941c382e718c6021c0b5802117de02348918c63010e05740b580fb184205344f5805f077a0f5c1ee83db1a1a344c685830900e90b9e132808d02ba1acc60486b305ce02346678cb704ca1acc2ce82e702ba02c4036900d14c1333e317862d010e02140458beb076e20c46344cb782ba4612359c2e7011a175c2f083dd07b632dc3598c6b231e27c43608c48996f02341ee86dd07b60ef406680c7070e09940ae805f19e2319c040825513e205ac05b8c4501e203ec3398c230eaa053434281311a460ab465146b3811a0f741ed83d705ce175c2f086b318d234c44f88c470d8311948d246b38d82453c04683dd0dba0ef406680c7070e09940ae805f0d6627c40b5802d01e203ec0fe851f23e6093436c82550e82331461d8c170d0e314e21e91ac8d671b048a7808d07ba1b741de80c1018e0e1c132827518b60954359824d07320e6c1ce851f18ca2fac2cc805301520a14638821522791b0604683dd0dba0f5c1de80c7070e09940ae86c1194a41746348d3104b2020466746c1811a0f7436e83bd018e09940ae86c113e205ac016822d18a60954649c259192d314e1848083070e017c12680b70ce61d5436b8c5306a91b0604683dd0dba0ef41c38c5904b209342938c7085cf0e1c132808d02ba0b9c631808702d600845f7808d2246318c043815d02d603ec610814d13d6059c02f83bd07ae0f741ed8d0d1a2633dc68542e7870e0994046815d05ce1b04604cc6b1807021c0b5802117dd1b061c382e7011a057460186c122ee319c04391848d8302343608087226d1b061c382e701623fc40368c0304ca16742d186c104aa0204046815d00be45b436e8c93016e19bc3b186eb196e30246524cb78b460e1c046816707060faa601c265070e0b9c2ce85a30b42147c36082550102023402f834f078202c482386dd016e32dc33786730ec61d5437586d723c20fac6378d310732021c1c94387811a057406c80e11806422c63542e7811a0f7436e83db07ae0ef406680c70d820954040826502ba017c05b86730eaa1a141738d23070e31ac8c789f102d6312407880fb185310f48d68c289a4702340ae805f18ce27c40b58c45005a03c407d8c23029a04c4154910e870f02340ae805f196e31a469889f102d6311c07880fb087a46b461242e78d82020412a808d07ba1b741de805f016e19c43b2864507b60f5c0638265070e348c65382e71a590e1e040808d02ce057402f8c67194634840b581bd070e03c407d8013006e308a691c08d07ba1b741eb83bd018e057465b8c691a623294667c9f102d6311c07882ad233d1b06132808d02ba1b04667914f1982316c6a58087230a023462d89f11876021c0ae816b01f6305c0a6803702ce017c1eb83dd07b641746628cf119ef0e1c03ac43d00ea0d5483d8658998702340ae8c631972021c6614ccf8d820994046815d199e02c42ce806d069e3fc42d1919d0c96330462d8c9701060efc043825922061b746044ccf8d82099404680c707ae0f741ed8ccf19e2417436e825905cd1b0606c80e10d810b9e04183bd04ca023402f80b70ce61d5436b8cb718d6463c17389f121863122678c08d02ba319c6618cbc999f02340ae8c59192e330e85e816a996f02340b383830d651b760c28189189e27c463746b38106017c12680b70a3e19bc2cc87630b46479a12dccbf229a321a126c05f010619448f941b5994234642ef85d70a9a342c2968b88815f420436a408d815e023403988be815f32dc05781b5049a0ef466d91d120c50936057824d0dba1acc13d825a93ff3fc42a646b38dba09340da80af02ba09c417b86b3049627fc154807f194e) (ReplayFast.packedGroup 6 0x2340ae805f18ba30d48528c7301be0f3c05b86730eaa1b5c11a90ed06060d54218843d09a631ba155c08d02ba017c4f88c5d214a31cc06f83cf016e19cc3aa86d7046a43b4017830323b908d60468cf718e505ce1eb91d0826b01d406b8ff106fa04d48669096826b01d406b813501160574126816b005e0e5c17383d51a2104d6046815d07ae43b4017903b2259035e0468167026a05cc8a789e513e234bc09a8173229e2794043815d02d603ec03a89eb13e2458c06b805f046a311c6128cbf006e053404082ab016e0ef466f8d2c8557017c63f4235826a05cc8a789e5010e05740b580fb00ea27ac4f8916300be020c1558235016d0aae0468167229e302402f866f0ec6196415785670556305a157c66f0ec6196402f82ab186505ce06b813500ea02340ae862f0c5a093404389f102d603ec0b981850dba30f462a8c45188e0f64269908b089216e462483b717d231342d4839d181a238a0b9c07501ae05cc8cc909682e704d48ca8075049a0abc0b98235879645e20b9d0450106021c0ae816b01f603c44f589f100be02dc33786730ec61d5433186850b1e082c0b9808f17e208d463a458f80be30f460d8c4f19350abe3598bee81af04d403a808d02ce163c8a789e513e227ac69789e5010e05740b580fb13e2458c1a790cf00be300c06b8d4b197d035e0ae89f1069e175c2f0918922c6017c04180b70cde1d8c32c808d02ce27c4043815d02d603ec33c82af01ae159c6054c0393ca021c0ae816b01f603c44f8834f219e02340b3805f1806020c05b86730eaa1a146048c150ace464c8d68c32982b017c60b8c53198930266548c549807017c65f8c47184a34c4040814d087a47ba429ccd71966159c673458f869e04d403a808d180627c42c786dd17d60b9c33c458f80ea04d48ca8c03010e05740b580fb01e200b42eb89f113d60d3c2f08c09231204d48ca80751806021c4f889eb02ba05ac01680f101f630241a790cf00be214c05b86730eaa1a142c7813500ea465460189f1010e05740b580f113d60d3c867820b1829214e2f085d7069e11942ef854d010634d46238d3121d210f44294c1599ae41d461e8c7b010643da604c0d3045a412a601c34f0bae177c2a6808d0c5a31cc8c08c58826b01d409a91d100ea2fec64d8217195d2fee03a918697d702340ae85d70bc2462436e49eb82ba422c8ef458f9872305487a91ac849b0234896413580ea02340ae805f018e033406983bd07ba0f6c1c386dd026a27c40b5802d01e203ec116869d049a33546908c451846020c0a680b70ce61d54342820b02621b0c651424d80ea034c063815d026a05ac016822d0d3a03ec4f8808d07ba1b74066824d03fa147c2c7469da2f6465c659458fa08e34fc10b8cda855f0e1c02f8c1718760aae01b91b0849b01d48f291cf06120ef403a91d7011a0f7436e838700be034c063815d026a05ac016822d13e203c407d8beb010202dc33987550dae411c1aa851f21c631ea09ac08d07ba1b741c383db077a034c02f8c5d18d231ac633824f0106443203ac08d02ce057402f8075026a318c8918d19010e05ac4f5802f01f630840a6824d0102095c2b38d0d072e0ef41ea83871a26061c827424d826a330c12f8cb8826b01d40ae862f0c5a163c09a914f04c2300c4f2808b07260e5c8fd8804826b163c046815d049a04d40458ff1072e319c017816a826b093403a91950b1e02340b3815d00be0aac04389f102d6300c07880fb04be0abc269843117de2fec2b38ca5188e30940de82ad029a04d434387410d3a07cc2928d3297f727c465f8c3b030a1aca5f7ccb1041e354a157c25f011a1b7415786b313df18e45fd46b3810e05740b580fb01e227c4046816700be020c1e58567192e305c61d814d055a04c434387410cea02dc06c864ba1162fca157c08d0dba021c0ae816b01f603c44f8805f1996353c65b808122d61a1c3a0867513de02da155c08d02ba319c63989e500da022412f91030d65093603a91950b1e02340ae805f049a134c218864b06fa022c1c98397073200c40178303061a40ec6328c7318b2439401d83cf06b61b4c36a86db0ec61d9438c86cb0c8a1a7c1948327181e02340b384ed00be429462d81bd20a6004c1078207055e0aac1fb90608c97163c0ae824d09a6133c1a780750bae178432589f122fd192e0468c5918122792126c0750b1e02340ae824d01160e5c017903b17dd093603a834f232a163c046816702ba433c126864b1806097c8db808122ea021c0ae816b01e227c404686dd18aa464c65882ad21ee27be06c8c0a849b01d41a790cf011a1b748ca858f02ce057402f80e1049a021c4f8816b180603c407d825f236e30ac04080b70ce61d5436b8685191e32dc21e90a6849b03841a790cf011a31cc62c8c690a5a09324f2c08d2345192e0468c6a8b1f163c325867981a6031c046816702ba19e41ea8c6b1a5a05ac2b3802d045a3302325c0751a22163e1de80d3019a031c03a808d02ba017c070858f19e21b74826914f22c627944f8816b005a03c407d81fd20c60df47f8864b188a308c040814d016e443c33982a913dd418e1b183dea09b02342c78cf10dba01d48ca904c99e3034c06680c7011a059c0ae913122060f5467885671a41413607083bd01a6031c0ae805f13ca27c40b5802d01e203ec116904b06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x436c2b3854d23b2342a059c0b518c6061436e80b3186902d60c0817f1a2e310c059d0db016502368528075016a037c126815d02ce01b40468bcf19d603b417f827b035902362f185d705aa02341118ca5188e34d403181bd01ee0ab450a86390b1634c40f983d909a61a7c21882ab8e321a2409c42238bc6175c16a808d069e0abc15582ad1812088c620438785ce45a4530863905fe341a173c49723820ab465542af8f96283450a84971812159c07b8cb11a9e44c40de84d3086204e434387410d56087a0b3c15d01be175c2ef854d02ce34346508d0b1a3214b42b38ab282cf175c06f85df0a9a178c05a82d502ce32946238d3521d208861568a1282cf057406f85e30bae02d416a81670bae177c2a68221055732c42b38c9f04470bfc5344221855a311462a8c0923b1059e2eb85df0a9a285450985671962423c695415d81be09342f185d7016a0b540468cb9197e325c61d8ccb055a0f2c0ae916f07b2134c218909100ea2f14317862d198203745f9816702e70db41d84167808e021407680a702ea44ba0aec5df0bae32f42a68d231425037e2f185d7016a0b5403a862f0c5a09940ae822118c631a45dd8c59186a31ac03380ed055a059c1ed80d5010a037c667416798b230d415685d70bc202cc6338465044631ba0aec265016a059c036834f07b616840ae836509a5057613285e30bae0b54317862d02ba03b406a8085076e05cc6868b5d1a1e20c45fe41738f9a1fd440487e923820e0c1568ca482cf09942f185d705aa178405880b308ca05740b38d0d1942342c6898c43087a125c51f8ceb03e22d6c2c98fc282cf17842eb80b308ca05cc8e08167194a348469882ad044710f4505417394c2283454482ff117e04bc62041678bc2175c232862f0c5a470424b8cab1a4a0ab450a8a0b070610e45038d4506e20ec20aec5e30bae0b5403a8bc317722f3c266822281bf0edc1c187d2816b02d406f815d00d205cc0b38fda82e701a42f185d702e509ee8698078846b08d42b3863923e908d62eb85df0a9a34ac6a78497046909368d08220846b18e484f8a9882bb01d42ef85d717862f545f185671536133486d854d23b22f4a06fc06904ca03bc06f80b10b42035486d815d06ca057a0aec075099a1fd206fc0ef00d201d42f185d70bc20f741ed80df1776057c22d815d02e70bfc16691050285037e1ed83dd01de01d42eb85e102e6037c5ee815f08b6057417f8cfe82e703bc03a85d70bc22f540af845b23e2057624381b281bf0ef405a8069011a429424b80df0eca1b5434c871502ba057c21884c509aa3f440b3d0d32081057e03491050289057624b83db218a0ef4034807517862f4c0de830902ba13142188149055207cc2938be082bb12e41aa40df8d22125c0af40b580d202348528075178a32fc64b8063016a332c1e5815d01be059c65f415d80ea2f1465f8ccb0796325c0318069011a057406fc0b701be33020b3cccb0796325c03186730eaa1b5c8da90db09a632f421883091a460d6a0aecccb0796325c03186730eaa1b5c87d8fbd0612348c1ab40b580ea2f14076806904ca02d405885a101aa009c1b28144816b32fc66083bf192e018c03a8bc5011a42941ee83db016a02dc06fc0dd17e6035e023906a816b32fc65e830918b6331424b83bf00ea2f1485286710eca1b841c4839b073a32ec5f9804d20d50236046825504a63282046cc93197101d603a9073011a02d406f8074811b01d40ae8167046a422c83f8647016a01d411a827b02ba059c043826d00d641c417982f7034a03541ee82c9011a30f40c38ce0816b01d40ae80b50116035c4f8816b005e0e5c06990ea81670f74058408d80ea0234059823501bf05cc13d40b3811a022c0ae80d702d600bc1cb80d301bd02361c38075016a057413682f70592453c126808d221608d4845907f0556191c0598c1b17ee00dc0a69146855730f41258c3a811b01d40468c5b049644e2126c075016a057413682f300d6017c0b3808720e205ac88580f1034a03541de824d016e0204041905c849b01d40ae826d05ee0ae4154805f0ce61d54342824d229204c2126c07502ba09b417b82b9011a448211ad07300e9059e03a80b502ba09b417b82b9011a318205ac08d02ce02d403a80d701be09a4138885305e248642b3919881bf27c4875807481af093405ac075011a05742f185d704c60bcc17b82f9223e0b4203ac08d02ba017c03a80b518c63344891808713e205ac4f5802d005e03c407d80d71a1a3fc41cb83951a16034c1de83d707aa0e64661822d215a34646898081030e0b9c05b40d7811a02d48918c63010e05740b580fb184205340788021005a01d44f5816701062fec650914f19721a742b38d1904de037c06b81871a2604d61ee91d081af017c06b80b681bf0ef41e391771a15035e02f86730eaa1a143618130816b01d4046815d00be035c0458ff1026a01ac8a7869d02e6037c05680b50dba0f5426990ed07262fac2188303073227c462e8c6718e60d5463586d31f760aba06fcff101160df4046815d01be4124633816b005e0e5c1ea89ee81bf022c0ae805f0556037c0b589eb005e03c407d8397072a0ef41ea839907da08d417380b7010201f432542e780be19bc33987630eaa1bac34282af189230a469d42af8b520faa11ac05f1996315469c8c3281bf) (ReplayFast.packedGroup 6 0x1d45e640d781de0bfc03c8a6100ea18bc3168bc317aa2ee41568383076e2862046c1d71f5d00fe06b803f011a01d45e780eb229e3434035862f0c5a44cc03c8241008e434c0268bfd046a3422046c075179e03ac8a7806b0c5a023206bc13501d600fc8a780d700d618b489980790482434c492413581ae00fc8a782ab036a298403a8135099906d601f830104e6006c0da42ab80ea2f245ea862d17c616e415541b5a29e06d4073808500ea01ac316826f04e606fc12080a5135e067c7eb84cc84e701d405a8bd304de01ac2eb85e103f60af48898bb9099a1b045ee41b580ea06d45ea423587720e7c49440d7807e453c035862d01de035c139808d843e0234077826100d6178c2eb828d051608d417f838684e703bc130862d05ce47f206bc0ef007e01ac03a80d707262f5206bc03f01de01ac13980d70727416c0778261229e18b41c982ff22660914145439381de09848a7806b0bc6175c316821f048a0a3411a83878036005c88781fd059e44a4157c18d01a9087e035804b2081035e05a80d700ea2f4c1578309016a01d45e98be100ca0954130914f214a173c2ef862d05ce44ec5df85170376087c35487550dae0d5c28f85a107ba13342a98a9685cf01d417f8bcc855f01d45ec80ef0c5e18b45da83b7073a1fa453884cd03220f744024273807e453c03a862f0c5a2f1466082730096011c8698a01009a31dc1db8bf319760e74664850512d909ce03a914f178a08d6077909a845706fc0f140df86ca118206bc3c7242502d61ed9176811b416c122403f811a00fc62c8c5d00ea2eec899820518ad02ce0448fb2811b00fc0468ca119a201d45e79133040a3202046c03f011a329466b807504562f52046c03f016602340c0807f046a09cc05a82af00ce035c89980eb00ce022431680de855f01d45e180630c8509ce8eb82350c5a16e413982ab226609041578ca70b5226e2157c2ab2266060403f80630d62081464542ab80ea2f1486f8bd884e709cc31685b9032201d42ef85d71792214c03380eb10122ae406a907904b70f642a6423580ea2f8c11a8ce6811b00fc03a808d17aa329466b822ba2660814643408d807e02cc046825b045605740b3422b811218b405b80cb017e059c89980df848e037c115416780ea059a12dc0b500ea2f8c11ad133046902d60448075179203ac89980b50036011c7fa822a816b01d47e58bc8811b02cc046815d055d023601f825b00ea023405a8bc484b701d405a8bc8846b32c41028c94816f0224316907d045102ce316803f016602241358229045a07041238023003602dc835826b011208b40e0817380ea43c45e140b780ea41ac5e440b3807e475c0c0807f00ea02cc5ea8ca5197e018c0de815d197e335c03a8bd50c5e18b41218c0101b6087c35387650ce202dc69683b7078226a469083a106da346a046c03f23ae060403f862d048605cc06d89af0f6a26dc24b8385011a32aa111c675016d02ce01f80b302ba06d2110c3bf21e506d6317862d04860edc4db89af070626a205ac0b502bb011c033906a816b18bc3168243076e05cc05a815d1a7505ce3168243180a057624b89ae816b0e744d440b3a3ae060403f807517862f645e28bc900c6038c1df808d837a19dc05b403f807e31c462c8075177608240588c56807f023401f818d0bc6175c16a8ceb05fe0b62058c04b1fed00fe2f185d7016200fc65280b305aa311c1568d350bbe175c50a858b0a8a284a059c0b1007e34d4110808c807f02340c885e30bae02d416a80b1007e0d3c059821d22ba0d3c2ef85d70a8a0e4a059d1b7070e28545068567237d02c6046817d01a2033c2f185d70b42147c0588ca51a66063416a8c4702ba02cc0c88d3082bb082412d40b3855a03dc12c8063037a28340f984bf05561a7a058c08d0322178c2eb80b505aa00fc04680750c5e18b4059815d14c2133417381730161057606880cf0b3a067c14291b8816718bc3168223076e02c417382ad016502d60c6808c816328545068383140d00fe03f808d01a2431405890cf016a34346508d191a164474184852d031a310c07b815d0ace32e461b914d190200fc00986450eca1b54861908882bb034405881b5092e064468940b58bae023406880b10bbe15342f1815d194a34d487480b501a202c469a82218336470a0aec08d0322023406880b1017a033c06480c3046a0abc8da80df045902d616a8221188d02ce8c68a60811b023403a815d17750236046807502ba2f3a046c07f016602348ae914d0302057405a43938c5a16d431783b704460e5c1c982e7055a1a6c65385a5195d0e4e1c9858b14b10e5e65882ad1a8216348df839d145902d603a80b517a90576046808904be057411640b580ea2f8c1e58bc300c602d21c9ca4714aa0e0c519415d81da0572157c07517c6059e31c8bdc81670234044825f045a01d40b380c1016605745dd40b3811a059c1ed80c10112097c1168075016605745e7427b887a2c120b3c08904be08b4011919d0b3902ce03f80b3011a45748a690c5242a059c05880c10112097c0ae822c849b004c3248666844718b431783b7238231245f4839d14e1059e03a80b517a9057601180df803601e205ac07517862f645df8bb504b200fc1ce80dd01274564049408d8bbe175c04680b3049a06040bf8d171a1a328465c8d191886)) (q (ReplayFast.packedGroup 6 0xe741cd8e0a999716bc664c6530ebd3316036845c8d8f00d41ce80908d5f1b1c3574cc380aa047a335c08f0cd6304a660c17f01ee056a352c263051500461e5856704ae03741ce80910cc61a94364838b002208923b2c0430ec932fe044826901a932f607980f71bf932ee03091ee997301640194cb789fa32ce30885ea99630f3c29183568e23098414647058e0a1dc438886e90b0215a42df863a995f08ec07480a8995705dc31b4ca984c60bda653c4691e61329664d84b90de6328e7d1863a994313ac2844c9b87e611a42084c97886a104264ac53119271b4c3924c8f89d64182645c4db0e121dc2643c4a5084d32063068624823b048c00c811c98ff160431e4c7b8bda404c63bc5d70c6d31d62f2851498e3141c389c7130e7931be2b885bc98d7177c31b4c65a026176428b4c63896e136a630c6f50e4e141c2e2840e894712fc2514c5d87e6315e37a840e98ab17bc31b4c5381460eea627c57d0c75313630984649893184c1674c47867e31161fd842a98870cfc2174c4181de139c0c88fd8987b0fec2144c3b868a146a2b6c5810ad930e638e84d8986f0cfc7fd4c35896e127a619c07f0106302c1fa901f0e1d30ae19486b30dd930a608b842c984b13ec27c8032984711d4207831d0775069e13f918a8343069c0d080d4984312342734c1b850a16e260bc1c1044d30360418081181930563ad873c874b0f8c1d24c0f8e1e1d6c30e4c0d89da15ba605c3f509413026042921a980b00640ee4c0380a6029a5fecc0302fe2ff2601cc031d12061c7644c03830a06040c48e8a97fb060c0c08eae97f7439c36a4bf78bde078a5f8c047014d163e080858e97df15ec1dc4beb818202fc2ce4be981f6062c0b6816497c7037402087b497c3063417e81b297bb139431b4bdb805e03f407f836917b314d429d85ea97ab14042f54bd381de279c0ba804f0476029c0918bcf89562f362f88636979302140bd4bc5895a18da5e1c4af01512efe18b83150bd52eee040825520ed08d611a8f5097730fd424d4bb787b20da25dac069033203525aec03507422ace8be8a99a28a024252cc6cd07dd295602a8fee947f066c0a14a2d84ca0a2a157c069055d282e11c86369403095c86549ef8ae618da4f5c18102b5279614888538aea09123e5c19d0f9520c624183fb206d201618283548fa710c40a247cb84e23f5a3a1c03501b21d0a3dac3a10121004e0998fe900251dae2f686368ecf10f409c4765881a044a3b1c30b06d11d7611e86368eab12ac31b41e59fca07923a9c04b1f951d4618283568e9b13ac7d7474b867615dc80385148df71bec2e5470b8e16126a3a1c08f0cd608923a0c1790c6d0c46188830f0bd51cfe028823d075e02a239cc0491f951cde38484d88e6b0514169c61305990b2e16585dd05a5024e03e80928e6303841f4472b8792430a394c07d228d1c8e2f68fdc8e4301547f6471980fa47e2315c5ed0c55056e03f815a82c301fc0b0435780ca0d5a047c07d011d0e2e041838a86ab01941aa435b80ca0d6a1acc06506b107ce03181f28273018409c413380c204ca098c06102610e260418388812301f404843a387c60e8a112c08104490e36041838c8e2f01a485c47158eba1cd2381c75d0e051c4e3ae87288dcf1d9c373467f8eaa19fa36fc763233519063b186408d931d8c36f46bb8d921aea351c6c90d451a36364868c8e131c8c39047058e461c4a37dc7230e091bc639186fa8dd31d2c39f46e18e961cda36ec74b0dd11b5e3a5872a8c9b1dac32646d38ed61cc2363c6c70e851b4636387088d9b1b1c37846c58d8e1b42361c7190e711b063a087168c8b1d9432246b38eca1b322e5c7530b951ac63a885ca8c9b1d342e540138c9a004a322c6450025190632080128d5701ac88746a9831e42ba353c60920651a7e04490048c5317b4314469d80aa3fca054c0850151145e2f7851683f701ac0fd439181160e421cac08b0729080e035820283ff01ac0ff41fd80d607f2100c06b040108b6044822c844f02241134229811208a2214c5f10851050e0348142829301a40a4414b80d2052a053c085014d029604280a481570214055414780d2051a0a2c069028914562f785148a3b17bc28e45198bde146228dc5ef0a3510be2f8842e885717c421544278be2109a216c5f1085918962f686248c4f17b43134165810e05920b4c08702d11a6e1be82208d330224607469183021b72347c075217d1a2630490128d0f01ac7cd468580ea2f8a33cc07517b919de03a8bda8ceb01d45ec467380ea2f52338c075179119be03a8bb88ccb01d45db464b80ea2f3a324c07517c1190e03490648b1f01a484e458d8af60902266c40d1155123e023806920d50fb62bd83b0872f064427181ae86d301b41b443938322134a1c3c42102450aae38c86c484e73cf41058dcc846b3c541568ea4844341cc01f41b58972277a0b5c66300f31d8c347403f80f200fc0438075031605ac010801920822f545e78083031641c40b6908b13e201d45e48bb921f22ed45db824f00c2061401e808f0cca1d94338822117b101e603c806b007e27c404385e30bae062c0b5802d221e0b3c17f913481af00bc1a64079807e021c0c5816b0032008407789f10bc6175c16a807501ae01e45e740d7810e062c0b58019004203bc8458159091e27c406b8079026b) (q (ReplayFast.packedGroup 6 0x1df638484da8c4f03243be907908ce01b403386270f26122c24883770f1e1e3418e83f3081e214637a871d09b5210e2b885148fb300ec8be83290d66196a3b9cbfb0121189e83c80cd0192122c248862709963e0a313d08920f2122c248806d00ce189c1bb831d0fb218843b980cd01920bfc2688ebc8ee701a4107820b0ee60bfc75047738042005408f806d00ce210c3b98e7d029a378a421c06b00ce39940a68db68ee7008400a811f00ce008c3b9904f03c6210c6d2820505fe3722421c14d040e396a3b9c3c10042005408f806700ba3cbc097812d02521dcc3ea87e1022207bc0f583511ae60384038c0711f811f6683c84670c4a17cc30487d920ca3e0c42185271ee9210e3f0884310a20fcc097900ea113183416b8624a0fb078c2bc8636a0f301b40338378a0ef044420b4e8d88723a32767cecf04223c1282ec205040e37127d6c2e505a93e06036806907f611823ecc0cd0192182c26846278c4e033406484ce8f03405c26846278f0201ac3ec8e850c4e3cc41078f908c4f189c3ee48698d660c9a3eec0c90efb02ec0d9462780d601a47c08e9b0f021f6431382d70d121df423887dd03e221a23bed05d0ef93e063ec84390f023a14035806d1e4a083c7c04e8580da01a40338df11b1210e46f047d98f02189c742806900da11747d682d70fb207c43448850a0eb16742a54fad80d21e04036845d10313a16034806d08ba01ac0338f311b6a3a6c0a8878e8c4f1e04742806900da11740358f6f1ec23aa478d84390c4e18243068f2f90a207c43ec4e85819a032468b84d08f031e0406680c90176122c24884d11f063cbc0d982ff1d0a3af60338df5041a371a742cf8300d23a141078ebc9e5f1e0406480cd091613446408fb31e5e3eb2835cdd11d5205347384fad8192033426880690fc23eb44284e859f0605340108015023e083c7424f8380d601a40338021002a36d474d814d023e398a7becf7d1f0214947c14f7d8a4e14b47ca4f2f80da01ac7c78f7d0a4e3cba651cca30e3541960368f608ee318fc39bc7370ee141861028dc8a0934124804505d83e21e623d5c7ab0ef11efe0eb87be9cd739ac6b6820f1cb9403e221900f081d416e10582071db5414e2bc851ca09f01b4035904d89ee1522825c0150046078a824c6ff0e351d562b98754a08f0fcc822900f201141160888c9aa0833f2c00d81faa053197c36c91bd06a91ed62f285e903a105ae0c9844f0289056e06e8183092e1ed40b5815aa03f12b421350058d9e1b8a34ac0d1018206ca349c0c1017e1682335c3a70cd30c341c8415b81ea0582006d03503f5000e334815b0006003433546698d2a1a4c3568669182600140474ffb892e0582335c24b0cd504e60bf80f702713fce18d85ea9fdb006c08c41f384a607ca7eec057069a108c1bc4fd7890e139a7e8c3d706360e424bbc88f022225da3d5c1110f553f0e7288e57087238fa7dec069028a009c06a4ee78eb21c9c2834e9187f6184c2f54e25892240da69dc5c7054d32fe276850698e3156c63886d70a1216fc2e3861b20520a9a638c6b70ebe0a9c2e1861a90f3063c65f473b896e21e42e285c10e7615a243cc4b70e0a0a7a3e6c1d7054e1adc35c86d70de214242e284108f0b17d430c47758b8a102c285438589ee14521c0c58106ff13b46388568853f12dc24d42738afe13cc2b442358af6028c12141ed86620d0c01940d78032035a0f4c1f11e3904ae2ab8878824f1edc6918d2f101a049c2ab856110063ecc4094127824e074c3c287cd0f6e34bc69d8d19018a02e40458085004e005c044802903f62fdc7e581e9053e078c14a85791012090c13a823503da07c440184f71d561e143ba8085004e005c097812b0fde183c2f583fb0fd6047c3fa81111c0e0e0c1c28d6f01b200d404942359d2e08646d6814d0d421ad415341e99e2a08d417e8272824f1e143ba87cd0f6e34bc68c80c50172022c042807b002e022401482450af615e40fd8fcb0fd220243fe81d71dce3b347128e911b3e0e041bf81ed03d204ac09380d9006a3f027ddc10d054d3ace37986ff088538862458d169c3b3acc710839b1c393ace1ce839f1d653ece30486249f5b04bc7544f9b805207ea745c4a71d153d462e58f3d8de2103a764c085004e005c043811f02f53abe2b886369d4b12bc1db4d2f9a5e0b7a745c5731a813a260f182449aa702140448243047e15e468d4d4f891a109a691c08501120a146914d4b8c6a090a06fc60f01bd35162528481187935060458085076d34fe27685089a770314061808b05ee00fa69ac5610c3534be3d3808b05f600fc17f85ed1a6a12b431b87b7002e00a4697857903c534e62ae85089a6b021401380170112021c08f817b0c6a090c3db4d338706126a3d6c47720351dee3bd81110f5934c61f9846d082134be042808905fe08fa696c0171a5700a40ee4d2597ee0912691c575048534861228d1b802e00a40f14ab3806a2aca68cc0270186050a68bc60b0c4d344e13381c703f934461308d0a9a1f014c05441cd839a073c2f54d0d8102092c8924d0b837e07f2684c0ef05fe0a2a683c0f7197533fe10b8f1c99ef03a411880a899e303bc675c18f01a9339e0778ce18322035266fc25f044d336e0c78ca899af38ec01e8e728ed31da43ab4cd58ab61434668cfad0c3533160348cc4999f) (ReplayFast.packedGroup 6 0x15aa24dc3830935483e05c80c30365483606084ca9793021c5e4520b81a60304146520982f6039c0d94c39870630e2757c5ef1d5d481e2c08c52a1b70fec25690daa01f0e0c39d4c39896a30e47cc4f69a01e1e127aec3fb21b538e67b48f5d073e38e2902c5db0836404a901c3f1084d48062748568a3ff12fc62951fd999644aa8fdc5830aaa16b28a9c57722a51c162bb83450a29126e1fc84bf0e0a126a8fcc4bf0c7547de7f281dc89430564250502188d240828fac5771f6947c63878703201147be1868394a3db1c0c38751eb8c3a1d8438484b709b147a602780a4a3cf15cc3b5518b896e462a8f2c2610b6d478e30884ff0bd5478625f84b716d5477e255809f068e0eea8eec6350b69476e25f8b62a19f433c8d551d98ae20e128ebc60f0bd51c5639e87150a61475602c8055085934362b885b4983715c4642839507ae306c68651d38ae616d28e4c5751835426e2da909b0b7533466688cbea0b346ac82c91c89e7b3cf4396502d895e40b28c7d18f0c31473e0888410a39713b40eb8508a393162c2fe863aa38f0c846304c4f989e16d28e2c01d1f95470e07380a4a38317342e885429d9f03b476751a1a3421cb28dfc4b90c7546f636987569a5313ac2fb8d28a3770a54302864ca2a345442de5165a2ca16f28dcc61105a146de27481d30a2d46d63059012a3671bf43468154a363183c1b2845aa35f124c8094ff386323fca8d6cde30a8e16ec81e90509a1b00c400e8d0ca35713cc2c58568a3530f5c06a4d0d86360c3468651a780a2029a8d2c2750481468e2be85b4a3431bc420b516ba2d60e428cfc1ed0a2946760eb8ca0a33715f42db5021897240828ccc3211ff1465e1b9804d06f146561fa8e7ca3270ea431b519185fe3f2c09a518f8eb21c347cc42f581a20bd28c6c02f21d9462e25c8b58a31312ac1a38c28a30f00b4017822d01a643b28b4c0cf01a245a261cc70d1871308e23a8c230c3d4616661903b02f5460e39e875b1a6946060888920a2ff04448bdc295054d45e619d8bfaa0630444818517785c631f28bac02f003a047a8b8c31b21d9308e25787590dea308a8b7c4a709cd39f627985f71cf945b6378872ca2d70c6c1868514839f073c0e08516a2d308b401890ec981f17d423a8c0f224143362aa91390edf43343b751638c1e150a8aec5e50bb2116a8a9c33b0709452618e8384a28f1724208514587ae167289ec7590c3544ee3ac861ea26b13dc89a47478e8e16b289cc5fd0b0618ea89bc2050a6144c68988b52a26b18242a151318b062d32897c5810b162e62896c5810b162d3a891c4b709722c8a890c3f5053d447e20185eaa23b12fc5b2511b880604fc626511980b2078a88bcfcb06ed444e07191e8a22313b4046c55f0119443e00e81e2a21b0a142de510ba05e105a638c1d718e1441e1418246a20b033c0d947698ed2187273ac49309cd0d261a48e7183b6146a736ce6d1cea18e4738510383160352880c28518e5274e29389d2a1ff17d47d750fd84be0a4287dc7590c31305660a856ca1f309ac2db50bf81f60482820c46f11cd40a62c58aa29ff709ac2ce4003849e000a5ddc181177532562a78c949dcf15447734d258c6234927f1c0e1205107a62ac81e8994b17fc6524bdb87b62f6a5f0c0ef17c13b3e13090408e77160439d4e9183063fea6a7c5f11d2133c61318cf089470fe42514c738ae616f25aec0dd16b91cae032872a8e5300d43944c69894a353a0e4c1c9217d319e1df8ece97f712bc5fd4c5b831a05120b5c10102d51c4607687108e33036438c4c5980ea3f8a400c07f010631a47f88c670102316c8a78c59239a31cc2ef85d7100105a60b4802f20e203448768195007d43ae0658069004a0334876806b21d600fa87ac3dd04d60352400c52d0a9a2002879c3e309b143c603f8083186a218232ad0df0caa3e82874c7c30af221c2872c4ed1a71438e0df81faa1bf04446984d3983ae34e286dc483084d43662ed9012a19f1cf4866c75b2255431604180810ad9430e13082008d43086c65087270d414306016801903c542fe15a81fea17b06fc0ff50bb8c220b4485cc5e70a9142de664861ea16717a416850b185fe425a857c3dd033a133a0f9c1bd03e542b67b58f770ace3cda854c4a5085140f630884f70a852fc6309845905a1114e229903c81cb03945f850a780923f22852c4ff0065274e2fa89d30c753b3e183839b07111a7e0e3869e82b73b3c105815aa13f01142828328a13b075c499509b851615d4148509781de06b40d9828b052216662548de68b2f165c0698598992b13ac65085831929399e7338d6f016239325a1c46d08e211cc5a14ee78bee13ac773861a9cfb39f430d4bc3817600545e180a4a12712ac21650918ba61734232508f82de029a32bc6570c7534360ee851a9827304c3568d0ca11b10142f5508b8bb641b62f482d4a0cb061c21e813282b7081c76f40438086056a4f7c4a713dd41862f2842ca09f01b4035860f0a91403e66485ac9b930eb46e44f838bd217742324f2f8bf2187275ed06d007d3a86664912a9bcf15d431b46738d3619ca6b1cde7073e358a73ec64d0ead002636c90c71fd2432c00481329bc713dc28b4db78bca1764230454ba0c236da2a3c54b0bb2151a6e4c3af0c6d341e307904e98a717d431d4bfb8af6314a3c9c17f1a0d)))) (q (q (ReplayFast.packedGroup 6 0x4b43f2861110ee134429581eb03de37440388f6080e7112c3fb80cd019201ac033807309a214ac79982ff1b8d01ce22587f7019a032c064806d05be184443b84d10a5616847be407186a20d4c03980709cf70aa416f47f1867e210a295c4b910b5112e22580cd0192120c295477d88ea3ff2225c0cd0192112c295c4cf1989112e30786130c1617cc225877d10ee1f9414a87f7109201b40358021002a1e8408f8865022212dc3d683f51cc639ec29586f28efb17cc23387f70c3a1df43f84f8189063e02664ccc90c354c4e036806b1e2610f478d53118bce1764168530fa4ca074c10e824098bb409462e8758a61b184497485e705a94c2e13a8300a3f715e4830851a837b160c2fb827309e615ac8fd91fd079214c40de80e318254c262b89307867e0e12982c1cd04594c0e29f91229ceb129c73a4c958bfa32527f1c3c11fc52fbe0518bee9f5b12ac7d643498af60d2261dc577187547862bc91e0876b03e462d400980c200221d9c3b50c6a0eca3c9c07f0f254c060259022a5ff0a0c13e80d4a5fb1c9c28652fb8bf211cc30c52f9a18e0d5a673c26519cd45968b285b4a5ef39bc6e7814d1d4d4bd6123824504fa08b2883c099220d4bce06780d10b390ee6042808b07714bc609f82d0a5774ae495d52ef8b2a16ea19bc5db0bba042a06dc4f9066e1452001c0db00054bb62f385d9059d4bae840865a8a7b14f42f552e98c2215228f0c4fb03b2145a0e7c1cf0459441605f91049707062c81d4b61a3c22d845c143df89920f7a973c5df0a294b9627d92dea493184c9245241848a091c13f822ca24349048904afb88f62bea160c2c10bd5191e3238670a5c70d141dd511f8c1e447a970c18f257a06ca96fc5710a2d4b6e04592daa5bb19c4323803ea30b02e4062828a9e87034c7a1419383260512837c0590a2928b6067906e8d271a4c5164f4381820a2a794d169230e4612602c02d180937a67948de904163d0a96dc30d00654b661ca84f9061a146a96bc0f302654b561428246a5a711d445d52d184d208b2967d0ed007d4b3616882cd03320512965c5e10c6d3cfe6e78f3f04163c6293ec0bd24f94b2613681fca58f09c42d0416382c6063408547358e6a0b2a962cf531ede18e47b952c38c224ae42f5505b806e45f26e0cdc11b3e416c76652c185a24afe08285eaa57b02fc05e82f2a577184c88f52b985364aea228c451088e17aa6e0d2b91b814aee14e80329e1316842dd4dc79b8e3c2410b8db49b8f08341078dc6a24709bc0fe4fa78bea3e9a32bc5f50cad2d8625c8b609663448c5984a2783320bca512ca270b162892814d02915494ae610882051b594ade7e2860d05b14ad66e98f4104163c72959c61308060a742f552b1895a3e74019811508513a960518ea4a55f17a41664a0988ea2822598cb25097e2cc2933d267120612fc47b4dc19e06416c6e052ad80ae047a955c14118994a9e30692a6a55312a43b540fd81fa03fc2f552a7853a0b32952c18f05e54a6694c8f03041e37025f7c4af17dd4a8e17182cca5430a54507529f905a4a762ac8824a5370b8c9095299841a085c6d6452b8a5619323b7c76f18a54a5e2548636a52b0f641bc529388e623c25bccb55124211b45bc4a3f88c228fc22d529186f24a3e8cb8fcaa51b12a419c9037085e0ff425484e702ea3f841d9456f843a15ba945c62306e915be1be856ea5130b8c165528785c60b4268fc3d71a3d18fe2ff863ea50b0fd41f98b5ea50704bc75352818c2215123c2c58119961e123a3c7270e8d1226305848920252ffe30691ae8ddb2ffc376527f8c1246ba360c3f90d8149f606084d2a4f712b4214527986ce150a93bc60f0bd6429627e90a49f5b15cc19c83b08c7f1bfc7d183f9097e110c31f81251f5949d684c8542a4070c749015273866610b2938c55b0ede481a3bec4b70efa1d823b4c5f50ed12756237847513a949be2418c3ca4db0d941b9526b8ae60eea609c24b182547b623c846b11ed1b06303812f0d81172e30382950b951c2e0d280d48d8347b424e44c58e161c920abc20702ad088e11186c10989347e0458d1e8f9b15743e650e18b02157431d90e11a7d46662349198a3cf12bc8f34e9f829a3a7a651cca309b549a625b84b916bd06d625b81b4a4cf12dc25c88f4a4cb13b42b5526389e618142bf926183e214c28f6d1ed0885497e1ea84caa4bb0f5c7f990eca4b700c420251f1890a1a22710c2d91c41450e1fc84b523e2450a92cc5bd24af02c41bb4bbf977e0da292ad16d0a19494e22f846107b2133a928c05903b93ace1f98eb29f4f3e9c30e51838bee460c139524f87ba132a824d04909b149361af85429f3347b47cc4c4f8eda313a925c3d51909492620085eaa48f16048fe52458cfa1b52921c4b707060fe48f88f98a4831c3c37b9066989f17fc25c8c4ea27312e489c523fa43e014c0bd523d87f212d4804523b863a419a91cc38304e548de1a18518a46b074c18e851ca4670f541c8523189ee489a3d6c1110f5948863079220a45f458c916c26f03f548ae1b28378a45313dc28c522786ca458a912c5711bc5488e2b8851ca4430d942a446dd8dba1be27ffcfff0c39487e0bd80e7015148761f1921b8b0216b2659c5ef09ee32ca607c383181d48667f8845aa42f0a542fd82b0a42b12e48235213828a0b2a908c4f30afe) (ReplayFast.packedGroup 6 0x22400b80851a4a1eda3a6c23703bd10262338409107e2d4423c8c4108f62d14318913d02ba44cc07588e724e21d344c58fd7265206b4069932d25fe091a996c5ef213949c62f785f103ae2cea89ec40902a620fc5ef4b51822217c42f68a8691cf44cc648474d8bda06a41718d00881310242f688ca881320fc23385cd0be2174c996840911ce075c5a888f10e9a23b41b2845b096617c493888ee96a317c40eb8b510e9a23b25a8c46716a1102641f840d081244f4996c5ef11854cae31984e6a27b17d4003913c988317c46208838a65318cc26380d4931717c4444898b08f225c2993d07b0d953efe7df812ca64b0374096839d0ee545ce0709172931717b44c553238c6216d48a88c410b9a174c7ec80d507b6116a990c0d10c623f627ebc5cd0ba606440c6845e898f131c7eb531f8aaa245a98ecb3d08f623b298cc47508f224324bfc11112fd2d1608686330be22d128c0c47508f22442620c5cd0ba601a40368460979318cc3188bc8923f339c2da483f907e247a5e4cc410b79247e48f85ed0be24c64597491f8bde17b448f81111201247e2af847911f120fe233883f0bda2f242a9855f0aba247c8c08b518b9a17441b285430ba6116c1ee8461033618c42ca931d16a1247e2f68111123d4c6e2ca85b69793119c41f85ef0bda2f24088891897932f24233883f08f215642f7836512292f26233884a96a301a408686330be203545a2cbc90ef5212e1bc8841a32e3f3241fc5ef0ba217342f685f10c62174c4258841169620fc2ac8561168a4c6c98f8b48909717442e685ed0be218c42e985530abe15745a8884910962d541b2931f88c2150c22d819b07ba165406a931d8b7a03b41bc531b8bde17c41b28b44a63317bc2f8855f164d4c5e30882d4a4c3181493052bb90b6430c2db50fb9e3a3aac1568f569e4f062c6724f2384ea1b925e2c5f117890c6618c90ec98c3318487d4f0b8af2145a782c0eb035d3b962558345084d38b695d803299cf0f746734da58bde1d041d785791a1d152e716854b1b4938b6716820b040e3b92716ced304223c2a002cf231e4e3c140028e2ca5bb12341a64f0d8c5a090496e424b84ae094c1258f0ca62b12dc62950018bf212d48004165895205923dec4ad0f794016183838b200a0ca2989c1d713654c3e967830d007d4c2e2fa8cd0898b0fd427683210a0e0e0c26252eb80ae109a808cff907e64042957c5810ad548662fd8d34a41315dc28e51f7895a10b2855c5db255d09ae135822c9ef73dec7768f41040a3c727bdcf7b042608247814f7b9db608347664f2b895610ba790cf7b1e42148c7954f7b8a4e14947bd4ba3a1562e8a664ccc90b61268e0eb89a2a15715642af85611741427e02591f69747427c5d485571745427e2a9855d175d3e6e7cd80d49c5f082c7174fe1807245f27bec2710b393d8610081fd057e40d27a7c02d02313cce07b8132979b12945e64de19bc2125c6ef4f2f84b21b7a792c309078e0d5a74dc03522f93a1678982ad1e9d1b16362866c98bb012c0f181dd04cf15e428a41c7838e099c0fd4c21831a48220c9c10103252efe0248fee93a7012408f431387a60c4c1b4489f861a48ca2c4c575048112ee2c484bb0c7521de07c814690b709bc10048598dea437a3a6c5f70e99215625a84da909b0efc1f5480f8c16121480947ff894a30821b3c4fd06ce15223f6c7ed113e11d444e47ed88f611e44eb47478b021d1c69f47e19f5247f4172930a8f7b3e7421347778afa47223b3c40308c106f62c085f509e644ac7d4876f0eb21d7c0c490570dc2194c297806503791b9627686d70dd24c3c28446dd9fc24862356c05925b50e8e23483a30dba3fe2296c46b18b9004629685251ec5001e39386f50a1a0a9420a40058ace09441e5839d0022001c002838b044a1ab4372462782c24bac8be454d8736427a0e4c1c906d22efc01882bf03fd14ae0c3843725ad14a61e6880488770f0421c8804825b0f1c18483548253061c3b340738966136a038c12d00ba14ac03980710252119c3fb8f2f0eae3e8c30b806d00d601a416f84b92156195c172857d05aa179c2a687fe83df0cfc2bc8384825b0174295807300e204a43fb8617019a032426882df08ce3cbc3ab8fa30bf201b40358069097242ac32b82e50afa0b541498f7d00da01ac0348f251d3614a421d864c8253119c3fb8f2f0eae3e8c06680c909a204a423387f7019a03242688f2f0eae3e8c036806b00d212e485586571ec23c6c172857d03de0b2c2a387e0825301ac25c812d215501c6039852b08ce206481287571f461ef403886570afa472442c920710a901ce039880f02521fda039c07310b514ae29587ec825b04b478d452b80e214ac06680c909a23a1431387f7017601ac3bb87a108e23cc40d982ff04163d1a3bbc06d00d23aa47b784391ec114ae3fb846f089717fc7fe43538fee20b4313860b0972206202ec7dd08960d4c3fb805d0be63ff2225c44b00ba14ac3fb476985ca1da2295c46f08f61e3a1a9c44b00e10d461f9844083df14b44e9412d80d20ab475441298972189a039c62700e301c43fb405d88961fdc02e862700e312e425b884c80bb112c06680c900d601a442d807300ba3a5c268931280bb01cc3d0844b00d2019c02e8d7f041e3aaa02ec85b0eee1fdc06680c900da019c02e812f0252)) (q (ReplayFast.packedGroup 6 0x9c319828704fe053461f8101055e063462f83bd10df06b40bd8231196a0bcc5dd8ce890cf20cc01c83bd00de00bc00c85ef0be215d42d1886722fa198436683eb0732364a433c3db0b6921762f682e31839214e07083ef0f8e45f2419c019050e0a147e58826905f44fc1f548278bda0b8c5e548238bda0b6c680480d80620074692480999760024401c00f06a91fd63fa8eed1e3a1ff61038dd28feb1fd410782091b3d1fd676682151b591f8e448811112f11f4e3e987e31aba08346ad47e3841e085c71447d39c6238bc6b347b3a5324ad22a5c209041e369a101ce6b040635cc1058e648407080c1068d6a8257152c3e9812b0f66152c3e9812b1b391f4e2a58213042a08246d547b3841a366a08fc05701f2047a03ac07510651dc61fd91d689bb0f8c26e46e38aee1b8a395c33f18ea31a2371c4ab068a0ee22cdc6f10ec240921c4c33f1eb90d6e252848d18850aee3fa87e907062022002c2bb101a15840024357810a022442942bb8576262c002855f10450bde24690a88577262c2b885ef0186031c062802b05e64b3c84b85bc857315145d14005800a204a03ac08b010a0cec1d94005800a031c0158075202e0da2101c20f042e397203ac075211234bc7d94075a41e0014063802b00ea122493f8368829715ec7da4075905e06a43d9401f8bba179c2a14005800a01d406280c3102617b4101801f212e354a057c60d2065007e00f8203017203141458215042e017c045808500f6005c0448029010e07740578edb1dc23b0476f8e231dae07f415e82b9078e0c2406c851f1d1e3b741ab817f04aa194200fc01f04060b62057c0c50172005c014828b03ba04aa00fc01f0186031c05c80c51f36022c01380871f661894305814b09a616841078f1b1d2e3c547628f131e3e148c0574203a112049a095c20f042e0854765400585760d6c63782f706b6080c09583892112031c062859b005203140fe8827000a1b8c6dc400581121cac0458f21010a149429180048e571cac29285231dfd1cae79c85271e011b8e2938de486b7080c15d85ef018a030c045881321120e24339909685ef080c15d80c5017240f417b835b05224224409435b8576005c014922503ba0aec101903d05ee348c4178d2309ee4ba430885ef018e0314061802b0c4a0ae4967909685ef021404482f70ae248941218d2c85ef031c062859c84070aec10180c7018a030c00f80b91f364134304881284070aec1c480c7018a0bdc2d0820324e104ae095887c8407031406385a10052080c996852706b510fe2ee90b8871b37fc2828e0a85770aec1c4c0b9002e3f2a15dc2bb1006154c3fe435b818a031c2d080c50052080c0458db101120e246dc852310e90bde06280c305ee202468c80c50052080c06380890b420d6c1c4852710050e266d485671b710d6e06280290406022c6eb8d851b623c8415687e285770314061872b0576184417b42bb85760d6c3958dbb07110d6e06380c520e90aee1ad82bb024a1cac17289e5018a030c1c685e508ca0bdc21f908905e510fe28f808b010a01ec044808710ce21ec42e8439087e10f46f58d651b3236fc1e383090ace0e0c0bf8df7106e14dc7458db510de094c6ac8770871b15243958dbb0c4a0d6c4338de110de12dc6e843898c4a21ca15dc2bb06b7031c06184cf09a6121c1bc42bb8e56022c04480870576363c6de8d7b1b7e125c37142bb871a1cac061802706b6050c04582bb1b990d6e39586e313ca030c013838907060d6c0a586110576189443d435b86b61b8e06180270286184415d862510cd0d6e18483c70a3e0314061808708620d6c36d905f0dc60bda1c4c9e506120f1c395851f0186009c043838906ae1b6c82f81430dc70aa416481f31b1a125c6da438986120f1c061802707121b8c86387d306b50e364f28d890116361418480871aea0f3424b851f1aae0e341c4839917fa4cba6abc3cd25f21b8a5fec609011636140428d570056005c1cc839f1b061e06819834c8e57147c4f2808b010a01ec04480871026377c68c8d810f022ff43958d571af636246c28255079a0c246c38d5980ca0374864472b9bbe34646c0851f010e1cac6cc8d5901163c946f5472b8a3e0f3421e872b06b2021c0458d951ab31b548408cc08e57147c04280870e561b548408d971b22356407b8e909b2f02240438d8f01ee41a26c8c51f0e56431c1e6818500ca01ec0438255015e432c06e8d969b03147c04580871bae36443c08d81015e37623c0d27f018e030c3c040af81ee02ba6efd089018602e493f81b290e7377c43950698112021c6c78d7b1b7e02be39580af1d21377e2ae887c9b270d341bb49e593ca364c43d4dbb818a030c8344d93811236ec0458ddf0ace379406380c51b2637842ce49e5810a031405c8017011200a4994908903c6368499889e5047d4cc68c282131b854ca6062802903f636bc00b9328a65f20dc1c188669bc300ac00b8e8b06f24b741bb4d93818e030c26780871b26022c6f08866a65b37942928daea65308240f18da0a4e302246dd808b1bbe37942b3887b226a21d2830c5770a290ede255834520c230ea1c0c3bb076e0c741be8380a27b0ce41dd4c558af23152738c579069639c27ebc245188303a40534b51a3ba139a3a6c5ef0e992d161908cbe9317348c3db48e781e6061c099483f8052) (q (ReplayFast.packedGroup 6 0x40ca6fed305047d37ee0fe8d1109f6145a6fbc28918dd37ae0e0826a9b5315d41428da925a937963049135209a378c13790e29bc30dec3b18378888717142214da789ee41342a1826f1b4d377e0fb81d09997332c30d4ddd86ca183c1fd845a9bb713ac9304dd988e64a0a5d8c4670cad2ebe9878636975b2eb45d7858b17612eb62c085831759375e30784608e6b1cd40a14dd18676210a48fc91f0b79373625584269b7f03bc0d94dbd88c203e451f4dbb825e0aca6dcc55724c5310e16782d104da310a6dac6bb054d36c61e083ea8d8b010419386c50121276608889d88ca301943284dab996215126d4c1df03c615d48b04da787ba16726cfcfdd06ed16ce2d986369b3b179c14e829b03da210a6cdcb430a02402c7f64d99867648226cbcddd073a376a6cace1d1d611dce06e80350ee647ca6c9c0e70155364687683b29b1f16049324d8d871e0dd26c4c05500a205ea6c3c0e71b0b013c0534ca3a59e17aa433c4b71945194643383cf0ca1322e2ff8c8b237d360e1f185ac86370c6c1ca4d3b8e4e1ad469d85088a97152c79a8efb040e37e22a5c54b1b72085476a4d818aea44326bdc3210a0d35d61a390929ae713dc91b44fd89fa49e26b3c5c1082135961b2904c9abb15ec1234d5b8aea16f25a1c02f003a0462597c11112f92c965a18b2f08f211ec5924d59811601ac13791a899c34c6498e4b6b81160f546704b2f96862dac5a18477165d244e0d780ef060124065ad84b916f923ce9348b8091d323a448988f308d224026abc19724bd355697b8d551c86054c6bf4d5582a2053c6b748e99aaa47b44744d5588ea4102697c8d911ba11d44724d258bb617a41674715a35613cc38a4d23850a0c0252cc06b14b1348619c8f2a9a3315e428d4ceb85ca3e9a63bc5cd18ed333e18e852c997b02c42de4cbb833e05c40a48336997306742684cb58af63a92658c5e70bb20b32644c27119d5320e074805101523ed486e4c7580ce0dc49584be7874e47ba13dc49704f52f9613081bf1a220a340ef925123b1279627189e494b306fc2a6404594b238140228e168253071c8288244808b01146aa812917ce2f941078e011c0e09848584c43a06a07f25fec04d1f952fe61eb82650d851d461e0875093cb0f547e94107820e04242a0c5390a8217aa29ec5370a7922461e2825d21950b0614e8105058100260048354825304a470088911aaa083c70b45918c6a16f2094c1291bf602f406789e51aaa3f2c00d859103f527960948dfb019e381c4f282bd21c504a60678bfd055201146aa8bf91c3227940c58191037e342c65e8e152606147c7068129087a0f34345915f06b12ff605e80cf03f6006c0df8fcb1aaa27964f28dfe97f3063c70481910c7238525f6c3db06d10afe07782ae808b0afc7068e17226637fc0228e10857f224470b8e07226637fc1b782131c0a3b3c17f82bf20260b8a448ce011122082470b4ab38b52444a4f2c2151c2d210608192be8db7147c1ac46c380ce03b406a456381020954865454d862232e21c6c18f212d057e0c6815e808b08541098d551c0a381c4208e1306e2382c0588dff008a0e34033800519ce38541328305078201945f38be505fe425c0c5818d1bfa37ec03f80f7087a0d5436a86b30c8a15340dd8e0f239a380a1c6c8411c260dc470583051c3227942918cb10b4a381436d80b10d860e342b1861722aa381a420c34f08ce2102357c04d1f99164615e8e06844b095c11286af0b210c661ea831894b3385c4f2c21704263554448d1331bfd21f623c847b167521d66448c8307422fb2437d2b918912176309845e906721fc088892a904f333c73c4823904639fc1cf8e1090470e841cd8e0e834f0e6c80241018442425a01cc285034e209c2f6828500720b6c7679133032a208c1048c9c807317b414282e3106618cc2f785f1050a15d460e80b118fa00e467c837102ba21bc42e8d0119ea0eec28283a115fa044446f4039906630740338039081210c462d85cd0baa30fc1678439086e063c6778cfd07b20402419c0391065219e1828cb0909b0f6c426422b8bde08aa426d3030a7e00c41b448338be2274a38cc1750241069e0d385ed050a0b8c10a8d00834f069c142871910dd203602c834c8e3321340d38833045e20342f78d1b00720a1c13f82850b4621d438c83a110bb17b4433471981c217b42f88ab30e3219b41718cc310b921d607085ef0bda17c402c834d07322acc38c866d05c64ab442ec85d0d9a05341f58c3f077a0aba439c0d9156521be2f682e317f12136142884c90cf0b8c676484d8bda0b8c67a4121809e0482419c2850329069e1428237032b17b48bb416387362132080c5ef050e15d40d390d5010a348201cc5ed050a0b8c419803901c233d201cc021004e058c0d38101106617bc8608c7d00720a1c14283bd0b9e168c5e981b317f213540478cf514b219b20b1c8330bde430463e810101f20084013802d0b9a175413f80d119e20b3c0fd8207193904060108027005a17342ea85ed0ba60a1c13f828505c621cc080810b187e219c06a8163032a0b3c67481fb11020ab464e486790e620cc14285ed05c617bc8608c7d19ea03844334101820206340108027034e0ef414285ed05c6317c4198cf501c2017c0788633050e09fc437487390660a142f682e310ba33d4070805f01e2) (ReplayFast.packedGroup 6 0x16fc2e08f3d0a0d032623c80c884f7028c5f7817b06fa12820f0c57b014609120b2c6531e4616ba066c38306fd032e016925a8193471c89d40bb831605b40d64073802a021409080331f3a0ccc6e640719b0e05d408c811d01fe40da036c2fd071901ae07790fc80d307dc940406781f2051202ec841028901166cb8d5e802b01147658014808b005480b8070804b0c14193402188de400200ac021002a01747c0807080473fa47f14021802a008406680c9099e1fdc01287d50fca1f6c2fa84b70ef9008600a87f7008a008c424847710ca00846314023802a1fdc0228fb908f61d843848067004601c2033c0730fed008e00a87f7008a11ec7dc87610e12318c3ac86f500da01a441e802307e2473a022c6010f421e343be84b70f2100961a9806d00d601a4038882d0c26313417d906c8047017423240218e3a1bd43d6401586a602ec6c080bb002a008c033863500420774066922522c900860108067094e129483c848709be12a45e180c902ca0054012834d00460784010811b019a0e4403680690f561efc71f8e511c9e39547298e47008a39641d0827a80cf02ec875806d00ce00940108015004607743cd811920f20ddc24687ab1d5e1efc96e8c1113dd02ee3c5877900d6019c011801503ba032c05d828d02551e2e25487a48ef30d4c3bc82ff0f1601ac033812a8f1743ac00a802317ee41f23bcc78b21d601ac033801500461e8c3d787790c6e15e43cf87dc8ef31ebc3c584a90ef21e643cb47af819602ec0358067002a008c14681dd1b811e8e03580690baa1734168479f80d6019c11c87f48f171e2c3d1879b83520d4a3ccc023002a2fdc875806900ce008408c81e31aaa15e45ee47978f9e01ac1a9806905fa0b2a3c7ce5d1ada081c725478b9cf61e2c3c7848700d601a403387970f3204bc74b820f1afd1e6624380690f2e04bc755479786a606a43d7478f86a606a43bc478b9d5a3a8c3cf878b198a12cc8668d5d0f311e2e3c7879f0ac20d4c035806703523a9c41285f1094a3d4c3cb878b209637023c5c79f0bf60d4c87580cb017601a413a828d05fa18dc664857b047620543cd878b1c360e846684ea786a601ac03480671e7e3a9c17e88149ea7008400a811906b53ab63d08ea386a6005403480671aaa008474f4825904a1e3c235878c9d3f06a408c4e959d3e39a2742c2071d29341e2aa8d069c1b15e45e24d5d80da01a46db904e9a0f17dc2bf8cca999f028c6ae48398af24aa2056c0ad22f920b6036806b00d23834626482588f211cc41c481988464ab240ac81500da01ac74282ad08723c6240ac069102a3a8c21c8f52902b01b403580691d0a3ab23eec1e31b810d4e1a987dd019602ec035806705221eca3e7c06b00ce37021a9c7cf104a20b41a980150046078c9848d0723b220546678818905b1f7403580670fe91f3e28f83530c2e4a7c3ee87cf00da01ac59747cf86a601a43ee806b1f520b94165882d0f9d3ea62be90b91f51432625284e69f533ea41a950b98a3e4a741a9482d8fba01ac0f44353905a1f7431583530c4942ce1088db28fbb1f741718ecb80ce124c76550b186764182847c109243d421680985d90a3130de256842e93c317642ed8491186d275e27d81bf0a2d27564ea89e108d6275a83fc6310b693d2e2d285ab1e9541d6043910290131294202400b874201041828751264e0ca2004c809001600221e7c3cf06b141c630984611b6e17842f48e1ea0d3156455a4b219642157458b505f877e0e741f4913f01213ad624684a5085d38b67ce842c9c3f492471648e9964a23a239dcb9517522e9c39d8b869c3b453c121410786be041c0194d959c3a365470f83a11d69410619f81e2a04703e46368144851f03bc17e828ea01706442734d678dea359a802c05103c53fb623592929fbb022487a4fb5886e383a7c6c04d06992cbe7bb80111e392256597889495670f1455945a79f1a169c7a24ed78af23b5c8f081ec9f130c848d08d7a832f065c1ea918d20753e162ee85e70a893ce61eb86689e670ffc08c4ee59dca179461d4f21832e41c2780c3e30b613bfe241811c9dc317dc2ac861a9dbb021411f4ed79dae145276dc13f02153b5e61281db0a393b568f0919e9d9701b41bc486f9a4a09b470643c9818a4ae4437422380fe125c1e4822290df184c842886e9d830f2c87b497f87f6321a44bc97f112d3ac6148823e9d4b160c6c14e9b8bce310a748c5e7053a467a57dc47915f53a2e11f8d1302552e765ce847716a9095612c82551df939fe1718c429cf317742ea85e30bd24c1271ec5e70bba178c2f481cd229e09ac2a24df19f0a3e2471e8df1073a21ca220c3f9097e11023aac5f10ea939ae2ff91be8ee317c43b84e43891a4a32001c181000533fe1058cfe900b0f0440244fd8c1e13f25fcc08b17f138c625592728c8f41fc3234e2f81b23a6a2c4c2850b110d9e30783668a57053c2954529886a14a2623c483188d38a62ba92d49b0f05d46c34e2580ce4c02711c29d258138662ba92409c2f0a6c8f1431586160c542164d4b83be078c0e08d4a9c2b039c6014e1381ce423a708c0552045383e0bf8f32990708dc6414e0d8bb642ca705c5710b260d8c8d64e09822e04548524e07894e38162bb833b07613186190847518c1380e27591990a9e45b46bd4e018aea2f126ffce250bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b422a84b7089913f681287610e12056427e81b509b5164617b842b0906132229ec5f10bd618bc214406d8c22357c31f806c89fb01b422683f9097e1274387875b1f422302226c55f16c50b1e339864680db157c5bd401f8c2e35b400f806d0b2a15f417185f1000a0b1c172844d09fa07dc16182f30a7a12843d291968a7b164c00287690a7a28b409a815d01623fd227ec44d000a35b400f8617108201b42c98595058e0b942be82e325d242ec2f28199176a051407c87a506f210a40768590889b00146b68611003e185c420806d0b26165416382e306be213495e8bb518520b42163c0051ada007c30b884100da164c70f8ceb109a07dc2be82c7094211348cb42c79ada184400f8617108201b42c98e1f19d60b8c42685370afa0b1c16785e319f61136233844d09f933ee2f8800506e6465c19787be858f17c4163853d0c5e4c3c09a9023085933ae30b801f05c6184400282cd087e0d7c614cc29129532e624684c898a717c425087be97e30d041bd8049085d2106002836507f6120c1718dd7028221042c9859501aa03ac915484187f6120c8d883651bae394c5f84809843e0dda3b4ce470b7513462be91d2889b068432b431b8b260d8c226831b0a8511562af8b58889b164c83141a1897e12e454a419b9662314a00fcd6d108220240d08fd3033620242598365089a17a4163801f1bae15f45d8444d86ca066c40481a10c2235b42688543089a184430b82e3215e0b3a226c1f9000a050422a844d01aa391c076922a89a320240cd8d6d0a72119c42584b30c22185c1718769059d066e40481a10c2e33ac65c84d103364a22675c6110c2e0d94974843f250e212e1b28005027e11348cb87d4901306843088d6d0c2e202424a884b0b260d8c70d85390a8531261bd815d1b21212e40481a10c2e23a424a82e3189233ac426884a99d735b400285bb0f1a4b1229cc5390a6e0de48cb8ff70b7531260d086171012125417188e919f633e46b68611189215147118595254a0b2c0c6929a98933c6430885e719620b440cc81452182082477448099ada2024420c0d30182164c84d480986ca18444208809109317a41638464901321040fb8d6d109214dc2be861705c60d9440484671cf6111c6758c489d4f05741224e7b83f218440028465057e391e8e8853d17b318c42de480986ca00148d885d30bc22022424c84103f235b41b28611000a458c73d82bf0b7521061b2843f25d24574233861705c618442a382cd0afa33aa404d19710811f3e317835f17b2041440441a19ada0d9c036857d0f9e21340d084b317620d9c1bc919724fa3f2a0d0cd6d06ce01b43e7884d0b2a164c42481a109ca249e7279290834317542f18d6d000a06842d98d5b124d21266b6806d0b2a1f3c29b8367109a185c1718611109218bc31985eb1c8e4a941674e4780ba041405e8405003a0c3c88b48499ada001403685930b2a06841b387cf109a185c171857d0c22212416782bf1fb6316c63980d706ed212617287a509cd1f3e6b6806d06ce165430b82e30f9e0a749528c5b05951f3e30b82e31ada01b42ca85930afa0d9c3088005059a0b445da927d05ca393c3d2c4671f4d13f62af8ad280db35b42da907f222a15d42dd8a2d00da07e484b406d9ada185c17185bb20fe44543088545196236740364367800a0d94243837906e61e948cb8e471f1a035c7e5803106ce100427e80bf01da212488482c70f9d3a8e120900504853a4601c8a2c9cf7179429c84649cbb113c1684e55827e0462729c1f709fa0fec002813f006647747284bf18a8e3e145f84ca38c220b1c16485391945394697584289c9f03bc725c59109cd391e00285730fca45ba71bc5f523d538d62f2845725d138ce41e842c9c5b165406a4e1f87261ffa70dc59306c6151a708d031171535b62af8d6c9c130f7413280d4985312b42f48797068230a26e6cdcd16d211cc4884dcd88f611bc47f4dab822a20f26cec61104c609946d54d9783ee4ba26bfc3650c22001425683fb090649bc6eb91b10fee050493a4d6d8ac22aba00ac1150029358e71192cc9ac30bb406a4d5f897211bc32b4d5d8c6a109a678c4010f9d339e08691f699ab1af490b4cc5894a3312664c31d12ff12044bf4cc58902139a644c1d3191105962c0816484f712bc13d438d88de0e32644c31d19a931861fd87ce984b06340a44c21818203440d6439f873e30841ce839b1c6530867ac83a11c6901160228d6307360e846b0439f9c6e3d9c1cf8f5a98132e0c0bd4bc984820914074829097873f9488c4b6b8b1e308248fc0a50765005600a8e2c90f300547ee4865802a41d2424c01520e1041e00a81069083005470f483d802a3842416c0151dad0f2600a83c8904b005476a4815802a3a423fbc0151c111f9600a891e8fbb00546ce47db802a2daa3eac01521491f3e00a92768a9b00542a646ad802a1ab23e5c01519111c2e00a870a8f7f005496147bd802a30923d7c01526411eae00a87bc8f4b00545e447a3802a3e6a3d0c01525fd1e7e00a8ce68f37005496d4799802a4ac23cbc015257107b600a81ec8f23005443c478d802a33c23c5c0151811068600a81a08efb00543e54779802a403226fc0151fb1035600a80d48067005401944a1802a3e72225d0570e650e3625a844a86ff17146bd43538af61daa199c32118c2) (ReplayFast.packedGroup 6 0x37dc1a1922503ba275c7e793168a7319cc63745378c2216540fc85448a6b0db410f904c89fb409432b875918ae2cc224ecbed0b69116e07c811900aa113222ad1a70485110630983fb0a79106e002841b108601643cb844105a9106e2b885e7083510662f38418889b001428e851706961ef2220c57113ae448c8e481dc883713ec16a91231a2216da20cc5d907270b441c982ce880309847b0439393ae4b221b3c4f70c2217bc0028cb32566296471a9286861f242c23a88ea85ef0cbc3cc401f803e157c2ac8aaa8217476c5bd40b389060d84948406d8ab2338200fc10b003e02cc03681a90239042e059801f0346007c6b680b30216001420c87fe821735b400f80b305ee06a408542f7800a474c63985930ef1042e00f806d01662d0c25285f1000a12343ff8bf103563fbc91981190f2e4a4498b803f07fe1502059cd6d021615cc00f806d0b7a16d4144857d0b260564176830f023a3edc2579175259e16cc2ea80b302824c5c29f82f71bae12cc5d840b3803e35b46c0806d021615cc2da85930b7a0a240ac830f05da077c30b80b2861f15cc2da85930b7a0a240ac82ed1b0212ac18789e707750c3e25585f1175d042e00f810b033e35b400f8d810155042e036810b06ca0c3c1b3801901ae446c1bb84cf01823f2a1b3d2ad13a60dda187c365090635fc1fd922b177e375a085c06d0c2e042c24a830f01ae0c6e311837a861f4ab44e9837a821713246b6801f0c22001418d87790b76165406a80eb034a35b400f85bd0c5a16ec2be8d8103be1154233837b06f214d40854159800a1de498d80d480db35b40ac8573003e00148a885bd0b6a0a242c980d50346007c6b681590ae645442de8289000a16d42c980d505da36040ef806d0c22185c059836502824c340c882ff10920b3a059c611000a1254948835f109a312419e879701660b5409d803282b310046b6806d06ce35b400f8401061e106c0ac837306c60e4a20dc00516a2393c0d185931c590c3e20084e31ada007c200861106360c3c00285bb03461de2200c1591ada007c036840124da01b40ac8d6d003e10041b28377083611040c89098888305742dd85b5051218d47e5801918120e5a20dc06d02b235b400f8d8108020d941bb815d08ce446c0558c090c6a16d42be86570abe27a425b8aa08803185c24a837306f60d8c6c08005015603ac0cf8400861f068c2ca830e880303543bc92ee82b335b400f81591b0206a4055430f800a06ac06a415982b20c3c0c884ce861f01b406b81591ada007c6c080050182034468784df0c6a3024055415980da18440ac8365061e48ac22d84011f190c3e0ac83651ada184400f831b1b020014187854725d216542f292ab01aa0694055430f80da05641b286111ada007c18d82f70bca150c2be83f11b02119c18e85f50abe187432b875913d21bd425b840f16750bde3088849000a4aac3bc876882b335b4308806d003e0c6c8f780d70c2e23a424a815906be0db41a6840500a60bdc20d8c5b061d106e6c0800505da0bac3bc80d50b7615f40d28454861f35b400f8d81059602ac604863505fe16f217bc677109a41fc6518541056a35549338df082b3035c308800506f2465c9488f8d0faa02f4144830f25d2150c0a281590586391a0f3c0bd241905669868301056a1da2059c4ff016501b603681591d6a16441fd84c882b3001419783410f2e01b400f8d6d1b02077c0ac82f703ce10660d582fd0efa16ea0f3c4c9215e44540f342f78672227c002832f06821e5c01f81e70992042c2f282f683cf0d943b8884b1b6d05660368483197102ae2af8932812b184416682cf03f204ec7de406d803e35b430880051b02077c036809505da02ac690831b03ce1de42de863508522fc42f48ddf094102ae04a806d003e35b46c081df0be218440ac80ab1ada007c04a846705da0b94308800506361de42dd857d1f4d056617685f1000a0cbc1a0841b06e21efc89490ed03ce1de4786409580da007c6b68d8103be1ffc30880951bba348418d8c85007e042c2158373085e30dc2f486350b7a16d4144884d1f9e0b52085c005065e0d043cb8c53016707dc03480b303a1025603685f11ada1844085809501573eb484991d30bc217a492e40959ada01b43ff86110636120c6b6810b0a6e17d420c83ff0bd20fc46b6810b0906119c00f8d81000a02ac604815d06ee0d3c2208159243e02540cf8c5b01aa07e498b44418abe40943ab86ff0eb21c344f48441093a462c22640ab803e35b46c0848308ce077c27e8d810c2200142dd80690a860a24250836f0156016a29bc467003e35b46c091f7085a18d42da84fd8afa115632b81b512a9042e2f88611000a0cbc1a0841b0f2e17ac894930e80db35b400f8611000a179408582ed09fa0ce4036831b08aa10a227ec005212610b418d84558c6a1152036cd6d0906119c00f810b05da179c2f287ff0c22001419c831b0ef216ec723857d0bce01b2085c5e70bca35b43ff810b085610b423384830c6a16d42be853700d9042e2f385e51ada007c308800506820ce43ea831b021614e421482d50c6a04ec22ac7790b79042e6b683410c220ce418d87ff08ce120c1b58d6d003e00143ea84551b02042a22ac5e70bca184416682cf03f21da409d82891f79042e2f385e509fa042c15e85470afa01b681286570eae)) (q (ReplayFast.packedGroup 6 0x2aae00f8aaa94a7007c2af8a52967b4a142074b3b8bf217ec5214aab8ab2295a0cdc4a5033518fe1b291e109ee48bc49940ab81562cec31f8aaa93ab120c6224541867e488a055c541167602ac8bc8b408d57462c0854541815636044ea8617003e02ac6c082db1676001455585ef105a382c8f08019005e0e4459e82870d5624cc2a085991f9623a424a8dcf041e3c625a0cd8113d129462fd85f714a12cf66ad80aa967702ac57acd8112952aae4f48d81015527562ac8a6688cb117c1b584648c7f15c400284ad0fe20cfc1a585e50c7e1ef2480c901096e447232bc3f51a6513f67f88376861f21f418740ab815615644da41b5895a066e307836509060fec6de926e815702ac9848aaa815702ac0cd81a9134d066e555857123b2489418e834303ba275c49985b50afa27542fa861d0eae3e8c27e865703360fd41f981b516ad2aae2af89b293d3157c53249dd951611cc46040ab81564c248ec9225063a0d0c0ee81bf126624ac296892c9267183c6b2445588aa0902475c0e7048522962be9314908315ec5e747cf8be23182339c11108f2187449387590a0a1bd483b4335866a4182074c0e91b09166e6898672882715645a743678ac2156457a431b8b023dca0acc11108f2249a083d181168211ec478401f803e041c0ac835b067e123418d415982b215842ac8367169e17d42ac85611c2224721b3c01f11d618b42bc856102b2277400f81590f9e0d9c0e988410bea249c08888a486cf056400f87cf108213dc2f78005245235cc18e833106ce1efc08883f10b36104a475c01f09ee05642b087cf150a17d428a831d10820d9c08888ea86cf14b41b349278c3a1d6437a86b5228e0a9a475c61d0eb21bd428a831d082d16463cb81dd03ee13dc30885ef209a15141b18590908311ac23c8366904b03fc95645198a3214742f28d5c901315842ac8b9908ea2d3a33bc5791049041e0ac81070ced1a6e06780bd051919ce33981fc8cef1584834410782b2007c30884f7020e0cfc28c8809003e056408393070c5a13dc19f85190f9e18442f7837706c60d7c33b85450b2217a414e869a8cef007c083833f06ee0d7c27b8519260e18d43168159000a07dc629801900a20154604884a86cf158447f410782b2007c4208343020e3f2c1b68366820f007c2f7815909ee1f3c002884106860cc43cb884d0c2e125433b837906c6041c30885450b2318449798f7d00ba4c5a083c01f0bde21041a1800509ee0cc40ac87cf109a185c24a86770f7e454c30881f7006603f408281070af2164417182ff1c3a1d0470a4107803e05643e78617092a0de48a9861109ee17bc4208343000a0cc40fb884d0cee00cc07e8107180a145c31a923f109521362b08f9e909715844ae4841803e05643e784f70c22185c28c849506f620260258fcb043e2fac2a247cf89ee18440028365209a07dc3b881ed1b4e446a3b8c8090a311a6e2f780050a2a18b431a8e32889b07e42ce436797d640f20acc01f0ae211348b28367003e15c40ac85ef000a20b400c85bd050e3f2c30b8d8105c604d42cc8c20889b007c2b883670b7a05641438d81000a20b42da87dd0c2e0e1430892251c1614d422382e30f960252223c4872455056600f857122a216f480a801f0ae20d9c2da8df702b2191c1ed844d1f961a6c1bb8331088d1a6e00f857106ce16d40ac864707ba0f6c493844d08ce06a4002872b180a1ef4421831d0d35111e00f83670ae237dc0ac81a90e5614743b88447063a116c233869ba04a1d642ac86f50fc6105c4ed444d8ae216f400c834324ae1dc20accdf70ae216d42de80050fba17bc1c28611244a382c0ac833105da4b3c5f2904d262e0d943e78636869700641a5844d01b617bc00285150bca177c2ec8e328c7f04548fb441b86264a421c9c00503da1ef428a4367803e15c42f7800508360d9c1c9833f0fe2036c2f285df0bb236ac8fb445b893a4a421b3c3670c2e007c00287dd0ae217bc28e8517067e17942ef85d90ee2116c31f84c90d3639fc171849501f239bc7b7926702222cc234dc5710a3a0cfc6fb84950a7345942da84df87b64a4222dc771088f15c426f864688370d9c00f85710c2e0e4c19f87f101b6488c2f285df0bb213ec20d845b0856119c424844705c632c417291a31f4d111e1c9801f067e1fc42f285710c2e0d9c06d92230bbe176420d8df71f9d106e00287dd0bde106c73f439386ce185c00f85710d3603044258393092a4a441ae849c872700143ee85710c26111c1718393027e20b47a185bc888f03041b092910c2615c46c08c6f0b6a301482180b107ae106c29c84471081212e060801f0ae2185c28e877106860cc47e584df092a12741bc44df81a20304002836109be446a424c1fd22464792420c5ef000a3f943d2ce250efb07b41bb47718ae2001428e92e503d91da609f82d48d37007c1b38646883700143ee857108360e4c17c8c6e8c8f15c48b2463f8d3618fc23786468d3711d4235855916c919ce1308240814f02fc05346478ab22cf231fc5591651150634d8cf286cf007c2b883850c22489429a84f7261200143ee85ef0c2e150431f82e3026a32cc1b38d63092a23a452c80fd020a16462648d550b2118fe2b88e0b1bee067c0ac45418a8206c22c8d2671edd150600f85711c1600143ee8df702b20bb46c08571070a) (q (ReplayFast.packedGroup 6 0x28fa022c823008a05346ca48b396822de2054cc09015202f481d48b1915a22ac45a88b3115222c470188ae85eb034c17a4ac989d614bc6498508958f44b48984ac5817e03042cf4abf9fae0902490c54f124129ee2868ca106422c6a512cb1308ea2c0a085c10b114d288e1c7837294432e74490410b821624042a7918a821724042a7810a943b115c16848f38c5e18b401f930f11e5104e74184131be5209e88f8cf10065208e41188271ced286e6b482051ad5286627b8cb30c5a14524f7cf1902a23a5a4dec9bd0a4a149c7b249bd9e26148c78f49679eda3d7c1d08e3a92cb259482e8da304163b8a4b2cf0721663b424b1c96304163a524b1ce61029a3a624b0cf551d520ab478d48f38776321246bd0511f4a0c0246ac0bf019e06ba2b3cf951e76159c7c345a78b4e3e4c7a485a91f15229e9348b69097e23ca446c0d321dd22167b28f1f0a4e3dda3fed1bd0c35114e252842f190e1ffc945900b08a51f5665b87d50f7d1dee667823517f632d40e091870d591cae2e2841486ff0dfc003427ba036419c086827a8ce7022404282448cab13b46688bbf1a7d141e279858b24c1121e070917c85bb0c4c1ba40cd89da141c901864c802b033446380cd002a11e456582dd002a11ec0668ae9033612944bf8af307120c747738aee85bb00542398ad7019b033416e88a6819b0b7400a84791436005423d847305ba033450e8a21094a0e22066c01508f611cc16e80ab143a2884511897f1062066c18e8a19144a033450f431b863a043461b42dd85ba269a170c88d08de222216ec2e105ba2212170c2dd002a11e44b082e1002a11cc16e831b094a0e244b1431b85c2005423982dd015617ec4b1848712cd0b8600a847b12ca0b7645b801508f2297400a847b08e6185c16e85fb015612b418d86550e56186c3af86e105c10c6e14a85fb015619cc18d8a648e57390c2f885990ffe0bbc925803e8ce7005423d8a6285c30e240f782e11b722b5232ac38915a1121e6648cd08637186c3ac84ed19a21d3c18e87fc802b29a400a8a0485c312942468389176a2f3a0acc90d07c6238200ac8b70ef600542fd89bd2062270200ac617002a19cc395877b01560b8446a8159090e18fc2cb831a82b317ec30c875f0dc236e432a85791bc6074c0ac8a5c8cab2b2432a8ad48e571cac3bd86730156269c2fd86190ebe1b843ac86f51b72235c31f8ac915ce1eb456f48d78c2e0b841b348d58bf63124566477b8e5619cc4d38579015617ec30c875f0dc236e49838a668e57005453546738e56005405585fb0c321d7c3708c5715e236e4576877b11a6185c170819b0ce62b4a3fec3f118d11cae0d88015015617ec30c87590e4e1cac46990e511ad1cae05580150e562b143bdcc29158d1cae2fd86190eb21c9c30b82e1095a3dc42418a7b1d5604bc56c90e515a5005600a8c610ae2185c17080ab11aa1cac2de9151023a39cc3bd90151eda15c42de84d51a0617bc3fe8237105a27bc66b8e3b005e037482f83951ed523560d8801598c2185c17080ab002a269c2f78d030b3107a608b81150f7900564d3861718c2483c00a80ab05c21ff45b584af0156318430b82e1105a3dc40178495072a18fc7b590bd157e17ec0f488d520622b7a5b5c01505c220b41778f71092a18fc85e90fb01f22daa00ac4ad0a8220b419f91e103b600523fed22525ca07fc7b892231dda3c741b887fc8dcb466c3724c578bf6315a630c5fb14ca315e05586190eb21c9c8e54ac589da17ec0464abf957e0e0c5624c4991ae40c45714c29815617ec30c87590dea234c088901b15b930862bf8d82977f074c18e856e975f09846ce433388ea0cca5c2c5d51c79209620f882480d313fc034428f84c60a3a3d7c0c10f5d0cd627c833496af0ff47184047808e434a210c1770842047234cc62d02d3091c34c8244808f00640b4862f008e01246044b5182ee32ea38ac58b0e292d260268c74956709445594b3b895644f2555c2611bf51dce2bb83ba8ab30e743b940e781ce36920dec55903791ebe06387ae94f721dc5b5456f83c215bc5f74a538aee145a235ca5308d611e445e4a53917611cc53d4a3f84d6151a426c0570699212e89581650ebd14b6307836507f6120c51f405b813e016a209c14d1d750d9e24a8f7086972cac09788ee836b0d9430783fb1b7a3112055c0ab036a14b48f0857906ce212c1a58561155617ec2098b51022211e4493923510990d2e002833f095a036c1a58015006521362b08aab08262d442fd847922150d9e055801f0a5a06d431f81ef06ce15e442581a9109a0e1418e85611676294c542452d815615844dc4367836a02ac00f8b49134e15e41b3872b070a18fc18e8561159a14b456c4b49803e06d405589a70af20d9c0f7863f070a15845668b3b1b9a0c74529d02f1679169e7a585a693d318d431685eb01fa423a0dac1b513d206a44254673891a2ed46ec41b5815606d42b08a5284f70c7413d41b58156185c5d180ab109615845d78b5708f63ee43ab86ff036a2efc91e8c20836b3ee43ac86f50bf6007c0da8b490ce61eb45c24c218bf623cc7fe4bf18b0239aa5f2c933245a48c25e7c8d71bb22b625dfc55f16e12ed60a3887707fe42a25d8c4831bb92ebe2af89169693157c5a44b578abe2e4a425c0ab10952d462ac891c96833fb4596847911fd) (ReplayFast.packedGroup 6 0x14e42bc8769013a0a1413a80ab1306027429c85790156025c3b482850c3e1d7c3298275026f1f842d781371e0240a23f0c61f0eae3e8c3f08ab88ed317bc4979296813b025c29c85790482354c12386170352344c0ae8417013a12544748964813b15e428b86130bce1da404e453990920bf429c48498a7209d404b8417015621240d48519130717d467081070b06332a424c2ff109114e604b81a9015631bc3f68518812f025c17e85388b6317942ef8e9a8a73025c492857904824b4427d8f0a812f025c19f90531249025e29c8617012e119c2d89225130623a230ec5831eed16c604b85b10a7202ac5ce8a090bea18743af86530eb2415c2bc810719c202ac120821d24222c322d8c0970b6238a45ce4097931e289404b8275015614e430f875f0ca628545864097882e14e449285790482344c6a982470c2e2bfc24a86131e16179c16a813f02821ef404b81ae961b26744c989991d4a25ba57fc9250af2091c12080e51a262592512c5b11c52249250ac78512b921262b892df25ca21246584a0984ea289229cca090a71263e27b8f0b124914e64c78a1504ea14e40558a2592b6491c4ae4a15931e14e40558a150af20904123821d1c2a146c89584e90eb2415c4ad92af12b928565ce898f931e282619f8c690bca3464492498f924a263c78585df140f139462a498f924a15e44c7811d1bc60a1413a82ff12b625747378d070fc5263e20b85ef131e24942bc824125b2281c17581ce940f00fc5ee498f924a15e41208247229e03944b24983a46248ac6b98beb1f9525f660d822092f312b400c81171811146685b851892930a6c6ef4941a29e3c2c8f092d1196124c62f78c6b0a2d24be96c803e8ad71d7c32985198ad626e220cc4190a2d105e28c80ab082e24bc00a85410352285450b8a07141e3a8490e492f882e24bc5048417015624bc4988a170c3e1d843848a0709ba283a498c0151b02105c4cf47e1956a2a74553858b262915ae4d889b5136e30844d444178a32105c497856b095a0e24225456b925e146420b8941015615ac4988e0c8e2b12b468c81e923f515ae2fd86190ebe194c4dc89b7135248744d84417882e250428c87e10af217bc2b58931252e02ac6f185fb1a6a1d7c329875920ae2b1c66585ad04ea2b7c1208983043a2bfc7d88b34882f1f842bc8de30a321f842bc85ef12624a5c20b847508f225045b3456b882e1f842bc8519128217bc2b58d190bbe4a5c083456b9282105c3f085790a320a542fd80ab0bde15ac5128de312922d4c59c8b4f07061c524a4c47517362e048ca8b988ad74a5c3578648882f1f8420b8d1909ee13a44a480ab0bf618643af86e10eb2415c2bc894112f215ac563821d234a332a4bcc0ab0bf618643ac82950fc2105c68c84e90e9e13dc2f785790a3224c44a4929707ea25e44be8b0f13062c324bec5fb015618643b0870909b925e65bf898316f9105e18e89490a321f842bc85ef015617ec49892971282378c8f0859703fe105c5638ccb1df6081479a44178bf618643af86e10eb21bd420b906712f22c346dc8b0e92f317ec30c87610e120a9476981f109ba2df24a4c7e1128202ac2fd86190eb215e414a8979063a346427484f70e9e02ac2fd86190ebe1b844be83f5129125f65c68507171525e62bc80ab0bf618643ac86f50ebe1b844a49067171a141c6f18b8a929302ac2fd86190ebe1b845a985071bc62d3a04ec57909f61ef404e92f48fc302ac4a480150fc226da4a4c9b9128315044a08d810029250691280ab136e0a544da89af232a26aa49ac5790bde4a5c498c5df1e1524be28c81a90029248e2b885ef252e177c96f45b19bee300c9114519925e489497281ff002a185c28c82851c5203945da4519924624bc49880150a3224bc05585fb0c321d6437a92231b020c742d84931802a14e623392250ae237dc29c492f925e252428c892f126225f238ac1f10e2924c6497899d052a02ac49a8579131e0fd473e8de3133524be49789471276248c4a083831252460c4a2492f8a3224c405585fb125d24c62fd8931131a40c44494931815600543f0c6170b020b7c3f0492f8c361d7c370897b125625e4494c5791bc516c64959067125d146619f85b108ce14622d8c33f20a602ac5d3833f0a82248c91486170b620b7c56c8f7a8b6309d42fd86190ebe194c49889350b620f8c4944bb585be37025d3c33f091a14625cec87f08f224aa0facd1303ea2f225a6cabf1b0a02fc116456b958e15ac51d926116992d065a08c0900a202a25cac1cb0f7a03140fe4b878112021405c80c51d612de6014802b0a012dae0ae80b104852d9e487890d1222260c4574b5582b636bc1028dc2962f2c5c5c38383174d2d2e7f28bd49683362490f4af395e62a8a589cb4b0aba2d5237dc6070df52bce4c18aa495db11ec9694adf967e0f8c58049dd88f223024bcc9791b7224f2139c38304e5260655e855d156125ce4c0897107f225ca225cadf13b909ce139844b1b71260e90c91bd1b710b86170847b130526061fa83f313012b9e37986bd05651bee37d923c95bf11ec23788bc930711cc4c14ad991aa080256bc38316052b565b38473121d2b4e94a8de095a32d2c23b8b94814b0eec02780a5076203048b84acd8622423216ec2dd076128265048a0e901315cc59d461d8c3a202430d4a3fa29e)))) (q (q (ReplayFast.packedGroup 6 0x1f8a4c9c0050116264604490ad10f5263e5d186488e772c5c39d41fd86860cc40fe81ec931b0cfc0f485148793124481340a98bde17942ef84f90c261e5c054803283fb04fc4b683c903f9146e2bc84fb03b2146a475c5e51ce2128222ac8eb08a921be25b901d20350bce43782f292db184c4b644c7898e03523ffc29d0ffd26262b8897d8bde25f431b49838afa48c24b7c5e905360a74728842905ee04624b6c29d25e125260a081911a4a31324a0cff3072924ee24182f7126b045c1a091f6925f4a9c90948fd8bca17a46b1489387e6180c7a847b58f6a109a1a3c1cd157d016e1a3805a8fff100c76d42438112021412147ed8992159a3e5d2d1229e0b323d5c0cf01a21682179c2f31a4917ee0448edc85ef0bdc3d5426da06e3ccc690408d802a0086055808d04da0ce4010808d17f609b4010808d0bf615cc7db8339212605d440445fb8bf626da3dbc15d09f91de619c83b284db008404684af034a09b42bd80a30c2e0b7c1dd833d1f9604d4680814a8b7f248c41e4479a28a32d218dc573200d09b64db85fb11fa00843f681a50f6e02342b9826d111a0bf43e585b884db0234010819f0f6e185c09d877904da164c8e9426d8bea09b430c408d800e074c010847908ce023487f85bf0c361d6469d831b25f9023623c87ff11fa02344494479800e074c3ff88fd0c3e1d643938d3f14ee008455284791571248e018910e91fb06a401048938c2e2bec697484995da277453f47ff8042185c28180070dca346c142813b034a22343e591c88dcb077c0034021802a02ac010431986721ffc6348eb50632279c1d94021924a44ac3af80210af6256c0b2895d004215ec37245fba2561d6439390e51371114e2468452804302ac010893b0bf621140e98faf09da25ba14fc2e519a900862fa884503a602ac8958faf0eb2171427687270d6a1c344a3850d22f60dfc18e810d12f6275475a898d1312264c010839b053d1f863f08168908b001c4a54815864210523b4d0f316291d3600b80d48c3b154c6ed45b189fe2522278c9e12065025614e8094816703040594073809e01ca111c183044501c6027807089df0a6c40a4323865e2d220fac74d1905032687d899e800f02ac04b912b0eb21c9c00380c911260c8c27781f5109211e6895875f0ca61d64393847907c648740eb850d1a760c740868c3708ce38dc54d41f589de44ac3ac872703ea16c2277d12b0eb21c9c55390e515490c8e5578a7322561d7c329861c83eb44ac3b087090eb21c9c0eb850d1a760c740868c37153a119c631410f962a2dbc23790f2811b17d4888912b0eb21c9c1bf81f50eae3e8c3af86530bea23bc3b48847108a2b7c0eb808d08f63c0425d8d831ffe143469d84ef09e2094413c84bd0646043c7e048938352001a2d8c84908f344ac3ac85f506fe444454141f5a3962cfa064c5411c5205742c48285229e04aa003c0c9000e44ac3ac872703ea11e42d890e512dd16c689587590e4e4394449899308f60f8c71b898c83eb0324003912b0ebe194c04b85b112d9032600385410aea0a1489587571f46255438a8952800f025c064800703ea255a424c1d7105b34fc53b41f5a25607d43ac44798bea44444ce437f8e4e0dfa003c957129a44ac3ac872712ba253c69c8321000d03262a08849019220b42fa88b914de11e408881d7124d03264248541105a253c06488829093025c4ab482d8aea0a142c48e29179a453c072817382e619c2412cad508de11ec47e476997362c741998b528e2b466c98a46e5850a1b9230ecaa1243a2ab22d8c991132e48744ca45418b62150400f912b0eb21c9c0eb8d3f136d07d639381d71a76143408681f48b63025c4d94541815615022afc55f0ac227da2a0c0971366185c16f853983ae3bb21bfc32106fd001e2e2800686cf0c84286426d8eb21c9c0eb8d291a7e27ea0fac31d1d6904ee16f8300826f08041368300813b3244656820717bd025e04b89291049025e3b48097013a209409b833f241e1c5209bc367012e04dc04e80ab0c2e165c0838ce105c6187209bc367104a15e404e8097082e02ac30b813b1a3207d42f385d909f60b8c09b82cd04ea248a09dc825012e185c04e83670156105c2f78343170e3c2c09d87bc86cf209404e8097082e17bc30b92df06ae20b42ec83670b6223a21b3c09d104a0d5c41692df012e105c05585ef0c2e04ee2ec854105c604fc1b340a9827e310a04ec7690952025c20b8617013a0cfc1ad838918d20b8c1da8d2510de4a9204ec849012e105c2f78617104a15e404e8d190bce176427d81f505c6150429c8cb1259a04ec0544923a5a2090204ec769104a025c30b88490952105c1a18ec91e161ef478585d90af217bc171854103ea2504658813b013907d60fa859a9093248c3b44825812e269a3f0c04f16991da604b894a8b6304fc2a0c2e30b6114e62cd86130b6232c40cc80a9a5a202768a08240812f105c04b809d09ee48a46b98de31e1618d43168331067e184427b85ef1d921efc3cb882513d202a491f451983ee0b5204ec097013a0cfc28c85790e2a00a404292f48a33027419f809721b6150405581a9089614620f4c5e503d247da04ec097015614e46c0809d04ea24d44c180970a72360404e893504ea02ac09bc61f0ebe194c09b409d8a72105c04e82eb0af2073c120409d812e) (ReplayFast.packedGroup 6 0x1940c686431cbe00f42c78ec5028603c401681031e1e06045dd8bc91df9040e0c68143004e0bf417a878c809b05c48398f1d000a38ac0058f1105ee397c01e896d0862063439a829b055e0c2c08182d31e3201340a98dac855f3c4c9928f150f361ab402687f484cb09941eb82ae85ef002c788805712da05c478e80050cda00c412a8fef05ee4ab2336c05720e60b4a2dfcd1b0b7d095607c881882e33c745b7800b1e222ff494c4107820e2882021c0dd105e0242005ce2b07420c7400586cb0fd22f746d6805f0742037403e8c9d193e41cc7878b7d17c619b487386cd0e620fac26a85a314e6010c672817d031a455c74b89ef04aa05341198e5f084218da021cbe30cc63c3c5ee8c9d193e067c3d086df04aa09741198f1f0c6e32ac3cf83d702e2397c78d8f1500863b1236fcf0f01ba01f436f818503023a5c4f88ec496fb41cc7878bdd1b5a017c1d080dd00fa2dbc5f186630cda1b341f585a3051a1a6c12486df030a060474b90391d891fa604583b30fd11b2e5be800b9c562f5400b8019009601247668e5f1e3a14147bd83a10082002c3658f130d9e0dbc195840d1e311b2e3338be280170e84020834f060a002c19489bd0d961e7c83d8f1b100a10f42188bef98b63a5a5eec3c507863c7c3cf8f1a97ab2dbc7e546c587421b125e7c15d1c552f361d08f16979301f41358f1f011e09748ac41038206113c62d4bbf86de3c4a5dac3bf1e292e9e64e8c9f0c6d2e76218880493f30f144fc4b6f81d636b40778b6e97370fa41cc866897330db46d64b8b86d63c625becdad16df33fc7814b6782a6397a5aac399073a2d361c78f14969330bc61686368703028c1c04b3f8bde47d24ffc7db196911e61428479239127862a2854907b63fea23ccccf1bd608d2169c79705a50cd64f082c78bbe15e419d851484d30b1c01f422fa2d240ea05bc22f095e15e405b8930845f022c59f40b7895e17bc2bc819f226602dc11a828504fa18dc17f87a108f2175c2ef86490d0a088431283d30a8627fa05bc0a3066a12bc2f78579045e02dc0698269259e47d259fc33b17dd02de2f780b70c6d1cae28586f10e552c765d18f76962b1cbc14a8db4961b17fc2c091f88e9b25dc046889689bf454c8b5415b9e5a3d141058dec8203056c4b240b589ce18d42de874d09ce45bc86484a9016a04041b984df023a211413a80ef050a0dec0378fcb003600749818723112e0b8c7338e730412397a3a6c4e70202137c31a85bd04ca0dec077828b03461d347e544df87b60dca080c1010182137a080c4e70c6a16f48b784e71e7212a4864811d016a2114995826501de4a44185836d0e46225c586810101aa36043e44b0d83460b8c7268e73042a35ba05ad16f2656392c0778b0d00b23ce4058837907b60c2c391826507b641cc58a81a3031a02d417182cb162f00545364b15820203546c08d2a961b392c058837a8e6f12e439b8e6a95ff22bc45483e311691226244849315a639d2513c01b1e9d28060408a0093ff02ac5d649f98b4a0faa47ec39d1c7520960ef8c910f97075c4fc4799870a1d561b58de48b2b074c00345938b8e34e22a0ca53012d14e605590fe8a3302ac923441f886a10f475d43fd8bd2176c28c41d983b6076401943cb8ae216d47e883d70cd2210a191c39b02c60c1c615431b80ca020c1e390ca844b075c4e140b98a6a0e12015c0ab011a1844015409980b2014c0b4402b813215d401584ad0be202e430f87590e4e089418e82f3a59610b2112c1d70a1902e62ba84ad0be2119c93d8c37187a178418e92972616209204cc31b0a06077c2a0402b822a045c18d808d0be2140c30b802b083e026417180b9222a385c0f1879b0b46023428f8eed044a2e143e542259eee3dac1e58f37215a06ec11240b98c2e140c046831b0056107c04c82e30be2045c2568d031c2e16cc0f189ff022e3f2c05c83228133045408b85f1144e16542c9809880570c6c04684ad0a06185c01584270bc20bcc0038e0103bd0bce256842707fa0fec2f08115022e17c417188fd03ee07e43cc8fe70172030c7de82f28057045408b831b011a17c42818617083a14e451382e3222a385c01587f7249a00ca015c02b018a031c3aa4a27822a17c40038d1b222a16fa29cc5f1011a045c08a841d0636140c30b85950b26026417185930b2a140c3aa89230a7127fe6e98eed04223d023aac41d0eaa12349074755822a045c2f887f70f2e00cc3df81f7259e289c8dc4099800e346c0ef85bf124636a496780991ac10c6e18d89ff231215cc3aa86491fee16f24ffc573095a17c42f085e923be350404684a103ee3eb492e89fe893b12741bb446f88de463a57dc4690972322a4f0c5ef13c12bb62468d208a67154c275853293bb0d943078dbc90071a0483d843d079a200c83240cb81963f9205ec1470292006405e8fca82b727740ad8aed040a2d5421c8d7895db368421c8d7682b7056c108820b1d192b5677a8f47040a3cc24eec9dd08723a3c7428d7c86af031405c918506ae0a42539cdbf144b033c4fb4a1584062854512814f02a635f41068d78944b258c6d9820d1b892856209814f02a6362a504c1c7218608fa4fbc0ef052110ae86c842a93c315dc7d549dd96aa3b7a4cec05f00ca372a02dc11700b5265e2d488a691fb176c47e425b87ba096a4cac8950b06)) (q (ReplayFast.packedGroup 6 0x1040118b6f193a327c0918f1b0322138478b811b0c4636b405d80791c560f148f48d851e3e1d7443c87190f6a01ca091cbe91d8a024478c802309aa002c5b784371f6a1a2c7f486d10cbe11f420381af0082002c7178121824238aa08fcb6f012201341a7873906e90136026809104520de2026cb991e2e01347158b550177002c439404d8082002c78b836d1b5a038402686ef0cba3f8476690dd0f6501360208f1716de361401184d501c20132048c0230082048a03cc04100461354005811b22e61f1c3984041808205d4715404d87320e9c5da83e88083188c0208f11004636b426a8f17009a3c7202bc6591c5d013601a80d9001601347178399073a198478a86cd0cd23ce41de8f1f0b4a0fba020c04101b206b2020c0571d2e2f34020800b16de013438b8dac80af05b47628041179a024433180791981013671780d9153100961ee80d4804705c47888f17004a047c74b802307820efc7898f1506da022c5ee87b28047013478d80231e32015c218843901763c4a02bc1711e22015c012823b1e2604cc0bf8ec502da42fa11dc04d1e3606440b88f111e2e002c5b7836d07b23c746d6800501c20354124879304a904ce0118f191e2e002c00081330cb2188c2438dac826741ec3408355001e04ca026c02504763a5c07c8171009908ee78b80231e3209946d6825f047509960118f19086e049478b84d7096605c4788800b06da117447b423b886e002c11d8f1c84bf002c3408fb504ab2fa4762423b81c20f0c26b86eb0e0e0fbc2b0847e82e306b4011831d00de0dea08dcb6f07320e846c28e2a80473c5c012800b16de05c4788805706e20dac6d68f1304760e5c08d8fc91e3603c474b843d0046419211dcf171b5a0384789800b02ea38ac01a8e2f0cb2196c87380910d8e0e6478a82551d2e200c44f8f1a82e305c40d6c6231b5905c6012811d001605d45ae8e2a81770f647e940258206009468b817104760cfc78e8f17001602ec1bc922b04be0e3c78a839d035902ee0128171017608ea12fc8df11ca1544470423b9e323c5c0058f1106f60dcc1c78f150736237426b8f1b03220f6426590db1e0905c64188102804b3c5c2038b6f08461074788848302e20e6401281af8e7236b20d1c1a3263e24620d1c551124100960058c9d193e038401d91730cb6198435986cd004a0c9c1958f1306060c1c78a8f1d01160c4c4fc85051e3e3b345ed853b107905c62118f111e2e101c00581a31e260c140d782291b5a00ec0b8917284532dbc39c41af88463c441d081ad9b0e38aa0d1c49108463c4478e81a307362d320d1c00b015623920bed17307360c1c0b8c8690cb5040e00584c924ce3c6a07fcb61011a1aaa026d2ad1e21009e08e811901fe109a005cf170016009c0ae8dac804f009c026800b16de040c0d784e5094e3c646c28b66820701340058c9f031e06340b88e97036205341808bd31cbd009e5b7804d020605c401381ac82e3002c0ae818d1d2e01346d689ef029a397c091c48d0239009e08184d5009a009c78983c10016327464f81a3024636b4070817113ce364c8e18e5f07320064029814d07d23c4474b86ef060a0514863843106a905c664f8c9d00160134091875d0c6e08ec6e0412381ca3f1c86b4103801605740138f1316de01340d7818d1d2e064478d843d03163b1403f818f1e1e05f47f581b111aa0f04032800b193e36b4070814d1cbe361c4f38bd30732348c7818ab3049e3c7c865859f218e1b6a026c027001605e40268377012b327464f863700a62dbc39f83af195e3702026c15d0015009e005815d0016327464f8dad004e013472f8d8713ce15ec04a804f22b502564f7919300d7279c02781751b0e0e1c1f6404d9b5a009c78880e1029a054c74b8f19089e316c0c9802f1d8a3c740268bb706262fb478d8f151e3e125c1cd8c670dda27e2026cdad029a3a5c0c681531e32113c0a48c5b001602145b78363012a1e343d940278016327464f80271cbe054c5c540279b92361a005ce2b009a062c76281911e36048c0138e9700163c446d689ef029a397c21180f7031e3c3c0b880c317ba018406e8c9d193e040c08e8177033e2eec2d9806b1df9048e0058f1101772dbc5fe404d804e3a5c0b8800b1e2238ac02680bb1e3227bc6d68f1d06da048c6548f0e82473c4c21c800517ba018406e807d030a048c78d879f1e3e26f444890c7079d048e78980dd09ae040c5fc8f15073a3efa081c6391e3d02ee0058f1102e2009c74b80611c5603745b78c9d193e0dc46d6814d1cbe41cc7878103035a36fc05d817709c63b1431b8f1b01ee08a2081c00b1e22009c74b83711b5a053472f842300ae040c0d48122820705c40138e97193a2dbc0058f1106e236b40a68e5f20e63c3c0c280611c56037464f81af02da32ac76280f702063c6c114c3c317763bf412f82330451040e06e807d16de0dac78983c117763bf412f88790fb63c7c78a825d22b21b1a026d0730595009e0268103004e36b2081c18d028a00645ea402782063c4c02683b51cbe38ac0b8818d028a009c5ee803d02922dbc78e801f055e3c5413289bd0a8e2adc3158be1125d0abe1ce85590aae010a081c04d076a397c0058f1106d60aba026c18d00163c4402686431cbe040c22782af9e32054c5cc41039c56063402681710286009c5ee80dd1e26) (q (ReplayFast.packedGroup 6 0x114422b8378801f00f401b896d1266002c00781db015219da007c037126600f40fe8f5f0086000400987b300160774905805508c6311c7398f77158e10347b8844f001e26d2021c03700261ecc01e896d0c264c4416882cb0cee1f74147403d806e000415480130862021c044807b010a022c0028e3b1ba63cdc7b58ec701b2094c01e80431d563ddc0bf80f71d8100f60098037126600f40008089000a3cdc1298dd3010a38ec06c80871d8e022c7b58063202e10c4021800f132642b422784590f3a3dc47ba847b0445010e06380c5006e24cc2d0403d811600147b580851c7601d41ce8f6c806f002c0098431037e00dc28f836517ca0aa44ce803d010e0224042808b000a38ec6e98f371ed63d8c76380d91e4a0f1c36c90c71fd204e475582c91eae01060c08562807b17bc01b84f7001606fc5f28013026a4acc1b2877c806f002c85e8d0b018a06fc0fe87491a2200dc28a85790602269a01bc00b217a342c06280cf037e1d246898d11202e143c97680a9027e01440ed8037007a007c55b8557140500f671d8f571e823cdc001903b1d8d00de89185b68017004c01b922325be48942b88343001600f43fa8419027e2e5201ec03725be13ec9128013007a04ac89185ba807b405c6cc8097006e489455b92df0bbe179400985ef080200f406280c710f616842c5854a807b00dc96f922306861ef480b8037244a4b7c2f285df0bde10042f3800b0bb204fc8b382d48017004c01b92df09f648940ff800b0fe900363df800c806f366404b90171376405c6cc809700264784785857909ee166c011cbad0b2e152a009c01306863f32009d1331b32414c80b8097137500462fb80ab0ad6186a007c0111109002e80b82de8003003c1cc80131e22000478b803d1e2a0e747158e15193e0c2c029800b00f236b40118e5f006e03848be865b0cfa384c76280f50226101c073834c801f002c03c8dad0046397c01b8f1701c245f433086cd007a3c541df8f1d001e3c641f483eb09ae3c6c0c880408027003c78c80231cbe01e46d68037007a3c54005840d02fa3c5a007c0791b5a000401e8f1500160dac78b8f1d1e2203848b9839b060e1f6433086cd0aba058a000c00f1c563c5c000801301c2010a009c03d1e2a004c789812d22be19840078e2b0002008c72f800b20b6010e2478dac802710c4000803d1e2a008c72f800b002636b401b80430122064c762810309c63c6c78b8183092e0384313404386f2004e218815f000301e474b8f13007a3c540118e5f001636b401b8001002604b2000cdad00023a5c7898431087a10e478d8f1909c606440118e5f006e00f478a8f1306120f1c0058f1701c245f432c866120f61b243668f2507160fac2bf924f1e3d000674b80011e2d004e36c915f1fd2198405692d680030e640118e5f01e600f478a8f1306120194041800b16de0e741cd8e2b1e22014c70a8d0f1c2605e4762817f008603840718dad1e060dc411882371e323bf47668439000206ec009404382fe008c72f80f31e2600f478a80430d0642d4840831b02c2092424b8f1b03221e2c1ee8f1f04a2095c78182311df9010e0bf80231cbe3c4c00592d708723c641b88094808300145b785ab0b4a3c0c7048f1e807b3c5c026800b00863c4403c8dad22e61984366865920f61974070805f00e6003c715803d0ea202ec74b8c5b0326063400c8ec500fe03740c1804081bb0f040458b6f2196092406a83d71e3e28042c382511dfa36c4781839919ed02ee1e0803d00e6024400580431e2201e46d691730cb21a0432e80e100be2dbc8328f1b09c6355c3ed8ec5049201fc0bf90ca8123008c72f80f101e62fba039c0431e22002c039865922e601e46d640738862010c788803d20f61a044028f13089201cc78d4079801e2f3a021cbe7001e38aa020c9e51e3500f601e804100860db47884043807a010c76280791e36008c72f80f5001e38ac78c800b0eca19ec340852b0121010603c8f1b1e323c4c0118e5f00863b1407a800f1c56002c0208be71e2100f603c8f1b06fa00f478b4091891e3a5a03cd24b001e38ac1d583a9174d010e78b8f19001e38ac0218f1b07aa19ac78880231cbe002c4f88e9701e61d9433d907b087601367f88f128087003c715816f001e38ac1be8f17007a3c6426b84b30046397c07283a707523c44795840d09ce25d201ecdad01c23c6478a80231cbe36b401b800b1e2e135c1e1917d10a61964330907b0d9a0fa41cc804d008600f2026d07b1e2a0f4c1eb8f131e3e10d42c183ce80873c6478b84d71b5a0f0c00580231cbe00dc8be86610d9a2e6a01ecf110a520e3c789400f809a3c5c7888be30cce431c0058b5d1b5a008c72f803d00f23c64007840b01222efc5f186670d9e431c33183a100fa01940218305100a1d4419486410c0607542a78297191d02460118e5f01e603d474b8ec502d6064c5ce8f12801f2f8c333867f01ba00f4362800f022501e65f186670cfe03742068765001e1b12021c3c10742010a039c0231cbe002c218844f11ce3a5a026c00b16de2ff43948dac808314a492287648047008c020804d1e2201cc74b80f91e2e046c03c90a71b5a02ec090407992fe0ed2039cf17045236b403980fb1d8a047c789804d1e22002c64e8c9f00f245cc1e286591e3e1a045ed84311c1d01ce0268f110122) (ReplayFast.packedGroup 6 0x22425685f5225614e43ac87570e4e0a84066408985c211ac11d85f5011108ee18e84528463450c09084990df5068e0d1891d122a156c55b42298f1e286c108820b1c91089e4e6889b08da272a112c3fb1b79088e95b903283ab4224454416588e2412208dd12f172d044e45b88831132075405b811b118e059408988c908f222e20b2c8990442230c0ea80b7023602b40b2422183aa02dc1118221119205944634223910645e444c41d5916e06a4441411b80ee046c0ea84f11185075603b811b0d4e154c462411b918e089c46488bb044a046c4618077045202dc118831d0446119c80985d703a9088e7fc86f31f46088a118c11b1186075431692e68453089c46488bb044a046c4618557118a454c45c8229063a0e142bc88988453231c1d18383117d089e08d88c30443231c03b8073117202d411080b6844b22f480b80768237046c2ae88c8823701dc45d8553202e231445e807724fe02dc25c868908ce136c2ff807724fe02dc25c871d0e361bd47d191990c76134445c40779196046c4648561044a1d5c7d1811b119201dc45e88c704472c3445f411b9132360445b4077919602ac08d88c31196088c46480b5016e01dc4634223919608943ab8fa30ebe194c3ac9057044622e43bf88bf118e0e0c2fa8581240e31fc2b4856d0b5a16bc0c484f507ca0f846094225a256232a111c11b1186232c46380ab00ee02dc8a98e07118a0df4867411b9106232c055912b0eb21c9c3ab85f5044622e41bf88bb095a231c08d8113054202dc24080cc844722dc46580ab113244ac3ac8831014615ec39388bb03ae34ec3ba8c23035202da0eac88303aa2262110c8bf00ee232c25b838320b2231434491d908ce0c7489084f1117505960b288b88227044c4648165a01e22fa089c0771196405c08988c30ae201dc46588bd097213c445d8c4f0e1a195c45f411380ee232c26a8899117e12dc1c184c520b222ec4628e0123e213246a64077913202ac89587571f4601dc45b88bf114a472203bc0ab044244ac3af86530446146490e8275113201dc46f877b111d01de1108223015644ac3af86530eae3e8c2c092070b5a135c03b8899011a05942bd8112844708842fa9111122d01de05588d30f0e01da110c8c9015644ac3ab8fa30ebe194c2c0921d262a2264445917911b5009e013842e83fb3b9404b41d5895231520cbcd992266065a0e2c5d92161065e93f8488817302e46f1418fa17a28220c5c18f1291059e27f8d96805f40ac8418b8300323f34325802f259e034c060818b007e347c342819702cd06ee43e8ad0836b120c0da41af803e44aa0d6c2e5027506060a68eb680871bd4386804280e7405c0398d9882fb324c283417186620e120b1c5950a71057e1fd893a816f05f45078171154e06040af8aa1016e2aa4278901714fe230454581630c0e0fcc0978859154626c43808579088a0d3c6f2418183022a840afc17d11822a940b88aa7141e075c872815f0e5e29fc35d917e8303060c55484f10301060e0b88aa702fa02da0afc17d02722aa4353815e830329fc460901708da2a2a09cc13902fb05bc0b8ca631b0226c20b7c16f15524224531416f94c625540b78aa7095a05c49378389021a31c45504171954e230400f8a8b25f61d5c7d1817123fe2a520b8c581154905be53f801f11822124088861f136225543ac86f51ace41dc493831d03a62fec003416b82223e2205bca630c2e23045078aa924321d6435a89b10af205ac5518955016e105c0e9917b02224c1c53f416b9552298c010816b15422a9c0b188c082d72aa450781f113623b841428757053e04ea0b1ca0f0a3e058c5798aa882c7405c50781f10c0a4a84545812f05661afc42c84f114fd057e0af8aa7141e2a8c0b0c1f103ae32520afc8c1141e2a8c2788aa1101e2a2c09781f10aa6298c4d891c9184a216c74e41398042298a09bc6890ae21d548ec40738676454c0394133a18604da096c5830aaa47f2091c5810e6d04867cc923c823f15c44c6411b9a7e231a03bc5f50c321d5c7d184bb0eb2415c3938d3f00ee363c903878507ce06ec25e8c128227007c30f87590e4e165469f4103867e12941ad848d00aa009a07dd14b05bd03de8378516816b15c42f780b509ca454407b81030c6e4a9407d410381ee15c405a85bd09ca25f207dc3cb007d03de2b880b50b6a45442de84e501ee17bc0819015035218dc86e80fb24d5040e1638c54816b15c42f780b509c21f942de85b5011608842d940b58ae202d42da40fba0e600fc1eb930e81ef15c42da80f71261031606280c70b4103de27284e1016903d64de8b2e8177070405d40e58f9631f206ec1d7114102ee1138cdf21f102b6257857b070102a61b2860f0a5a120c3b340959d66437a048c705068a1b8c0f440898156334203cc5f9015611bc1be900280ef16047b4407583e20002039cc6f016215c44219259062e1272028c4911019013672c8e63040e35c2021c3f504f500f62fb87fd0a6100de01b822503be0b8c77640378abe2722007d0d100ee2192005c00f006e000480b8933003e2adc2938525007a004c09a8613001617bc3d9820f1b9637541b0804303fa118c3ee8e5d06f5010e30981c3143a3f92007c043028200dc00987b3007a25b400787dd20e61cd2007c043002604d4309800b0bde003c0e281c31fca))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6013920524f604542568e51065e009c256901318ee18242ec85dd0bae02c400484311f8a409c6f0837901a603047f3804d03a204ac1198249051902c601384ad01624364213851318f502c601381531246000c02c868903c606fc0e081b7004e12b42f681df03a6409c0048431184a029c80985d70be631dc700875d047244cc3e98ad30b2e10c41ca80b10202159c79d8df504961d0a080c431114e240420f86ab0b062b22058c10b1b8d009e08081ab02ba012c05884f11a961c840139205085106ae1bd80a7001210c4809860906f23fac3b141979f8a0bfc50a4101832e10ac3118fc5144e2d0c0048431204e21dc05382ff11aa3fac0fd868906d204020cbcfc505fe065c05390272026182456c404d8bda1a2402641978d5e04aa0a8c0b7014f029c31a81c518ca409c00484311f8a065c05e815d094a12a400182ff0356091c5fe8a230226047421888331046089c0a841c5a266065e0cb80a70c5e49fc00484311f8a409c2f681ab038a013494841c5831e3f120cbcfc5014e1294254811d0c6a49fc00180090862409c85e82ff03560dec94882650b7a080c1988bed04ba1f8c4ca827b112905b63a99084814f029c0d490130bae315449240a7814e06ac94840a79f8a0bfc17d927f001210c481385ed062600fc02680a7003a248c7e6812a814f05e4273404d8402034c0e440038006129c0268353001210c47e284e72016134c17d83d5007d013681380090862000c612804d014e05b493f8e7503560c6484e819706262edc00e832d123d065e08e88331f8505b60d48002814f065c001404d832e077a001c04d000607140ef40038d12013410d800302da00242188229014e090c2b991d305124a4422d83db003a094a121d0271f8a430c17c8009213a10c434d81490486395c7778ed11d260ab412e40a7809a086c001816d0012029c121c29f10fd08a62bb8c64814f029c4198e6904263a0a053c8331cad0136114804d22663f1480985d921620dec1d6833d05fe352a026c57b001201340ae824701da2ff421890130c12106c0ae83b2809b15ec10d800302da002421884c918ca002481390130c1201344bb82430aa61f8a026c609001210c481382af014e075c86186ab00990abe00484311cb2395c933829f88da11c453f4243886225dc12e912703ae181c14a84ed1a7e1c944b9864c845315ec63d421b80063f14257874b0436028c17f8c092182333a10dc11302da1d2c8138009000610c4612821b0452077c0888a7f08e23a4c09789a08453075c4ec80dc8437077c21893131cae38fc21b84c91cb105e61ec8722800705b47e2811d0bda05e410d8009000626c4238811284370bfc667400382da047425786230e96090c00183532625000e2f68179000604720bcc11d1986301486082c7029505b686c903680073f1481382fb05fe05d40b68eef12ca3b8c7138ec3038e000c76c4161822246cc86f4153a1b2407a0a8c1df1c8a395c09789a2829f35ec2e2881480131a240bc90271f8a058480b8229043624fc0f8829f2182051c85e8721001205440a782ff02a505460b09017111100260bc902702c2405c114821b03a624fc0f8829f2182051c0ef90bd0e4245ec6b58e611c821adc0a886e111f200243bb861c853f074c037893f03e20a3c4c24179a02e05e210dc21b0c463f1481381610436289c14bc1ff031d086e8138161202e08a46128889130e26140eb8553127e07c4147821b1ded0a3e2a986a08453404c2ec828f202e3c2c114428fa02e05844448fc5204e42f40b084f1023a405c17f8c252266285213dc55703e23cd20e2c1c5202508a60b0892c801323ec47c85530011063e17f812a801322b447d88f9001223fa031c0631e5d029e114868703fe08040c7858d0036029a0a9c15312c5097644081111279053e6d9814f184a35e20bcc98702c305e40b091e70487175c809416182f21a240b09017204e290414a88fb1612404c2ec825704862ca4088825516da15c4421833108b509560eb8321054e1adc35c86d70e55090e0bc90130bae1a240b090171c02278a10dc15102a638fa0bcd1b502f1086652b891d17422d3c0eb8111162a29ea0bcc21902c217b480985d70c12052c5ba88fb161205e45b6855d03ae2dcc3a381a907c62d920bcc5ed02962c24278883916522d945ad811102f108660b090130c12278a0b0c161202e26b20bed20b1bc1058612a8fc5204e058480b90130bb20bfc28f815d031e44cc785817d0b2e155c2c18f351df608147a6417988ee0f8c437400983e20a5430284eb03ae34e4392872f0d7a1b4c35186bb05620acc29885330432086c8bd818504ba161413c814d0011058612a851f204e405c0bc8579184a165c0be85570b063afc6fc8f9302a222b40b088f882fb290c5b88b770aa6075c0be8ca082f33f1417f90130bae17b43b58bc50296176480b851f204e090c0bc8e8b04ca2d4433b4265924620341bd425f82ba1d4c1234257817e03041448f0884ab147c0d2929104933f1480b81a5049200741ae82539f963782124cbed05fe16ea11dd0c1198507f619092551029040e1f180b6819b05740258da88113112c2358089019a119c252903f18a9033623381fd0206088423980cc8113022453280890352223c2398984811302245478473118d03360d489be811313b423584670156) (ReplayFast.packedGroup 6 0x3d748f7803f05de46d444685d707f6178c2ef853d207e277411292c706da47244c7401787f6184c04580c30202005c418848300460cbc01685df0a7a0e5401f806f0c261d2402a846505a211841ec819d0e42133c05fc1a905c5015602c861300a901be02c861301be015609f8fcd029100b600b85f101160404011861307f62f0a011cf5d13aa436c31780551a9e366c24183fb1caa037a00bc1010116184c1fd85f100de005c014808516f21a642f5401780de00b486d832f07f624d40118115002e030c30985f1006602fc689903505c618b47538134817f005c061808b0c264a1c01690db002e030c04581410c260b8c95192bd22822ff46e0406f805a436c19783fb126a008c08a80bf00de00ca05fc01706ae17ea016c02309060fec05f84271ca200b205fc0231062184c1fd85f10c6a18bc06d4023890620c4080808b0c260fec2f8926f019a2754220927b0c6a18bc1a080bf0ce61f3c06e4017890620c4080808b0c260fec2f880170232353c011926f019a49ec31a80dc80470fec3098119002e04040458d4f16f2366c0af81cb0906008c16a846110ba0bb41b08152804717c408c861301160fec00b81011a9e2de46cd815f039a16240e580c3034a1c5c41880070045046624188310116184c1fd862d0bbe18bc339853d084e39448f7802d007e045488382ed05d6131c92987170291005e24188310116184c1fd80df176204fc00b85df0a7a492c09580eb0e2d005e24183fb01be04fc418808b0c2617c465b8e1702a2005c0af87d51ca218d406d401789060fec06f8141027e2ec400b80c70232054e0d484ce82a349bc4ea8635068219cc019414982560c3436e40db81b61f82095c13520aa00fa080c3fb0c26311c19f848318d2436c0808a5524a6064442e4101867e436c6238831011604046a784fb0af21f82080c62f071100b6016811881bb14045a580db80360d1a061c4850c26404a050c92302d1022e14d808b0142120c06140a187f615ec0508d7500aa05a2061c3fb1ca218d42568099188a1a743f0408b8116030c24084a512dd030e14d808b0186057c0d840c38bc6210414d80c301b62f1446a8e7903c62afa06dc08b01b60a6c14e80330c6a040408c8feb01ba0c540c584cf1f050406045829b02bd036e061829b053a022c01985e31082184c17f892301b618d40af83fb0be2046446a842d1c2a37f206dc29b0bc6184c1fd85f1178a3a8c46a9304818715e4045829d0536036c019408b8bc621040808483018e030c1fd84cf10ba0adc04541018bc60a742f88d45094a18dc62a85751d3e0a742f1861307f617c42df8b8681bb050416282b71225033619789d4817f00b43ff8613080604fc7908464805b006401680bf2082047205fceff023a0ce442291b512bd022e002808b05763daa05ec2a7135602c60888076814f0d0c19887970bde0d9427b8167104d01be1b28166809b00841874025983a307c31b401d83220092001c689000500260df900480073f1417f804d01623f2c001801d02f2465a001d027009a02c47e5801b03fe007400480a70006009c14f875300de10c456a80bf17da02f205fc04d01624a3a05ec5a7114d02c68138009014e000c013829f00de10c405f81e7158a08042d388a71f223cc41068f4680df0404037804d02ba02c47148009014e009c0019027017a154c4ed89a5242a27ca05ec04d020205740588e29136501be00480a7004e000c14f90270862013405e806f025e3aea037c04d00de02c606681de80df0024053802700060a7c026815d204e38a44d18ef6800701340ae806f004e409c00182570e722ff43a981531c52037445088a30aa60a3c77b8ef11cb607c42664003809a009c0538003001210c4813815115fe02c40a48153017e079c100812b0972056448e88f103e2329a0acc55702b104ae4888557121902c600180a702a2409c0268027001203ac0a980b10255054e5fe816c82a3009c81380090862013405e80a702a23e2c75b843708723e3c7bf817903ce47120a8c151121a23b448e84690246246a0a8c557122222d447883f308d212e439b84d90a421c242e541498292154c2ab8916829324542ae891c81630524058891707c6237a0a4c159043102c60eb8603086222c4058919d052a07c446c88f10e4a1cb43698709191e14cc21984dc825729fc1f9812b171e2c4448681d7022207f2095c6030162242c52590df052a04bc0f88ae68163180c1f9843103ae467439686f121be22c414a8c8e809b409c7e280090862000c01380b1009a09940c7404da026175c02640b1a026175c00484311f8a409c058804d809a0de2058c0090862000c058814902fa0544013812b02a610c4095904306f60de45698de106262fb40d580c108d2343c0ad85a71bd227d43e94149804e15e480985d70ed6409c2ec8f0b217a05240bb851506620c742f980b1014e0024218837915a60d3c5f68197035611a425c9010835723c44768ac70aae12e47ca419794fe22bc4878911121a0fcc14a912f09e6155c4314149801210c4813814901a237820bbc027032e05dc08e4153804e00242189027217a30140a38cc3032d02c60588101a02617644218571001210c41988df708b502c61bd80b106160de2058cfc50006009c1bd8265204e0d3400d8296804f02c40a980268163009c05881a517f9)) (q (ReplayFast.packedGroup 6 0x15e503849480770d8c00580050c2217bc27b801f06d618a40068535026a0cc41a18797196601040f6806914b20b3413891b9033203540ec8f7d1bee2722006c00b000a13dc2f7861125be3ecc9148de31ae60cc431687bf001a0dac1b6804103da07dc4f085b0801b002c00292291bc60cc42f784f71ae61e5c7858fb3003e454c3088167001a07b2005d15309ee17bc308803b00ae059c0058fb32452378c6b98f0b06621f240f68797001b27a449b400b89ee015c974821f1ec60034005837680af003429f836309ee015c1b5836f1086023a02bc03b001a454c1c78f6b1eda340c30884f70bde14fc711862900ae19dc04288fd106d015e043851f06da374c006853f00020aa41038eed0a260cfc7b8862906ca0d8c68184f7011e02d429b8b25182e1ecc79b81f503e638ec34b8056811f1ecc5d7859c810f18a401d800d22a60e3c7b58f6d0a7e0d941af8d0309ee17bc30892291ebe0dec1cd804b106e1e5c6b1400d807613dc3088545207a01a40fc8f6d06be13dc2a29153071e021c1b5836d0019021e7b5915309ee099c7af869f073642b47d98b1e801b13dc2a28d030bde18a41bd8343132200340f68041820a03f46aa8076807700ec918808e807700ec27b854125d23d8c3b8800b843e374c2898f6d00163dac1eb84de801703841e0800b00ca147c79286d9218e3fa404984ef170a0b0c0438f371eae01047634093867e340c27b85ef0c2232cc5668d03055203c4082810901fa3aac7638e7302fe0534098403b8016023c2be915306c60d7c29f80011eda02242818f7106d60dbc7af8dd3072200ec0708f6b0646187c3af8653041616ba047c4f70a82454c28186111eee151481e821f06c60d7c6e98f6d078a02247b8836b04ce3d7c34f8391007642b40d38f6a81171844974844d0a85020e19081d704aa171c2e4850b22da2052040d1e10ae2073c135827f0b6d01fe20285ef01961e9203ec409183901b60d1810700da06ec2a78ab680c7225c00f874c80a30e7c53c4035a1123ecc03e81330f6600d403e8fb31b02165c844813300020144292820f1ba901463128003006a01f403f82390bae17b431b84e51fbe42243058c250bb23ecc6c0859705fa04cc031800500a219dc2108b511e4e0cda028c003092213942f68923084239b43f1814b02160e54028906b12c238e40ea407f9f66422409987f480fb00d431285d90c1642247d98d81026644cc785862b0002132408582091dd5018e0ae90891f6604cc3fa82370f6500d68448fb300fe04cc01a82fd0f6500d601a8fb3211201fc0998301046e1fd201ac02d1f66422403f8133000201f46e986250c16309475580610006360471d803501b21ecc141827d05fa3d5c0938259030a18ac040819f011e1c2c33183bd00c5020671d83971fd63dd42cf80f51eee0dac1e88967012501fe016800306e23d7c84486250c16309475580611f6604cc899862302ba00047768e7319ae38ec1b78f6d037203cc7b18be3060a093203ec07d1f66422409986250c16309417e90fb142501f67d9908902661eca03dca7f15f20f8c59c407587c6048a02ac553233900b6016805500ea17d401640758c3602ac016405580aa01d43ac905701021fea03ac7590e1a01fc041880b016a02dc61a87f280ab01ec03a8759011600b40108871005a00840548759011643a42f7805500fa4a5c3d8407d8eb21b9c041807d10d60e943d89179106902a63ac87c30117415c8624081981a201a03ac0810eb21c34045807510d5022e38690f0810300b40418081182a06ba03dc07b1056020c040808b0eb2415c2b68828811700b40d78015005901ee016801500f602d4410802d1052303439e875b035d01ee03d808b03ae2082045c1d30f5200b404b91790f7501ee40e802d105202ac054882101161d6438685710f5201ec03f8083131a205c605881a8117022c3c440a99a7e1c4c606408b805a11ec7dc861f003e1f4203ac07f0106218460584a3093e211c42b84b3198900b601687e680e3044453f4055810601f4040880100e22fcc02a8c0080e340ac400402d805a2044037c493000501568c3822e805b00b440887f30f06015400180830922122c41d908902421f5a02ac08300fe302c38786f70f5a1e0a016c86d10be000c23390890fbe00b4427848514fe1e540888c32805b000c233807f097e1b043ca4027984e30642d48c3080470bac6b04017802e008c5d8819b0a5a02a409e80b3099d008e0118027002e0154037802112bd008e0118e01004e005c02a806f004200b419f8bad0b2e0b7c58e406f80aa3604016833f09060fec037927b12ad01be2cb8055004e00b419f80231062005c2f8842500de0b7c5d18f77175a282c003406f80ea009c016833f10621cec037802d067e02ac013801714a2186c3ac86b5021a015424181a500e204ec4468791047e074c8bd8a1080df00b4013833f00ea20c4037873a80eb00b419f895703520152037c721108901560138a6d002e0052013c483002e009c710402d890600b4899837a805b005c03a8e21002e06d47ae86351062275486d806f01d20914343807509062d0c02a838f24660e446c6802d08b90156074884500a901d603789d509060a0c39c837a80df3d7431a883113aa361c123405585b62adc1cf8075146d00b606087168047120c00b88310c5e) (q (ReplayFast.packedGroup 6 0x3561088c90819f032c0078ce2819b061402840cb801e18cc2f78631019a336406781bf00b200240ef8cd307762fd40658ea2819f003c0668bc7042a31e202cc0590455033610b8bd7001e18cc2f7863104262ef40df822b0012077c02c83bb17663a8c5e880cb838e0e8400f806a818f17bc2e885cd0bda150c5d14063801e083c1068bc6807317bc0314025801e17bc31881bf057a071c00ccea303bd003e41f85ed22aa003c0558d00801f17342ea800f019e034406682ff05fa0afc0cf82cf0195003e2f680ef0bde031c3e580390032035414880390bda01dc00786330bde17442e685d50b9e17c431882ff05fa34045d18b1306c604442a4802517a60ed41678128818f17b403b80ef0c6617bc2f88631018e00e400c829105fe340463e8b132182036a00cc27d0031031e2f781df018e0bfc0ca409d957a160455d406b8bde17b4590400f80d60374007406b813a0bfc007806b013a18cc2f785d10bda17c43188d01003e031c01c828316260d9491380770222009408e9175033e356465a86231b3d031e2f785ed03be0392035c06b01b2482c34d80e1018e098407787a281c3003c2e88711244101ae00785d100d63b3c910406b81c20ef4068800f06ca0274141827d0a3e10c431985ef0ba217342f685f10c62174c16f807719de2f2c06583590daa420417e8ce901ce30fc06f9091029a096c1ea89ff004a04a48ba884d00d5039e2c7814318be03c44f540e1813a20fc2f687a105be067c065c6330bde17b42f88631023a032a06ec5d12441036e6618111004903662f7803903be17b406c8d0118fa02ac3e540d98bda0b7a04ec09d0bda2c5a066ce91144902762e685d50bda02741318261254502764fb8039202900662f68a6c801f003c2f785ed17460064007809c818b17bc2f68824813b17b42cb8bad1aa1018e2f68ba28033003c2f780ab0b2e354400c914d1922018c0eb858b0139018e05585971aa217bc03180c5173d018e055914d03ae324200cc00f0be202ac2cb8d51158e09d42f78cc70032018c5cf8bab0bea44ac4fd875906fe2c644cc81e119122fea031c5ef00c603162c08ba080c717c456380ab011a06bc3ac8727168a031403180ab0aca02340d787590e4e14240e98cbf063a415c2b789fc818b146458d40638b02266a00cc58b0bde027400c83f500c502762c18ba480c717dc055808d09d606bc3ab864d05423eba00cc5831719003e01c800f000a03143e287c10b163542007c09d0c62003c00c806322a21b0a031c7af019a424200cc5f1013a03b438b80390c6617bc2f6863103be03641b88ff702ba454400c926b05161b943e58c091922018c60840d9801e0274076932281871f2c608400f81a2033c04e86330bde17b42f8863101863fdc6368025001e018c68040c38072063451680c30b9a17542f680fa81971d34012409d8186027406540cd87b641fa065c5ed007217bc0ef819505c61f2c07785cd0baa1a941668014813b17b42f7803903be0a0404e87cb1a1231f204ec0390186031c01c85ef003e077c061809c818f17b42f781df05be2f2c63e82070001030e6888261040200e4063801f0185031e01c85ef0bda1f2c0ca82ff18f9030e1308d091a0102f60f88e648173299409c8a65003e29741998a5a81032ee47cb8b2c80ff06046f74073817231bc039898900fe02e484481370c8d01fe04080b918de0a0403f92df0bb23424312407fa02e02e4844813709e202046028571018e410c68683db0c5e4aec001807f0c4202a60548000817331bc040857101722aac4eb8385244a0d0c0ee40b98ae202e41c284f7017902e663780810d263432040c57901861474040807306862afc05c8579018614742ef91e101ce3862061cc6f050e02e427b84f903b6144480b80cb222d02e6061857901ee099c28b8cbd00e602e46868c6f0ed63ce46208268818713c42bc8517016a36049078cbd0bde030c16c8fb3026a343463791510f56425a061d1790af2145c1338cbd1b020c740e980c30bde183480983310fba119c6868c6f072a15f411b82690bd60fc41108a5d081e1bf435d8111054e170c4338a6081972fb468640c3816a02da05ec6090d120dac2a440b9816a13c403984b08083038c1e18040811f023c174403d8b06153c275803d025a081469440b3896a0592054c9b503e2267a02ec54525e60172053cb370b022ce202bc5e905263eec216400b89ee15040058057124a029c2f4829b126a0772053d3070c6a18b427b87f1067e454c50c83ff1682045c0544057801613dc2a0846b035e1d6435a81d30dea185c05e80770b92473c4d5400b835e1d6427b86f503de099c18e808900161fbc7fc87ea8017022400f86110af202e432484f702e2029c0f7800b0bde1efc33b8fd50582007c324861700ee015c20940a9a08634b42c840a783b60d2404b4093814e0e12047c2ab0081021e2bb92e2805b00b4328407d805a2aca034c02d0c89014601690ca808300b4892403b805a193a006c07d19f1002e00684f70076099c7d9800b003e454c02081f700d20e3c850805080d313dc3b8404189ee00ec42185150c5a099c00685ef0c2241342a283631efa16748558baf213e1eca01dc6110c4a00ec1a18167001a0774198800b000a0d0c3cb86110bde13dc01d8167001a14d409a80a71966144c1c98041067e) (ReplayFast.packedGroup 6 0xb5441e867518b20bc44cb8670804715dc37183390956294c1db81e90149007602c833909fa016c02c804b007a0c6419c84ab10620ec43bc862d00920074011836307bd008e1ff8085006e249404d809f004612841fe819f0289007600086110672021425590931c2e0074016892480930ce402d805900960c64006883117460dec1bb8467176e077c02481af16c21f2c77c405b96ae279c02c833909fa0eca02cc059067205741d990ed0c462d5a02cc15d01823f2c4bc892480970f244d340498ec21c24020cc63016d00f601e8041009205747e5880917d5010601e833906ee3fc44f38778807b000419c84ab106210b45ab85db0bc217942f4925d1f5a1de40ae837717da0d8c29f8f7d00ba422a01cc5e90f2e013c849402d80b61fdc629402b80ce05141ff842c804f04446b38926804b000431b401d800247540f2400f850a15d438a800d801e405c007801d09e2009484489530e96000c2498a89001e000c233802700e6003405b8afb00f61cda006c00f00e600345c0858116fd0036007800308ce01cc25c800d0e021c0c37a871f09b2437c03d400d8972003c0398503005600b42c1800d16724a14804402d948e406459a402b8afa17fc0078073226a0d3c1a880a6804f003c039890311ea242446d83e30246241a012c00f003a13c45678a5d004a2b6c57d800f00e62b8c2c08ae0804b003c00e8953235e175c41c89c0803b003c00e84931f8a0074007849300062ffc16c401d804a2834007802700061244233801d052a00ac47a8b230222277c04187cd160a44045af402b83421804007800308ce00ac53f8903025e0252015ca7d242a044a013c0250992003c5678adb143e12e44678471025e411c52e8491184a3ae2012c00f004a42244674025804e00ac01284b915b500ae015800e804f003c013802ba1122b3a013c00f004a2b6c01380af14b9009e238885120890096844800e803b003c56e8b590006124c248890516f62ccc90a90891489003e0078a6080330ba41558040801f2a7c0078021035e007c3ac8727003200f400e81d71a7e2e3200eca9f001e00744a98479001e00642758163153d006600c8a9f001e00840d787590e4e007c4a98025000e074c69f8b8d17122c3c015837f166d00960128a9f001e00840d7875920ae1c9c00f85f512a6195454d4025953e003c00ec021035e1d64393801f03ae34fc4f64019953e003c01081af0eb21c9c8728a9a801f2a5c4d789530352254c8bc8a71153e060c54f80ab22561d7c329800f243a2a6a007cd81153900365228073149100262bc80058f32000a000c00508ce0004004800f0c6617bc2f686310ba6006431185b9001a10c406f840917462d22006c63100120574319800d0be2188c1dd8001001e16e400285ef0bda22cc47480eb004e097c01b86e50352225a00cc633001217c43118001001e18c42db80050bde17b400c8ba31aa2338c69e8d01169216a417188950352041a00cc633001217c4311815d0002003c31885b7000a17442e685ed244e15140c988b3043e05ec0138247106500363578008800b000400786310b6e0034007800519ba351c00c800d000a351c00080090bde17442e685ed043e0ae2002c0090bde17443188371003a317400281de803b00241b88001004a00746a84025800200241b780c6803b00240078ce31a7a16a42478d1d1a7a003c31986310776091c60383a113a10036000800f0c6216dc00685ed1a8e17bc5d18001001e33746a380090ba217342a2821f0033084c646400d801a138c00c800123820024006800f0c6216dc1b885ed0be2125421880eb032206cc01c8d5118a2338c69e8d271a3a3404030825101c60f0440282fb218e033468a401986de0022006c00d0032000400786310b7200242f785ed06de349c8e08ba28033000400786310b72173431985d31a92337422f84e71a86265c69b400d80020d3c84891c1001a35246258d431a8e10f42918a8c801b0d3c84885ed0be21254004834f06e200048e0800f0c6216e431985ef0bda17c4075800d0c462e8c00e825f10662d22006c001001e341461f8cfd19ea34046768ccd04a2061c071802c800300242f786310002012c0ef8bf7000b07045b54001801a002400786330bde17b4318800106e216f40ae8247077603143e5887500d500060028019081210c400680010bda17c444b88e9003b17b405f4019801a002400785ef0bda18c464687cb02ba091a002c0090c4618c40078005048e00342f785ed01850036000800901d6003c31985ef0bda18c412f815d17fa0b8c1dd86e4800b057400440018012003c000800506de2f64680800f199a00242f785d10b9a17b45d185490426087c63e400599f23404004800f0bde17b42f885d311d210c400689d301f2037c5ec806c800334040078ccd19ea006400485ef0bda16ac002837119da0834000821f18fa14140558ba8800b003c6668005001218cc27380eb003a09bc10680008013002400cc00f17b10026004800f003232640318ce28033002400c8217041632b200cc0091782018c5ef4009801e17bc2f680091746344c5ef8ce301aa003c2f78631037e0062004c0d9019e032c2f7853f17be34f46a8805f042234046488059001242540128d1d180e345403e8c5081b3032c06c8bde80fb0e840c2807c81b3033c065837700b2)))) (q (q (ReplayFast.packedGroup 6 0x2ac4db912b0ebe1b84283899e800f276c4fd8007139d0096055912b0ec21c243af86530306009423a804f00860132027c04f142d010e05581bd008629da027c0ab22561d84384875f0dc201342838ab909ba29da026cab509ba29d2021c75f0ca63a92017c3f50019008603192068033004c0108955000206bc3af8653003200840138577035e1d5c7d1892512ba256c1638bf1037a1e9c4a8809312b1009e055894d12ba48744ad40218002004c00c802f008606bc3ac89ab004e074c04b875f0ca61b8415291530041009e0d78759004e044a021c1af0ebe194c3ac9179012e074c05b80430156009c542806b14dd010e30b8076805f004c424402581562a1456385ad1b062b7c0de8a7480431bd44d584110b8a170405589b9136a04b42c185ad00b6249a00cc001002a360400989251b021d2c00680b7136e26ac60789a8802b005400980010032269c8bc8a5b016e29a4010800714b90086907811e8033005457a89a6802b004c00089a714d6252c8bc8015035e1d7c32980ab0306296c90e8a688027004c00c8924803f15e431f8385011248ea00cc001016a004c2bc8335015644ac3ac800d20ae25744ad85190b0209d422a821d1f622532009c001003e025c89980010026185c0d482e3095204d462a4013802606a44e34013803200040de81a9002a27140058013088d007e00f800122f206a4055912b0eae3e8c0109207138d008601080150552003426184c1138e14643dc827904ee023a010c0ab22561d5c7d185f518fe271a00fc001016a45e44dc4019800202d44dc400f95ae0202000c00f0002255a007c001155a003c00c801f03520004557805f02dd007e00c81a9000226cc00080ab22561d843848759001e007c5d28b91001a12dc0108b47003a005c0874021800211d40218768803f0034055912b0eae3e8c2fa80190002003c30b801f1726146463f82750359007e00080ab22561d5c7d1800f262a160455740198bea003c00a81af0eae3e8c3af8653055200040558aef103e2bc428c921b18fe481c13b81890031003e0008a6503520084012801f001e06ba012c01500f6013400a9025001f1d5c7d1800f016d008600089b2803f00045324007981e0032000c08d003e06bc3ac8727004a00040278844800302340d78759003e00bc00383ff00d212b403e80011a76043403c823d1811000600385e903a617842ed80250002023400f800d0042185c0368a6907060b8c7b5407d800e17845e2802e80f3001c01783fb011202340d787610e121d64393801f001a34fc286831d1a76043475a806d14be21545744007811a075c00f81af0eb21c9c286831d005e34fc0038d3b19ce25a2003c1af0eb21c9c00f802f004a001c0e9850d063a01e48fb810d1a7501e600f81af0eb21c9c0128007009f074c69f895a8043013c03c802080f700ec700402f805e0232027c02514b500be012802f00f6013c52d407b805e06bc3ac86f50e4e007c03c814f054a0d9a03cc025000e009400f81af0eb21c9c0e9882c80db0094003404f835e1d6400f837e805f00bc0128a6e805f06bc3af8653003e00bc542804f14ba06a453f806ba43a2a0a027c01f004a06bc3ac8727108a074c69f897a805f007c0d787590e4e013c0e9802f004a01ac1b3801f035e1d643938d3f158501ae017801f035e1d64393804f03a634fc565404f80d20094422802f0aea185c035804f05c604d40ae80471fee091a035c025005e140c05c402f9b0201a2012c06900d602340d78759095e028c00f857b03ae34ec086817b005e0092035c01d00d6023400f80690af601b444a884b224d01b604681af0eb2007c0eb8d3a80d701a46c0808d035e1d64393801f239625a2021c475008501a64db89a70042007c0d787590e4e34fc2819312807700ec3168069048e057401d862d00d209048a7817280d318b401d910700d205a400d919080d30574173403ba26604d417d864b007e0bfc1be868f00ca19c412790a300d232149258675077a0f5c348803b0b521a12034c62f003a028c794823480cf122c0014063896e003202fc1af0eae3e8c3af8653055202ac3fc85810bea486c923876f0c7a12f4127801880bb01a436a405b8b5244da000c001128101660008de6809f00042cc404b80021532024c001029500f600087408073000470b403780020c42016c0010bd500a6088894e803b37fc00e40238c0e36ea00ec831001a00a401680370046007201bc02912bd0076014801d007a257a016c02d0af60c62016caed095644f4027848d04da00a6721809109560ce4014842d07fe007460480a3006d00a60168001106200e4014801d067212ac8a9857703d230ec30a902d05be1d4c0e181350bd6107416e402d9062007407f84c905be01242bd81df1dd600b43e54049867212ac0ba83ba80730ce402484ab00720ee43b98117022a00cc00e80a1006d00e62bd85770071012600e80a3009215dc01b4049803a20c42648bc500922d8404680910d5501260ae8678807b02344ab4039803a00de4dd802d811a26ca015c2b5087d008e05b807912a1007600e857b16760ce425587b707d9007600e880913ce0004255801d0ae60ce4179401d8002016c02c803d06320ce42558831003a1b8c8a98577010e381416e803921da034c068802b0046342c1798c0521da482c20e8c770002) (ReplayFast.packedGroup 6 0x34002806700be09cc54640258002002c008801f14fe000c0078013003a005459f82d714520f8c233800d00ce28ec61c8a38803b00040058011001e0b5c49e8001052a00740088009002a002c00f8a7f12d6003403390b112e213a4118401d801600444958399003e0044009801509623152004c001001e0044005801d11b20b5c4558015113a002400688ed04e623ba00ec01500262cfc0058011110d00560058011003a00540138886802b000400a801d0016004400f8a7f001e0b5c0128027005a24f414a800d046213b44bd40278016004400b89aa804b002c0088a80803b0004033800100160044012801f15fa003c53f81d705ae28a446c8af7003a181c25c90e115bd009601280270016004400f8a7f07c600a2016c00b002225c2014c0010aba075c3a3800b0022019c595402780020094005801100ce2c9a012c0010016004400f8a7f0006119c0128075168d009600084310016004400f8a7f07c6003c16b800308ce00744558607004e136438e871f004a1c9c38184431a71009e0058011003e12e453f40258002003c008800b03ae0b5c455855d0e3a1c9c69f834a803b15740eb8431003a3bcc008812504763a04899807e803b00042ae81d7001e0b5c77990c1028e3ada005c00b0222044a005c0010006119c00e8113001615e40128017001a0fd40d4901b0df21bcc37e86f50dd21aec38e8027000a00a425b90f2805315e42d180290002003c16b8a4d172e45ec1c181d31e16046c90040298002003c16b80212472293a013c0010006119c80d86fd0d761bcc1fa8579001e0b5c0138a2f00120084588402780020fd43d686f30dfa1aec03380010dfe3e8c2bc800f05ae00140138021227228aa013ca8d247a28ca002c001001e0b5c0024025800215e400782d70006009403387990002003c16b8945151a0a5401190de804b00040078011023a47842d182d70a3e155c0ff80bd128e15fc2cb8e8680170004089801d0006119c01791cf004a000400b81a90dea1c7437c86d70006119c0058029004e019c0118b0709ba2d8a011c0010dfa1aec153868d0de61af400184670045009e000800f05ae000c23380268053000400b81a9001e0b5c0018467052a009e52584dd14610096000800308ce044c01791cf0df21b5c00782d7004a0a540058942804b00040018467022600bc8e786fd0d761a3437986bd054e019c0128001001e0b5c00184670f9a250c011c12f02ae008a012c0010006119c3e68984804345ec8db91ba803f01bc000401d800201bc0008067113202dc000800f05ae26b490a899e801f000484480010c4a182c01a89ad000200d400889ab000200d4089800f133d006691e800c802f00ec024401580ce0002009c0110026047400a80290cc9005600080130bae1894001849302ba1aa47f588f28027004c0238fcc8027000484480670bae189461286490cde000403380030926132433c818700c20bec17f864b007e19c4127837d21461a3c1e6843d00a2431c1aa83590606148c96783d70d0900460218000801f0004097800308ce0582005c5930f99001e34480018042016c0208001003a01dc00b8027016e004c016806900ad000600c80010162003a000c0270b4600840d4800f016e0004009802d1949000600f80270b46003c0058001002a020c00880ad000d002e0058021035202dc01d802722f201a402680250b06155c2fe80630e8901a605b83e30021005e00b880f003d017e1fc80b280b706a400c40298052044a021c4910005002684480088037006c04c403180e600c2013c043004d015e2388736809f126c006404d8af2024c31f40318062006c3c04043804201066c0801e80030004558402d80020272013c001157900960008ab680430004536401f800226ea00cc00112bd00560008980802700045494011800229e2007c001150d002e0008812800f2aec000c0130002001c007800b035e1d5c7d180b7001a260c98a40078002001c00c80150022262c08f4011801a003c00080070032004c0d780b70eae3e8c00f9179071a004200fd315210e26da008c01f020200444da401f951a2a440de8a8e8033003400781af0ec21c2400380130002249408080890081003e0038015002600040558617067e007404b81d3001e00646c080170c2a44ac3ac875f0d6a194c00f80270305007e01d84ad00ae049c28d81e911d600b200cc001000e007404b800f217a185c16f80a8801f02ac0008007003a025c02181ef0c2e005460282df028e235c89987b319b60322003c013001e29fc0008007004a15e405580190112187c3ac86f5005e45242074019800e000400c863f0049003e0008013002a00640038025003e02ac89587571f46008405580010026005400c8007004a44ac3ac870d0dea007c2bc8d810c7e454c1c28089063a00344538b3d001d007e00f863f0111007e6c080ab0bea186c3b087090eb21bd431f9153003e29fc5a98b01166243ca00fc01f0019009601289b680872f940df8932804b00940038013000202ac895875f0ca6060c90e9153135100964dc80010026060c055800709ee15c46e892251c1602ec8b5912b0eae3e8c00684b7262a15f491887ec800f00944da8025000e00048bc8958804b001c00c80150002010c6c0917912ba06f44ad40078032004c00a8001004a360405b80070087)) (q (ReplayFast.packedGroup 5 0x474c02b80050082119c0018007208a1be436b80550085001e03980050bfa00a401684eb0aa63e24151801e800700d4013803f09d6154c0b5400180d2001c023806300ce00bc037800117f64c3c0244001801e018c0338071005e000c2ba8001007a321475e4001801e0134003804500c600bc0388067001201bc001800100c215d42de82bf11e60164210801b02d20ff401c401b80c6019c64285bd00e20afc8998030800315d4000930f003608b401e8e888007003c0318007001201bc0308067008a01340368003261e035c1b5802b02ce00dc025803300a628fc11f4003800a018c022806b003a000c190855d02063de2022c00f000e018c03384f700e60024022836b0115011627b826700d100c608980450005005e004800f801e005a00fc4eb0082009c00283f311261d3c1908c4f0ae600b200bc03100b6005c023805f016e0104002801f208e044a02fc031016e016c00b84b9008100c602f805a800300c400040038006296a039c073000101c6001910480df000c970406d800629ca035c00314c901a600189a680cf000c34a4063a4fe0002030c003241d017e249800080b73f140004057a0260002028c60d000101363048000808f1244000404380062bba020c00314bd00fe0018ac08077000c578403580062b92017c003036100b600188cc8053000c469402780062342012c00315d1008e00189c28043000c575401f8006281200ec00314d500660018a66802f122c0004015a02e0002009d1af000100465ff8000801f3204000400b8002000c24882228013000c16c400594ba000e0088005129e000403780b7000a000c088888280070004004800f000a0b5c001846719361bf4089868d02aa04bc49c40098002019c4a88005800201bc0008009002e004c8f380051371002600080150226044400480830016360403989b2802b00440058d811355002e0898001000a003c16b8a1700161bf435d86f3001200140088295002a29fc0388255003a2e4a00ac00100161bf435d86f30dfe00140088019002a0076002811122f6074c4dc8579125200341fa802115690066000800b052a0024002801902220954011801c8033000400586f30dfe0014008801580ce0064596400b8016005200ec06716e100560008005001e0b5c0088a3d022234c40338a4280170004004800d00ce0044002800b14fe2da40388d308017001400887ad16a6490c59640098002004400280091606238c08880151a62002a00ac001000a003c16b8a35052a238c0088b030222008c005c067161500266c089a8800b00040128013003a005459f80090016004400f8a7f14de2a0c1f189ab0af2) (q (ReplayFast.packedGroup 3 0x444007803b0aea0034004901b0dea004c00a8035189e0102008c0070046000e0058005000613ac1518055001a1b5c2fe83f50d61000e2a981d71a7613ac02a87250e5a1cbc37886bb054e172420a831f064a1db439985fd000618ec297801b00220fcc64b401b85320fdc32640118eda1ccc001863b0a5e14c41e6806503d601741aa400780e6001a007c5a3000f044c005800702220012004c46700ad001e0038011002d001e0058007000a00548108040800f26c400580050042255400380350106157401f80ad0049001e010895522f200fc012804f002a0102001c58b0b0615f400b8051003a004c039800b002a) (ReplayFast.packedGroup 0 0x10032002c0018011000a001c00b80510052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35554 : (runProg 6 (evenMask 217) (s35554,get4 s35554 0) p35554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h63 h64 h76 h80 h84 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s35554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4403 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),(R (R Z5308 u22 22) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2123 121),Z6080,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6888,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4736 u14 14) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1217,(R (R Z5545 u29 29) u93 93),Z1217,Z1217⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨Z3422,(R (R Z7165 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R Z4874 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5713 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R (R Z6562 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3718,Z7577,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5021 u14 14) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1877,(R Z5820 u109 109),Z1877,Z1877⟩,⟨(R u63 Z2827 63),Z6755,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),(R Z7830 u116 116),(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4447 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z5436 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2175,Z6136,Z2175,Z2175⟩,⟨Z3107,(R Z6912 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z292,(R (R Z4778 u22 22) u76 76),Z292,Z292⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5566 u29 29) u93 93),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6416,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,(R Z7246 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z491 u90 90),(R Z4901 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,Z5750,Z1729,Z1729⟩,⟨Z2614,Z6632,Z2614,Z2614⟩,⟨Z3762,Z7612,Z3762,Z3762⟩⟩,⟨⟨(R u80 Z788 80),(R Z5212 u22 22),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1937,Z5854,Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z6799,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),Z5476,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,(R Z6196 u28 28),Z2210,Z2210⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1377,(R Z5601 u32 32),Z1377,Z1377⟩,⟨(R u63 Z2415 63),(R Z6476 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3608,Z7309,Z3608,Z3608⟩⟩,⟨⟨Z538,(R (R Z4958 u14 14) u109 109),Z538,Z538⟩,⟨(R u100 Z1753 100),Z5771,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2659,(R Z6688 u104 104),Z2659,Z2659⟩,⟨Z3823,(R (R Z7695 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z5978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4236 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2239,(R Z6256 u28 28),Z2239,Z2239⟩,⟨Z3359,Z7103,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z4854 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5628 u32 32) u109 109) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2484 80),Z6524,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3663,Z7516,Z3663,Z3663⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4981 u14 14) u32 32),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1796 100),(R Z5794 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u20 Z2684 20),Z6725,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3863,(R Z7751 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z913 u84 84),(R Z5278 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2033,(R Z6024 u116 116),Z2033,Z2033⟩,⟨(R u121 Z2959 121),Z6866,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R (R Z5421 u29 29) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2140,(R Z6096 u116 116),Z2140,Z2140⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4742 u14 14) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1228,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1228,Z1228⟩,⟨Z2274,(R Z6382 u104 104),Z2274,Z2274⟩,⟨Z3428,Z7179,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4880 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5720,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6572,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3732,Z7585,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5025 u14 14) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,(R (R Z5828 u109 109) u117 117),Z1893,Z1893⟩,⟨(R u63 Z2833 63),Z6761,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R Z3999 u32 32) u76 76),(R Z7843 u104 104),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4455 u32 32) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5454,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2185,(R Z6152 u104 104),Z2185,Z2185⟩,⟨(R Z3121 u116 116),Z6960,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z296,(R Z4802 u76 76),Z296,Z296⟩,⟨Z1341,(R (R Z5570 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6436,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z7254 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z497,(R (R Z4926 u14 14) u22 22),Z497,Z497⟩,⟨(R Z1735 u36 36),Z5756,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2625,(R Z6648 u116 116),Z2625,Z2625⟩,⟨Z3778,Z7619,Z3778,Z3778⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1959,Z5860,Z1959,Z1959⟩,⟨Z2888,Z6806,Z2888,Z2888⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4582,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z5485 u109 109),Z1129,Z1129⟩,⟨Z2220,(R Z6216 u104 104),Z2220,Z2220⟩,⟨Z3321,Z7082,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,(R Z5612 u32 32),Z1384,Z1384⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6488 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R Z544 u76 76),(R Z4963 u14 14),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R Z2663 u116 116),Z6698,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3829,(R Z7728 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5245 u22 22) u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6837 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨Z3376,Z7124,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4861 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5634 u32 32) u117 117),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3675,(R Z7527 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4987 u14 14) u32 32) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1817,Z5799,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z6734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,(R Z7756 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5286 u22 22) u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2052 u36 36),Z6036,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4415 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R (R Z5425 u29 29) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6114,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6896 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4746 u14 14) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1233 u84 84),(R (R Z5556 u29 29) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u100 Z2282 100),(R Z6394 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3443,(R Z7205 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z456 26),(R Z4886 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6588,Z2596,Z2596⟩,⟨Z3738,(R Z7589 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5036 u14 14),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1920 u117 117),(R Z5839 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2848,Z6770,Z2848,Z2848⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7849 u116 116),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4524 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5458,Z1105,Z1105⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z6990 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4807 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R (R Z5575 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u109 109),Z6448,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨Z514,(R (R Z4930 u14 14) u22 22),Z514,Z514⟩,⟨(R u100 Z1741 100),(R Z5761 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2635,Z6664,Z2635,Z2635⟩,⟨Z3784,Z7627,Z3784,Z3784⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5228 u22 22) u29 29) u93 93),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1971 u104 104),(R Z5869 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6812,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2225,(R Z6226 u116 116),Z2225,Z2225⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4831 u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z5618 u32 32),Z1391,Z1391⟩,⟨(R Z2452 u127 127),Z6500,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩,⟨⟨Z555,(R (R (R Z4970 u14 14) u29 29) u93 93),Z555,Z555⟩,⟨Z1779,Z5781,Z1779,Z1779⟩,⟨Z2668,(R Z6710 u116 116),Z2668,Z2668⟩,⟨Z3839,(R Z7735 u28 28),Z3839,Z3839⟩⟩,⟨⟨Z859,(R Z5265 u22 22),Z859,Z859⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6845 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4319 u32 32)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4679 u117 117),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1175 71),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,(R Z6288 u116 116),Z2249,Z2249⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z387,(R Z4865 u76 76),Z387,Z387⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5640 u32 32),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2516 57),(R Z6544 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3696,(R Z7544 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z682 80),(R Z5012 u14 14),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1859 100),Z5804,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),Z6745,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3885,(R (R Z7764 u28 28) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5290 u22 22) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6878,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4390 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4434 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5432 u32 32),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2163,Z6126,Z2163,Z2163⟩,⟨(R (R Z3092 u58 58) u64 64),Z6900,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z287,(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),Z287,Z287⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2313,Z6406,Z2313,Z2313⟩,⟨Z3500,Z7223,Z3500,Z3500⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4892 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5743 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z6600,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,(R Z7593 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5047 u14 14) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),Z6776,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4554,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z5464,Z1115,Z1115⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨(R u63 Z3231 63),(R Z6998 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1372,Z1372⟩,⟨(R u63 Z2407 63),Z6460,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3569,Z7287,Z3569,Z3569⟩⟩,⟨⟨Z519,(R (R (R Z4952 u14 14) u29 29) u93 93),Z519,Z519⟩,⟨(R u100 Z1749 100),(R Z5765 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2655,(R Z6676 u104 104),Z2655,Z2655⟩,⟨Z3799,Z7672,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R (R Z2928 u104 104) u128 128),Z6817,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5503 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2233,Z6244,Z2233,Z2233⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R Z4849 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5622 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6514 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,Z7508,Z3647,Z3647⟩⟩,⟨⟨Z599,(R (R (R Z4974 u14 14) u29 29) u93 93),Z599,Z599⟩,⟨(R Z1790 u36 36),(R Z5790 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u20 Z2675 20),Z6715,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3859,(R Z7742 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z897,(R Z5271 u22 22),Z897,Z897⟩,⟨(R u71 Z2021 71),(R Z6012 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6853,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4334⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4704,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1201 20),(R (R Z5540 u29 29) u93 93),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2258,Z6358,Z2258,Z2258⟩,⟨Z3390,(R Z7147 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R Z4870 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,(R Z5709 u109 109),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6554 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7564 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u80 Z693 80),(R Z5016 u14 14),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5814,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6751,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3974 u14 14) u76 76),(R (R Z7810 u104 104) u116 116),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨Z961,(R Z5301 u22 22),Z961,Z961⟩,⟨(R u57 Z2095 57),(R Z6062 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z6883 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4404 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5310 u22 22),Z969,Z969⟩,⟨(R u121 Z2125 121),(R Z6084 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6889,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1222,Z1222⟩,⟨(R u100 Z2270 100),Z6370,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3424,(R Z7168 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4876 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨Z2560,(R (R Z6564 u28 28) u116 116),Z2560,Z2560⟩,⟨Z3719,(R Z7578 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z720 7),(R Z5022 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,(R Z5821 u109 109),Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z6756,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),Z7831,(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4448 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5437 u32 32),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2177,Z6144,Z2177,Z2177⟩,⟨(R (R Z3118 u116 116) u128 128),Z6948,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z293,(R (R Z4779 u22 22) u76 76),Z293,Z293⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5567 u29 29) u93 93),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2321 u61 61),Z6424,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3515,(R Z7248 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4922 u14 14) u22 22),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1731,(R Z5753 u109 109),Z1731,Z1731⟩,⟨Z2619,(R Z6636 u104 104),Z2619,Z2619⟩,⟨Z3763,(R Z7613 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u80 Z794 80),(R Z5216 u22 22),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5855,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z6802,Z2878,Z2878⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z5478,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,(R (R Z5604 u32 32) u117 117),Z1378,Z1378⟩,⟨(R u63 Z2417 63),Z6480,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3610,Z7316,Z3610,Z3610⟩⟩,⟨⟨(R Z540 u76 76),(R Z4960 u14 14),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u100 Z1754 100),Z5772,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2660 u116 116),Z6690,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,Z7719,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5241 u22 22) u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z5980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5514 u29 29) u32 32) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z4856 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5629 u32 32) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2487 80),(R Z6526 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3665,Z7518,Z3665,Z3665⟩⟩,⟨⟨Z626,(R (R Z4982 u14 14) u32 32),Z626,Z626⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2687 u36 36),(R Z6726 u104 104),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3866,(R (R Z7752 u28 28) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5280 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2044,Z6028,Z2044,Z2044⟩,⟨(R u121 Z2960 121),(R Z6867 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4411 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R (R Z5422 u29 29) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨(R u121 Z3047 121),Z6893,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4743 u14 14) u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5552 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2276 100),(R Z6384 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3430,Z7185,Z3430,Z3430⟩⟩,⟨⟨Z436,(R Z4883 u76 76),Z436,Z436⟩,⟨(R u65 Z1689 65),Z5722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6576,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,(R Z7586 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5027 u14 14),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1894,(R Z5829 u109 109),Z1894,Z1894⟩,⟨(R u63 Z2836 63),(R Z6762 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4006 u76 76),(R (R Z7844 u104 104) u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4459 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5455,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2186,Z6160,Z2186,Z2186⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6961 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R Z4803 u76 76),Z297,Z297⟩,⟨Z1352,(R (R Z5572 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u126 Z2391 126),Z6440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R (R Z7255 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z499,(R (R Z4927 u14 14) u22 22),Z499,Z499⟩,⟨(R Z1738 u36 36),(R Z5757 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2629,Z6652,Z2629,Z2629⟩,⟨Z3780,Z7622,Z3780,Z3780⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5225 u22 22) u29 29) u93 93),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1960,(R Z5863 u117 117),Z1960,Z1960⟩,⟨Z2897,Z6807,Z2897,Z2897⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2221,Z6218,Z2221,Z2221⟩,⟨Z3322,Z7084,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R (R Z5613 u32 32) u117 117),Z1388,Z1388⟩,⟨(R Z2449 u109 109),Z6492,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3632,Z7490,Z3632,Z3632⟩⟩,⟨⟨Z545,(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),Z545,Z545⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z6700,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3830,Z7729,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z853 65),(R Z5258 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6841 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4313 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5518 u29 29) u32 32) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R Z6276 u104 104),Z2245,Z2245⟩,⟨Z3378,(R Z7126 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4862 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1584,(R Z5635 u32 32),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z6536 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7528 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5002 u14 14),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u100 Z1846 100),Z5800,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6735,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R (R Z7757 u28 28) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5287 u22 22) u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z2053 u36 36),Z6040,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2964 121),Z6871,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4416 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R (R Z5426 u29 29) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2160 u58 58),Z6116,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),Z6897,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4747 u14 14) u76 76) u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1235,(R (R Z5557 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u100 Z2285 100),(R Z6396 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3446,Z7211,Z3446,Z3446⟩⟩,⟨⟨(R Z462 u14 14),(R Z4887 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1698 65),Z5735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6592,Z2605,Z2605⟩,⟨Z3739,(R Z7590 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5038 u14 14) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5840,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2857,Z6772,Z2857,Z2857⟩,⟨(R Z4022 u76 76),(R Z7851 u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,Z5459,Z1106,Z1106⟩,⟨Z2191,Z6168,Z2191,Z2191⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4808 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3550,(R Z7267 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z515,(R (R Z4931 u14 14) u22 22),Z515,Z515⟩,⟨Z1743,(R Z5762 u109 109),Z1743,Z1743⟩,⟨Z2637,(R Z6668 u116 116),Z2637,Z2637⟩,⟨Z3786,(R Z7630 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5229 u22 22) u29 29) u93 93),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1972 u104 104),Z5954,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2908,Z6814,Z2908,Z2908⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,(R Z6228 u116 116),Z2226,Z2226⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4832 u32 32) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z5619 u32 32),Z1392,Z1392⟩,⟨(R (R Z2453 u109 109) u127 127),Z6502,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,(R Z7499 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z561,(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),Z561,Z561⟩,⟨Z1782,(R Z5783 u117 117),Z1782,Z1782⟩,⟨(R u20 Z2670 20),(R Z6712 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3840,(R Z7737 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z864,(R Z5266 u22 22),Z864,Z864⟩,⟨(R u71 Z2016 71),Z6004,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4328⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4688,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1177,(R (R Z5536 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2252,Z6292,Z2252,Z2252⟩,⟨Z3385,(R (R Z7135 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R Z4866 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5643 u32 32) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6548 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z7559 u104 104) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z683,(R (R Z5013 u14 14) u109 109),Z683,Z683⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5807 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2812 126),(R Z6746 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3915,(R Z7765 u28 28),Z3915,Z3915⟩⟩,⟨⟨Z943,(R Z5293 u22 22),Z943,Z943⟩,⟨(R u57 Z2086 57),Z6056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z6879 u116 116),Z3018,Z3018⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4439 u32 32) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5433 u32 32),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2164,Z6128,Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6907 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4773 u22 22) u76 76),Z288,Z288⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6408,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7224,Z3501,Z3501⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4894 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6608,Z2611,Z2611⟩,⟨Z3758,(R Z7594 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z749 71),(R Z5048 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1925,(R Z5847 u117 117),Z1925,Z1925⟩,⟨(R Z2874 u117 117),Z6793,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4555,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R Z5469 u117 117),Z1118,Z1118⟩,⟨Z2204,Z6188,Z2204,Z2204⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6999 u28 28) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1373,Z1373⟩,⟨(R u63 Z2409 63),Z6464,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3570,(R Z7288 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z531,(R Z4955 u14 14),Z531,Z531⟩,⟨(R u100 Z1750 100),Z5768,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,(R Z6680 u104 104),Z2656,Z2656⟩,⟨Z3803,(R Z7685 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5233 u22 22) u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u104 104),Z5968,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6822,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨Z87,Z4614,Z87,Z87⟩,⟨(R u7 Z1148 7),(R (R (R Z5510 u29 29) u32 32) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,⟨Z3352,(R Z7093 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4851 u76 76) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5625 u32 32) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6516 u104 104),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3649,(R Z7512 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1791,(R Z5791 u109 109),Z1791,Z1791⟩,⟨Z2677,Z6718,Z2677,Z2677⟩,⟨Z3860,(R (R Z7743 u28 28) u104 104),Z3860,Z3860⟩⟩,⟨⟨Z909,(R Z5272 u22 22),Z909,Z909⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6857,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4716 u117 117),Z194,Z194⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5542 u29 29) u93 93),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2261,Z6360,Z2261,Z2261⟩,⟨Z3412,Z7155,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),(R Z4871 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1638 80),Z5710,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2542 121),(R Z6556 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7566 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5017 u14 14) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5817 u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6752,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3976 u14 14) u76 76),Z7822,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5303 u22 22) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2112 121),(R Z6064 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5418 u29 29) u32 32) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2131 u109 109),Z6092,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3033 57),Z6890,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R (R Z5548 u29 29) u93 93),Z1223,Z1223⟩,⟨Z2271,Z6376,Z2271,Z2271⟩,⟨Z3425,(R Z7170 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4877 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R Z5717 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6566 u28 28),Z2576,Z2576⟩,⟨Z3722,Z7581,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z722 7),(R Z5023 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1885,(R Z5825 u109 109),Z1885,Z1885⟩,⟨Z2831,Z6758,Z2831,Z2831⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),Z7837,(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4450 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u29 29),(R Z5438 u32 32),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6949 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4781 u22 22) u76 76),Z294,Z294⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7251 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),Z493,Z493⟩,⟨Z1732,Z5754,Z1732,Z1732⟩,⟨Z2620,Z6644,Z2620,Z2620⟩,⟨Z3775,Z7615,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z798 80),(R Z5217 u22 22),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5857 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,(R Z6804 u116 116),Z2884,Z2884⟩,(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4573 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R Z5482 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2213,Z6208,Z2213,Z2213⟩,⟨Z3319,Z7049,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R (R Z5609 u32 32) u109 109),Z1379,Z1379⟩,⟨Z2423,Z6484,Z2423,Z2423⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z541 u76 76),(R Z4961 u14 14),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R Z2661 u116 116),Z6692,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3826,(R Z7723 u104 104),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5242 u22 22) u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z5984,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6835,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5515 u29 29) u32 32) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨Z3373,(R Z7105 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4857 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5632 u32 32),Z1553,Z1553⟩,⟨(R u80 Z2493 80),(R Z6528 u116 116),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3668,(R Z7520 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4984 u14 14) u32 32),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2732,Z6728,Z2732,Z2732⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z915 u90 90),(R Z5282 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2046,Z6030,Z2046,Z2046⟩,⟨(R u121 Z2961 121),Z6868,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4412 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z6894,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z247,(R (R Z4744 u14 14) u76 76),Z247,Z247⟩,⟨(R Z1231 u84 84),(R (R Z5554 u29 29) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2279 100),Z6386,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3439,Z7202,Z3439,Z3439⟩⟩,⟨⟨Z440,(R Z4884 u76 76),Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z5727 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6580,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3735,Z7587,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1897,(R (R Z5832 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u63 Z2839 63),Z6766,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4010 u76 76),(R Z7845 u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4462 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5456 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2187,(R Z6162 u116 116),Z2187,Z2187⟩,⟨(R u126 Z3197 126),Z6964,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4804 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R Z6442 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7258,Z3524,Z3524⟩⟩,⟨⟨Z500,(R (R Z4928 u14 14) u22 22),Z500,Z500⟩,⟨(R u100 Z1739 100),Z5758,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2632,(R Z6656 u104 104),Z2632,Z2632⟩,⟨Z3782,(R Z7623 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1968,(R Z5864 u117 117),Z1968,Z1968⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6808 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4590 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4827 u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R Z5614 u32 32),Z1389,Z1389⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6494 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z548,(R (R (R Z4968 u14 14) u29 29) u93 93),Z548,Z548⟩,⟨Z1763,(R Z5779 u117 117),Z1763,Z1763⟩,⟨Z2665,(R Z6704 u116 116),Z2665,Z2665⟩,⟨Z3833,(R Z7732 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z854 65),(R Z5259 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6842 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4667,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5519 u29 29) u32 32) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z6280,Z2246,Z2246⟩,⟨Z3380,(R Z7128 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),(R Z4863 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,(R Z5638 u32 32),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z6538 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R (R Z7529 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u80 Z679 80),(R Z5006 u14 14),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1848 100),Z5802,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6737,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2054,Z6046,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4386 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4430 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6120,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6898,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z284,(R (R Z4748 u14 14) u76 76),Z284,Z284⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2291 u76 76),Z6400,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3447,Z7216,Z3447,Z3447⟩⟩,⟨⟨Z473,(R Z4889 u76 76),Z473,Z473⟩,⟨(R u65 Z1700 65),(R Z5739 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),(R Z6594 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3752,(R Z7591 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5043 u14 14) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5841,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2858,Z6773,Z2858,Z2858⟩,⟨(R Z4023 u76 76),(R Z7852 u116 116),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4539 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5461,Z1108,Z1108⟩,⟨Z2194,Z6172,Z2194,Z2194⟩,⟨(R u126 Z3207 126),(R Z6995 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4810 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,(R (R Z5578 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2402,(R Z6454 u28 28),Z2402,Z2402⟩,⟨Z3564,(R Z7278 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z517,(R (R Z4934 u14 14) u22 22),Z517,Z517⟩,⟨Z1744,(R Z5763 u109 109),Z1744,Z1744⟩,⟨Z2651,Z6672,Z2651,Z2651⟩,⟨Z3787,(R Z7632 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1973 u104 104),Z5956,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6815,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R (R Z4197 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4606 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5499 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,Z6232,Z2228,Z2228⟩,⟨Z3337,(R Z7090 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4833 u32 32) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R Z5620 u32 32),Z1393,Z1393⟩,⟨Z2454,Z6508,Z2454,Z2454⟩,⟨Z3644,Z7500,Z3644,Z3644⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4972 u14 14) u29 29) u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1787 u36 36),Z5786,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2671,Z6713,Z2671,Z2671⟩,⟨Z3854,(R Z7738 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u26 Z873 26),(R Z5268 u22 22),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6847 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4330⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4696 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1182,(R (R Z5537 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2254,Z6352,Z2254,Z2254⟩,⟨Z3386,(R Z7136 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4868 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1604 u127 127),(R Z5644 u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2525 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3708,Z7561,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z689 80),(R Z5014 u14 14),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5808,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2813 126),Z6748,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3918 u29 29) u93 93),(R (R Z7766 u28 28) u116 116),(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩,⟨⟨Z954,(R Z5295 u22 22),Z954,Z954⟩,⟨(R u57 Z2089 57),Z6058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6881 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4443 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5434 u32 32),Z1023,Z1023⟩,⟨Z2166,(R Z6130 u28 28),Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6909,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4774 u22 22) u76 76),Z290,Z290⟩,⟨(R u121 Z1277 121),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R Z7225 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4895 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1712,(R Z5747 u117 117),Z1712,Z1712⟩,⟨(R Z2612 u116 116),(R Z6622 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3759,(R (R Z7595 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5051 u14 14) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R (R Z2875 u117 117) u127 127),Z6795,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4558 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z5470,Z1121,Z1121⟩,⟨Z2207,Z6192,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7031,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R (R Z5584 u29 29) u93 93),Z1375,Z1375⟩,⟨(R u63 Z2411 63),Z6468,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3572,(R Z7290 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z532,(R Z4956 u14 14),Z532,Z532⟩,⟨(R u100 Z1751 100),Z5769,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2657,(R (R Z6682 u104 104) u116 116),Z2657,Z2657⟩,⟨Z3805,(R Z7691 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5237 u22 22) u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6823,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨Z88,Z4616,Z88,Z88⟩,⟨(R u7 Z1149 7),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2237,Z6252,Z2237,Z2237⟩,⟨Z3353,Z7096,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),(R Z4852 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5626 u32 32) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6518,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4976 u14 14) u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1792 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u20 Z2679 20),Z6720,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3861,(R Z7745 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5274 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6858 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R (R (R Z5543 u29 29) u93 93) u109 109),Z1210,Z1210⟩,⟨(R Z2264 u36 36),(R Z6362 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3413,(R Z7156 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4872 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1640 80),Z5711,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2547 121),(R Z6558 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z7568 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z705,(R Z5018 u14 14),Z705,Z705⟩,⟨Z1871,(R Z5818 u109 109),Z1871,Z1871⟩,⟨Z2825,Z6753,Z2825,Z2825⟩,⟨(R Z3990 u76 76),(R Z7824 u104 104),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5304 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),Z6068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6885,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4400 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R (R Z5420 u29 29) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2136,(R Z6094 u116 116),Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z6891 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4741 u14 14) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R (R Z5549 u29 29) u93 93),Z1224,Z1224⟩,⟨(R u100 Z2273 100),Z6380,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3427,(R Z7172 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),Z5719,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6568 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3725,Z7584,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z723 7),(R Z5024 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,(R Z5826 u109 109),Z1888,Z1888⟩,⟨Z2832,(R Z6759 u104 104),Z2832,Z2832⟩,⟨(R (R Z3997 u32 32) u76 76),(R Z7840 u116 116),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4452 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R Z5439 u32 32) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2183,(R Z6150 u104 104),Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z6955,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z295,(R (R Z4800 u32 32) u76 76),Z295,Z295⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5569 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2388 126),(R Z6432 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7253 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z496,(R (R (R Z4924 u14 14) u22 22) u32 32),Z496,Z496⟩,⟨(R Z1734 u36 36),Z5755,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2623,(R Z6646 u116 116),Z2623,Z2623⟩,⟨Z3776,Z7617,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1957,(R Z5858 u117 117),Z1957,Z1957⟩,⟨Z2885,Z6805,Z2885,Z2885⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4575 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5483 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨Z3320,Z7054,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,(R Z5611 u32 32),Z1381,Z1381⟩,⟨Z2432,(R Z6486 u116 116),Z2432,Z2432⟩,⟨Z3613,(R (R Z7360 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4962 u14 14) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1756,(R Z5775 u117 117),Z1756,Z1756⟩,⟨(R Z2662 u116 116),(R Z6694 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3827,Z7727,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5986,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6836,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4244 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5516 u29 29) u32 32) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6268,Z2242,Z2242⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4859 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u63 Z1571 63),(R Z5633 u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6532,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3672,(R Z7525 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4985 u14 14) u32 32),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1805,(R Z5798 u117 117),Z1805,Z1805⟩,⟨Z2735,(R Z6729 u116 116),Z2735,Z2735⟩,⟨Z3875,(R (R Z7754 u28 28) u104 104),Z3875,Z3875⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5283 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨(R u121 Z2962 121),(R Z6869 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4414 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R (R Z5424 u29 29) u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6108,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6895,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4745 u14 14) u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1232,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1232,Z1232⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4885 u76 76) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1694 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2593,(R Z6584 u104 104),Z2593,Z2593⟩,⟨Z3737,(R Z7588 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5033 u14 14) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1919 u109 109),Z5838,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 Z2842 63),Z6767,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4014 u76 76),(R (R Z7846 u104 104) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4464 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5457,Z1103,Z1103⟩,⟨Z2188,(R Z6164 u116 116),Z2188,Z2188⟩,⟨(R u126 Z3198 126),(R Z6969 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4806 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1359,(R (R Z5574 u29 29) u93 93),Z1359,Z1359⟩,⟨(R u126 Z2394 126),(R Z6444 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z7262,Z3525,Z3525⟩⟩,⟨⟨Z503,(R (R (R Z4929 u14 14) u22 22) u109 109),Z503,Z503⟩,⟨(R u100 Z1740 100),Z5759,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2634,Z6660,Z2634,Z2634⟩,⟨Z3783,(R Z7624 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1969,Z5866,Z1969,Z1969⟩,⟨(R (R Z2900 u54 54) u64 64),Z6811,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5490 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,⟨Z3326,Z7087,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R (R Z5617 u32 32) u109 109),Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6496 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3635,Z7494,Z3635,Z3635⟩⟩,⟨⟨Z550,(R (R (R Z4969 u14 14) u29 29) u93 93),Z550,Z550⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨Z2667,Z6708,Z2667,Z2667⟩,⟨Z3835,(R Z7734 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R Z5263 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z5996,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6844 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4318 u32 32)⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5532 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,Z6284,Z2248,Z2248⟩,⟨Z3382,(R Z7133 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4864 u76 76) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5639 u32 32) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6542 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,Z7535,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5008 u14 14) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1853 100),(R Z5803 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6738 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z7763 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5289 u22 22) u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2055 u36 36),Z6048,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4388 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4431 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),(R (R Z5428 u29 29) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6124,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,(R Z6899 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z285,(R (R Z4749 u14 14) u76 76),Z285,Z285⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z484,(R Z4891 u76 76),Z484,Z484⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),(R Z6596 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3754,(R (R Z7592 u28 28) u104 104),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R Z5044 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5843 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6774 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨Z2196,Z6180,Z2196,Z2196⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6996 u28 28) u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R (R Z5579 u29 29) u93 93),Z1370,Z1370⟩,⟨(R u63 Z2404 63),(R Z6456 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,(R (R Z7285 u104 104) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z518,(R (R Z4935 u14 14) u22 22),Z518,Z518⟩,⟨Z1746,(R (R Z5764 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2652,(R Z6674 u104 104),Z2652,Z2652⟩,⟨Z3789,(R (R Z7650 u28 28) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z811,(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),Z811,Z811⟩,⟨(R Z1974 u104 104),Z5960,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6816 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4607 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,Z6240,Z2230,Z2230⟩,⟨Z3341,Z7091,Z3341,Z3341⟩⟩,⟨⟨Z334,(R (R Z4835 u32 32) u76 76),Z334,Z334⟩,⟨Z1427,(R (R Z5621 u32 32) u117 117),Z1427,Z1427⟩,⟨Z2459,Z6512,Z2459,Z2459⟩,⟨Z3645,Z7501,Z3645,Z3645⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4973 u14 14) u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1788 u36 36),(R Z5789 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2673 20),Z6714,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3858,(R (R Z7739 u28 28) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5270 u22 22),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u71 Z2019 71),(R Z6010 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),Z6850,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4331⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4702,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1189 20),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2255,Z6356,Z2255,Z2255⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z4869 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5708,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,(R Z7562 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z691 80),(R Z5015 u14 14),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5811 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z6750,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3967,(R (R Z7768 u28 28) u116 116),Z3967,Z3967⟩⟩,⟨⟨Z958,(R Z5300 u22 22),Z958,Z958⟩,⟨(R u57 Z2093 57),Z6060,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z6882,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4394 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4445 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5435 u32 32) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2171,(R Z6132 u28 28),Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6911,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4777 u22 22) u76 76),Z291,Z291⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5564 u29 29) u93 93) u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6412 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7244,Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4896 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1720,(R Z5748 u117 117),Z1720,Z1720⟩,⟨Z2613,Z6628,Z2613,Z2613⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1931,(R Z5853 u117 117),Z1931,Z1931⟩,⟨(R Z2876 u127 127),(R Z6796 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),(R Z5473 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2209,(R Z6194 u28 28),Z2209,Z2209⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7039,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,(R Z5598 u32 32),Z1376,Z1376⟩,⟨(R u63 Z2413 63),Z6472,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3574,(R Z7292 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z535,(R Z4957 u14 14),Z535,Z535⟩,⟨(R u100 Z1752 100),(R Z5770 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2658,(R (R Z6684 u104 104) u116 116),Z2658,Z2658⟩,⟨Z3806,(R Z7693 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5238 u22 22) u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z5976,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6826,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2238,(R Z6254 u28 28),Z2238,Z2238⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R Z4853 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5627 u32 32) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2481,Z6520,Z2481,Z2481⟩,⟨Z3661,Z7515,Z3661,Z3661⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4977 u14 14) u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1794 100),(R Z5793 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u20 Z2681 20),Z6723,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3862,(R (R Z7746 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5277 u22 22) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2024 u104 104),(R Z6022 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2958 121),Z6863,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,(R (R Z5544 u29 29) u93 93),Z1212,Z1212⟩,⟨(R Z2267 u36 36),(R Z6364 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3415,(R Z7158 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z4873 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1649 80),Z5712,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z7571,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R Z5019 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1874,(R (R Z5819 u109 109) u117 117),Z1874,Z1874⟩,⟨Z2826,(R Z6754 u28 28),Z2826,Z2826⟩,⟨(R (R (R Z3993 u29 29) u76 76) u93 93),(R (R Z7825 u104 104) u116 116),(R (R (R Z3993 u29 29) u76 76) u93 93),(R (R (R Z3993 u29 29) u76 76) u93 93)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5307 u22 22) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),Z6076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6887,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4402 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35554 ok35554)
