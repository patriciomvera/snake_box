import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954873077803057163) (lf 90117) (lf 90117)) (node (lf 62126769446957) (lf 16643981424) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 136347495825514) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 8781559983183671934988) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 918844280247222296) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362575917) (lf 864791191529979958) (lf 4362575917) (lf 4362575917)) (node (lf 6376087631) (lf 137999044313114) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 8560054946807259938842) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 864776897476165660) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182341) (lf 119854284357690) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071984270166999206) (lf 1130514569895690302) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 936849889374634032) (lf 3391829) (lf 3391829))) (node (node (lf 1315075282931302404) (lf 13422362682) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130305886871749) (lf 8412670172889455689804) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 101164197134344) (lf 62129856913457) (lf 62129856913457)) (lf 3506559))) (node (node (node (lf 1597603) (lf 125351439925259) (lf 1597603) (lf 1597603)) (node (lf 12416606357) (lf 7822284272944942678060) (lf 12416606357) (lf 12416606357)) (node (lf 16711950549) (lf 1130500272620437512) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 1044916484389994516) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 1117015860944044056) (lf 2214731785) (lf 2214731785)) (node (lf 1441187619047702576) (lf 954863183674900534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821457) (lf 138000520839200) (lf 17248821457) (lf 17248821457)) (node (lf 3375405) (lf 936845484885409824) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 8043735265026314502172) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 918839884616663104) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 1130525566220091472) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539297) (lf 114361557975110) (lf 3539297) (lf 3539297))) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987)) (lf 85769020735499))) (node (node (node (lf 11074117765) (lf 11543085080) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 8486457131592242069548) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 1130494775330652172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 6272586621870053474326) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 981890277923356730) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1130511269750145062) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 1044942872669356064) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 1026906484061798428) (lf 4228112411) (lf 4228112411)) (node (lf 15638012041) (lf 1026926275673751616) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164705535475754) (lf 666607516339306504) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3285391) (lf 8560199085085080240196) (lf 3285391) (lf 3285391))) (node (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 9150611997831264501844) (lf 123709085556937) (lf 123709085556937)) (node (lf 991351) (lf 8559955859918876213260) (lf 991351) (lf 991351)) (lf 917515))) (node (node (node (lf 13422895236) (lf 1008900880973791256) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 1116987273641852972) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 137998641971220) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7674728322658879438870) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 9150404801462079504412) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 981896874993221690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 101166881873968) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7674701309857208188966) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 11543593004) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 9150566955237920948296) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 936823494652723208) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 1062946280693907620) (lf 14630649946) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728659) (lf 1026943867457142880) (lf 1728659) (lf 1728659)) (node (lf 141303956299961) (lf 882782497342226444) (lf 141303956299961) (lf 141303956299961)) (lf 100063074762763)))) (node (node (node (node (lf 155659) (lf 981896874993221643) (lf 155659) (lf 155659)) (node (lf 1369155863667154960) (lf 864785690750566444) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 2023647) (lf 16845283398) (lf 2023647) (lf 2023647)) (node (lf 7449862207) (lf 7231799298206673846292) (lf 7449862207) (lf 7449862207))) (node (node (lf 112160656171140) (lf 1008918473160097816) (lf 112160656171140) (lf 112160656171140)) (node (lf 35738356244535) (lf 8043681236124437119030) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212570) (lf 1130500273828397082) (lf 15034212570) (lf 15034212570)) (node (lf 3195173) (lf 936849887898239002) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 8043681221830785957916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 1117015860944044090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 882802288686039088) (lf 3539285) (lf 3539285))) (node (node (lf 15369281699) (lf 15033172026) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 855758700689211400) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3892510731))) (node (node (node (lf 1409359877) (lf 10469212184) (lf 1409359877) (lf 1409359877)) (node (lf 12349489300) (lf 864785693569187884) (lf 12349489300) (lf 12349489300)) (node (lf 52233044189211) (lf 137997836664840) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 8560081965106489327636) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 126450951569432) (lf 5436088337) (lf 5436088337)) (node (lf 106115691389105) (lf 981884781841825846) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 16844898336) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 107764488110112) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663781805736230924) (lf 954848890023739420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874309) (lf 954868681233039424) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1130534363923857512) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457381) (lf 1071971072872398928) (lf 3457381) (lf 3457381))) (node (node (lf 58827831877675) (lf 112163608428616) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1117004865827848268) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 666609712812425228) (lf 2023635) (lf 2023635)) (lf 12214255627))) (node (node (node (lf 13221798021) (lf 13422362648) (lf 13221798021) (lf 13221798021)) (node (lf 105015642841239) (lf 8486484153190006341676) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 137998105100300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 6272631657866327261206) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 105560230330426) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 1044949469739221024) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 85769424027676) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 8412634141893413404744) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 7010438362724686807048) (lf 1941613) (lf 1941613)) (node (lf 3441009) (lf 999910174259494982) (lf 3441009) (lf 3441009))) (node (node (lf 90673421238057828838834188) (lf 136353133035596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15034097868) (lf 1117009263874359380) (lf 15034097868) (lf 15034097868)) (node (lf 974903) (lf 6493929530858903093260) (lf 974903) (lf 974903)) (lf 94561892663307))) (node (node (node (lf 13422895236) (lf 900819985864507416) (lf 13422895236) (lf 13422895236)) (node (lf 34638710399003) (lf 954863182198292534) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 137998775877654) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 8560226081394077073430) (lf 3490073) (lf 3490073))) (node (node (lf 10256524826167014998022) (lf 954848888547131420) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111747289283) (lf 112157702848570) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1130511270421233712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 8560199068592405823526) (lf 3293511) (lf 3293511))) (node (node (lf 3422904355) (lf 105565330604086) (lf 3422904355) (lf 3422904355)) (node (lf 51132458688581) (lf 9150593976835685220424) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856929895) (lf 8560027915313891016712) (lf 62129856929895) (lf 62129856929895)) (lf 3375485)) (node (node (lf 1450155) (lf 15033253984) (lf 1450155) (lf 1450155)) (node (lf 51132995625029) (lf 123152819372128) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315186360) (lf 8560036924712169029644) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 112155286781963)))) (node (node (node (node (lf 548883) (lf 116555346771979) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 981879282807029804) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 1130480481410842632) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014103650366) (lf 7010456383720266088468) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253969) (lf 116555346771992) (lf 253969) (lf 253969)) (node (lf 4362592287) (lf 900819988549009462) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 137999044624410) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 8560226083593100328986) (lf 3227943) (lf 3227943))) (node (node (lf 10470252690) (lf 9150485866255372320796) (lf 10470252690) (lf 10470252690)) (node (lf 12027628456416746422278) (lf 126451354222650) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642343) (lf 1130534361507938372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 8781695110963702595632) (lf 3490139) (lf 3490139))) (node (node (lf 15369281669) (lf 917562) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 981896876469731404) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 882780298453483528) (lf 974965) (lf 974965)) (lf 819740897712504843))) (node (node (node (lf 2483134469) (lf 864776894657298456) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1130531058946473992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7231979442191768993812) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231119024) (lf 1026920777712959542) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 138004682096672) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 127555697704992) (lf 3359031) (lf 3359031))) (node (node (lf 120956816408716) (lf 8412697168098940895260) (lf 120956816408716) (lf 120956816408716)) (node (lf 14027399365) (lf 8412697187890150195264) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129425608) (lf 6051162634893771505672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309929) (lf 936853181466984510) (lf 3309929) (lf 3309929))) (node (node (lf 10994736881380184383498) (lf 125357748158536) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 53331750395977) (lf 981901274113589332) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371)) (lf 13422362635))) (node (node (node (lf 319495) (lf 15033171992) (lf 319495) (lf 319495)) (node (lf 7010591510958326464662) (lf 1008900882047959084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 1130485979774369812) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 83418980732527781374738436) (lf 7822194192156302082076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042021443) (lf 954873077803057210) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 138001058709546) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 8560054952304818077732) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 8043735289215570313288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 8559964864919107715080) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 1044957166320730182) (lf 3359091) (lf 3359091))) (node (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1008926170815397978) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743)) (lf 94565113888779))) (node (node (node (lf 614411) (lf 112155286781976) (lf 614411) (lf 614411)) (node (lf 11584834534455804051498) (lf 100062672142390) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 1130500273559961622) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 84667093221402) (lf 3293467) (lf 3293467))) (node (node (lf 12215050386) (lf 85769020981276) (lf 12215050386) (lf 12215050386)) (node (lf 125907840344261) (lf 1035944469373550650) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777123) (lf 1130525564072607792) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 8560081977201117233194) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947084) (lf 9150611991234194735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 8560054936911655288840) (lf 7584211023) (lf 7584211023)) (lf 3473789)) (node (node (lf 1400999) (lf 15301689444) (lf 1400999) (lf 1400999)) (node (lf 102762974726246480931749908) (lf 1035953266137808996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 8560054939110678544396) (lf 893021) (lf 893021)) (lf 918839882200645643)))) (node (node (node (node (lf 1335429) (lf 119853881704459) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 94565114003500) (lf 1466515) (lf 1466515)) (node (lf 1843401) (lf 137997836353544) (lf 1843401) (lf 1843401)) (node (lf 141303889002688) (lf 101165002129428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1140957193) (lf 119854284357656) (lf 1140957193) (lf 1140957193)) (node (lf 12953575607) (lf 8265060179407863906358) (lf 12953575607) (lf 12953575607)) (node (lf 15101321437) (lf 1130534358689366042) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 999892582073188384) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 9150485886046581620800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227529) (lf 138004682096710) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408225) (lf 1044939579503476798) (lf 3408225) (lf 3408225))) (node (node (lf 1324114368157466630) (lf 116561118134336) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898083468) (lf 1008918474234003532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1044909887320539144) (lf 974931) (lf 974931)) (lf 954848888546885643))) (node (node (node (lf 10000343173) (lf 1026906483658555416) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 8412634126500250615852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955624935450) (lf 1130485979237498892) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 8560145015501272629268) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 100063075188790) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 999903577189629984) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 128106595131529) (lf 1008911876761583680) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030211084331) (lf 5682263782215928414216) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457387) (lf 8560289153779092930622) (lf 3457387) (lf 3457387))) (node (node (lf 26941055131685) (lf 136352864600136) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1008922872280514644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126035161941164210) (lf 666609715362562060) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 15033171979))) (node (node (node (lf 79791760533807327459983364) (lf 917528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653869361651826838) (lf 1035922479409578028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1130494775867523092) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925))) (node (node (lf 14295408787) (lf 819740897981153308) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 109958276907066) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040484) (lf 1130514568553513002) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 8781695104366632828964) (lf 3178821) (lf 3178821))) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13691871426) (lf 9150539933640156676168) (lf 13691871426) (lf 13691871426)) (node (lf 7315693645) (lf 101164196823048) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 8781695125257353756746) (lf 3408249) (lf 3408249))) (node (node (lf 130304007577765) (lf 123159932829786) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1035947768177016922) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8191048000041778364428) (lf 2039929) (lf 2039929)) (lf 864791188308672523))) (node (node (node (lf 81000833945388945089052676) (lf 981890277923356696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834533905444192282) (lf 7822284278442500816950) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338139) (lf 1130514567211335702) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 828755800259641370) (lf 3440925) (lf 3440925))) (node (node (lf 18143619751945) (lf 7822284264148849655836) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907571875973) (lf 1008926169741606970) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 138004682702958) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 8191210146121038413866) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 12214681654) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1117002666804592712) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 7674638242969750470664) (lf 7449927759) (lf 7449927759)) (lf 3383707)) (node (node (lf 1958055) (lf 15435956326) (lf 1958055) (lf 1958055)) (node (lf 117112149942421) (lf 1117018059967430756) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 1044936278015803404) (lf 2105595) (lf 2105595)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 155653) (lf 1008916274136809483) (lf 155653) (lf 155653)) (node (lf 62126769446929) (lf 7379517379178834346028) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 137998105485324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941725) (lf 8560226075896518934540) (lf 1941725) (lf 1941725))) (node (node (lf 112711552835717) (lf 1008916274136809496) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575901) (lf 9150449851752004452406) (lf 4362575901) (lf 4362575901)) (node (lf 6376087583) (lf 1130493676758532122) (lf 6376087583) (lf 6376087583)) (node (lf 3211553) (lf 8781415875692177211418) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 864776897878818844) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172896167502018) (lf 1026943867054456890) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108013067185963174) (lf 1130517868430622782) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 1044936280431722544) (lf 3424597) (lf 3424597))) (node (node (lf 10773348923200854310916) (lf 13690830906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 936849886690279432) (lf 62129856716849) (lf 62129856716849)) (lf 3539327))) (node (node (node (lf 106663500726404) (lf 125351842578439) (lf 106663500726404) (lf 106663500726404)) (node (lf 12013838485) (lf 8265006130714777223212) (lf 12013838485) (lf 12013838485)) (node (lf 16711950537) (lf 138001058430984) (lf 16711950537) (lf 16711950537)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391))) (node (node (lf 3288473609) (lf 125351439925272) (lf 3288473609) (lf 3288473609)) (node (lf 1441187619047702560) (lf 954863184077553718) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214564942032) (lf 12348989472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 1044931877552914464) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 8043735284817523802176) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 1044949470611832912) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 127555697705030) (lf 3375461) (lf 3375461))) (node (node (lf 15503646887) (lf 12885770304) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1035940071595622476) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 8781695088973470040072) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 85769423388683))) (node (node (node (lf 13221601413) (lf 12214255640) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 954857686116761644) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1130496974353940492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 101165136347158) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (node (lf 5570617411) (lf 1008911876090232890) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 137999849930790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 114354578571296) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 1026906484464451612) (lf 6375596059) (lf 6375596059)) (node (lf 1044949476249731208) (lf 105560633327680) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13355938164705535279146) (lf 7674512142180183867400) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3309935) (lf 8560226106682844512324) (lf 3309935) (lf 3309935))) (node (node (lf 33538393350181) (lf 126457528238156) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329734856) (lf 1035944469642133588) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495)) (lf 16643981323))) (node (node (node (lf 13422895236) (lf 1026915279751708696) (lf 13422895236) (lf 13422895236)) (node (lf 16711688377) (lf 864791188308705334) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 1130514567077117972) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 864776894657544220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 112713432342723) (lf 1008918473160097850) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 138001058758704) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 8560145025396877279270) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 11543642156) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 8412724213885960978504) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1044909887320227848) (lf 15906480301) (lf 15906480301)) (lf 3539321)) (node (node (lf 1062946280693907596) (lf 136354072559706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1026943867859796064) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 76970511826956) (lf 136905775456441) (lf 136905775456441)) (lf 1116992771199516683)))) (node (node (node (node (lf 286731) (lf 112157300195339) (lf 286731) (lf 286731)) (node (lf 12953460909) (lf 900814488306401324) (lf 12953460909) (lf 12953460909)) (node (lf 1826967) (lf 138002266234954) (lf 1826967) (lf 1826967)) (node (lf 210014640652382) (lf 675621312663830548) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 112161729912964) (lf 112157300195352) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356244511) (lf 8265042165009354391606) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7453340374375221149722) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897477251082) (lf 8412616103305648078876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172895966150788) (lf 125351439925306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 138001863196740) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 7674728336952530599984) (lf 3359067) (lf 3359067))) (node (node (lf 11611185285) (lf 15301640250) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 8265123241897275113548) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 7674701293364533772296) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 105557411430411))) (node (node (node (lf 2483101701) (lf 774704900767711256) (lf 2483101701) (lf 2483101701)) (node (lf 101167016476820) (lf 864785693971841068) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398278171) (lf 1130514566271811592) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 855785094202769428) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 7517061144) (lf 5436219409) (lf 5436219409)) (node (lf 141300197744825) (lf 8412724203990356328502) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 138002265882656) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 12348604448) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 954848890426392604) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 954868681635692608) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 5460866824533992112136) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506533) (lf 1071984267011932264) (lf 3506533) (lf 3506533))) (node (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1117004865827897420) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603)) (lf 475143))) (node (node (node (lf 7231862348606289805445) (lf 13690830872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642742935) (lf 981879284283686956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 1130514566540247052) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 6493992586751244533782) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 105560632983610) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1130531060959739942) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 1071971067906097184) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749209) (lf 1116978477548830748) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979607107) (lf 918844282260521032) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194667) (lf 7231799291609604079624) (lf 7584194667) (lf 7584194667)) (node (lf 3457393) (lf 1044946171204288582) (lf 3457393) (lf 3457393))) (node (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097864) (lf 1117009263874408532) (lf 15034097864) (lf 15034097864)) (node (lf 7986798647) (lf 7010438364923710062604) (lf 7986798647) (lf 7986798647)) (lf 864785690750451723))) (node (node (node (lf 106507) (lf 100063074762776) (lf 106507) (lf 106507)) (node (lf 34638576115755) (lf 981884780365168694) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 765696601867157530) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856673923078) (lf 981870486714007580) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840311491) (lf 981901273039798330) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 138000521019440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 8781559997477323096102) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 109963377180726) (lf 6644129827) (lf 6644129827)) (node (lf 59928820162629) (lf 8486529204579442917448) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 7674593206973476683784) (lf 7584211051) (lf 7584211051)) (lf 3391869)) (node (node (lf 1450151) (lf 15033303136) (lf 1450151) (lf 1450151)) (node (lf 12544308438262509879364) (lf 1117015860944126048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411)) (lf 119852807700491)))) (node (node (node (node (lf 548899) (lf 116555749425163) (lf 548899) (lf 548899)) (node (lf 3959840787) (lf 1008900880973905964) (lf 3959840787) (lf 3959840787)) (node (lf 1843413) (lf 1130484879457419272) (lf 1843413) (lf 1843413)) (node (lf 17249018081) (lf 7231817312605183361044) (lf 17249018081) (lf 17249018081))) (node (node (lf 253963) (lf 116555749425176) (lf 253963) (lf 253963)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348688) (lf 1130514567479771162) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 1044925280483049504) (lf 3260711) (lf 3260711))) (node (node (lf 14631010459) (lf 7822338307344378200092) (lf 14631010459) (lf 14631010459)) (node (lf 98531217785703672605851654) (lf 7517061178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 138002265882694) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539291) (lf 882809992917844030) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284114751620) (lf 16643981370) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 9150566957436944203852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 7674728314962298044424) (lf 958563) (lf 958563)) (lf 85765799510027))) (node (node (node (lf 4630618117) (lf 918820090991050776) (lf 4630618117) (lf 4630618117)) (node (lf 34638307581975) (lf 900814490588217388) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1130534357481406472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 855765297758978068) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 10469457948) (lf 1812127763) (lf 1812127763)) (node (lf 140750441922744) (lf 1026920778115612726) (lf 140750441922744) (lf 140750441922744)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 130854232637472) (lf 3408183) (lf 3408183))) (node (node (lf 990878240020267148) (lf 981870487788011548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035269) (lf 981890278997311552) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 6272523563778688778248) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359083) (lf 1044939574134489150) (lf 3359083) (lf 3359083))) (node (node (lf 10994736881380117200906) (lf 126457259802696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843418185) (lf 981901274516242516) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795)) (lf 13690830855))) (node (node (node (lf 581639) (lf 15301640216) (lf 581639) (lf 581639)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1130488178797658132) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 7010555464011580047382) (lf 3326223) (lf 3326223))) (node (node (lf 10182981044251920580612) (lf 8264916049926136627228) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 981894675969933370) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 1130507971483648042) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8560081973902582349860) (lf 3506497) (lf 3506497))) (node (node (lf 35736342700049) (lf 109962706092076) (lf 35736342700049) (lf 35736342700049)) (node (lf 120410282221763) (lf 8412670170690432434248) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194661) (lf 693629111553441800) (lf 7584194661) (lf 7584194661)) (node (lf 3391859) (lf 1071984262045827142) (lf 3391859) (lf 3391859))) (node (node (lf 130303739125925) (lf 14227947604) (lf 130303739125925) (lf 130303739125925)) (node (lf 12470404363979179180050) (lf 9150593986731289870426) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655)) (lf 94565516541959))) (node (node (node (lf 1155085) (lf 125351036928024) (lf 1155085) (lf 1155085)) (node (lf 11584834534455804051482) (lf 1116992771199549494) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 138001058545686) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 1044919782924877850) (lf 3326235) (lf 3326235))) (node (node (lf 18143619768341) (lf 85769423634460) (lf 18143619768341) (lf 18143619768341)) (node (lf 112713432342661) (lf 116555346772026) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643239) (lf 1130534360165761072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 936849888971980842) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939107644646129676) (lf 1035937872975020104) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960551) (lf 7010555456314998652936) (lf 7449960551) (lf 7449960551)) (lf 3506557)) (node (node (lf 1564843) (lf 15301738596) (lf 1564843) (lf 1564843)) (node (lf 12544308438262509764628) (lf 9150621013826612281444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 892989) (lf 8560081960708442816524) (lf 892989) (lf 892989)) (lf 954868679756480523)))) (node (node (node (node (lf 1597573) (lf 119854284357643) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 94565516656684) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1130493675550572552) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 855765297221861396) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 1026943867054456856) (lf 2214731789) (lf 2214731789)) (node (lf 12886466742) (lf 918834387058524214) (lf 12886466742) (lf 12886466742)) (node (lf 15101321425) (lf 137999715434528) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 101166881308704) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 7822338327135587500096) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1130517869235929162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440993) (lf 107764488126532) (lf 3440993) (lf 3440993))) (node (node (lf 1324114369164140550) (lf 119859653066816) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 8560199052099731406856) (lf 974899) (lf 974899)) (lf 981870486713761803))) (node (node (node (lf 11074084997) (lf 85769020735512) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 8486421102795223040044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765561280206010400794) (lf 1130488178260787212) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 8560172037099036901396) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 900825483422728250) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 1130500274633703462) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391803) (lf 1044939574134423584) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 1008892085552283676) (lf 4228128799) (lf 4228128799)) (node (lf 15638077641) (lf 1008911877164236864) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801099) (lf 666607513789169672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 8781695118660283990078) (lf 3506539) (lf 3506539))) (node (node (lf 33538393350187) (lf 116561923440716) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901283135817486237712) (lf 9150593983432754987092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991349) (lf 7453151215494289850380) (lf 991349) (lf 991349)) (lf 15435874315))) (node (node (node (lf 9740205138888510980100) (lf 16643981336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653868811560468630) (lf 1035922479812231212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 1130496974890811412) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 7674701301061115166742) (lf 3277077) (lf 3277077))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 55531042021381) (lf 109958679560250) (lf 55531042021381) (lf 55531042021381)) (node (lf 1044961022799544484) (lf 1130517867088445482) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 7010555472807673069606) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919820304) (lf 123156845821996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14631403723) (lf 8412697192288196706376) (lf 14631403723) (lf 14631403723)) (node (lf 7315693613) (lf 855758700152094728) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 8560289163674697580624) (lf 3424633) (lf 3424633))) (node (node (lf 130304007577741) (lf 125358956118106) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1035947768579670106) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 8781343810401557757964) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 981884780365135883))) (node (node (node (lf 81000834017446539126980612) (lf 1026926274868150296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575931) (lf 8043645207327418089526) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034719) (lf 1130517865746268182) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473693) (lf 7010528444612839030810) (lf 3473693) (lf 3473693))) (node (node (lf 1261025489527685128) (lf 8043645193033766928412) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 125908377247941) (lf 1026940568519524410) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1130511271360757822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 8560172049193664806954) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 12214730806) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 1117002666804641864) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666995278) (lf 8560081958509419560968) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3408255)) (node (node (lf 1958079) (lf 136354877866086) (lf 1958079) (lf 1958079)) (node (lf 14832804037) (lf 126451354255462) (lf 14832804037) (lf 14832804037)) (node (lf 2056429) (lf 7453340366678639755276) (lf 2056429) (lf 2056429)) (lf 105560230330379))))) (node (node (node (node (node (lf 286725) (lf 1026930672914726923) (lf 286725) (lf 286725)) (node (lf 1369129474381414416) (lf 7822239236948668891180) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1827027) (lf 137999716098084) (lf 1827027) (lf 1827027)) (node (lf 140754267504860) (lf 828744804740546580) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 112711552966797) (lf 109958276907032) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 7527172402059630149686) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393756454942) (lf 1130494776270176282) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 828759098794573850) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 9150449837458353291292) (lf 50031738740763) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 123152416636986) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996326) (lf 1130525565012131902) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473749) (lf 7453340386469849055280) (lf 3473749) (lf 3473749))) (node (node (lf 11611185315) (lf 14227767354) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 954875278302806092) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722695761) (lf 1044936277747367944) (lf 62129722695761) (lf 62129722695761)) (lf 196619))) (node (node (node (lf 1089541) (lf 125351842578443) (lf 1089541) (lf 1089541)) (node (lf 12416491669) (lf 8412580083304722071596) (lf 12416491669) (lf 12416491669)) (node (lf 136354475966664) (lf 1130507969201946632) (lf 136354475966664) (lf 136354475966664)) (node (lf 3318163) (lf 7010501419716539875348) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 125351842578456) (lf 5435957257) (lf 5435957257)) (node (lf 1441187619047604256) (lf 9150539923744552026166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 16845832224) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 1071953475719790624) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736280076) (lf 8412670146501176623132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 8265096213702441074752) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 1130534362313244752) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 1044946176573243466) (lf 3391845) (lf 3391845))) (node (node (lf 126456052375714) (lf 12885819456) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989323) (lf 1035940071998275660) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 5534689831825006821388) (lf 2056439) (lf 2056439)) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 475160) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 954857686519414828) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1130500272888872972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 855766396733489174) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 10469851164) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1026926274868150330) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 1130514568285077542) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 127550328717344) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 1035913683316555804) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 8559955857719852957704) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375473) (lf 8781695121958818873412) (lf 3375473) (lf 3375473))) (node (node (lf 26941055082509) (lf 13691076684) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734856) (lf 1035944470044786772) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147447) (lf 6051207673089068548108) (lf 8121147447) (lf 8121147447)) (lf 819749693805658123))) (node (node (node (lf 13422895236) (lf 94565113888792) (lf 13422895236) (lf 13422895236)) (node (lf 136352328261814) (lf 900819985864540214) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 936831191234428950) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 900805692213379100) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 1035940071326974010) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 855780694075883568) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 8560172046994641551398) (lf 3227975) (lf 3227975))) (node (node (lf 3422855203) (lf 136350985551916) (lf 3422855203) (lf 3422855203)) (node (lf 59928820162635) (lf 1008916274808094792) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307430383788) (lf 6272631650169745866760) (lf 130307430383788) (lf 130307430383788)) (lf 3187075)) (node (node (lf 1062944631225090188) (lf 125359358771296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 17249018089) (lf 8560027917512914272268) (lf 17249018089) (lf 17249018089)) (lf 105557411708939)))) (node (node (node (node (lf 548875) (lf 112157702848519) (lf 548875) (lf 548875)) (node (lf 12886352044) (lf 918828887084318764) (lf 12886352044) (lf 12886352044)) (node (lf 2023575) (lf 138003608412254) (lf 2023575) (lf 2023575)) (node (lf 210014640652350) (lf 7674521155976508391444) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 918828892453707908) (lf 112157702848536) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592315) (lf 8412616117599299239990) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 1130507970409906202) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 900805694495195164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 125351842578490) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130517868833275972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 936845484885590064) (lf 3391835) (lf 3391835))) (node (node (lf 15369347237) (lf 15435874362) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 8486484170782192386124) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 8560145008904202862600) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 123151744958475))) (node (node (node (lf 4630585349) (lf 819740897712504856) (lf 4630585349) (lf 4630585349)) (node (lf 11946721428) (lf 9150449846254446313516) (lf 11946721428) (lf 11946721428)) (node (lf 51133398212635) (lf 1130517864806744072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3482023) (lf 936849887495585812) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 136347495776280) (lf 1204243) (lf 1204243)) (node (lf 141300197695665) (lf 1008906379606097974) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 138002668584992) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 111063023042592) (lf 3260721) (lf 3260721))) (node (node (lf 86321998758028) (lf 9150539909450900865052) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 5682227753418909384712) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 882809985267433534) (lf 3359079) (lf 3359079))) (node (node (lf 10994520700901422022666) (lf 119860189937736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419)) (lf 475147))) (node (node (node (lf 73735) (lf 14227767320) (lf 73735) (lf 73735)) (node (lf 135802505322647) (lf 8412724198492798189612) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8560027923010472411158) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 774704901707366428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1017928978064244931) (lf 1116998268757737530) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108474425509) (lf 1130534359494672422) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 1044957166320730144) (lf 3408193) (lf 3408193))) (node (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 918844282663174216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 675614715594063880) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 1071967769371164742) (lf 3482023) (lf 3482023))) (node (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8559964867118130970636) (lf 16712130791) (lf 16712130791)) (lf 981879282806915083))) (node (node (node (lf 221195) (lf 105557411708952) (lf 221195) (lf 221195)) (node (lf 34638576115739) (lf 1008906378532044854) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 855768595756744730) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 1026906483658801180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182403) (lf 1008922871206674490) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1130514568956166192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 8560226090190170095654) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1026930673317609544) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 8560036922513145774088) (lf 62129856929871) (lf 62129856929871)) (lf 3416479)) (node (node (lf 1564849) (lf 136354475212896) (lf 1564849) (lf 1564849)) (node (lf 12544308438262509879316) (lf 1117015860944175200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958557) (lf 7453250294686092181516) (lf 958557) (lf 958557)) (lf 7114014731)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926169741606923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499315) (lf 1026915279751823404) (lf 1499315) (lf 1499315)) (node (lf 1745097) (lf 1130485978969063432) (lf 1745097) (lf 1745097)) (node (lf 17249018049) (lf 693635711173345300) (lf 17249018049) (lf 17249018049))) (node (node (lf 647199) (lf 1008926169741606936) (lf 647199) (lf 647199)) (node (lf 4228341791) (lf 7822338321638029361206) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348640) (lf 1130517866014703642) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 101166210138144) (lf 3309863) (lf 3309863))) (node (node (lf 119857237680274) (lf 8043699236229295472668) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736542807803314182) (lf 900825485704495168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 138002668585030) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277151) (lf 104465953243198) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 8412724216084984234060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 8560172030501967134728) (lf 958547) (lf 958547)) (lf 864776894657298439))) (node (node (node (lf 4630814725) (lf 954848888546885656) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 900814490990870572) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955625001034) (lf 666609718516678668) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 7453340371076686266388) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 105563585773596) (lf 5570256915) (lf 5570256915)) (node (lf 140750441922736) (lf 1035927976967716918) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007331) (lf 1130496975964553252) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 104458302767136) (lf 3424567) (lf 3424567))) (node (node (lf 120956816359564) (lf 981870488190664732) (lf 120956816359564) (lf 120956816359564)) (node (lf 15638012101) (lf 981890279399964736) (lf 15638012101) (lf 15638012101)) (node (lf 136355080077512) (lf 6493884492663606050824) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391851) (lf 1071961172301365310) (lf 3391851) (lf 3391851))) (node (node (lf 11544125602) (lf 13422641224) (lf 11544125602) (lf 11544125602)) (node (lf 62128917192781) (lf 9150566961834990714964) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763)) (lf 14227767307))) (node (node (node (lf 40133852274697) (lf 15435874328) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 137998641659924) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046451145187332) (lf 774704904928591900) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 55530505183301) (lf 1008916274136809530) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1130511270018580522) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 119860459299010) (lf 954873079279550536) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584194637) (lf 8559982879317617229832) (lf 7584194637) (lf 7584194637)) (node (lf 3252619) (lf 8191291228506517274698) (lf 3252619) (lf 3252619))) (node (node (lf 130303739125901) (lf 14227996756) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 1026940568922259546) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943)) (lf 94565516541963))) (node (node (node (lf 42334217805837) (lf 7114014744) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455803985946) (lf 7379562420672666271798) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1826911) (lf 1130507970141470742) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 6272640667264605274138) (lf 3375389) (lf 3375389))) (node (node (lf 13745439023113) (lf 7379562406379015110684) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 116555749425210) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 104465953628222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 1044936280029069354) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 9150620998433449492552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076833871) (lf 7231916385199915925512) (lf 61030076833871) (lf 61030076833871)) (lf 3539325)) (node (node (lf 1958059) (lf 136354743648356) (lf 1958059) (lf 1958059)) (node (lf 14295916741) (lf 125351842627684) (lf 14295916741) (lf 14295916741)) (node (lf 761917) (lf 855785093665898508) (lf 761917) (lf 761917)) (lf 981890277923356683)))) (node (node (node (node (lf 1335443) (lf 123152416636939) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1116987273641410604) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 1130494775062216712) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 882786895388737556) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 123152416636952) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 137999849668640) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 882802288551657504) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 918820093004709916) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 8043699256020504772672) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1130525565817438282) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 936856486981271620) (lf 3490145) (lf 3490145))) (node (node (lf 10847144912192639614982) (lf 123158187999296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465223) (lf 1026932872340865100) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 8191291192222633558024) (lf 811091) (lf 811091)) (lf 1026906483658555403))) (node (node (node (lf 13221568645) (lf 85769423388696) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 918828889097732140) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 137998104789004) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 1044916484390305812) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 918839882200645690) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 138001058676774) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440955) (lf 107756837699616) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 1008892085954936860) (lf 6375612447) (lf 6375612447)) (node (lf 14027399305) (lf 9150593972437638709312) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 936856480001867844) (lf 3539307) (lf 3539307))) (node (node (lf 26941055131661) (lf 119860458373196) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 1026937270387376212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565)) (lf 868363))) (node (node (node (lf 9740205143287027277830) (lf 864785690750451736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953526455) (lf 94565517049900) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1130500273425743892) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8560145016600784257046) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670533) (lf 7379517370382741323804) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926090784102505085681668) (lf 1117002666804314170) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 1130525563669954602) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227973) (lf 936849888703545382) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919787536) (lf 125355869110316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119860459299010) (lf 981894677043822664) (lf 119860459299010) (lf 119860459299010)) (node (lf 7315497005) (lf 882780298318970888) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 130303739076749) (lf 126458467762266) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 119854284488794) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 101164465258508) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008906378532012043))) (node (node (node (lf 81000834017453136196747268) (lf 105560230330392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094124077) (lf 8265006136212335362102) (lf 4094124077) (lf 4094124077)) (node (lf 6510338127) (lf 1130525562327777302) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 7674611231267590848538) (lf 3490077) (lf 3490077))) (node (node (lf 1261025489527668744) (lf 8265006121918684200988) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 117111747289221) (lf 1035947767908483130) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996386) (lf 138001460543550) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342673) (lf 1044928579018211370) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958118) (lf 855785093397463048) (lf 1958118) (lf 1958118)) (lf 3441023)) (node (node (lf 1071961176731369638) (lf 917610) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14832803989) (lf 1117019159479009382) (lf 14832803989) (lf 14832803989)) (node (lf 2056413) (lf 8560145011103226118156) (lf 2056413) (lf 2056413)) (lf 105560632983563))))) (node (node (node (node (node (lf 548869) (lf 109958276907019) (lf 548869) (lf 548869)) (node (lf 1369155862660481040) (lf 8264961094718503436332) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1728663) (lf 138000118751274) (lf 1728663) (lf 1728663)) (node (lf 7986864191) (lf 7010438369321756573716) (lf 7986864191) (lf 7986864191))) (node (node (lf 94568470126724) (lf 109958679560216) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1130496975293464602) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 7822320292945868685340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 123152819290170) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 1130531062570352702) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 8560145030894435418160) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565667) (lf 14630469690) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 954875278705459276) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 7231979435594699227144) (lf 62129454063665) (lf 62129454063665)) (lf 94560952975371))) (node (node (node (lf 872488965) (lf 7517061131) (lf 872488965) (lf 872488965)) (node (lf 12349489316) (lf 8486367059599694495788) (lf 12349489316) (lf 12349489316)) (node (lf 1794139) (lf 1130511267736879112) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 7010510426915794632724) (lf 3326211) (lf 3326211))) (node (node (lf 3288604689) (lf 1117018059967332376) (lf 3288604689) (lf 3288604689)) (node (lf 1441187618913386528) (lf 8486484158687564480566) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913040483) (lf 138001460477984) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 104465953177632) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663780156267462668) (lf 8486457122796149047324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 8486457142587358347328) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1130534363252768862) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 1044949475108126800) (lf 3424613) (lf 3424613))) (node (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 112157703094348) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651)) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 12885426200) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 9150539918246993887276) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 1130507969470382092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 1044917583901622294) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 10469900316) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1035933474257109050) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1130517866820010022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 1044946171204288544) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 1035913683719208988) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 8043699260418551283784) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 828744803935240200) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408241) (lf 936859778536783942) (lf 3408241) (lf 3408241))) (node (node (lf 90673421238059478307651596) (lf 13691125836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027423944) (lf 116555749605460) (lf 14027423944) (lf 14027423944)) (node (lf 974951) (lf 6272568601973985820684) (lf 974951) (lf 974951)) (lf 94561892663303))) (node (node (node (lf 1638537) (lf 94565516541976) (lf 1638537) (lf 1638537)) (node (lf 34638710399019) (lf 918834384642457654) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832853149) (lf 1130488178931875862) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 8560199059796312801302) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 918820090991296540) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907571876035) (lf 112157300195386) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1130507971886301232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 909818389160575014) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 12214288438) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 1008916275210747976) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 1062946280693858444) (lf 126458870415456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1035951066711900256) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 7010510422517748121612) (lf 16712016057) (lf 16712016057)) (lf 112155286781959)))) (node (node (node (node (lf 286739) (lf 112157702848523) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 954857684640153644) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 138004682154094) (lf 16577716375) (lf 16577716375)) (node (lf 210014640521278) (lf 8559964871516177481748) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 139275) (lf 981901273039798296) (lf 139275) (lf 139275)) (node (lf 4362592311) (lf 900819988146356278) (lf 4362592311) (lf 4362592311)) (node (lf 53332690051105) (lf 1130511268944838682) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 8560172040397571784730) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603027) (lf 900805694897848348) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630151028807) (lf 126450951569466) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1130525565414785092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 8560226095687728234544) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565637) (lf 868410) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 981896876067078220) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 8781505937789120135176) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 10469212171))) (node (node (node (lf 1409392645) (lf 85765799510040) (lf 1409392645) (lf 1409392645)) (node (lf 12349374612) (lf 8412616112101741101100) (lf 12349374612) (lf 12349374612)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 1044936278552674324) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272048) (lf 9150593966940080570422) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 138003608223776) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 114361557975072) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408724) (lf 8265123215508996046876) (lf 120956816408724) (lf 120956816408724)) (node (lf 57729796874249) (lf 8265123235300205346880) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 630578716770140168) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457383) (lf 8560172060188781084734) (lf 3457383) (lf 3457383))) (node (node (lf 10994736873683535806474) (lf 123158724870216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1712209) (lf 8412697198885266473044) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403)) (lf 12885426187))) (node (node (node (lf 188423) (lf 14630469656) (lf 188423) (lf 188423)) (node (lf 135801968320663) (lf 1008900881645305900) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 1130534357749841932) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8560036930209727168534) (lf 3260687) (lf 3260687))) (node (node (lf 10182728842672787832836) (lf 7084324429206577840156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613893) (lf 918844280247222330) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 1130500274902138922) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 1071984262045827104) (lf 3440961) (lf 3440961))) (node (node (lf 53328528777241) (lf 11543199788) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 7674521149379438624776) (lf 7315742797) (lf 7315742797)) (node (lf 3506545) (lf 1044949469739221062) (lf 3506545) (lf 3506545))) (node (node (lf 130304007577771) (lf 125358553464916) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 6272586616372495335436) (lf 2040055) (lf 2040055)) (lf 1008900880973791243))) (node (node (node (lf 352267) (lf 109955995090968) (lf 352267) (lf 352267)) (node (lf 34638576050203) (lf 1035927976698921014) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 882790193923620890) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 1035913683047759900) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 1026937269984591930) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1130517867491098672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8781695105466144456742) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947140) (lf 1026930673720262728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 6494019600652427411464) (lf 7584211047) (lf 7584211047)) (lf 3441021)) (node (node (lf 1958065) (lf 126459138850916) (lf 1958065) (lf 1958065)) (node (lf 12544308434414017740820) (lf 1035953265735155812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958525) (lf 8191120057635816423436) (lf 958525) (lf 958525)) (lf 7516667915)))) (node (node (node (node (lf 1204357) (lf 1026940568519524363) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1035922479140782124) (lf 1466531) (lf 1466531)) (node (lf 2040021) (lf 1130488177992351752) (lf 2040021) (lf 2040021)) (node (lf 17248821441) (lf 765693303332274196) (lf 17248821441) (lf 17248821441))) (node (node (lf 9961593097067841011718) (lf 1026940568519524376) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732417495893935570974) (lf 8043699250522946633782) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401323032608) (lf 1130525562596212762) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 1044926379994693664) (lf 3326247) (lf 3326247))) (node (node (lf 14631002258) (lf 8265060165114212745244) (lf 14631002258) (lf 14631002258)) (node (lf 12027736546106405347334) (lf 900825486107148352) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642341) (lf 138003608223814) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163))) (node (node (lf 1324087979878400006) (lf 112163071557696) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854107422429315212) (lf 1008918473831350348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 936823494653034504) (lf 974947) (lf 974947)) (lf 864776894657298443))) (node (node (node (lf 9463472261) (lf 981870486713761816) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287955625000986) (lf 1130484879725854732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 7674701299961603538964) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 140750441873584) (lf 1035927977370370102) (lf 140750441873584) (lf 140750441873584)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 909831583300042784) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084363) (lf 8559919828922833928200) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441003) (lf 8560226103384309628990) (lf 3441003) (lf 3441003))) (node (node (lf 1417261) (lf 13422690376) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1008922871877861460) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691)) (lf 14630469639))) (node (node (node (lf 9739988966106397196292) (lf 868376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076626847213796245654) (lf 1026915280557473836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1130493676355878932) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 936849887629803542) (lf 3195157) (lf 3195157))) (node (node (lf 10537312403) (lf 774704905331245084) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 1026930672914726970) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040516) (lf 138000118366250) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 116559775957036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119860459299010) (lf 954873079682203720) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584194605) (lf 792708304429383688) (lf 7584194605) (lf 7584194605)) (node (lf 3375481) (lf 8560226109981379395658) (lf 3375481) (lf 3375481))) (node (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1026940569324912730) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 693631313126834188) (lf 2023607) (lf 2023607)) (lf 100059450884107))) (node (node (node (lf 80999653353768227677749252) (lf 7516667928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584825526706189451290) (lf 7527136373262611120182) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690034767) (lf 137998776188950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 6494019610548032061466) (lf 3391773) (lf 3391773))) (node (node (lf 18143619768329) (lf 7527136358968959959068) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111478853765) (lf 1117009263874179130) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288167) (lf 138001461477438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 7453340383171314171946) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 109958679838792) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 792708305905909768) (lf 7449960527) (lf 7449960527)) (lf 3359103)) (node (node (lf 1564839) (lf 15435907174) (lf 1564839) (lf 1564839)) (node (lf 14295916693) (lf 1117018059967381604) (lf 14295916693) (lf 14295916693)) (node (lf 1711431637323710524) (lf 909828289194442764) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1008911876090232843)))) (node (node (node (node (lf 1597587) (lf 123152819290123) (lf 1597587) (lf 1597587)) (node (lf 12416606373) (lf 7527136367765052981292) (lf 12416606373) (lf 12416606373)) (node (lf 15101239497) (lf 1130496974085505032) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 81368558338068) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 123152819290136) (lf 5435957261) (lf 5435957261)) (node (lf 35738356162593) (lf 8412670160794827784246) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305041) (lf 138000118136864) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 96761721258016) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 918820093407363100) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1130534361910591562) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 1044942878038360132) (lf 3514795) (lf 3514795))) (node (node (lf 15503515811) (lf 125357211287616) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1026932872743518284) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8560226073697495678984) (lf 811059) (lf 811059)) (lf 85769020735495))) (node (node (node (lf 10000375941) (lf 1116978477548142616) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 918828889500385324) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130493675819008012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8560226080294565445652) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (node (lf 5570601027) (lf 954868679756480570) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 936856480001851424) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035209) (lf 1026926275271098432) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355938164705535475786) (lf 7231790284410349322248) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3244399) (lf 1044942872669372484) (lf 3244399) (lf 3244399))) (node (node (lf 33538124898341) (lf 123158993305676) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461164236816) (lf 1026937270790029396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549)) (lf 917511))) (node (node (node (lf 1122436) (lf 918828887084204056) (lf 1122436) (lf 1122436)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 1130507970007253012) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 882787995034877974) (lf 3211543) (lf 3211543))) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 14295474325) (lf 14295474325)) (node (lf 97926681079912863791333380) (lf 954875276826345530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070777794724) (lf 1130534359763107882) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260741) (lf 7231979452087373643814) (lf 3260741) (lf 3260741))) (node (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 14631395522) (lf 981894677446475848) (lf 14631395522) (lf 14631395522)) (node (lf 15906676941) (lf 74771488571400) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 792728653582860428) (lf 14630600794) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 1117012562409242714) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 855760899175350284) (lf 206716307161204) (lf 206716307161204)) (lf 100062672109579))) (node (node (node (lf 95118293049477) (lf 1116998268757737496) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094124061) (lf 8412580088802280210486) (lf 4094124061) (lf 4094124061)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 8191120065332397817882) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 8412580074508629049372) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 119853881704506) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 909831586185822270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342675) (lf 8560226092389193351210) (lf 3342675) (lf 3342675))) (node (node (lf 1351717) (lf 12885426234) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 882806691161735176) (lf 62129856913489) (lf 62129856913489)) (lf 3473791)) (node (node (lf 1450033) (lf 16643981418) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 1117019159479058534) (lf 14295802005) (lf 14295802005)) (node (lf 2105581) (lf 8191264172823892541452) (lf 2105581) (lf 2105581)) (lf 918844280247222283))))))
set_option maxRecDepth 524288 in
private def p31066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc7c28776a0cb3db439150638082021a830c06f00a2059c81f81af0d1e417e3b3869aa047408c348505d80a240fa82dc137023a416604b807920af19243b2863ea0ab00dc04350538ad62c3a828c061209f17f401b8039026540861d383ab1a2518a637580970c52194a312c68d0d2a187431286350dd24082826c6212097193404b5049812e1924326861d0c4218d43729021a042016a823c2bb012e0c4c32690458eaa1b92821c6950e2e1ba2820c05100a6330a81fc167033140f6675903b89d240e2518c5eb146140e61608318a06f0eac675503580de06f404e901aa06727f40d48990a063015c00180e69f3300ec7cc4c5780be00e401d8c568c831904817c7670d5140b601c805ea057409404b50298eaa1982813c56b10b1409633090238eaa1932357c6250d5d40860038312a03f14f44ef501b9fce013c0298c769fdb01b40378c868d6f1d9432e466f8e8219ba356c1a90ae62632308c9610ae6257a080c2a9047e0a6a02ec05d03da33ca02ec05d0c2217ec0ff81f303c101760fb8cb1203618440eb8cf3203e30cc05181d119be33340b3805100ba04648068c990082022403781b71fda1adc14d829d040a1ab43538d250c3a0e241be861b0d32344468f81ad005a0af408080149ff73fec346500383ee095a02eccb100ba407c619405da03618440e88cdf03ee33340b381d719e601bc35b829b053a017235bd01b0c22075c67981d119be059c11890030d6d407e80d804100bd40763b2868ca03718440f69016a0331d9c33550178bf640560f981e29f2b0d842f5838306fa34646888d2500a60e7415d831d2022349c244848b1f29404e3b286e0a0230e740298143012e193431086e50621403e3b3864a8c23184467c4fe3812e3f8c340500d8bd6044a805c09720131934803c6210cc203a202ec05d01f203dc6328c7f200b02dc078405d814e3fb402881570d021a1430e86210c921a3431c8097033201741878d18a00701440cb868d0c3a18d40518fed200603dc0018056a007014407b80e7032e40063318fff8e821a4a7fec0e700ae19747fdc7650c6918467fd824118fe18440f98cdf03da33cc0dc81bd196e313c112804118ca017c61980f5108a06a442b4ffb8c2207cc66f85fd05360a741548cb119e63fb405381b9037a32dc62782250082021c632805f023204bc6198fd901f200a40568fef82ae033c341c6830caf1d9c32b4a3186fa0d6a311c6250d2918464b0894f03e6337c0d58a3112ba153425487a50f4e17ac4ac8fef050e188c14d823103ee07b46668cf3032e1a44310864d0c22025c04e80a3189e30cc7fcc03700bd184660783490c2214fc3bd8ff78eda1cd2311ccf9053a1e943d38fef055232c43118cf29feb09040784ff38d2a025c31286509fe317ac7f44fef99623fb62f58137027232647f48c7e9fd7059c0cb46b78d6e31fa7f4c0bf022d3f9e1028fe5812e1a9c7f1c7650c911ab605582050d4e18743248097073a3462311c5eb014e081435386ad0c3a188c3248687012e303c69384890916056c08c8fe1022632627f0c119023604746328c4f007e021a607c3a91a3128c65188c0f0b5a169414381f712ca3dcc28484ff1fbb258c288895e946328c414d826319f128c651885f90b4a3f7412f85e89fbb28c42f38cf88e97162c316c62d0e9528c65188fdd12c93f7e19284ec9fbb14241438a3a949317ec2d6803b007a137251dc5c10c1a3dbc2ed4a318bf616b426b89651fbe28ec69485fb0b5a135c2d2851109fa28c251dc5eb146a297452582f105ce3f7451f4a318bd628c452c8a4905e20b9c7ee8a3a9fbf34a428e89629fbb0d741a38d1e9fb70ebc1c94fd98bd6045a7b9c5c11ee51ade1208cf88c6318c435b417782ea05dc2dc462f8c5e1d827ebc459029e1252365c6cb05453f5608181228c671d5c31987771fa717043074fb99f721ae2315c75b0c561b3c1504fd1842a08a27e7c71d0c5e1b4c1514fcd82e2008a7e5c6cb0c661ddc7e34fc982de01040c94fc78b92183a7e2c7790d613f0e2498fc18e021db438c4fbf8b76177a7dec4650c091c0e3ae87028e171c2c3bc86748cd318bc3344fbb8ef21c2a7dcc7790ead3ede31586b504713ed62dc8fb3803a007c25b43d18bee1da43b786330c561c2c3968727086a13042618599057e00d4277816107a1080e1018153054d1b66237855f05f60e4a1e8c3cf07a20b7400a86d90eca186a7d8c4930e371d6c3ae871a9f5f005c00f83049f5b0d040324fab840e3ea63468fa78eca1a9a7d2c7410cc53e8e2fb87270eba1dba0b8c17102e616e27d0c33d00c13e7e23583949f3b02dc0714f9b88d60e627ccc33f00c53e5e2b1860486730ce40314f9586220ee47c9c6e10eca1be27c8cc2b086230ba7c7c2c506ee0d5a7c6c5f705421dac3b686cc9f1706440c480229f1311cc3024f87886a17dc3858f858ef21da27c1c54f068e150a7c0c5bb0bba130c7bfc7590e4b1db43924f7d8ac63dee23586049ef311441a3843a9eef113421b4f758b76170428185070a12159c7b9c5dd1ee318347b7c7571edb1de43bb4f6b8b763da62e285de9207240c13d828311e5240e481827f15953d9e1ec83db00453d8e7b18f658aa227f27b1c18d12c53d862ab82010b1d3d7e108828904f609c21b7c55508ae0dba2edc5bb0bb53d761d983b71735) (ReplayFast.packedGroup 6 0x34643048d16a1f315ac58050e1a1c2337a87bc3ff084943d61b0835aa1e703d407450f1809a03dc07450ef8642016a876c16b02d215747c250838bbe420c64c50eb8a7a0d42874c11d11c90d2e1378011002604341a581b2a1cf182467850e5864e41260269048a1c718a418b50e18c123372810d0211a320e8c68f50df8c92025a86eca311a01436e14f826f141143667f68c8721af059c7f950d589d240fa818c4e920613fce7f98198a1a70eac65450d181be100a3a9c76d0ea6168a7ffcfff1fd5433e1468966a17b0a3c85e50cd8bd629ec1498ac0a18b013486250cb84de0a5a864d06d0d55401e08c8157200e1a12863c49b1a0543160158056a18703dc0508ffca0ff3fc483f50c18a7a3472846c027005231048468c58a17f0a7c104503186420c4a7fec04d20621c5c34a8197001e00147fe5031809a18f43329030981f0eb46075023a046066a85ec5eb051a29aa85dc60919bd42e614987e48d270e9404b4575827240342f58117015a04640b3806f01ce197433187650e821a04327869302b2025c0ce848b0bd615d424481ef181e349a85bd0290cd9403e00a8097201e187a34fc7170d3d42be0b790ae8dbb1d5436e50b5816e3fd2375c6c90dd5415e82b8096a167192c04b50b1999e09bc67350af839606d2856d07502ad42ae8368642a15309bc0d650a780de06b263acc75012d31562dd8c54a14b09ec14682a0a1431dec35dc76d0d75427e8148684a1133f6405c8ff12112314407c8c6883af075c831509d8eb61b3a843c17f045917762ee8fe38bee1d643b6876a99173f8c0ad4c758e82193a639c5bb214118be317870698ab17042ee479f8f3e32ea386c77b0d971db438646b9a1161ae43bc86ca8eb71d743ad46518ca2025a629cc8d1fe231d22efc98f0bf2177c143828d0526268c4bc825d0565177e2ef8c811fe23eb47ec8c6918aa005c42b805f01ea30622efc857213a427c6398c5301f2177c1208c67182a1ac67ec85ef802e017a2efcc73131e25e414d82110b9208e435886b30ef21db43ab86bb04e617bc2ef908698a7322c7f8824101e202dc6294c8b98ce3eb46284c7398e63fc4645509d8bd6277c84e885702aa03cc4f4841b082627fc4e990a38b761704850c5df079e113c3ac83ed0e031db4380509da13e268c84e85b104523eb4645509d8552428c84e90a1210d428e4c7827d04fe2584462901700fe017c42b80f701e6305c7d68c12a14317042dd86b90ef21d5c2ef509f991a329c7f88c7510ae03dc0798c25205a317a84ec98f211609744bc4fa78d323e9c102509b9932182464b509983661a743aa8691212f40fc84ac4e10af9424e68083a71a1142460da801d1fb1423e2868f80a11b17ac05c812b0229422e108829304e5422607b80f518a9421e13189fea10b07ec02e89610ad6258a841cc870a7a324a7c8cf91182d42060828483192d41fe2d285af0821406e05990249f5b02e47ec4c3b9f5a406c61b811b1875406e090811d18a53eb662a8c81023e30f265accab027231e264dcc9f026e04e46438ff118dd15e60ff85788c231d9434c457980ba07dc2d685a50af2141c64d80370076405c0f98611187f32d461f8c429937017c2bc462180763eb230ec49b091115e664d805d0f3e406c2bc861d075630a230ec05d0f3e406c64d8579014e07cc60f806f20f915e60f980a700a241fc31083a1074e0eac66b85790c3a18d48408c7901ee15dc42b5081a0e631dc01380f700ad41fe037878501ee31ba310c0a700a2025c324864d0c3a188431a869120fa31bc07b805710ae00142b98198a0fb014404b864d0c421a44324861d0d4e41f264dc79f00a201740fb85ad0b4a326c837850719520eac27487bb13ee07cc2b58c9f0d5a3f9283ecfeb207e08c42b7829b053a082283dc7550d2141e607a80e6996b07140de8cb49937017c2fe8017006e00ec01c8fd9202e30f40988c9b18aa320408f81c5115d406e120829b053a07cc80d80a7013a41bc7fc8c3ca0373fc47f685fd2036321c64f80f1002e02dc02f8c5b025e307c08d80f9105141d6342906d8eaa18e280dcff1203632047f885eb01e2005c00f80b700be0d7c6298c17192603e429e8856a0373fc42fe85eb01e2005c00f80b700be0d7c09785790c3a18d43409079203641d4631501ba0da406a83cc5eb195641d629e898f13be040c462506d8bd6046c07c8c2b0a7a102c7c88932a037332c60c811b02ad15e602886490d1a025c2bc903e99970144836479f80ba07dc83c901b1996090414d829d03e632e40788ff1190a327409b907b0bfa17ac00f80b706be31640978cc5023614f43cf8933012e10c43248cc90c3a1224340848b02b5406e037901aa06b14f46624ccb83ee332c80dc1f31971332e0fb8c6d20ea013c02e907b00de32740538139012e192430e86810d4e41f4118829b053a40d480d8209188206dc0dc85830b0232cc6638ccb00823e640438c1d023203dc0ab507d80de04e4812907b8756330a812c04f012e409407650798146027460e8ff9188141d605680b320e941de3bc86b8a0eb3f6464250738bd60d6c624837d1a2941c62718bfaa0df029c0518c18a05f1a6c8178206987f06e461f506d8052015a835ccc509d2344a320c64100f53f967f28206a0d332142748c909f0b168c2fb8f850ea1419e2dd8fd30eef)) (q (ReplayFast.packedGroup 6 0x435e3cf90d7204205043cf806d009a025c32687550dca44740f88cd919ae07c416090bb809a17ac2448311064a42ea893c3250621447688e879f224e07a4896814100da330c0268097226319343aa86910c921d94353804d19d644bc0db81b5003a057c0cb8231046603c463b512f840a0a7c654512d80da050402680970c9a1d5434886e5225a3314835819900260c62896c06d009a025c32687550dca17ac160901109120c44192912b8936331a808c2c1009a025c32687550dca4042894c15f1fe5449e0368141009a025c32687550dca336465c8cd7009a40ea88ec79f21ae347c810814100da013404b864d0eaa1b9468c85eb0582447419291258c3a349288ec04d0621441e0f48cdea1af435c88990ed8746442a86bc14100da013404b864d0eaa1b9488985eb0912013488582c106220c940fa90bb8936336a82cc0b3209b08cc812479fa0b21e7c8268d1721da441c6878d052176349c86b83ab00da01340b384e91fe5343e883806d028209bc6875107813202948834d0f9a4e343c2f58d170756013404b86490eca18fc88e8cf12092448c6908a3119f63132891c5830ae62c4a88ecd0f1a4e345c1d5804d012e19343aa86e503d6349c68b83ab009a33242748316a1db41643cf8d27209a345c1d5806d19ba07c466484e9223a07cc682814121d944763cf8cdd014607a467850ed9a1e412468b4d0f8bd6345c19083251a1e3e3c690504d8f3e41340508caea1bb332469385ad0b4a345c283908189d22c3a826d0590f3e349c68e83a7209a34140f98cdd0a7a420486bc1f71991420682c879f1a4e07cc66e806d01fe07b4678907d2102263a85dc137195d413682c879f1a4e0e9c036804d0282025c32587670cd61a6c377904d03e2337429e826f21da06cc0078106a09b1e7c66490591a4e013468b83a700da050404b864d20631d54372903aa02313a418c479fa0b2435c808879f2062413404c80a503ee4372826d01120b2435c3cf9031181e050c036804d0bd6025c324864d0eca1d5431f86f90dca41340fb8ce719fa42ec67d90dca09b07ac3cf5031828601b40f5912703d61824607804d012e19343aa86e50c921d9437c863f1a3233cc85d85eb220a33ee0de90f522411e7e86b9059224a1e7c0518099014a43740f691228f3f416486b9011224a34242f5835f058a0ae4607814300da013404b864d0eaa1b9467d81ed223a4134274879e99f74164684804d19fa32fc8188cfaa24b17ac1af82c50572303c0a1806d009a449404b8099014a182488251258c1219343aa86e5181e013468c8d11197b0c84188479f8f3e32f288ecd0919fa330c83e8ceaa177013419285eb08f20c441dc82b906c20d72808d0bb202207c40fb8cd2a023416485d8d0921ae303c0a1806d0bd640440f981e906be33f465f8ce7058a13a4051911d19f5440e2b5856f20a6040c4a24d0980ba3422808ccd721ae17ac1af82b9058a404488150bba1ae42ec0f49125224f028c0529123a24628c46775125a0b217ac86b835f058a303c0a1806d009a025c32487650c6a1824877c04d1a32344401690eea177416485d5121804e01ea86bc43120b2303c0a1806d1a3e435c66c91271a0207dc0f691252241449e21890592131435e82c843121ad44960508caaa243331483e8ceca1af347c0f986091a0142663048d1ea0b301b402685eb20b2435c84c81f506be345c66e82c51a1e00b419091211a4228c4626809903de07e46788cc9037a059c0d6805b20da1a72890c06d009a02941ce81fb1a0a05048845099a1ae4164036804d1a3a07bc0fc81fb03ea33c46648d0519ba028c0b3814122360d2484c511b809a4462886c04d064a0c4a86bd0d7075e07d40fc81ef0862050c03685eb22360d6c518837706be0ae48819123009a15f4270904d221a330a826c04d075241348905123814602646225121809a1b943488313064240fc6605103828601b4026910319ae335404c80270752448288dc1f503f207bc0268cd919da3314051910ca1cb028c1d484e721c944360b3857d09c212047f950d783f207bc218814300da17ac886911b06be0ae4162909521ad44861909109a212025a88fc6f90775435e0a1806d21ae33bc68a8d0d01460ea488ec3212091435e0a1806d009a02941cf901121ae330a88dc04d1a363314052839f02ce446684a8ff2a21b07d488651179896078c86dc1bd21b544560088310a21b443466b510f8372421282cd059221e07ec682510f84de07d466e5059a21e41640fd8cfca0b3443c2188103020a01b402685eb075244541d781fb21ba340404c802706b60d8482c51158862443c2fe85eb0bf644541ad835f05720b141cc807303f6404486e511583f63402887c26f221e444e0fa8cd6a22313847f9510f84de44361d4843100da01342f5910d075e07d466c8c9f22060d6c050802706c2416a886c4310bfa17ac2fd910b06b60d7c15c82c5073201cc80881f52205404603680a5064a4042885c1f519b14426326906d00b5441e6268a311a4144166278a311a4943766828d03188e10c486e510399ba310c66d843114623362880cc7f1a1202cc137810ca1ff346465490210742047483950c18c1243027f0ccb11a123f8413781b7021a003c0d650fd8ca6025a876c45304de14f42188433069606c40d9834f181a181c14290eca1f7) (ReplayFast.packedGroup 6 0x33f42f585ad0b4a0c9429c84e90a0e1b845ec87650ad61be41de46e38dc641663b386ee8c831904829c39d074207bc68c46418f3e07bc0368141009a025c32687550dca14e43208cc28a73013419285389f274454086479f8f3e3e4c67e4f95873e345a7c9c79f03de43ea7c3c04d012e19243b2863500b600147f94d1199921824666479f80da01341ce832503de344468281430f3e025a688c39d00da01340a08097009a0e7419281ef0f3f19343aa86e50a730c4418b82b90582302c8358d1e86ab0504083806d00220b04086826f2215041e08383550142028c65381ed19410d5629c83550bd61e7c686c4890936345234cc1fb1a1114e634c81f70a711a661aa81070d32342429c81ed0c71302608289908c7316b42d2863919d51a660fd853986aa041c67e43558f3e17ac244810706aa14e40fb90c68a730d54083879f00da01342d685a50a72342428383ab18061b943aa864d012e04dc0828c9d0ca713a4588453986aa1e7c2f58489020e07ec86343d1812e192432687650eaa18d43728311000e016a1aac6990bd61e7c244848b020e01b4026839d064a0d540fc8d0903ee339c2c183bd0df61bf43aa86c90dca194c18b8097020a448a1aac325073a1a642f5879f0912122c083806d009a342c68483d1020a025c29c835487a316942d6850707a23022685c325073a01340fd81f519a632fc0b38d0b06220ae41608c0b1a01342e37487170d2a42540cc469983d61a62602c4e118091a66083879f00da01340f78d0907561a6460186e50eaa193404b813703da329a601c3ab0bd612240268c0305720b04605906b03620c5a605c5eb06bd300e1d585eb0912013418c84e922551a6608381ef1a120eac2f5879f0912122c036804d064a1a641aa8c0309d2025c09b8c9c980701343cf85eb0912122c08381ef1a120c9434c8355075616942d6850700da300c604c3ab20a6301618b8f9307790d561d585eb0c9219343b287550df21b941dc8311062e0d8415c835520d51a66192810703de34241d585a50b5a141c2f5879f0912122c036804d05820c4437086e50eca1d5437c864d077a1a64601c105012d1a662b78b108c73160c283862993f215cc4fe45398c9a1d543728325009a0b0418843d189d2448c65d4107820e02841e88ca889d708cc29e8a7087a3041c0508099014a30f40518ca1077e09bc0f583d1146232b21e8c5ad0b4a07bc2838cab1962327429e9080877f07a464f42dd83d2336a083c62904de041c29c8c0305ba07ac0fc84eb0aee346216ec5eb0f3e0d7c1628d0b1812122424582b906b60d841a281a708ea01b407f85fd0bf6330c602856703de33ac16e907300e606f40f18ca90262047446642dd82ce00b4026832b00b618d431b86390eca1d9c3aa868d0d321b6c37d8199036606b416e82df077e12ac2a881bb089e142c1e84c0581fe17f42d685a51a32141c1d0907300e643fc098910311e5300e29c879f020e18a413783ab073a300c0fc861b8bd60d7c16282b9003e122424d806d009a331c6868167005a0c8402d86350eca186c34680151fd602cc11880f118f5300e2f5879f06be0b14244835b00da03fc2fe8d111f2a44146928321078232c409890e88a7317ac3cf81070912122c1af82c505720d6c1b08629028201b402680970c9219343b287550c7e1be437285391a1600b46018cc303d633ac6029073037a01ea602c32b0771300e08385eb0f3e0d7c1628489057201b40a0804d012e19343aa86e50a721906161840b18ed14e6026864106220c8424d8d0c820f1e7c08381691a261e7c314810702d209bc1a484eb03de4082275c2870bf233ac65482b502d70a7c56441698bd612241d1839d02d5041e314814100da013404b864b0ece19ac34d86ef020e13ac0b48d1289d7041c68c81f90c5201b40a08cc302ce446c68c434b809a4442161c14100da4162083c62900da050402680970c9a1d54372864b0ece1bbc34d866b04de1e7c23a85eb09d605a460584890362041c18841b1864a05ae24d8d1a820f1a6c335806d0022004c1618107036606b422982850a723e1a0b4c26f028201b4219842d069614f41a781b303620d842ae800f02c605ac0b481b70c0e041c08c828500ea3e146018c0500820232588d053162113ae27590d703f2347a86bc62900da050402680970c9a1d54372864b0ece1a6c335879f0bd60d2c0fc848906220c9485d44eba1ae18a40368141009a025c32687550d22192c3b3869b04de1e7c23a911d198a059c0d981ad207e1544255853f09d61cd639a876d0ef6182a88ec62900da050402680970c9a1d54372864b0ece1a6c33581a7050e0d2c0fe90950631435e86b81ef1a3d435e314806d0282013404b864d0eaa1b9432587670d3619ac3cf85eb0696190424481ef2177126c6924641809a449a314c1410f3e01b42f590d706b60d7c1b08021058a18a466081f5036a07a40db90bb1a3233ac68583a1005a41cc320912ea1770eac1ce8d11220a43bc01690ab00f533062f5835f058a12241ad828701fe17f42fc8cd719aa0eac1ce832119be336c51883c1188604c40f78c9f056a0474667829f11e918a62f5835f058a0ae4026862903e207d40f480970c9219343b287550c6a1b948778cc12262330a660c04d06220c6419084e9198118a62f5835f0572013466b86292175))) (q (q (ReplayFast.packedGroup 6 0x17ac1d481690c3a34120b4c10b07520e8c29c8641020e09bc668861b02d133460d385eb0bf6347451881e3189a06f45084cc186aa14e468a810b03f214e41d183a91a36186c6904cb783f219041aa8ceb021614e432083a3075233b430d8cf086ab042c29c8641020e0d54607869918060eac68b4c038bd617e468482b519620a7c4cd479f8756343234cd03719e50d5608581f519a6335c1d490ed19823372085c10b06aa07dc02e81070cd717ac2d685a513be15cc28389dc86ab07ec085c6990a72041c036804d0dc2025c32587670cd61a6c3cf8355196e33f4370806d0bd609bc57f810d0216003c0588119035a06dc0de81b920e6427c6014cb786aa1e7c29c86e100da013434c80970c961d9c37786490eca18fc08385eb196e340c68490d71a0228c467d8c46996f0d543cf86e100da013434c80970c9a1d54372864b0ece1a6c33581070bd609bc57f810d0216004400780b1023206b40db81bd0372300c659c5730631300e6328c4f196e0114043435586aa07c4668835503e2334c3708641020e17e46018c05a17a0ad48664c0383e201b41188243203631ba3cfc1f906ab1b8434c806d009a0d5404b86490c9619343b287670eaa1a9c335869b0d221e7c6018cfd020e14e4370806d0bd609bc57f810d001e06b40de9073180a40d46664c058dc201b4083826f021a02b40268feb207e08c465980f12201300e3cf8cfd0f3e330c3cf86e100da01341aa80970c921d943538699020e30146018d19196717ac2b9856f21f62bfa602c79f19ad300e04b86490eca1a9c8118ff30462057c85e81b5036e08123cfc6e100da01341aa80970c9a1d54348864b0ece1a6c33586490eca18d434c879f180609bc65f90d51a11300e2d285ad0a0e041c03685eb15fe04340858afd001e02c408c8573035a319487781b7037a011c0438c4e8f3f16941aa85ad0a0e1b8434c810700da01342f5879f197e334c68484e917b23fcc0af856b036a06dc7f2479f8a720d54370806d009a025c32687550dca1e7c6668c0321e91e7e1aa86e10b4a16b428381070bd61e7c2748c0521f11e7e08385390f3e01b402680970c961d9c37786490eca18d434c85eb1fc243bc6938f8f21ca347c69482c1066633a23cfc5a50b5a141c2f58cc70f3e34921aac6e100da0d546598d0b197d32ce036804d012e192c3b3869b0cd61a64083826f021a042c0078119035a06dc0de81b9223632ca1aac6e106aa444a370c141026e329a1aac3550d32041c036804d012e192c3b3866b0d361b8465f826f021a042c0078119035a06dc0de81b9196731048318cb28dc319343aa8691009a425a1aac10700da01342f586e103ea334c0a08097212a192c18d83210ece335433586ef1f1e0d548858ce9869a0d841e346e18a7207d466d46998c82041c674869919d607dc65d86e119e51a6667482870ace1a62674c64119d61904673814100da013467480970c9a1d54372864b0ece1bbc29c8cef0bd63e4c0f890eb0c3a343a7c9ccf31806439a674c64119ce0504036804d012e192c3b3866b19d619046738141020e01b40fa8ccf21623e4c086810b064202b4058811919d2317402383ff01c514e629c839d074234640fd83a1073a0e6c68c8f95020e17ac67e8d1303ea43a4660463984de08cc53545398a72190482990bb03ee18e402e50bb8a72041c2f590bb218e07c467e91030b062c041378cd6a207414c29c8d18a18f42ec8298539020e431a87dc28d041143d63048cc8a18f16b42d28d190a0e440a85dc6410a7233aa829c1fb03f214e4863806d20a632fc0fa8d0b19a5414e036804d0a72025c32587670cd6041c2be905304de0434007834b1985414e29c91129a17059c88d45398c82041c2f585ad0b4a342c29c81f700ba141c88190f9197613a4602c56b17b114e63208d0b064a041c02685eb0a7207c485d90f50282414c68484890b06440c2458c04a1eb342c29c81f1020e190485d832500da01342f580970c92192c3b287670df21bbc87d8d0919a6160c86b83bb21ea340287dcd0b0a7207c4036804d012e192c3b3866b0c921d9437c8635020e190485d8325220a09bc87d51058bd6337c2c183bd0c12122c2448cdc8a731904685810700da01342d685a50a0e14e404b81411a12440c67345398c9a1d543728538a207160c87c50e799ce439c6794d0b83f2440c0a08d0aa2070c94036804d07a13e4e036804d0c82025c32687550dca192c3b3866b034e041c8588f92a12b01b465c90951f0d43fe0fa8ccea1f7041c036804d021a000c02d50bb8bd642c485d8cf2a1f317ac5ee857317b543ae673860919e543a613789868c8307ac3204d179a1a345a84fc53d1a25343e083806d1a4e337468790d71a39057684f815ca1af0b0487550c7828233f285dd0f915fd414e0a081431a0919060f68640a047408c04b46418c82041c0f78cfd1a23342465f86e18bd616b42d28d108c831904370905303de34342f58489075642ea829c1ef181e349c1d590fa8dc31b84320814100da01340f780970c9a1d543728fe1180634362f58d0c9fc317ac8924d118a0e1e7a370c1ef1a220504036804d03de025c08385eb0b5a169428390fb0dc21e7e2748bd90ad62f6a370c64b0ece1a6c3358141020e01b4883826f1fc2042a320d0530c8232fc3cf81070bd612240f7848b1a12) (ReplayFast.packedGroup 6 0x7ec0854295821607cc14a806f00e2336214ac1070bbe066c08582dd03e607ec14a805d009a025c32487650c6a320c29e907d19890b7608581f303f6325a0cdc1ed0217041c2f5810b191a045c00f8cd1020e042c2ef819b197e07c4669853d03f234220cdc1070216314c0cd8139194d066e16e810b020e314c64685eb022e02e462f80f518a2332c31a87650cba02b402680e882170b74083819b069607c40fc810b0bd6041c66085eb0aea187a320c5830775187e083804d19123fb464c80a30756025c32687550dca302c15c82c5197a323a1a5c1070696042e085840b19a90d2e16e85eb020e0d2c6758c911986028c7f88117017231821a5c2dd033617ac1a58575822e0d5600f835e869706c4083804d1932322464290690756028c60582c5191e0c847c38625001606620d8c107009a07d4605801f058a3f646478c8919223214643802d0642028c02d86350eca1a3484b419b820e177c1a5819b03e2325c7f8879f0696066c0f88c970bd6045c05c80ad05ba31447f881070bbe06c402683551a3231e46318cd901ea01bc2ba8577012d15d6026900886ab0d2c0cd81f1192e17ac08b80b9015a0b746288ff1020e177c14a804d0bf201c43318355012e0e9c1a48c6501ea0ad4658829f10f10d5608385df03e2198c026864d0eaa19841aa853d0cd50d5632487650c6a013463280290c3d066e0d88bd91fe2066c0a28c7683370b740d88bd90bd6045c05c8c511fe233ec1a582dd03622f647f885b10b4a096c08385df06aa066c34c83a70692300a0cdd09100e217ac08b80b9015a31447f8804d012e192432687650eaa18d43308c0f0aea066c8468c6d18b2187e07a8056833701c402680970c9a1d5434886490eca1a9c31f81b7020e177c1038fe70ad242f47f9819b068e00140b0823300f631ac0e88c388aeb01346388c5d0c8232ea1aac5eb022e02e40568ff106aa15d20d8c34b05ba041c2ef81b103e2325c7f88c510f3e325c2f58117017202b47f89021020e177c026861f00e2025c32687550cc2198c588853d21e63192588c04d0cd743cc62d46638cd631fa30fc04d19b231e4631806f01ea402a14acced199e14f467941b186960b7414a8ff119aa0b741a582950bd616c42d28ff104b63144810861f0912106424d9089196e0c940d88d25198e01c4808461f86960b7483f82958b4a16b42839021020e32646498c8509d2187c14a8b108c3f01c40838c89014640421a5c1f90c3e2f647f88cd505ba187c5ec8ff118a217ac08b80b903ea02b4026834b197231b462c8cc500de03d407486630e82193c602809686970d2c2be469592a20a344a7434b8bd60b7430f8bd91fe2314408b80b903ea02b402684e118ce40fc03781670d2a0d2c38b8665180a31e411980ec980b16c42d2825b05ba041c2ef85f906923012630cc7719d23182633cc5b19d231ba30fc1f918ce3fc466a82dd18a217ac08b80b903ea187c67dccc518f2318c674c23301ea3ff266ac145027631a2628c0a10146328230fc2c1074601c42f58117017202b47f8804d012e1924325864d0eca1d9c3aa86350c3e19843488c8318a231b48798c5898a317ac08b80b9015a3fc40268167002a00a462882331fd5320e2f5811701723fc462d8c6f190632e2633c107192607e416e8107191217ac2d885a50bf2321466a84890816126c20c8c6704b6325415a8c8104660c9414f8a7499ab041c64281f5190e059c1d18071014601340859118990703d466542dd820e177c2f581ef05ba32346848117003e320c29e8cd186be3402641c2dd03d2334a16ec1eb020e17ac16e8c8319830d7c648801f022d320e16e81ef020e177c2f58bd91fe2045c05680b903d215d484f8ff119b231bc0a283548aeb013463f8cdf199a05141198c0f1ffe198a1aac5eb022e02e40568ff1020e177c0268071074e14f465c8c5b18de03d411980e70cc61d0432780970142327a16ec1ef020e01342f582dd06be007c15c8fd91932321483483ab06321ba438b869503d2041c026903f190d0b762f58355091207bc08385df0b6216946418ff104b607a424d841905ba42242ba8cb7064a06c429e8cda996f21a4149886e8aeb42247f881070bbe013463f8cdf199a32c4119857499074084083804d193232146498c9709d20b04857831919061ba40b087170d2a06621aac1ef020e17ac1aa835f003e3f6484d435583de041c2ef902106aa07a4870806f218217ac08b80ad1fe2041c0858c7f199a08cc81280a11961325e083908298fb01bc8124c0f809a31fc632864119992f660838c908f3f051463f8c790cd714f46374641846641e21dfccdf09d232e21aac10721350b7605080a5195905a68098634821705140a48c7d1fe2325a083c10b0142028c65081ed06aa041c08580a3013202940b482dd0bd60efc6238d091462407c6804539997e34242f585ad0b4a141c67e84e917b10efe2f5810721d20d5608580a30142328408580a1077d0b762f585ad0b4a33bc6818d2505ba09bc57f857315fa07ac283416983de042c05185eb020e43fc8748ce68217041c085816900ba07dc335416983f6042e0858641020e17ac2fc835502d21a6429c826f15fe15dc15a8cb10c370a7c5604539821605a460785391a121e7c682416983f205a467e835504de041c2f5898682d3330465b83550216)) (q (ReplayFast.packedGroup 6 0x7e403042dd8bfa17ac2fd8039006e413c01e8c3b072e23ac478834711cd05ae0f88095184207e40b541b1807a017a0cdc1eb00c104160dc869480c301846428051192601c40828c8d1912177c640813b053e029c0cd908319320e9c04b86490eca1a9c7f390bf036e15a489481b483373234642819b074632420cdc0a70276014403880970c9a1d54372857d09c240e4648406180c20414680819b05ba06c467b42dd9a0202546128d0508620b741a483bf1a12339c2d685a509fe341c2c090f8877f17ec19f8f9900c6006401b81e703690d266808d0508623424653813700da339c0538cbf00a2424c04b864b0ece1bbc66990d719f90b766828d09194e339c2fe85eb0bf2340c25184910b062f420cdccf7197e066c0d8c5f9056a17ac2d885a50912106c205825b04c9066e653813700da34141d281f519ce029c02880970c9a1d543488cd300a2425a030c5f9020a0ad40308141012a17ac0cd8c2b198a33b468f8cab00a20a7c84c8d1d05ba33b465580a700da17f42f58c4b0262047448084890aee122c64541ad8ad62b2a0cdc5f9020a0ad403081ad033606c41a480951ff230621a4c0950bd60d2416e8c1c869317ac1a482dd028201b40538051074e025c32687550dca025481d8c28869302542f58c3305bb00dc16e41b1828201b42fe85eb0262122424581b1193a32c48698c3d00a2027404b864d0eaa1b9481d8ca883630504036829f014e0d24620811d0f2a06c21a4c14100da01440d8811d189e0e9c04b864d206231220d8c5eb0691066e082806103623fe40cd41b18bf20ad42fe8131036232c43048cae836317ac14f81b10c123034626811d11f6238c1348900836317ac6938c4f0862047447d41ad9976328434c8cf3077e01440a0806d188a026c04b864d0eaa1b9481e416b812a30cc60f8c190a7a09bc0b5406183ea04140d68cd904de02546158ced0bd617e415a8cab053e06c401b82dd0bd62b0404a8c2b1a3a11e40308ac28363336467685fb222d06b60d685eb0c3a06c21dfc0951ff230821a4c15b120223ec343834918e909b63278096836317e408282b503623fe42fe85fb03c604c4136826f077e10b42188caf21b63132216c5eb1582284414f81bd18790efe2f58ca1188a33c408e843111d509b62f58ccf1886327c66e811d053e10c447d41b1812a17ac60f8c2118323e44137861a835b06b465c826f020a32ec13685eb0bf20ad40d88c9d006e0a7c560843105ba33220d6c10504da17ac2fc82b5036200dc0d682dd8912018620c8060835b01440a0806d05ba09bc0b3842d0c961d9c34d81ad036e0efa216c42d19de32b469080a70d2510b61cd8097015602a465043bf806e17f42fd90550116414419b839285bb17e42fe84a30bd6333c64f8cdd19b60a7c2188491165d06c62fc8105056a17f42d885a50bf60e5409882dd0816096c0d842dd8bf6078c2fe85eb0bf2128c1df826f05ba10c44758ae115f22b04508807502a230f21dfc5f90bfa128c6678c43193e337466d8367053e124458f426d828201b404a8c1d185a307c610805101560e6c04b864f0e821b141378141012a3064136829f219608cc2058c148697340c68085fd0bf6311c1ca813106ce047448e42958076017a0d8c5fd0bf60e54098834b04de06c41df8233198e327414a8c40877f31a463d829518710d2e66d8c9f1972310c6378367023a08cc46f42dd989a32bc6908295823a0d9c473426d8bf217f425180950bd63e446178c2d1832124457c41b18bd629c4535834714cd04160f48104833702546198609185d041e82b807a820b16b42d2810703de420c0a08d01197e334c684853d0a0e33f429c84e9020a2c3a083c26d03de420c2d280950b5a141c08382dd1849041e2d281ef0b5a141c13690830b62041c12d826f0336331463c8d1f20d608cc537419b84da07bc841826f0b621694083825b033606c42f584890832019a0d8c095183a30542758c32833706c40cd426d83de420c2d885a5020e096c6698cd9197231bc1198cdf180e17ac2d685a519ae141c1df8a6f154e2ad4134c26d04d210cc21686070a7614dc7c2419b8b62169412d80950bd6307460a8c251f2218e2083c10703de420c2d285ad0a0e066c14a82dd9a0232fc67e8d091a2213a429e8b0f02062514827805e852b16942d6850704de0a546628d130ca6347a14ac40b036309bc0d8853d0c1243720d8c5a50b5a141c2fe85f91a32349c21882950362128c69285eb04de182457c849119610a562f5826f0c122bf466684e71a5106c619f852f1492018a0cdc0950b5a169460e8c25185630cc137853d0a0e4204614410b812a30640548c2c820f33640f78cdf074e32e40288095183e3fb464f8107012e026c7fc8c42820f337c1d38cb900a219343aa86e519ae0b041df831880d300f40344095821607dc2f582950aea042c083809503e6321a04ac19b020e321414a8c9103620254048810b0bbe01342d685a50696017428390690d5a257c81f90170c4a28c41928c94852b042c0f982dd1fe2042c1a5829500b9187e3a0865a852b06c408385df193614f465a41b182160a540fb81b0852b187c08541b1852a17ac2ba82950336042c083804d190a32440d8805d075613a40f990d8852b042c0fb810b052a187e0f68c50852b0a5408581070bbe0d2c2bb805c8697) (ReplayFast.packedGroup 6 0x32b67b6860a91d323a41418abe9957129c2614ca989de1b243914ca7892a32863838780993f18543024c9d87ba111264dc0b90221325e2b5860c98eb09ec63a4c958982324e3888736991f32041f9430d98b20dca181c30300360c32646c6910c5a163a645c043070632261628304990716d426e4c818dfa1a6a63fc6130c0931ee23c844d092930e62a68c3898f31c0439284c10b3a0faa630c54b18c131de1eb840298eb0a3413a4c71831a08b2637c2fb080531b62eb841098d7175c12a4c698d221bd42a24c678b66136426b8049058e0c12115c2150455319617d84dc98c711d42224c618ad6150a62fc7030d79317630b82b298b719f434d4c598db61bca629c4b1004510e623c843898a31bf43b08fbe989f1c0c1f64c4d8b823efa625c155092d31261da8c478aaa0dc206ec0dd0805311625884af004530c622c8c3098871b6c3494c4187da032c09a4c3f87ae110a613c44f184d30f684e82a29877037c11641c78402071a61cc07100de30b2619c75b0e6d30c6036806b050605440924c2f8eb63efa616c4a90a8930ae30b8604985308441498278984f0f3c21d4c2580a21ba482286232096002c0cc4c2388ca1122610c043011118fe1ad835f058a3e6a134c31302d2016a03bc02f009e026c03b82690d6e18fa03bc12100ed0c2e01680a3065a016a14bc29f0ca20c2c14b4c1f88da04d260ec16900b1306e01b8088983302fc0884c178ac60e5a60ac57f09c615ea609c0c502210ce601e83388a6f0a7c09d85369823051411980e6981f0f742308487088530360c982170451301e04f803306da01ea3b3c1b902c61d9a602c33d00cd300e015805a97b32f641cf83a91e8d2f667aa839d1e912f4625b85b8962311c43024b0f8dd60c4257ec2c906092b86156860495833fec0cb4ab5842a089a553c46f0c0929c607180bb044d29be164830894d7009c08e85368493093412485b894cf41d40ac4a49899a16e2508c7410c85237e2f385348f3f07743024795a0ee1a4a3bcc021060d1dd60b881928ee713942c08fab03311dc6376911e8edf03a485b81088edb139c3b5c2bb06251da636a85f68ecf40bc0d747658aa61a623aec6f907711d567d184c68ea31a7c0d7453980de06e40b185388e9b17dc3a1c6d505450b2616482c70b711d0634581808e731a6c38384928e67179c29942598bae094a128c2510b560962398d0430625041e03581068e5f01447f9472d8136416a312c0530c491ca603790a88e4f01c486b4269827209a238fc13921e11c7609c90c28e2f0e74886471580d6448202dc04d00b5015e026805680b3013402c44c58b7a1312263c5bd098d065e028819680f701ac03d407d80d601f20d7c06f035d04260368108821b01b4086431580a60c52189c053062501de0358076869f01c41a7431180a60c4218cc05306310c5e0298316833b01440ce419980a20662076c04f01d903a602780e881d7013c07540e7809e039a1a6c071069901e6035807886df0ed41b743ef8b7e0fba1f9c5bf07e50fc62df83f087db16fc1f641b380de06ca1a8c07106a10fae2df83ea899316f426444c18b7a1302261c5bd09851ad63ae86b48ccf1d7433347118eba1c9a34cc76d0d311a8e3b686a28cef1db433b468b8eaa1a2a32cc7550cb11bb63b290de8daf1d9437646d58dae1b52361c6d70d8519fe36b867e8e0f1c7c38e46ff8e3e1c4237ec71f0e0d1bde38f86f68cfb1c7c33e46f58e9a1ce2378c74d0e5d1bbe3a686f48dcb1d3439445a38ef2168a36dc7790e651b263bc872c87a71b241e946c78d921bf2362c7170e851ac638b87308d5b1d0438a46a58ece1b6a344c7670d1117de3ba85f68d371dcc2fb46998ed617da349c7690bed1a463b885f68c4f1dbc2fb45a38ea2168a1e9c6ff07a5005631380148a6f02840268536888b17ac22244478bd6111a224c5eb0891110e2f58442812b0254619468d812a30ba343c095185919ae04a8c288cc702546134661812a308232ec095183d196e04a8c1c8ca7025460d464f812a3062326c0951829192e04a8c128c9302546084639812a305a30dc095184914ee04a8c308a733e9c0d74537a15a015a275c6190c0910ce3a686a4885b185c7bd434b8ac607821a4c6171ef90cfe2b1839286171c5c36342dd828a3ff20b5c6c90de1025e0f6806180c202540b5809700c21ac47f88095184241bc60a8c19028a0a7c7d68c13015e03cc04a8ff1182a013c803900c84d302bc07980e6835b007c185419b812a308a0b5c6b11849025e03086b101fe177c04a8c2b03de30cc29e81e9183d018604b806103e207e4841409780c207c404a85fb0336025c6128d0119ce334c0fc8d090a7a05ac0d68063007200ec01b904f03c230fc61d88d4835b34246738095184a16b42d2833f1a0e13f467e858120e105ae04b8d0100c207c466981f91a1214f46538095184a3fe41a540978bf2066c15a806103e2025c6768cab19b20a7c1378ac903f206b468f409780c2066c2fc82b502d60d2413482dd012d0efe0b68192812f17e415a81f119be07c466b8097006e3e8204bc3a71fda05046678c9f014e014c04b864d0eaa1b94160829f0bfa04c4621811d19662402134c061033617e415a816b03e20d2413482dd84de0b7402f42698bd6333c66f8c07193e336c14f858316862cd41348aca8693)))) (q (q (q (ReplayFast.packedGroup 6 0x142c6554c87817e03c238ac0990e2932160368c9100de321c0f88c8503ea32642d685a521fd440e2748004a203167421d50ff89d2141c3dd50fb876a124a87cc1ff056920163ad85da9003108c210880505b2200211ec23d034943d60b681a4a1e7154c26050f1813201e4855805aa1df30cc7df50ed8b6a140a312c58f1986315229bc0f9005214da002c0050c493c960b3819c91d323a413d827f11f1245622789149deb3c94795853d1de943ae16c84c6973f2e7c87585550aa62e72875cb9f17ea15645d34b9f8a96153c2a68b9e922b117422d8914911f223c2298834a1c314648704bf38a32144c28e8bf2a1d30c9479e50e7937214444d950e59362438628e89f499a70b6416b89a896eb142c28c851716e92dae5b88cd316d5437e0b78192a1bb0f5c2224fd588a63f5286dc4b5004532b62e08cac857b0af41b1834ca1b3031c22081169953129c655856f19511a26344868e980f0aec1ce8c070c86411418850d78ab213027ffc5c3094e3ffc2ed50d58ab23e02869c4e903311a2e23981348307190c3458182a1a3134c866c2150459432e2378402a18f113c1e783eaa187182c7b78fbe8c5718ac62a4cc19982125a860c139014e32fa85ed0a70d3e339a85dc4310edd42de38386d2a163157c7c45057805e01ac09c90a90136415a857c377078d42b6250849f0c093cfe1008281054d3cf679e832b065a3d3a79ecf3d065e3cfa854c121013601e284fc5b30805426e27380a72133309418c872f801a004c3975097884a11bc84ac3d50805424e6ae8d61063a357a6a7c31d1a9d364e1918d92a11b3154661858894cf08cc38e405781ee299c02b50898ba61042841c1c500f5420625684d6a0ff05840cb507d83523d7a276c56f09d918be3178c54a0f316cc2d38410a0e715bc1478cd4a0e316dc2d58410a0df059c397506b8c663152354c6890d5141a6887865c9a23113c68850639d5e0c947554ebf9d7a0c9475f4cad8bb632b43ab505b8e020fca82ac5a30ead364e18f8d929e3b12a42a684c29ce312b426c472d8a6a14cc25684dc8a0b01b439645018a0a169c2804de386423c726ebcdd71ce2047c6f14dd78242046c6eb4c6f87aa11bc63750538b82182a075c23301d5414621f8488a09f158c04283989aa70a347e94d3b88e2434269cc4890d1934be6968d3b1a56047469c4d2d9a5a34bc08f8d529a5b048408d8d2c9a833c6c6c04005802600141344d3f9a820c7469f4f1b864a0cac78d42618ba209847b45043864a0c8c6d0503f8b9e17a281ec5610c09390e2e782631ed1351e0798d469c0b390c07b80f91c09390e70c80f51c8540ee0ce900101d940e615086d50f05383607b80f91c1940de2b0818d1906089a81ac56109bd40c625685028dcf0d04033463b8c761b9c1928311000e0162312c625033140be2338134806f00dc031502b858a0d5a059c13f016603b2811c3df059616e23b7c13f0166046c079876ea043055480fcc3d18a9406e38186cea02304c460f900b8172045a804c6910dea14fa803c6f50e1d3ffe3ac872509811c2e38581249ffb170c2ed4ffb87aa3fce2eb85b89fdb00e40324feb85ae3f8e25484c08f0311b425147358bfe0ad221ac54b08f210d42ce85990e6a14fa21ac4790a961e0421a4fe185ae31e27dbc2851f6d3d262568f489913136426b804919113ede2ae80751f571a443778374992b154c2b584a9192a14fa7d3c21901b208b221ac44d08f210d27d0c56b098e12a439186db0a7d3e562b484ab0a7d3e4e2b1808503c53e4617382f9004506b600b81ac9f0f0a3c6664f85808602323a4c7110e913dce2e68f698c2a17a27aac5bb08b230ba7a4c52509ad349e22a85bf1a4d3d1e26c85b5044d39b61d9858894d704dc5354739876a1ce270dc5b70451384666084949a4f08446934ddf84fa344e2dd8d129a533db43064d27852633a2692c6fd07d5348622d8c2e9a3f11cc1ca4d1d8d32346e3ac8c549a3316ec1498f72985f30bc3134d178952130a68ac6270eb63132689cfe31ed134461e783ec9a1f180c0984d0d81ca08e2685c6910c5a1622683c551035209dc2a08d058dea1afa3a5c74b0d21340e37a85409887310c2a04d018eee1832674c27d19d133c62da822c99df33bc67846318b8a18c2677ccef1c36047c6ef4cfd9f6e1df2678ccf11cd933ee2aa869a8c6308e47df86310ec51e56081879504e533de1ee844899e718bc1f64c4f989e189a640cc8107d517762dd85dc99e338440908dd299df046c08e8db499db010c0454ceb939e26ec16a89aa99d315440d4869320ee09c20bcc17902f616e2673c06f0ca10d461d182c106321b8c1a843a7874e0b04274831899bf0d641af8cdd88ca327266dc071074a1bb266cc1492095335e0b0818099ab171c3064b738a36145c5b94cab8aa632aa669c5110a2a14345b74cd18a2e1324667cf7f0bb5333614082a2898f12a42634ccb809229ba664c5bb1ed60a047f14cc7850208047c64cc58b16330e316875e983b30741884cc18e0e1a6a062c0c5022d32fe027900a997b01240114cbb896632e62ea85b8996f13742af8561011932d60b181b9035d08262c1820881d704e481580ea8f031bfc3c0870f0dea15ac29f85970c1532ce2098419060915de0ed808a890312042bb860a99630a4c7b58f6f0c1d32be23980850269) (ReplayFast.packedGroup 6 0x26da8f0c4670885477e146911a991b0ecc64651dd8766311a8edc3e5088932362aa8c8ca3b315542ee4d218b7634828cec46d185539862e08cce9cbf0f3c227919c9a9739846a583251cbd475e0d391d5868a15128e9c4a90a7d47462878bfea39f146c28b89b6a1f3448c8d1828721f147362de9136a3870b648e151338e4a44ca694cd29218d472e2b28604a33b467434951c984ca089a8e3c5f5051e1d0c88e51c5851e1ddc88d4b939726113c2288b8897272ed422d8b92a3870b5c5a750078a1615a40dd4f79a00e3de28e0c4ab0a8146fe2e985b921b712cc86d51bda2ee008a8ddc2e9080546e60248307236f00840c944378b4210da0dfc56b037d18ce2e08632a29711544e54ccd8a9a3332880c0490ee942a61ef84b322dd3f9616c91552151345e1ef8cba837f145c0ddc55b0b7a06ec34c869322961d1c36d858b037246c20ddc1bb0e8e1c947fb8d17037e46c27bfc0ab0b063f92666c5db1efe345a3b4c2810ed23332694d101098d1d16694874494af097c52b5163851e0a82356c28f0ad6458a242c26d0d5a12128dac0db01021a2a8d9c2250269444e06f812e994f329c3074a5781be08a20e1c3b5198106ee254858b0376070c88991b094ab29542a585510a9a295a890d121236312a42a04fa39f463f8a8d6d1ad0541340e34884a91a052e761648306947328e45ce51af8b7a452a80dd01b07e53dc67b88fbe8dfb1bf43b08c4ca35b18b436851ab87be3e2a8b0c5bf22c146a610089989fb70d147ed51a78402266a8d2c3df0b71468e2b59184a3430d1416783928e9708043a5519f84be3f428cecfbb086d466e06d81910459466616983b11f86431a8cbc56b22394656100858aa3270be426d4b9988b62e628c8c95b040226728c7c56b040246127fed18319863ff28a7c4ad229d415628181f9229d2e2e25684da96ff2e2c5bf4fb19f623efa5d6c01900420c125bfcb7f08ae11345be4b7f96fe11445d64cb9895a32e2317c5bb0b8612ac82a8ffc87df18bc1f74bd388aa113c5e9518d88aa113c597518b889a2ed216ec23301ea028c16e5189895615a42a04c2f8b7630ba32bc65721651a0e1af839681a3034434181588e73115c39c5187858a0d62530c56b20a528fe1a38434947b28f42a785510a9628fa52fca5f0aa2152c5305039a07218328c2ccc518a9460e2b785110b113d262af8f48a30303fc21d517f8ad614fc8bec5970c19297e600855714bd28f651e8ba70aba29725fac45908ae247251ec5550aae28f252acbf50aae154c52a4bf597ea156c52e517b81e210428bcc459089a24ca091c14f024543fe22c90fea2ef175425a85b8a2eb16cc2d49174a2c30a048b048fd889a22f247dc8fb089a23f28bac1a10a0d45ce1678402a2bf011c18348058a2a20148af5171967a11644824d158b7634528b7c5d30b713f2e7e582a2972b2e5422b8459123145b622f88be972b2e5422f8938999f15346678fe29a4b156c34c472b9a4a1caa82bc05120ad45ae16c82d7169545a62ac82d91901459e16c8c789717113c22d8455171545568aa872aa2cb116c34846c98d921d5a847c4a70b86423a629c4df09b20bfc6295163a07244728b0c155198132062df8c809473153451c515f895615cc29f4b9d973a156c2ac8a3c973b29542ae8b9c947315442a78a3892470f341f6469b80ea1a6c37b8372922f245c8af891308ae248a8afc45908be2dfa48bc45b08aa117448b515d808202228adc1510e99456614782a2a2af07fc0f051558dfa0fca8a9c2cb096d454603981e6a29f174c27e514d8ae633523a1c7430f05452e254854d22933e8c261500989521534804489b82a2053444d51478ba6141a8a2c1031215450e28b851b121d442e88588fe9077054441d513f829a44fa06ec46f05fa03728a0c289187944fe1478c3ca26f154c89b513d87be008a616c54d185944ee1d78caaa23b1724147860c988311cc3ac87011881440637e872a98d331a42c985950a8a401c21d4c698d2631a47dd9100a1df170c8778c988efb1444898911d0ef93ff62888ffc9e930bc47a451398ade144451d48058b82201439b51378a2e3472840c523210144d67fb91338e8e1622898c5c70ade182a5e1cbc70ade2f0a5e2c56b0ae62f12897c3e10b7131b61f080ef18d944b62a68b36a25703346394c5198a20fca38dc71b18a918ce3198fbe8a8f12ac2b98546a25315ac28b8caca24f141c299512585e21372891c56b14750bce1798398a2431bd43bf860c987b30f47b5511f85fe063e0c784dca23b1d6c62a511b8ade335288cc1511981445e2a985f6a22b12a488751139926130a888c54b17f1334616b8cd0a21f17047c0510d8eb2176a885c14f10f5441e6198c60a17f16f485f51058a323faa87fc151024543ae0558fe4a1d315ac68c50bf8a9a12a46344bf79802154c5fb40578142015a808c46d20213ede22f8fb6996317246584ca98a1632a27ffc50d1ffd13b62e384ec8c77029431d4fa18a9a3e82683c27d1a0d0826055820899b3014466c4c1587563052854c54d21d5420e1d790e89fab09fc7ea504f8062420a6c9c3271b2510d62b584349fd715347f54cd78056335a5b9c50d16e510e622684388e4f029c85f423d87461c9a0bac17504790af61cd82bc9f2b00bc8544cab88e6413a263c54d098d32662a58f949923)) (q (ReplayFast.packedGroup 6 0x331a69acea701ee3952699c509064e3cf260ecdd7183934c66998d671a6206e469a4d67837a07046b3511988b24462876c5ab21d935be1ff83089acb41141894d339a6635940e28d6e98a7157c62952a38abe135a84fc46f05f6427c63252a18a9e117c34c4c23803e0f8c0888c22992b0e641ca82cf068a325247dc8fb08b2114c597418f8ac20c040c75179811207925e7d1791276114c5e7529f8a9630ba94ec28508b21a6294dc2d91a494a662a985dc87a70df41e3401587a600527d1c54d1f454a5e2ea825aa2af09ec1448f5f0542069c8ab529584f63e3288fc1ff223d4a4e64d8c22a52331e4886528f83ee141a3bcc0190ef14a3614082a0a51715840c68e70a513158426c5207a40e008a354c0a30d5147a62fd81e124491aa605380ab1ac106060518163005606e410286a90301056e248815aa19302940508ea0a18b4324862505388f2414a068c0af02720342881c04101153d6690b82c500c13d36149821104e13bae2b585409dd3157c26f4ee7817202f42224e8d88e2100a740c137027a04ec7464e6f8b5247a270ac4e70e5d3786037806d1d0137561d591028133026402d47778a96375437a853f22fe164c3bb4dd58efe1a442c8860c998716fc22e869889cb13947748f4b09d23d62272c4e51dce138c77544e589ce13947a6411f9986047c08d8de0998737540908e6e983b36e470f811d1c29163e0c189f51402142c4fd450d9986163a0c1c18313e614444f741838a1a145c4fc4031806207140c18c1c8cb3009c0188d6881ab1a1432c80d49c7b38fc1928e3c80af04e402b528786ee461a864d0c904094a1630b82b49c63403431c4a2f8aae154c517415d802e0572712c21104e5373e037806d1b9d14e66d88dab0a7236ba0aec01f060d039e09c815d01cd12fe7138e251c6238cc71c84bf09ce27ba941c4ad0a461362940c3bf184b085412e804504511cbe612872f062549fe19a8732a4fb155c2a8857aa4f749a4224918709b508ee027805104750af62c482bd209d49e62ff81e0a4ef1174617527588ba49ce06683f2a4e312cc281526f8a2e154c8a4c5bd0bba165c8a4526d81be3f42935cc87082149a62d9844905960d628acc28322b1499e2b785111a3141962b591331e39295e10a8a56832b0a1c0ca82529fcf05247f34c91a2364194648526584ba3f42931c27f0d3134762dd827f08be3472930c25d15693f9e055839f1fcd447e25486e50dea447c2614fbd8bd63ef289ad1350a7d497e024921aa4bb0df41e4460b8e321dec249857f0c15340e2de8d02a4b726cc4da8569136d49662aa89c4a4af152c2a789c699fb172467e8fc6a4ab3f041f5464181561902884c04d2211494e0a380eca1bb118c86e52518146016a927c4570d3143ee1d5816101d141d622b90fa80b302840ab907500b13d0e1908f429987330c2ed51db81ea03cc6b151d38b6a169c12b4cf399e6176a8d8c211051208da88fcfe302fe069c0f043f78b720fdc11650ff850643fa654c5c719510046079801097b311d45ec410f88ce043a60bc085182d413e2a691d29fc715348d84fa58c2e1e026a3c563223d34962a68fe298cb157c6324c1d813a413a398c4611a8d18ee23391da830f15840c340eb80a203aa14bc13b052d03a6274873121a5004609c80e8800703dc31d83251f4a1c7c0088003183932862de8d248c1f124c650860ea49b1144313524b808e3ebc0715249808e0c12923c17f0991476628891d8a48b054422c8494975349146008555175149162a5854f1755490e10581e6a48311e47e3523f851a40e291ec0ef04ad481e8fe9206a4770a2415052398b5216ac0645237895e0bb426b44fb89f616e291ac5d50a0547e618091f8a46701940cd41878962061c26c523187be0b328d2c5d723492a0e0c88a82a45f480c09a522d842a32ea702c1a918e9351e2438c9c9a7b38146ac8d471a79421633090850c9148ae17683d9080544be2e9912e97372e6c5dd845717112e6e22a845b173548a608b8130a44f17ac8fe8ff2a44b198403090690ca5488e4c1845b13094886510845514452c6e22a84571635043e06b810f0265476e08791da9fe70f747f9521f835209c290ec281207142160f99085037a19720b7c16f0369486e1628022a4330d7425782c509b903a605780e897b30e945ec506983e641a290bcc0b00c1485690591aba40e46aa217c6bb0ea610bc1395213822e04ba908c5bb1a39483e13d828d0545483613d908aa41708547f951fb84fa422a786c35307253c2e6bc8f0b06423c32831d0631ab1433e23383e5021e0d642244a839f1648048674a7394e62a0a867c0d70451410e1468a649eb747ec86789689ea33d448218f5a9b030c8c1978d80a41310142048170a40f175c897520589b216d425784b1045a480e06b8022a403085c10c8022a3f30bb48fc51fd843647f28ffc40d080e16e28f0c3dd23c147f610e8022a3f70a3c149897e9ee317047b850c38b82430a8fcc0df23e92a0e5668293150547de146827b0c1e428413a51f59f4e08b410b8022a3e70a2413d8c3ca3e3037c11751ef8bae0f8410e85b8a3db08bc116821504c947ae0c681e69a3f021468f51e98b6e094a8f2c04723ca0c128f3cabf052629e2539c28f051a29ca8f2c2150591478e2368c7e817702ec05e85b8982f11cc60b50e7a1ce) (ReplayFast.packedGroup 6 0x4c6d280ad01220ddc6d881b303de07a40768dc31b5e197c82c80c6818736a406181f11b5e01bc0f58db106ee004c6d2804f03ee36d40a2904b205202b400b871f1a5641bc03240c383e236bc03781eb1b620ddc0098da503ee36d40a280c2818f02cc6d38db9084e10fc11e8dba817f02fc6d6830f015a004c6d280c724a640a405f8dad028e013c61a81f11b5d031e05f8dad0462004c23a80b31b4e031c00e9089034902fe05f8db11b7209bc6e184e90026369405681e903da36bc6da82330332494a137c0bf027f07bc6d840bf802636940a38db9009e005c1bb80bf1a5609bc6e1813f21fa1bac3b6806484df0ddc0098da5028e36e4136c4e9213102fe1bb80131b4a051c6dc909909d2370c05f813f80de04360fa8dae817f004c6d28147015a49f465f40b3816602fc6d840b3816603060f78dc2817f0ddc0598dc3018236b40098da5027e36e405681fb03ea36d46d7823304de02fc14b810d07520e742138dbf0c3a36f2059c0c11b5a004c6d2813f1b7213a41d580b31b620ddc207823304da36d2059cdb9018236b427480131b4a07a40598dae881f103c6dc40c181820c3e1bb81eb1b61030618784e3003a07c40fb81eb1b5e36d46d880c1052d138e6dc83ab063307e46e1430f83ee13846da830f1b8213d418c440f8756004c6d2813f00da02b4812429780263694036804f04de0a5c6d443199b72370c1d580131b4a04fc036804f015a007c0f58db106ee07c485990fd1b5e4064375826f021a109c1af8dbb05820c62187c0ff002614240fc92391ace13f42d980c884db07b40f98db11b5e0ddc32041b3802636940f68db503d608cc6d64199a0023c92061c0ad003a4094060c231034902fe336907b02ce08cc0cb40139b72004c6e181f91b5a13e40fa8daf02ce005c0f78db10332139c6e08051017e369c0fd8db504de0ddc06084e300da030c056801d186e40ec0d9810d0ce219bc34f826d0e520ea40db8dbf0326103c52441b3802e004c6e181f91b5a07bc6d881f51b5e13e40b3819900be34ac028837709c602fc6d3806d084e06cc31b90b307460e741878dbb1b7a49447c792c28367109c0098dc303de07ec05f81f51b4e36d46d7826f002e07e46d6903b09f2059c0cc84e71b82017c695801f003a417c3528729036606dc0c9835f0972134c6dd8db705820d1c190802d05bd13e60098dc303f236b402880bf1b4e07ec6da81f51b5e09bc0f78db106ee138c03680ad003e1a3c83d90192092412a009c4f90d1e004c6d881eb1b5a07a46d7816721a636e227cc0bf1b4e004c6d881ed1b6a07a46d7826f03d636b40b384e3015a007c82f90190366043429e84fa802736e40098dad06ee17bc6958db3017e369c06080c3003a090c27c81a480270ddc2058dbf075a138c02880bf1b4e01b482590450ca2188c6dc84e90026434a271c0bf09c5004e0098318a59f4b046955049821a0e8c27dc42706be36ea27ccc3709f2370c1d584e100da174c2dc84f31b820c9c95d904889f313e427d5175843645d48bb52cd9b6a4b2e09d8da89acb36dc6dc82bb073a014c18d92c503de370c6d481eb03d207b46d68daf1b6a13a409d8d6518694b260f58daca08f0c7482352c78c463c92962c0a91b514b0e0168db68edb0c6c1a083371b821db46db52c1814236a295fc3a91b7149f607b8da8a1c702941cf9108a07736bc6d58db103be06e44a7446988d2100a0cec3250df5003e0a2804f0466002c825902520f6003c0ce400b8012002c81d45218b0602ac0fb81f31b5a36bc2908dab20ba3ea4362506f89c20c6c6dc805321c502ce0f581ed1b5a36d40b38233033a4004059506783be06e44a94ce7864a126c6de4cbd82761bb261ac06f209530561648cbc8e7f05146d982431b491bee052805a8d8b06e410346b18a4236b40b680ab0e7e411436283ab00a60c5c27081f11b5e07dc6738db5028a36940d282431b650c5e19283ab062d1906037906e8c4304f409c8dbf08163692290c2091b82147c3108d2a8a3f02ac1928dd4877b1c9c6d44377814e36a2125c3771b6d05062c180ab073a147c18990450df619041de836109160d64828801f1b4e050409f8db51b4a092c078451f85720d7c21f84e39b4e04dc6d44209a57e082495f84e30646160c055839d00a630d4103828120ce0c4c37490450d621b1437d851f0a42305493e8641077a115c65086930ef61b6c61c904b052211fc7e950678b0602ac95f82070502138c191839d00a6003418b86e9208a1ac436286fb2096148493e8641077a0a4423f845720cd4afe2718323073a1aac95ed045062d4aee6d48137190e369a95cc4e905760eac18c4e4b844e3f446e4c04501c52b0e146898494fb29f41498ac286ff0dfc5704dc59b8a07040dc8dc89b8b37140de8e4aa56f47f463552b188e60e4a88cc283223110f621e81128a0b4acc95842cd80661412025c5b50442087c10b8219059a012c0114a6d851a0a3c53652b588aa116445d52b3a56605540a788b4a56726740a688bea563214442381511051410e1479042a55f0a0c13d88e4a55b42944c052ab864a0c746ca52a999120c0a5c1c45d08be2e0a953c3d522dd070e22b81c2a54b0f3c06683ec9f733dac7dc8f5ea01317dc79ec6d5241d388e0e081bd1c4539562de90089baf158c7c44d678b5616d427e4cc78aae))) (q (q (ReplayFast.packedGroup 6 0x144c4d844c7936614644f7443f8a1e27ca059c0b317e610fc28d851517e110fe5f98bf909722fcc8e8440f8aa63342200c01d002e064a01dc03b00c90f4613f8c2e878b311426d43bd876a16221d3c54d1a050e8e900822c86fb33c426d437785b2435a17ec2fd21950d3e256852523250d3661292608667062c18cc0db04590c5e10a822718d6062c0778022862b053480f43138b321174627430fa35a162a185c2c506bd0a5e100928c8517117448440c7818e37cc6f281b91be109be2ff82b084db0f047cd42698ac60f1a02ec1fb00b9092e2a9850b094e16243a484c0847b0bb4180840123e9082610c80d718e1081e142855d0d3508162a59188837b158426e41b3859e0d1460b419f83520844149827d04e106768fd829301fe318c3194199859e491a0cbc17f098d05061408ca0827f062c070822c821b008c7b382e91d1904265e9918b177503b62df8e5e81d3158c68f4079870640aa003c39f013e0d9c21881090ce619bc0b58645069a001c03c40c7818e3bc40e08ed2818f07140de8ed08183180409a40bf86fa022c00d835881672dac5b98b7516f5016e0508002802700b419586fa800b36e400286211b51001600283a3075236ec0598dbe800b016c6de8005002636b41bb909904da139c05f8dc28167016c6de80c11a5602cc18d832119ce092c1e240b380b636f400280131b5a030469583771baa370c05f81f509ce36bc82e8697203a1bac31a8315000e494202dc005002636b40608d2b0a3e370c08680131b5a030469580050a3e370c02d81fb1b69016e0098dad02ce01bc1ce80c11a560c940028377009a0f441ce80c11a560c9400280131b5a016c0cb8697203a18d49288007161d016e0a28198802700141bb80c11a5601340098c3703f207c40fb8dc31b5e36d403780e91b7a0e842c18db9064a082402d8dc11b5605b435880b309c213dc2bd86090a7a36cc6df8dbb018e05048238db6816700140fc8dc301d236f46dc82091b8202cc3998db2816707e46e1800501d236f40f88daf00de07dc6da8377018234ac18d805b1b5636e418d83a106ee030469582091b8202cc27090f501da0304695802d066a36da059c20901663702074c00501d20c6c0f88daf00de07dc6da81f91b860ddc0608d2b027e16046e083331b7236dc1d5802d2596442209fc1f11b5e07dc6da84e3027e1a9c1de413f80de0ddc0608d2b009a32f46d4405b80de013401581b902c6016c31a863d0c221abc65a90a70d8a0814145856d0dd903a60f88daf03f2370c0028377018234ac0748dc10b0204fc6d587670d8a14f43558dbb20da4a1c1858db6827f00140fc8dc301d237042c080c11a56004c0b6813f24be36dc19689b6827f030469581f11b5e07e46e18dbb0a7a36e419389b481d336e409f80e9250e36ea074c1f11b5e07e46e1853d027e03a40fb8db5000a0ddc0ff819d0a720a7c6d4419d89a643d48cf8530827f03046958db7064203a40f88daf000a07fc09f90f520ce36aa09fc0c11a5636dc190802d03f2370c1d581f11b5e01bc0fb8db5000a0ddc0608d2b01db1cfc88440e983f2370c1d581f1000a0ddc0608d2b09c213dc0cf80e91b7608f46db802d05760c8413440e99b8636bc0ff80c11a5614f44da83211b6e03a46d581df03722582074c013186e36cc063c21f182902ce2c180b306ee0304695819d004a001c016802b0e2e36dc6d586e909a605b43578193036e081a059c0c11a5618d48098316800b36c406380051b8236e409f80bf1b8603a419d83c7016606cc1b083ab018234ac0f48daf01da0dec1c38dbb1b6e14f4190834f0dc60c4a0d9c2c1057636ec11e8db681d34b240028dc1027e36e40608d2b036636ec11e8db7064236e40028dc1027e06cc6dd823d1b6e0aec05f80e91b8508f619990ae8367030469592c1047903a61d580e902ce06ca11ec071000a04fc05f8dc31b720eac0608d2b009a07b410681e9036e4b346d786510a7a059c3a841b383d236ba0ccc2312576369209fcdb91b7a0e740608d2b064a4b14063804d03d236bc0f692cd257a30d2076cc3715c236ca063c1eb1b5a13846dc84e90afa370a002d2c9000a139c6dc4005a59207bc6e180c11a564b3c6dc83ab064e0012060c199018e370c060813f1b5a1b9c6e08db909ce031c6e18da903ea07ec6d78db520ba3ea439340c18dce37040608db10b0e03b2060c0c70181066618c80c7818e03b66028dbc818f019c6dc86e71b8208246d883371ac9030e1ce831d0ed502fe05f81ef1b6237046d98da906ee0cec2f383cb0a66126c2708dbf1b724afc09e9098817f07e46d640b3878e11ac1e54091827a336a009c01f002636946dc80b31b4e02441d583a907460e746e18dbf1b7636f421f835720a236a41e081f903f636b46da806714ce34aa048c0c31b5a36e40098da5017e02440638dc309d2003c6da81ed03e636c46d7852120ba36f434b86eb074e4ae46dd8f8f1b6d02460618dad1b72004c6d280ad01220ddc6d881b303de07a40768dc31b5e199427492c6818f030c6d680131b4a02b40fd81f51b6a36bc0a2823318f902fe0618dad017e36fc0598da700263694056843f1b7601c406381991b8607ec6da81452099066606380b31b4e02fc6df843f1b76109c0618dad1b72004c6d284e9001e0d446da853d03e636ba063c0bf1b7e) (ReplayFast.packedGroup 6 0x327a394c45b05b21ca42cb85990e56435a750c6e322193a3e167913b092d04ce0428c1702660d148c04e898ab61534519428b889e0a2a62fc103187e317c7124e6d841e089a733cad70a2e2b6a72fca031bae237272bc563010a0792728c62d0aa6447c2c54e4f9522145c5494e49889e44da723c3cb195538ee2e285dc9c5b032c7e84c93868e324a68dc6e31a3538862aa855916dd386e5ac91c316e137ce23192689be308044a94de59f9e125a6eac0db2405373e15d90fa9b8f11d46584dc5831a15847a34dc38aa6330a6e0c55f085936fe2ac924c9b7b15543124dad9b5a08b26ddc0df187616dc7464db98b920a4c6534db7855618126dac0e3045936ce13f8cc29b630c847614c7788c631da188c39d062136be22a91609b5b16dc201442b88ea430a00ac42b002936ae042856303cd36a685b82a48e5315643944da781be386c746450d875e14326d2c54b0ad216226b7c45324c5359e253850b09810bbe1eb82ef219530d661a8d9f1e863d3a281c5b50b56140c0fc8d66981b01246064c35a10630d46cc4d658ad20d8e1b185889a831554736405b97b2366c7ab8f4b1d8e016c7334c939a4a324c8274d359d823a3c08d8e3a9a5734ac8e790e513e534ae50090e113710c1618483050abe39c2048c49101211dde2b5877699d716f42df8bc098233d9c2014795a34a481a3b8c5eb0b721c861f283e300451ba62b1826c8d730a3c141874c8d6f28044b28201134d017602e80608373176c3ac8ff70dd206e42a0438f871e30821cdc45722d902461cd80a901221d721b1c36b06c614fa32acf6b1ede447214fcf451df614f47a04147827a051c723404f809e014472740cf845208647e880f11c5a395c75780f3019e08a46098e89023620a2067c22904321dcc7fc80ce82cf1c8409640cf9d5e04647168d83005203e405081671e2e033c35c8e56819f04ec05780cf1fde195414f86b71e0230440f58edc82cf08a410c822f0ee6059c3b84773825a04d423381168ee33f4414d416783da3c040fb8edd045208642da85ab00823abc15b80a70bfe180430a812f03e6045c779816703f648047948771036e06343b98f270a0e14b23b8c041181a022c175835325611d0e171876c8e4340bc7f446b984523f4410c80f08d57116c16c915506ed19e63a1911a8ccf3f6400f8c0a8b4311e43ca45858b7a154c93144e9834e09d223dc5bd1f4509ce35d86cb04e616847bb44778aa61aaa1b2c2890d7103f6675875881f7053c2dd81031faa13a433c86750cfe1d6c3338fbb0e423efc62a80fb01fa3f5c24b85990b0a0cbc052847b08ee10ec03883650ee130f62928e708edf0a3480f4685978e153c5c34437876e44620acc479086d004614482111ed630f431887590ec603cc09e80af00221aec36a90291ebe3894150868500de046c3b780a7218211dc0ac4d1f83e207ac0ef4d0381de032221bc10308a610da678d1fd19e133ce1478fca874b01b421883a5090933c62eb9003256d33ae3808d1099cf11648ad4cdb85121d32669c155241d33460a8920e998b38848ed8e468b03331475085811d9533162c3857f1d49041e5c2854b170d027604e8106967344b459c4ab39566153455c4cbf968215345a1489d913a22942a688aa913b154c2a588a28e671ccc59c893b029a227265ac28d0c65323e24384a29907102c60c8c9c98c703fc6314c7d8a2e147456b827f1215316e0888448989f0a4c7e34c498aae4652371c5590dc530fe22792a4986f0554393443f8a2610fa61ac3232555308e1a98c22984b152c7754c078ac63ef25ffc1d11f912ff623791ba97f3405c8424bf38146432204cc02701312fc62e9927097a7118c61f433d867a3fb25ddc06b1b9d2dd62d285ad0a0615f25b9c21523552dae2e191d8961f0c746034a678a9a4482524c3a11efd24262a5917e9077116c7f2479588aa46623b6c4651e191dae2f58ff28ecf115c6244751843645da3a4c0451f990e0e02182c507060c1a3a2cd411e411cfe84384c88e671ccc0a7815512011cce41d887c8e53115c16c92908e371c6c7eb4727a41e42746264385870a2b8238fc4790c1d1c5e06680fc8a4f149c7b943bd8aaa0ef227ec4ad206207e427e417d834205f237dc5bf189d1bae39284a509811ba666285da8dcf053490746e388b6459a362c0cd19e51ac614285570c4d1abe10887948d570a0c31346a78a96468a352c6a517fe15cc60046a58ad615bc5fe469f9a6a35f234dc25901e11a5e2de85bf16a51a3e0c691ec8ce7154c2b591331a4919c63a28588849715bc125466f808e35ba0e2c1c51b8a371a336d00304a9199612f8ab48cbf0d1c7bc853e8ca3085490a464584221d4a1ddc39d077503ee027804d01f518f61468d15189a18cc3b1848f1e7918de2b991c08b3f167c8ea4003873a000a31ac2f11dd110de7e9877b0d761b2c21b82728c47188c467827b1199188e140827d11c518462df8c8e8adb15b430889c0838b01cc6e28e49038a3942310c019003a038a30ec01d00422eb462983088c2333ac2b682d3136117be06d80d721b515ee0238a6e8adb334c67545398ad63f8a290c1a90409147e05e913c8a1f1504682827089f7085427cd22d237913de622818d037913a613f8c5b1fa9139e0c691f4811300fc04444e3831a08f6301823d190608b2263c4c70a16)) (q (ReplayFast.packedGroup 6 0xeb40a98c73090910be042847302610a2e1498f6d20ee3f1c23a828b1c49009601289b8885333cc1b28475051703fc86e41af835214e2012cd2b12d60a2c4c08025035e0a4c62a906b0eb21d5c23a86bb1eda104c8458b6701fe490486e8b5e835f17140d785530bb617743ac86bb052641ac891908b08ea10a407f90dd16b909e630c8f88835f34ac546829318aa41ac3ac875708ea104c35d8f6d16c6422c92080ff21ba2d6a012c025085e06bc13f890f1216450c50541af835e0094733828b11ea21bc62a87610e0e1d647fb88e515b62b5c2f986af15aa3f5c23c84750c122b4c5e98345209e2b620d7ce67085e31543ab8f6d15b617147924025851610bc2f984bb130209f44db82930422037c28b8c5520d6448c3ac875708ea1c9435d8f6d0c822d741eb90dd17a63a3407f82c5059e09e4264873f02c606bc900869d004a1d02320d24108262d9225dcb6f15ae0a4c7b8856b16d910be1458a8d14ca393c54485c104fa11c450180df07b60b3c6678a8e85171a5c14584bb085e2dc45bd8a9315ba2d642e482930e561b0c320472b8f063ca2320c2930b92422c07f864108aa1cc45b446418aa61a4c7b68f28885f34ac21784bb0c82170462a87590eae3db446e872b150e2d5c1498f408e5731543ac872b120e243c76e8cc2920f0a4c62a87571eda1d642e08553192e330c48648dd96a62dbc4858b4b19851cae5488dc311b9190656b8ad115b623942a9845d242110be695842e846f0a4c10885c10caa3dac8a087590eae1d8c658813d0d763f1436a83ad1e9a08dc85280a70c8110be217828b08ce12ec34b872b120e244454885c118aa0a4c3ac906b0d7611d484580ff1da21112488c46718aa1d643ab86bb1eda244451b8a86922331543ab8f6d0eb21aec2a9921108ce11544888a378526422c7e380ff08ea3272488ca8b0c2e43e4547472b885e0a2c23384bb00ae1cac5488c5520d61d6423a86bb211603fc64e472b98aa448c89c87590eae1d8c35d8fc50daa170458a8a8f1e9a458c8d8820120c110be25d8ad715a22b6c7338a650b92154c2ee845515aa10bc3578056897712ec3958add04fe2442395c4bb168e12ec5448b450e55282e149912312191cae56b8ad115b62394395828518aa2b3c505875f0ac62b64517c56b1ca112ee14584bb15ba34ac13e8a3704f62c6454982930b922dec5b88b59084a17d42f98617180e470c5bc8c790ef6325a25dcd2b051612ec4838a2f150e2d5c149912316a928be62a87590e4a170413e827b0bea17cc2f58ea1145e2a1458b8a3514ea2d32542c2930be631543ac85f518f209f413d85eb22462c548b58a3314eb375c30b8eca945f04642f58a75150a280c72f86171c8e2a3a483cb6f151a0a4c8918b6c89772b5c5688a650b8a2b6c2fa8c551d421d6456787250976241c56c81bf1c8e282a483c5f30d5f185c87c8ad88977015c217d12315b10a2e25d828b15262b74488829304fe1aba145cd2b157612ec1458697145e17145a882110bba315414987590d763894483855316ae10bc5af4b5195ae4a6456d4abb89762aec5a3ce6718fa09fc4874abb89762a2455d8b45852609fc51d890f0ad6243255dc4bb151217142ed87590e022b444728ad3187e21ba544ca6504fe237225dcd2b0d2e2a2425d8b5916e22dec5498add16c217242a98211079e113c34985a309522de225dca89097510be217906a945f2a445468b471d1112ee34b8abb0b8a176c5178b45052617142ed87590d761a5c71284bb16ae2d446588429226d12ee10885c50bb61d5c7b68697196210bc5af8c9716b910be2ed87590e02431c227842f097648425a2cad115b639245694a2f8eb21b2c3808b5316b6113c1e78d11218e48445a280cb059e04cc5174abb8d2e2a445468b47226d2a265448b7b15262b745b0829304fa28dc79e8abb0ef53cf62e48f29992e2de255dcb59079e2dc42fa85f30e021b2c63c8d11059e386c0658132951331543ac87571eda2aec7948a8905261b2c38085f50be62b4456d8ad318f21b8c1e78d11059e2b3c0658133141606fc56c4f2998aa1d5c7b68abb0eb22a242e28f29135a171462a87571eda3cf45ab8f41992e2d5279ec69718aa1d642e2827d0e0217d42f98c79079e34441678645019612a42b687590d9628cc099c47302653ca656d8f25992e2b62544c6cb0e0217d42f98a8714ca2a245428c7904fa0f3c6888473059e280c065813295772dbc56b8a8d0b820a4c64b8b6c920f45145ad428b85162aec48346af8d2e2d645b88b7b15262b745b089110516154c3574e898aa648425a3ca87089e2a225a2c75b0eb21a5c5a48699168e2d449268b44950b2a1c548872b150928be7448a2f16dd2aee22e845316a1015e8218abb14e900ae01580569577410c1498aba9e1b05e40da4f0188b21772385c70b087538861ea91be87b7100c6d683db07b2062c0c2802291eb4abc47a8aba96973b742a58b6c89e313c47fd4b499c422d2c5a44efb826a010c2bb4ef3811648a2778c451185d3bae643812e9ccf399c56e40598c4208b2013c02700b1391e7238d24854f0a0c0a682a69dbb15342a98b76968f113c22d8b469da709f461748f584f609fc47a4b4b8ab215345a54ed1879a2ddc25486449d971d6463c8e47859e391a395c5170bea0b6475085970b321cac8794ea58ac6) (q (ReplayFast.packedGroup 6 0xad2306c5c10c19022e2848b6d2516022c4d5808b0a3a2752045cb6d095a315c0458a9115aa265451980fb15b6254c4b589a908b6332256dc5d901f614245ab8a3584ca2a0a045cc5716da03ec51a8a9115aa064456d846d169a089401d8c1f02de30ac2af808a969b14245418c5d03ee2fc256dc96b0b8a26d44a989af1302115413e929e95ab315c5b680fb0a122e2c73882cf0abe25ac4d485030b8a116c7df822d15aa1d62548c0fb18ae28cc4a9896b116e17145b14a3581f6315c5488b6d0b8a12b42848b670c2e28d45198fbf0eb21c045af8b4d08b62b6a5afc55f25463ef416790c716bd2d9e51a8a3316ce115456dced315b5315e07d851d18ae26944b1897b13fa2d944c84acb959609ec1408a1a959728ac13e8aca98af14745b68c7d0c2e258c4c8827d18ae116c22789c713c232862af8fbc98af03ec28e8b6d12f617142848c57185d31f628e8b410a122db428e8c5701f6316e4b1897b1bbe264262bc5491ec639c25bbc8c7050a258a59dcbe916762ab45288b65160d28ce5198b770aa228d261fc0fb12d528ce2a5855714652fee22e845b123d2e9622e8455117d2e66142828312a12e0613e81a919021674621427393d2263c462827313bd2dbe13f827d115d2db62ec8d2a942b09ec1408a1496cb06a47dc4b63850a49da5aed0db09fd2d6e284850296b315840c684de96af0bac9514b55811207921e4c1f107912d4e05d80e28d0b29642888b18820f041c2aa868496a3010402281349697008c62291a494b70a0413d894e94b3296452d4af995f2144492b89fc95f32be45fd854f17492c5e17d92a294b3152c2ab8a5890cf22ac2a8886695f3152c2aa8ba295b32b645dc8457170d2b6622a8b9895a7231c28888c281f72be458a841901f5197622d8b9082df05bc32e8ad30a3a254c4da81a913012b4e81989629577274428889d48c5326ec22f88ba848b116c45c40fb95f22c5407d862905ea2aec0c8805f048918a63148295048918a657c8245162a03ec31482f900bd2b3e2b091ea848b2be458a841504892aee28484db06fa0d0e2578aba848b2b3c1228af9162a03ec1a18191031208542eb825b01de2b1c2fd8ad2959f2be45678343850e0d0a567c0fb15f22c5431482f9048a49842848635168e2b64567834295b308542848561030e4a246388ad30b4e02dc12d4acf947a1a5468a86fd850209f44bf462981f62be458a92610a1218d45a384db09be0df425784b10ac2375437e43439ee218a42b5851113ed091657c8b1501f609140b681f70686133c7c88f5923dd1bf651e8ace848b2be45a38b1501f6142431a8ab5048a05d41a182cf05f20b9c12e86fd0ac2347c9028c208dfb142458a8635147a3454311822d240a37542fd8177079a2b6437e83ea879307ac0f0434395f2142458a83c906852b3e3118d1487932be458a80fb0bb21424567817504862c5c1e482f10abe4a8c2d985ad095e3e2c12e82250c3203243028f8908ca044a58bcaf9162a03ec2848b16959f2be458a80fb159e0bc41e44acf95f22c5407d8509162e0f249518acf01de03ec2578f8a968f2d042888b4593ce11544e84b4193d611544ea4b199eca258a52dcbfb0aa2296a58bc63507912c5658a85d921cd2c5628e851513f12be607d85d50a1213f256ec2fb08492b664c2827d12ad139e30584e695af182c2014323983a0c9c1918d2d1a852b56065905a95a714247c88c4509ad29d653a845508ae26ea53aca7513992b3e2da8ace95a300ec03484de959f169c3364ac79f1612bc3284abb8962182a48dc45b12352896512827d1589289e513827d158d2a4e1418f54951f3ecc8f74a0b8ab2493a311c623141609fc1428a08951b008400d81929517117c5c0442b88563e92544c3d508212a1e10a825d24c24a041294a8587ae118c62d80b9089129d622a845b137d29962f583d70b7128de0028e231c2d182e070860a94170a0c3114911889e115457c4773802e01fc3b9490fa542493449048e58b82113423c8fb081f717642c785d901f6106469540fb81f6145c2ec8d2b122203ec28b89eb121e21641f384551416231c0a7821504ba49849328e4b0c42170400f840118da0c5c23a88e49417142448792650bde280e0d19234922310544ea490f81f6145c4f589a501f6145c486c859186e2642485c54d13f91d064c884bb12c503ee2ec8d2b083203ea305c0d90045060e22e844f126103ee4f285d90b1e060c07d860b16820974930926502fe032c3a08c570335182e30588a48e83085428480db0bde1d04483c1a12469182e61b8b0c830703ec10a8183120e267c12e926524da032c2f785c1139e11543b589db08f23444380860a920f214c61b898a91bb0a347b8457f889a170423c90c30afe3ec2393c72109f503ee4f288c111ba2c344838a55173e1c9c22c818324c20d349328185019622940a78c4d01f61d845eb87070bd61194390849509f611d477349079182237458684590b76241a46ec8c108b216ec46e898b120f498c3ac8c4c91cb0a1c6534727961a2d040a8872691bb152c4f8486f8506330a3a0c51f22dd0f7e1ef91be8e5722dc22f89a88d5f15ac1de469d876a3eda068c0f301a109ce13f8293248211e408182730ef51a5e0c5802282b309fc0ac46418bd6118461544bb84fa3282008c5c5196219543938011027a) (ReplayFast.packedGroup 6 0x56e09e815a9c4b154c8324a839506347a559cab30aa6152c5584db59cae475c60b4b398e66153447f889b22162ce247fc8ff1072055449c4a19808e29c2478ca19050a09f44784a19943209fc46a48319062288413e8abe90630a0413d8a0e905f20c4141827b105d2c1613d85f50be6022c5828db510ea1ca463c81551d1e2b9a436ca6304fe236a418c83104fe21b2514ce23145209f45644e23850209ec50c48f994420a1447c4e179c2e28a414289009c2f0a0414188d49bbf23dc75088e89b6b2bcc13d8b2891ef36d455e827f11ed370e6e18ac904fe24026e4caf504f62caa6e3c27b188229a26e1c28304f623c26dac28304f6239a6c9c08b123a3a844944d918036020c02386828a1b158c041804703ce0e640ff850c9b0305348ac4d139e6636341908f2e98a3174c2da850692cf16dc1108966950b0d645424bf583ea14025f8cc55145e1d7a5cec13f17392f5e2dc82c907f249220ccc1991b4d168e2dd84a9199e0fa42d14af995f22a8a5dcc28f06292ab65288be9155a067c5834b6f96562a8c5e38a4516ca2bd2172cdbb05ca30ea575c5eb07ba46fa569cbb708b224a2562c17f044a45cc264445181160a3c2288f6111aa0c544324abb8ad6299a54fc44d08b224c254ac5b712cf2ff417e4933953e115455542fd842e182c17e92008cab0a34891462995d611345764451a2c6160c32a442b885624cc228891c8857114c22f8b8e83872fd4314845f172d022e04581c308562a544b385610a12063426c84df0b6a0b3c17a8c7101962b4c5dc8ac515752b4e07d851112ee2744562c5c50afd2a560e189671fba09f44c8896703863f7413e85111319259e2158509168d248e4b3827d129923b65b788b3050a253a2bfc5f518a110ae6c8857f177215fc2154133859e04ca177c2ef11da0a0c562457f8bb2163c2bf8f6b0eb2070c04585d301f6171428485bb132209fc463841513aa2a5449189e0952b174c1e78645094a41522bfc51713ca070c4c585d30a2e03ec13f88c10afe276c491cdc71a591a1649185b885df09ec13f88fe8387022c20c80fb05de1a14288897701f62fc41778ad301163d2454a850925161a142888bd70b761a4c36d8973108625e44b6894d03861ce40a784751162259c0d4914f0ba6159c6968f8312e12fc6569808b05ea1a142888bd705de03ec2dd816f12e622c44bb8843029e3d240e1896c95a70bbc342842b8a2e03ec4ba42ef9a2610ac56986850a2e022c6c080df17e22794226845713b60bbc4e04d819a262fc43428ad30a2e279422c88c09a27022c20f842a90f7228c8cb887a885710ac56986850a2e2fc44e7851708aa2792215cad30d0a10ac5f84c418ad61952215c5170116273c4f8845d08b623044e083c10ad61954215899e97e32b4c2e286850a2e4a7c4f84ad39b26022c5698f491b2229d404586850a222f5c6894b4797e207e48a74ad38d0a14440458bd71b22279c2e28b47185e0bd422c816f15a52f5e2a589f71e92360232ec44f0cb92be65e38a45033e2bd2342c08b082a1a120b7c0df1b763a340c8816e946b121c6964485875a1212485c82718722092342caf90a12176434289d50b1e2ee42e28d9113d611547b58a35185e2954485808518820f341e78bd70ba617ac08785030b7246fc2f7818b0459364620c808a946b2ee42e28b9f1a42271a342c5c1011628d47a48685185e271c22d89d4946b2aec5dc85c50d0a28d45a3cb47185d28d65dc85c515f2022c07d85090bb21a14617845b138e0bc495186350abe16b4257842d14692be66c98d910d0a022c2e08af915a63d245fd8c2e95f317046c8868515f249dc55d4af99b221a140458f4917f63452342c08b0a1236d457c8685031a18d26dacf49251628f26c8cd911b2710540454d918b82231c4ea845d185e242c4f9434f83220d3a5c1c9571e7e2662493c45316f9246e4938b831235341e683892908b62472683c45d08be2e125fdcbfb1a0d36062a59258977303ec4bd493d927a24ac22c8bb8927b115422e893c9a0f2e1c22f892a9517053435c4a2784ca371250bca27050209ec50b4a258422341a50aca151449246648c8a8b1249249e5c189269a6722e42a788c49937008400f801b032636d254ecc13193608a217bc0df1b4e08a4172c2f705ca480254cc45b14ed2a5654a8a9908b62a7254ac45708aa2a52696c3dd0c7645ea68fc227045e036c9004cc99baa08b263ecdd5240208a262bc8db08ba29e21cdc39b137e116445c491988ba116c48c4c3f844e08a42008dc880b3085c02c462997ea24ea122c62908ba09125f8c5d320612e964e2845f11892d7e5d292b51399022e0458b149387230c22f89c295b727dc4bb895f131a2d944d0408b81f617642848adb01164a2c012472b8076066a0b7c1891ecd022e395808b15b603ec2ec802501be12b41ea8e8d036247e45ad816f254d1cae284808b15b603ec2ec802516be1cac56d8c3f17e217145198c2e987f254c14288b697e32b6c61f4b918ac62a9a5b6cb211de22cd25b3cb67123e114449a4b6788be114c5c84adb95b6104c0454b6388be34525afc4ad162d2b6e2848adb251614742848adb011612b458b8a3d01f625ec4f589c712c6264422b8dde969b0bb410b860a95b7147428d89f2865334cc6c98d910652365a56acd811b060c9c7904a9197f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c06582cf05d605a42f883f3020d05a681b82cf18aa1d640b4896d057e116c891828d14d10afe38085bb07e6371c34c4169831a17045518a9b0afe348201ac08b002231543ac8ff70e4a176413289750a9a12a48878d2502fe0b3c8f691f11b6a032c4b786ab12d9005600885d904ca022c62a80150eb229fc38080130d1e40dc5418a7901960b3c1758a9907e50056254854d0bb2099462a910f0eb205fc3928ff723da47c469280cb14f20b3c3558b26802300444238c4110b100463a98c410ea6152c00a8011011617142ed8759057e05a42e285db0eb21d6c2dd882f116a25445cc86b1006a114c2af82fb166e266c0c485eb18ee182c856876c905f17142ed8c0d0eb1208e0a78a228ea7269400a82bf011617142ed87630daa231c4b1814d1f0d197625692a6857f005400885d904ca0afc2ec82b8857f06343478a19206d0ae60c6868f206e2d341134057844e011c90082ed14e1005602b8c41002908ee0a582a4802b015c04585c50bb61d6435d801512c641f44c8401580ae0ae400a8011011617142ed87630daa1d6438086bb0bb209942b0818d0d1e40dc541822722ae032c16782eb0b562bd41f98a350cb9015e0458011002a0ae402b85c50bb626943af862d0de21764132899912a22a0c00d841900ca08ec2e98a3512fe266c13e844f253d08ee4ca85331342361425585691fbe369202bc011011617142ed875f0c5a1764132823b206e2a0c17582e7224615ac14980571a822af211dc5d900220ae400a85c504ca2cac0c690371506089c2bf82eb0b5608ec51a8b6c8573005415f801105721d4c2e285d904ca296c94f8a7515060bac21284af05ee2b6c918834521dd1d4e5658a0c857f0054008808b0b8a0ae450d82be8a1b00ec7f691ec85ef14945a342bf933a26644a8897f04fa2dca15cc5d904ca40dc54182e70849005600885d904ca004e6d382ed150500460098011011617142ed87571eda21ec4cf8c4111fe250a009c011011617142ed87590e4a1764132854d1e3a05fc15f8013108e20bc71d844b002a0ae417b8862802b224c437883c80270afc04585c50bb61d643928f1d02fe153400880130bb209943a980150a1a4a7c22585c50bb61d8c36a8759048a0bdc411814d10de2e0a411c8b316ca22ba00ac5c50bb61d643928f1d02fe15344818e3b1cda00523a9c2bf011617142ed87590a9a00440b442f78bb20bdc8f6450d8bb2188c6ef91ed08d60bde2868a7082d322d44bf8db3133100d645a92a1132d004604585c50bb61d5c7b6803510f605a462082bf006a05a4009848b011617142ed87591fee242c5df882305ee004458642f784f62c3215fc41300250ae62e28289909a083e750884a806b022c0b485c50bb61d643928f1d02fe176413291f1044e083c620854d0b8a176c3ac8ff7002a30bc5658e8905ed00562e285db0eb21c9469285bb09521d4c15f8f1d006a3fdc61c87570b46005457a4169933e022c2e285db0eb21c9478e817f0bb209948f88227041e176c3ac87251a4a0b3c78e817f095215347fb8757176e26644bf8db50b46364a009c5d90116099414485051d6214d4296834106760cd42708d591d5e3aa4755801302d2030a144c08b0b8a176c3ac87250bb209947288289113a0ae4717487b90f62292717c851109a2dcc6e4c27b10890ae68f8817f1e3a214a144c5d901160ae414442f784f637247508ae88573099423891f101be0bdc01d8eeb0a6a361472c80f51c5d0a2672885d9011617142ed87591fee1c943ab82651d1e29541448a5b09523c746928c391c7605fc01a91c9041e347c2d182b9002a2612747c5c51d1e27940aa91f313153a3e2ed87591fee15347448a75185e09ec4c28ea1130539462ec808b0b8a09942ed87591fee1c944cf899d1e3a05fc8f88999176e25fc22a8e891b2712ec4a84c0d8b7622d44ce8e4f12a12856176920090c721145b288408513022c2e285db0eb21aec50a88630512262a5dcd1f101be30346d34bb793323a844cb4b6f851a453259dc54b0ad61a9c8918a611fce1622593cdb514ed114604585c50bb61d8c36a875f0c5a114404588ab17722522582cb8508ae2eda526cd93128128865858ea115cd287e5828b0a943715442a58a2a941b17140458b3b16de2dcc2a888671ca2286a439ca2116562c9c2908abe8477152c2a78b20835709ec1408a0c816b287c13e8abc802b3dac3ab8fc50eb21aec2e285bb042248347dc81ab0c8a08ec05a801485132d94144902114990ef62b483bc90c7218c83e88729d1b0c846c24e898a9a3a2272fc5611cbd15fe117903701960b3c2bf4e5f89b216d472f4e89999a12a46678e6782fe0b3c6da48d185060a044684e5fa336481246cc28304f62362728c2892041393e2a8929c98cb28f459bcc650686427a47fc283227d139e7d384f7037a16d409f41878ac248dc0c384df0602139a44dc8ff1136442c59b461d8b5e187217ec5b705f9056e2ec8024814302a40ad40038142000a629cb5718a5392e8fc816e9acf154c6b34ceb803e433a5abc4af16ad2ff62dd8cea87b30f645fe4e498bf6391e0f38cbd83d2079215ec5530579012e2db804a840f117c10343138b220c4a5b9c4550bb9197e2a591348c3b16cc5b940938a9e197a00cc0190c39002e049800a8287029c65e40078286001a051c0a32189) (ReplayFast.packedGroup 6 0x14ec015842d1efa104c02c8025036a104c50d80c707220b72015c2630a6a34ac02186170916104c144822d04320c0c15a8ff5182615b46ca8ed51cc63b0469a802a8513010c2098263046b14d4695861706060ad459f90b50ada36547318ee51d8203dc38e885310b608d4144404384c6010c5358b37084929ae021826314d62ee61168967084929ae13190f704c614d412e80250d1f0f2c19445378a9a152c4f942dd871a0ca211ec5351a56028e6118d9f1e6e3c3c71f8e6905ba3bb2021c25d04c62ee42128217004a08b42db829d008618041558403078614d469582cf1846367c6918ed71e6e3b247878e3f0a6e03e40518fb71095085e11e868e8087098c2128c4107f609745dc8025045a0ad460982191fea0a7410b8043078614d46958c231b3e3b247018e91181a29aa10bc22d042e086461a921b19ed31061318425177231dc15a8c35845a08647fa8c009847308c1d883b7138d308e4f583b3137d30366cf8e0d1d9130062d5848915112ee65dc826304ba17fc1e1842521ee3e9c070872d078a2d1a5dcc08904c610940708fa707aa43dc15a822104ba2fe48df853316ca2ede1e18b4697673b046ca80f71cc520d62b38834975f136c1be84b1095e37525b4cb7b169e0ed45b44bab88e211cc1814b99a3b635425cbd02b00c2457480b4b83811626e25b9ca33110f26a44a989b9116e117c441c285242122064438881076a220a44fc89f118d2d961be80e10789227e2dd89e11ade2642119cd51046635b2446c85722462162162cab3058a29c2444c88d113e0ecc4444ab79a962adc5b24b6d8afa0ca492d90e71e552d966a78d4c94e34804538488d87620edc446483d85d2182a41cc46f072d20d642d88451a32210a419c83d107e20cc1d98dbc905b28ec4e4440f907a20e441f882d106a17142074b47865200925a1c55707a1286e50d8840967f07ac0fb82b49667011c5a94b2b8442011c64d8308964f011c1844a1b92ba25844578a1b12ad1d2602281710b721d24257819284e709cc4bc4b05929230045828bc6915b022c4ff4885915a22ac4428891114617042074b0d91e24842432c8ab0aae2192582c45d06252b6e8db8308856307ac0fb82b095ab007c00d80e2871f06f42b0838f18551a1606582210d090e3e1c7924295a70ae41e14ac991da177214fcaa3053e0c8454c4abd9aea0c746bb4329865230d255bc32b06423992559c047009208ba551cd9b1ae214f46d14a9b87fe08b254ccf531e9614f477e4a818d0e198c18e866a94f32b5453c4a0d8ad619c23a2c745141a378c6c1423787fe0ba411b4a7f9fda00ec1174a7b8abe2a9a53ccd851e4e0c947914a778b6a12cc25a8a718c1608a2531c9c9068e278a50fc51313f5249630b89249437117406682d722aa3faa49bc45d089e24da50cc3b11755283678d831d1afd281e0fd928e940b089c11480451f3925d64d1892713fd25b6023866f003e038a4a1c615124924ee462827f131d24e681b818d143208ba493c61504c62492260c5bf0d221b9416b84c10b3a3202492c2b703da0aca489c3c3019d243e5d9845312551b2636485da8d6317d435889271225240e2b58a6111fe1dea480c8bd089e22ea47fc7251fee34948d0904e8307060c5d784531249236e45f845313b123666d5887b83d2395a189c3130bb921b62b58573156d218e5028455140d217e569845508ba24ea417cb0508b611545cb476d8e4a1c04260859d07e104ce68890c7019604ca3a9c4a9199e399c78e46e38aa24842358c54f121d1aae2da8219042e137417582ff00451a3e9158dad060247d22bfcbcd08a624e2271c45715bd11469228c6321fd0bf60c283a2857f138c0c684e718e248ac180920085732d5c7c58c528517157c3968ee8846f0bf411441078aa2153c42f4057831a0bd42734011802225e400888570022041c11b8e1708a2015a11bc011020e08dc04585c50bb61d8c36a8d81118908de083808b0b8a176c3ac87010022176413289011b862b2411b8b2908ba03341f982cf206e2cfc8e68b42846f176411b82b9167d08de04585c50bb61d5c3ac89010b762d0c2a98d6f05162cca0b4ca950451041e0088057020e388c04585c50bb61d8c36a896113fa263c100923a820f015c04585c50bb61d8c36a87590e021aec00885d904ca041c2b08013031a1a3c81b8a8322ae032c16782eb15e62b9c22d83f2820f004402b810702d106664f8855313f905a604585c50bb61d5c7b689fd20e608dc4c741078022015c04585c50bb61d6439285d904ca17cc0b4810713e200444e980850ac609ec2fa85f30ec21c1c3ac808b18f23f84167815b04da287a083c5d904ca004404585c50bb61d6439285f302d227c404580110b8a176c083875882d3022c00a89f0820f274c37189c480af00444d1403580262ee200ac19923e1004600a8011011600d40088968806b25ec4a682010d4d00562ec8265002a00d40c6868f00ae40da01ac08b006a31543ac80150022176413288d91566041c9088c550eb216ec4ba88b10952443c950845302fe25b44b8822718460bf2083c96f10de22c201ac01500221764132808b0b76236c5408c550a961d643928035044e21b45319211254235bc53b8a7b18460bf462b403582fe063478e8a7e802b00442ec82650116005462a87590e0200d4009868f206e)) (q (ReplayFast.packedGroup 6 0x46e2003c02b015a0c0c20983fb07860ab4302825d167e0ffc02682a903fe098c01280b11a56076c0e780af00aa321c2058c831ea240ac0038e3d01f2039a058c0ad060600ac1fd82ad239502be41988891c063b240908e3e800f35146cf8d371aaa34bc6cd80b1000d015654880771ad201540e08d70815b01341e380a184c609745a3404d84c6013410f838e811b1574441404d84c600ac026822d055a2cfc29981ef18a1013608f826304420134027826300560ab408f8221009a492c21285330e5a174c2568603078e16e420284a2809b1974299402b84c600ac112811d009a192c29d808b201a18e4327811b1191003e6c68d7b1a8a35b46cf8d51046636840558145015e0e7c007902500e21f7c40287e2809b0234015822504c60134637804f9b821092026c11d011a00ac112826304ba0a7402782b50bfe180430b8d2b212e109402482e907ce0e940758185004602b40648c87081633740128f5106aa0e545ec8bff1bc2028487a81f909c201346aa81fd0862366a050cf51014201360268bf31c7a00a407380f91d02195c06940e79d920c9476240a19b1a35ec6a28d9f1ac635b46aa888700a201b408d81430d020282064c02b04c6013c15a8617011a089484b8049084a0ba4075818500460e941ea8d2b0c0217fc08e821f04ba032407381f121ea07e408981e309c2174c2138383151211d40fe807710ae2164429890310b507f66cc8aa306a2366a073c02b009202341748185004608940568263056a34ac30085ff023a097414e80e700ee10345ff883503f9103603b885710b2325442940e79b1a35446bd8d451b3e358c11986a923b621a443583b701cd03ae1d2804f056a185c131842507aa00ac0468225212e0124695811d043e097420083bf0326437c710920902e210340128f51055636346a88d7b1a8a35c46b18d6d110e1aa48ed806f01d50e9602782b50c2e0f2a155c07704e7215442c884510b6499c42140778a7a331202acd8d1aa2351469b8d63046601da027c11d011a00ac112821f04c6097415581f704e611ac2168f7d1a5600942008ff5009e128c2049209182a0ca2027c04f09160a1c24d837b111a303c08a804300aa14f47668ec71ce6051c1d2453d81f203dc707404380863682139c25d00560aac143811d011a089410f8263212e10941fd804907aa2a9c7cb90df03260e1c1c08d2b080248242218e211fea15f401281151ea2010c139888d15320c9460640439a8a010c6b1411d8056047c0c8818d023a021c535415b9a5614ea08ec02b023e06240c8821f11590236015815b0826185c10f8263056a04740c88189031a023453582dd14360f1c29e8ff51f5e20b61948a368a7b00ac10f815b023a06340c8808d14d6062416e8a1b078e098c1128617056a07dc51b857d03e60a1c209832909aa133c7d792a915fa30ac6078409089604542728a370afa28f47a8805b105a1a945868aa3153214f41928efe943f287c500482d946e20b458a8323119120b67a8805b105a216442d913910a920b66068a9106ce20b2548c00523b6373250dc02b043e04740c88189031a023453588ad85ba22b2144c289156d047608f826302b6185c15a802b1a5609741128413004a0c0c143817f22ba22345488c870e62047450d4a91860615b45d94a1b8ada230445d88c51a5222f20adc26302b6109216ec4ad07bd056e1ea82dd0056087c131815b032206340468a6b0cba2a4426a84cf0b72286c51b4a918056056c0c68191011a087c535865d07aa0b7411282630806180415a828707860ca492d8f71137129ae2fc8a9082b70b740158225043e098c12e8a6b21ea02cc29d8b97030a062c0e282cf02ba2e7490d83c308122f4c5b8840d0146056a5b8c22504c60974608415ba4b6056c5b88b6116f2324c5a74b97a3720712535c02b043e174c535815d23721de40248c1515d62e5a535c02b044a0f5416e826304ba100c30082b514d6005c608cff5176f0a1c5db4a6b805608941ea84030bfa174c0b8819322ba29aa5dbcd2b078600944468c23181929ae30082b50c0640521c7c11f032206242668a6a85bb098c212802b023e064426984cd0312089410f8263182217f4953853285130a2484980f3071d047e1318534823b30746978321023e001416e811d1c2529ae29983dfa25e0f7c0114a3793722c545b94a1b881a097401590f5044a098c20483fb1b6e0f0c50d83c31846028c58a832713da232442d814f1d85286e6118a1b1b2e0ea46ce4a1b9846028c6b08d8b1af2365c6b5813b213522b61318532910f0ea41cf8d96851303d414482dc8e3b0cac1928f08871f34fc6a142dd9c3a0c8470f428981f203dc70483211c1507162988bb6808735546cd90bb1aa100ae0218617005607146e0855f194216b426e830b00c207cc8f441c58056010c131825d05ba221c209822d06fa01642d885b504320e3c7c281b50826185c15a82871fea304c3988289018e34c40e2808b0e3a216a443c02b05ba010c12e841300b2492c26f8b8b09b615242b081a50b66169c25784132496185c15a90b504c6104424d848706ae07ec194888709cb098c4568b1514c613944fd488d911a216a38ec0f501ee28da16ec02b04c6010c29984ad0c2e0ad459f81fb228d0a26420895912ae22bc4a688ed18be253a015c0430c2e098c12e85351a56) (ReplayFast.packedGroup 6 0x22dc4d781591359028649d89fd13e249bc4ff407f8052499493085d7042a10941ea80d90e910156269853080531094007800702d2001c00780290a66036415c8007001e00a40128533046e1a3a014c02900aa14d42818a77254d015663782230cb900a61138b370141003e003800f042a175c0148615082e28141588256805310941e1800f00aa49942998029042a3fec0038a9d1be626b44db89a9135e28fc4da405b84a607ac1574055801e001c212821514ee3fea007c00f009b001c4a14029815e0ca2007c425000e003c014822f0a6608a410c805500b60092007c0290a66001c06c804d001e088c5a68b64801f14cc6e2800f044d013601480af038900a600380290452140c114822f0a6a134c63b804c805300a407080d900fe088c710407f800e01fa050c5350a0501fe11385b50ba607ac0f7850680b70f0c53c402980521092026c21901e23002014c3c3000e00a4117804d031a009461180ce809b001c1148219045e01342998b9700ab3e2c91b86032455013600382290a0608bc1ea853509a6100c30082b6805300a41118007009a14cc06c83ff16ca0712026c5b50b56140c1ff872d140e09ba014c0d901c2001c1138029031a38841ff81c48053001c11380d901c23884007c53307862e5c7c582ed16d9001e12e8007001e00a402682a900c2186c33580551f4a1a1c085840b0cce0e7432681eb0c720b0c32d40558bfa16942d7849b146210446438130809b193c02192850cc2012e0fd8578808704dc09c86391fe21932014c029001e001c131842501be31bc46f815a8053003c2f5800706b60184154864f0cc200a40fd83c70af23e9409c840b0c9900a62f5835b00c20aa4330864f03f615e409e8d38801f010c0078dc1085a001c2098029070e0e447d2868b081208842bd402984c6010c003800f1b8214d4216825d0052307c1c68b468053001c021800f085a098c6e0853504ba035c5a3849b071a0dec8f081171a1d003e021800704c6003c56e8054801f010c003847304c6003c570804d072243dc345400f800e010c23982630096109487b80b107ce0f5406e8967195e10041df810d02e648248ff800f072204d2007c007008632bc13184731a5614d408c825d053a36dc345802507123d4452a800f028e01dc5f98e3d01ce00a406a8156809b00ac2124043800e010c156804d00fe02847d7805b08da0f1c7d284050812121c051921280b7001c02182ad009a01fc02d80a19c961354588407f800e010c026825d078e01fc7d2846d233a101420480a3183e04bc2bb8b510141028e06b80db044231142dc407f84c6001c026805582de1092026c043000e01345d5830315c2037c77d404d84c614d412e8025078e0ca2025c0070056016a021c00704ba0134021805508da185c8ce903d09aa012c050812e8097104c5d68faf08da036c90d8c0f00950156021804d000e098c02a8225031a10942388ced02690156026800704c6392c2124043809a001c12e805500fe11b430b812f207a010c050c22d0b5628d4062407f800e01340b7805b84c6109202ac007009a035c06d8225078a311427b84dd0c06001c11080d701b6098c2998aeb0095013602a825d04c600946958535000e01345d5830302ba104c1e180df0ef204d4097807f190e016c10f81dd1c4236dc87a80a280b7097464382630a6a001c06f822d0a0606945db823c80ab097413180250a6a001c0268bab0606104c1e180df23721594097822d1b6e321c11e804f8a0605d2026c26304ba013429a8b46809b001c131802b084a42b42b2804d183e1dcc0ee83d3074608b42da9230809b098c003802b046a1092025c0d701b63bca021c2252206307a015c3d51a75001e131825d00560aa400385eb00c2010c18585ad0b4a17ec26b81eb03de449a021c0251eb219ac331831f0a6a14ea003c02b04c6001c02580a1015a010c36c804e8087001c01582ad04c6016c0158007009602b4026826304ba015410f8225009210040c98adb1c4205cc90480b323fe2f4c08a82ab0085015601580070096028402682a9055a098c12e80b108d610b420984a31a560e44595840b045a2cfc0f490ed00a902c687b8bb8815b0e041bf40a1870e0e12025c00700560ab4131804b1b8229ec212404b800e00ac15682630096016e7be8563154e1092025c04d0142001c026802b03fe098c12e83af00b602b469583cb03d207bc209849b181e044c52a8025009605fc112840101e2010c03b840f110a34d405886251c4a229a058c8a505ae224a025c25d04c6009452a8d2b005607fc131829d00960a7c116897511e2032c3128b04815b0e341c58ae080b70dec1bc8ae0800f013400380ad015e016c046cc71031a16d4944405b815a02bc003804d0056098c7c280b1043e07ac0c8818909aa133c16e8ae123fe112c1fd8faf084a322485684610932016c08a90e70646230c28a88c880b72dcc7a88bd900b60324420884b10b6023441440c9981a2a4403b83671a8a35b46b190571aa102c60568f85015e001c026802b05520ab4131825d078e085c11684250b5616d40f48b3f09fa13642be86030946323c205918709ca015602a8272815f0ffc92540ad800e01345ac804d000e02bc0c4821f03220b7413180ac815f01340038263171602b61e3882c800f00ac15680ad06060fec302800703b2))) (q (q (ReplayFast.packedGroup 6 0x2c4725808b020e0854930822d019602d410c8404816b07f41198a3d18aa1d7c31687591fee1c041f983ed2422167451480b5142e35945654233a446116c4e289970caa271a083c0b10bb208642028106843316d425784b11991041e0588e4b0116041c10c85ab147a31543ac875f0d7618b411980f1146a41c453a8381242211d46588922846707e451e8011000e08bc2278419068e316a083c08b0162004411680cb000e392c20c85c10bb61d6435d81f90ebe18b47fb8701147a29d4083838118b648441f6827d0b3a25544af8d6512c108be4b889df12b2067c4c341fd98aa1d5c7b6875f0c5a1d647fb822f03fa08ca0fcc96f12ae26140cf89d2820f29d41f989d106aa2612082c3ef1332255c56189d5235218aa058c1f9095a0e1c2ea8105042a02c42728c3c816304141c3926101161764058828b020d02c61c3810501160b3c18a838724c207e42ea8105011602c462a87590e0215dc065840f07e617ac1a8439190ae210442a88590a42211218ad261020f188c1228107242107e6082838724c2022c31185bb18aa1d643ab8f6d062a1a640fc8999198622d218acb19086229648ef854b131d02c64cc8ac3016104161c38215020a0c542ea84ad09ba17ec1fb4315820a17641c3831518ca498459b808b0c4613549084315842a08b407080d9188a14da082c38705ea01a459b9261042a176408285d5095a0e4481584fd0a29041617a8104820f188c2188d330a7a0c540834105811631543ab8f6d0eb23fdc1c392610c462cdc2ec820d18ca14cc2be921113862e94255857319aa150476c81051e2115de1c392610bb247b229ec6950aba260c14689968a6f14cc26d451597ae47b227ec06103da4892260c56b0ade22a45f38fd712890e1e2ec808b09822cdc00880071e92170420285ad1b82176c3ac85bb11da2d7c1c39211163229642ab92671299130600883c5098113961a785fb16a608b226cc4610889135e1498d0089ab107c1cd44c1947a170404582451591128e433854b10c9126652884551489121e4ad845512ad10c64a88551134510b616483fa833314dc0cc4107820e215a213c561084e07a45aa442781122b3a207c55f095a2ccc26e44058abe101426c40759192272403a8964881b21641da884a88130a0c6734405a24a14ca058c8bb0162213418a899887f705c45e842fd85fa008a1e9c41f000d0d1e5bf8a3d068e022c1e9895f12ee09f471d43d387a625344ab895912c208441e7862e87a7170c76943478116263c4c689831312261c255834686ab255c4dd835513a90f1620a800686cb09ec1b243bd960e23cc38d8876868f15a41a383b50cbd0e9e1db8de4874b149494543958a4a140a1c8c4ad023629921c7c1a9074d0e2e4b089e9253a23121c3c94f1312263c72788b2870b022c5108af2870326444c4898f131a0ef44c1437f84ca24e21bdc559170d0de609f8227030a29c21aac27d16d503de7498e4d01ee35a21a8c90108a611744e5432b953e15fa191c0e11c410c062e98d2c85d31464260415b8aae056a16ecf0b0e3a2af2161cbf70a9a444215cd023072d0ade0ff91508193032470d42b18b7a1d52155c22117ad09ce444888084df09bc2e1891a84df16ec2ee85db1a0e24543ac875b0d610986176860a847b00fc07142358ed6454c60741959922065465441c182aa070210bc0fb242107e63ab8f6d046a1d5c7b6875f0c5a07f422e821703f108de6d28fdb21dd085e32a91df128907e60fc821711de15bc6244235846611744a488f316de251a119c0cf11ba2bd2117c873165107f60678c4903fa283a10bcabf08ba238a0fed1df148107e6466845d141d076e1d788fe83b3243c22e844f1269073e22a8b02838b116c57641c1829a234a0d5ca6d14f906960aa8de4815b02b40d28155127d03d66ad80f51c89069643f80ad120905d68498ebf065636c20b4cb79169e0d1c5b0415d84f61a642fb86cd0d86455a0adc2810e95056622d916882af07c45fa4147810a0b8c374414581ee39720a1c3ff12d904de71c8e5d01e63aea08fd0ad09360dec22140a3814620fa03bc07717323512085cd8d1d7603e471c40eb821603aa08ecd13023a361c1938f2c823b0cb418f8d8882370c0450a41158e421112086cd571d3e0c8474e40a19ab20284754410b84fa0a0456640eb943a09ec51640e79e763cd41938d8e819f2f145e140b5835602d2064c0c9019e2f0206ec937176a114c49640d5a3ce0a341478a68819f0b4c16b8ba081930b5416b8b88818b3d745b440b191a223e2056c14f029a2cf2051c8a102a221fa050c3211d5501fe447845d089e20da009cd851d6203dc72c400f8b6200ec7f6822c800f019c0038013001e0a6462e400f8026001c00785f90bae0854158829904a501362038256801f004c10a800f000e49b4930804d031a016c68b852f04c21092026c00f0026499406b9261158e004c1a682150bae003c003926501ae49843a483bf0b6647fc12b40138026001c4924013801e001c0268013124e1092026c927004a14d4026405b9a3e06140c58c7c809b001c1e58a78801f001c49280070336003a014c53502b5003e02684250052498403f818d1a5614d40c2800f0ac605fc2eb821524ca001c7fd883d14ee15f43369153081620e402d8bd317fe0a1c051829f179e0282051c9811372) (ReplayFast.packedGroup 6 0x22c00384150386058c0b58c550ebe158c517824518aa1d642a685bd03b224f4931899083b319040ec926306c509160e1816302d631543af8563145e231a0b5c1c302c623140b58007082a217c62a8759131e16144fe416b800e158c62a87590b82185c7be86410bbe107c0b5810310ea44ac579416b97ba2bfc5d8845d0b09058e62a87571eda1d640e183610b7a12e452a8245000e0c6c15382b702c6258c2b5816b1ade414c509416ba25231543af862d0ad616241cf85c10eae3db464b8149234602ac3ac8ff71872333c2de82d5057a11640b592630f8e43f20b1cc550eb21c9415b8f1d09520a9c0038245097229543ab8f6d0ebe18b47fb85c10b7a0bbc6b7848112c615ac89491a3184a162424180ab0f8e058c85e42ef8386122c18d84b914aa0d844b182d58b82333c62a875f0c5a1d647fb856b2252468c2c482bd01560e7c36b875c856f2584153c007048a12e452a8c550eb21c942de8285253a330c15b84a91e3a0a9c4ea841f13d50ade62a8759097229542de838b048a12e452a8007083e31543ac82851986274a153c5c10ad606e2122cc550eb21aec4598245118a067c458424591aa232c87488d68437236c22c88fc83870a9c218812902fe070c2f984b9054e09142de85c118aa3e043ac84a90435070e25c812902fe091415b81c322910ade25c8b9e838704a40bf911503850a9e0458011000e1054094817f0ab231543ac872509920b642e090d5095224a468e8af2848b09142188011000e107c122812902fe2e7c2e08f810b3a12a45c2891d070a222a122c011011609142e280070ab204a40bf90d50bb612a43ac872509920b641539149083e24a413f8af2854f107c6834245800e04a40bf85590b82315486a875909521c94264841f05b22a82094c031048a04a44e040d181a208e2094c129054e00c412280910736022c1779210854f091401889190252022c16a921105062302094c0910022085404582d5048a00c42f985490be2153c51c894118aa08b43ac87631146032c33b86d5029a0a9c15b81288737104c5ca42d5812200c44cf824585aa091404888f685ab024421380fb048a0e6c6e185c1199e0b5420a88f48737091421380fb01220e6a215c0891c8d0e6e68d88e881fb03f462a434f85b20fc2122c2451172109c122809101f6265c4c1876f029a212a122c24507361392122c427048a135410a855901f631543ac875f1fee18b4258842b098212a41a78b668963117c2ac84b1083e0b5445b4245848a109a272c4d5084d091612284d58ab2085a260ce61085512c67ff80fb1cc203ec4a28c550baa1d643758a648863145c4e3442781220042207c0cb0ed90456233811482fb12d40be4405831a397a1f7c18d09cd061e0c6818687a316fc5c041b98aa206e21dec5550e710e562a590f8870b1174362437f88a61c2a1aac27b0c790606098900b0269041e4c790f9132102460458007020e00c404882e5062a060462a87590e4a34942548b9f0eae3db43af862d1fee170453a921106fe14e464b834f04ce260a0c0c10701220c5400382e5070d02460188107000e0c6c14e8315082a2e7c62a87610cd21d5c7b6875f0c5a1d647fb87250b820d5448b9211070a12a46928f1d192e468c89485390ad60d3c0c08267209e162456f88e710e21f9c0488716870b245c2e0838507a229321c3c9e9138a1ca44e9435598aa1d6439285bb17f60d541c38d1d16264a6c57a438792924a6c495437f8b820dfa1c0c01f01ae0e8a1bfc9d51d42271a1b1c5c116022bd4479912b10ed0d5648f926315d10d3e2b58362820f022c930803113820c5462a87610e0e1d5c7b6875f0c5a00c41a78b9f13160d544f983b520ea1abc8c18475020e0c045f7435595562f848748be2820f2f845588b0b020e2f521a7c031173e0d3c018898a869f347446043478ade350218ac419000d08ce16c84c8845f03bc336421b838624749318ae68433068412d417d843605f2104c1b503ea45d20fed21900c1041e1499240820b15840f340b5891a1622058c45f06e500c6018803f1cbe08640de80b1066a001a058c0310022085455a803f233608640de82091cbe392c46c80b10a4a17545d68afd24360184143823f1ee902c6018803f00222ad410c81bd24fe397a01fc08b0bb200c405884e70ac206f42d985a7095a16d411685ad016a490c01f84f7084e370493085c11f7e1d8438380b7020a11d42084105995a13041de8cb110da2ae205ac561079208b41bf8427016a096c05b80e3007e32f456740b1806202c4003856105e2308492140b18bb200c48f680470ac202c42da85a7188a02dc00883c9084e096c05ac1f303da0d2a058c5d9006247b494480b10a4a3fb405a8b3702360bb41fc8a85002240ac65c8061012e02245fc40b5a3da0dfc92585d5081e3924645806103e6025c1a540b180624a242ec83350a6500c60588e4b011602d42568107042a498455a85d5045a00c426e85490bf6157c62a87590e0204141198684820b274c4ea8999231e255a018c2cf0162041c10a822d01ae032c05a9261041a466c725808b097204141e68cb90bf617ac61e8fed09fa1984329921900f2486c1b0864902be00c2082c3ef10620412083c0b50162392c0458011000e0e5411680cb01ae0e541a78c550eb21aec38081f91a222bac11740b58bb2)) (q (ReplayFast.packedGroup 6 0xeec4f2419787322d7c53a83390be217b42fa8b411eb6076c22a8989042217244f484a90ad6325c10c877b034e1c943228e5707d2065a0edcb5f14ea112c19c8f5b16820e64042810f0ac617c42fa89850b9208440e889d30ad6076c10c85090a16069c5a28e571f2617340c581eb16b90e665af8a7506720e264b7845512e50ce6042810f0bd61744332821504be061460a805b06a6305a0dfcb1b037e2c7a0e2c339038a2b8a19cc45509c50c265df845517c50bae25485f10bea299c2cd850e83a307bc0fa8f92839b244431441cb84be017c0cd409d949e11545214079941e1154509405183fe0d2a019c5ad0066063494440338bfa0eec1b08561036e0f6c0f880510396134c0e881f303ea0e647cc866b2082198c71886610c9202541d580330dc20272028c3db0776403464285b10b5a16942d7856106120bac19c8e3100a2079c605809680a307c432d80510bd606dc03c8389039a0184343866107ea07ec04a43f58b06292460489e087b716b46a385eb077615840c681e5196e0d2c03c80968087010c32743bb810a063443d8ace86db11c406f83da86cb339494a4341889a1c7a196c0ff06c90c2626e85fb0b710b7e1fa83088577053c22c8496843309c4361878322fa143a0b3c0070c3104e60c68030826f05fc04841218116443a078c54b0116468a061c5b70b52086204dd22701e1013e0038264807b269c1468992800b0a54002902d05be47b2002c00504ba030a002d02d01860b7c132803d056a18042ff80071ff2030460281b106820e64002809b052a013c116409b9dbe379c76d8ee11c4e3b8c090858706da247a002c0c305be09940038341180a00f415a8ff901820c6c0b38137000a381c6e58e5b1ca6161c09088c6800b03cc09c80051c6e38cc04d839d1c29059e0728c8719de22c446488b3042218c201ec0c305be40b41328295045a017c01e81eb000e30141a0837d0a0612fc079858f06823fe472e8dfd1e6e102c0b3812108323ce424888be81873fe46fa809b180a06c478b8f1300660db48168e2b1f2a190c32390450dba1b1c033831b06823c6478a82bb01850b7e20e80668187030c16f850b07750c7e315831f065a357a2efcaa508aa2aba27ac54d0b7a11ec8d78691059e05fc37a8db489c30e9400344bd82fe47b21cfc5bf22c9052617a816e81330a6c030404180821e7c0c9402d8cae26d404c8509005a26e427089b70a9631542b591a30ebe3acc6568a3b0c5a13d40a485891d563a541cf80ab0e5d026601689b901163ac2016c41b135e026445b8459005a3ac465188490b9e105c7b489ab132a03343298e190c422b546e2866f13623aa425e84090bbe0a1c18b45e5882e26aa04cc41b005a40fc30a864b0ca60d840db8caf010a3fb46ee8d5901321c52016c41b135e105c0038995005a032c7e8829b20863a9a016c5e5000e265432e8ca5194638647f68d59005a3aa4181896d1bae194a016c9ab098226b422a89b10f6215b40168c0712a6156c1408769198238440a490e28cbb148c32b4653932a194c4db4657936626dc2b7857d1d65192e4d7864b136d194e106895304023a6a326c0071329192e4d483c3076a3aba1ddc31d077518f60a688488c5f07b40f0462b9d7a0c9c6ae462584d208322f4d02306b1177e45b896b151626522d5c9b7132a19e44d945a78c263df22ccc82908ba2132263c5bd0b7e273a21fc43f098e27e22c0c55f1ef506f6638818d0b6a06f22bfc21d1f6915de07d8a3a8ae7166492a422f9fa201140c4822f0ca115060f981ed03c514f62c08ec91d9e160c751453790b2210410088468a2b063455a44f78106391a273d1fd00461e5480681f8845f12bc2eb91fd045e008a157c299055d139623c8fc31a2113562f584651d49130663d8fc11a210bbe2eb82ee83f308740fc44bb8ba2184c2f443478a260d1a246d183091a44c2258c5db0ebe18b411b44838956310a240c2fb05150916122865288a32c642ab854b12c10bfe17582ff23f910c62c7852d0d6e0834213432381b20c8a213c57d0d4a3c421cdc8c904fe264a1c5c5bd14150e1e5f6845517950e165e4845517d50d8e4f6845513ad0cee19d89cd089e276219dc44d229506ce33981b30cbd0bce4cc845513390926203824885df087491e42e985c6305a16ac55305d10af62328450856f15bc68540c5818a2fb450c8b7a810f021c41c4107a31a041a153cccd179d094e2f5872683f30f8468141d98b62375a0e1c1f303e2094a0dfc45b16490206239808105e505ae0138010813342ac04c410796461134592402781160c540038415004e02440bf8c550eb21c9478e8386804f058c083808508e6001c18d829d023232bc09880db190e05ac2fc81d900be070c013416b9f5a375a083c4b902c6001c0df8617078229547d2847520d6058c2398107052625ec0b58978837f001c20a8c550eb21aec0df8af9155a11543a041bf8972295462a87590d760d84003831b053a07e43ac82a7056e12ec0df898e856f115422782d513d10a9e3ab8f6d0ebe18b44b087a70f4a2cea0edc56b192e28340ed877a82d715ac62a9123050e05aa013ceb11b0a004c72c8df90272009a122d0690cc107662b1847315c208946d541c3866a0cec655416b8eb21c9469282cf0ebe18b47fb904f0b12162c1a283af03fe1cd41c941638022) (ReplayFast.packedGroup 6 0x410c1c289b50ad634041b1c27b13010c26184895302b600b41ba866512d617240038995208626c472b81a7157626d2184c3750cca25ac00389950502080435689b482bb0dd422d8457135610844d7415b800e26541ba815b0cca26dc4b58363136605744a98309037f0a040df415d86ea00b40ad866512d626dc20b89ab000e26541c283bb0ac226a422d855502ba26020adc375005a105c0038995070a06344a98387071214242688523136e0c241068ce323c601e492d815a871306240168191070e31f40038995031a254c1408375082e26ac1c28b571352116c2ae85f70daa0c249564387831a254c1ba841704be106c03c89b7000e26541c29043198d0e161ba85bf0bc900b61c2896b005a19941ba438586ea17940038995116e0e144d7815108b216fc35c8007132a0a3c11888b7070a26bc0a8828306ea26dc2d5855306c626c21c2c41b06e900b601683851dba26c21c2c18d146500b645b8375070a00b42f24385800e18f44ca402d800e265445b886f0d9a0dd48ac896b04be00b21bac9b906ea26a40038995136a153c1c288b705062d8a1c2c375135226d42a789b90116001c008838502fe0cec3ac87251e3a26c409c8309234626da1c2c375136a26e404580311362170466782cf1b7615b21bac00713720dd45c18953136e0c241c34375932a0e2445b8283070a26bc4dc813906ea26c21c4c9b90712158c1dd89b102d603ec19d875f136e28bc4da438992a626e4184808b136e0e1e2ab91a313690e162458849137226544d78c3713010df62a6875286eb001c4dc84b91a5626dc2a99211082626ac22e88b71302265462a87630daa0eac18490a486c712b4291836325064a24519855f136e254c4d4841b082e26bc4d58849076a36bc326436392d617244db8363000e06344ca830912a60a3c90e43638ad626d219dc0fb18a901362e8821504be467c3328a7f01b60efc0cd804d0ee904ce38086cb02650ce614981c486430bec2378f6715ad042e03b824102150c362098618847b158c6d5823d03cd0c264db8df113290be62be84310d4a06dc76c8da31dde41fc3448cd681930c0c06486a51e89076e14281da85eb148c94542f384be174410a806903362acc53742eb9ace1c943a387231eda154c2b7911b049644c48398fe70b150b9e2b7851123090ac67628ec10642358a138c4a9056109be07d816a843300c40c684a2840f17d42f8826e840b001c8f641e5895e13720edc45f0aba189a04ec56b08e6158c04e41c58352071467441cf8a9615ac84641cd83520baa0d8c5b3099e100a099c3cf026505162e186c909dd048e2358c7e820b36340a28eba81270a342bb403980ea00e40cd822e80eb18d4018841d175204144ff8a011392259417b89fb082a275c03a8a6319321bd44c9827d073d01d631a8031083a01d426f8603082a275c26d85b31402041420c927b13da03fc5d780311392116c2df896511920a1467d837d0cfa032c091885a80eb107431a803113fe280417b89fb0ad212ac082896513920b3c17c82f505ce275c2df8075012623245008207068a303c34e89ec81270f7401889ff19d6119c622927b244e03fc4be8a25132501d64e4845b059e27fc50085690956278c0e68a63079e024c0398075193203fc39b870307e2032c0964105883a18d401890352512158416782f905ea0b9c25689fb020a06c42029178839b2ea44ff8a011392298c2b4830d0a7d06c60398ba9034e27fc50089c913ae081422d873b0dee0dcc1ba834514c60ed460789ec820b158494484ad006227ec81a8ba9020a07940ff81a713fe28044e482050ad23fdc3a3858d076a32cc4f64039852a017c0d8803906f906ce2b7856b13ed065e5ee847917d1034e36f861f01a5041e2de85530d2502762548085192a0ebc0d9407980f2065c2f885f516820274179810704020a340d4856b0432166c81c41bf8b960a3c2b79038832f29d40e7819706762d7c12e82151fa217bc3b54197839a009c0cb81db037e24ca0edc1db039d065e0e68027039e065c0edcf49000d065e0cb856b0611073e0e681cf013a2d049338b44839f0e240e680fb00f217c404e8b41168a170c2ed87590ebe1d5c7fb862d1eda148424689e8837f01e40df8293039a18343bd81970d76067a0e6c92706c507162b585f10bea09c428786c30b2e1e0c64b419797c211545de410793d211544e9409d931211544c2407980f2121c04e825d04160aba04ec10700f217d40cb80270bbe17241c2809d0526071407f908b0d861e0c64b8386838b2d7c53a842f090d065e5af8a75090e0eec08385f5067224cc04585c10bb61d6435d8197037f073c5774197a11603fc21740b58be215ac05a8a60820f041c243410984c6149c003410794ea01e426a833a80f3065c03c81db020e04243ab8f6d037e2e6c0e2882f0b820a3464b8ad8821331545cd4107832e01e42b18b5f0212065c03c81cd07d2041a0e6c19700f20f6c0e683e98bd6158c13c8b5e87b7065c03c85f516be076c1d5cc55051a1d643b186bb0daa10bc15081ff01fe13a47c943998ac609e219ccbc108aa2f920edcb5f01162e6c2b18109821217ac13c409d95ee11545844079832e076c03c9221051a0ce44318577013a15ac24c4339846200420edca4708aa294a0cbc48706762d7c53a83bb032e076c22a89ce83b7)))) (q (q (q (ReplayFast.packedGroup 6 0x52628c8272810f03f407888530292076c07e8149010e211c00a80f110a606c44228857204e02741468841039a06ea0a4c0f110a6215c254801501fa154c0d8885b0a2e409c2e0809d024206e4420401581fa212c00a8857041e21440e1842102de03c442985530b7a189c388884d220a0522107c16f01e2214c07e884b08ae005420b884d083a083a0e1c1c3002b03c442980fd0aa606c40b785bd10b6145c62a87590eb61c941c58699249a2144225845b109e213406f83d7002a0f4c56291ec8387116c210884c836303f40e18927036108668038840836303f410c885101e2214c2a9882902de06c44268cc30d9a211c6688844838703c44298553036216640b781c310b50866078885301fa06c42cc884d02de073c42d8423041f0b5401641db8a3205220e7c0f110a6154c0b781c38a2e48420d8c82902de03c44298415005a06c428d85c101fa154c780841310a106c642d8415000e211c41480f110a603f42a9802d0b7a10dc2108850833b154c07e416f82de067420a884c833b06c40e1819d10b5070e078826f10a506c60788853033a216c2e0820f0362210413e88448363067442d856301e2214c07e8bf110ad067620e816e81e30674078816f800e070a0a4c423005903c60a4841303622134078884b08b603f40b7885b0b7e04e40ce8537005a022c64641b1800e067620c814881e3215c0b7885b011605240ce80fd204e48440788f710b3207fc14383bb250a14da0cec21910b505be20d8149829206740d88529039e20a40b780fd10a200b42918509109a16fc03c82a5076e0adc42a416f850605ba0e7c0fd10a205240d88529005a0edc2918855033a142403c88571b4a15a4255874f0cbe1c1c1a2849308ea478423c884e8363215c0e7821f0776210407e81b10abe067442685bf00f20524422827d0d221bd41c89081059e076a10fc0fd043e0a962a58856843f20a407e819d109a16fc0a48851043e211c21b8273883a00b210fce430291073e42880fd033a21342df8149109610342aa81cf105244647218846839f03f44258555033a213403c8149083a00b416981cf0ac2215c420884503b7409c1e841cf909606744268149083a00b44288c670b42213c23381cf08ea18ec2218c890b6a466c62241cf90a2067442680fd109600b42d0884f08ce0f0c2068ad10d0e16fc0a483bd193e070e6e48846836315542ab884b077621020cec417029105be493884682bb3efc62a85c501f6210a0a4c85b189a1d640ae885110b616ec0188139029206744144149806a11c406f816f0292019c10f81b105f60f0c139804f0d0e3fea0cec8411c9e215a0aec85b10a201e40ae884b01fa10342aa85c111ca3ff468a8fb1109e215423a85eb095a0f7409c920b060223b20aec55f10b6214407e819d005a3d241788855011605720cec51d076e073c42b415d8b821df423c884f08ca12c442b414b863e0ac207ec0fd134a00fc0ae897a81fb03f44938a00807f03f4500892701fa280420b80fd1402097c7e889a501fa28042e8825f042a00fc4f5841d136e3fb442c819b02aa052c117822682973fb40cd857b014103f62ec814b03b6269407e897b004e27cc62687571eda070c4f083dd0339070e01f89eb24820a4c4c8419d8062063462687590d76258c233819d132103f60ed89a5000e10544ea85d9042a09742eb926124ca03ec1a680cb01ae03f44f085eb07ba1dac56391bf02e214b42be915313fa070c77a41db807e24344f541c78abe1aaa0cac2c705bd064618d843e82b7116c1a740ff850203fa0a9c4b5120d047e235811e81ff155c0e3403f90b203fc20d803e829700fc42c40ff81fe106c50040ff81fe06444ea8859062a26940ad897b1c5a122c3e087bf01f6428c4c8827b0ede32d40498153029612120c8c0ff062a269442c815b24da25ea07fc0ff12f60c544d2815d82b6216207fc15d12c6104c4ea846d062a269412f8a0106761d6435d8ff7032217c422789e113fa26441408cb5051a06a47028475243e03fc2cf8446832303ec18a89a512c60a04228921082bb097c500813904be280407d841313aa27cc0ae8d1b138d05764f9825f140203ec2e08c4d0eb21c947fb89fd03321d4a043c423000d00fe50088c7007e27540668c4d0eb21c940ae89f302c603ec4fe81991e3a21bc0bf9261134900fe500803f13e6058c19d87590e4a03ec2e088c713fa066478e817f24c2104c4d28a9313d500fe5008c4d0272258c01f8189032216ec46387590eb6076c4e3855f05f60c8404383531ec6227a0aec8c708ba04e40458b7708a20c4a0adc15b02aa05744f5415b82ba27ac0ad89d51322065413d842908f227820cac28f0b9233cc2fa8ca682bb0a74118841b002228020adc28f0b9216fc1f387c10f7e27ac03c8155194e11d423c89e107ba056c0ae88c7019a1024141915924e6379436686d306d619dc38382bd138d05762338c9d065a26420adc28f0b92329c23f847d0e121c0436a8719054a3e1c8758496805b0dd420d8375005a105c424815b000e265482189b1136e154c1c289af00f205541b1874c805b08541ba825f02ba00b401d819b02fe056c4d889b70ba206544d9919f01b6035c27c80cb14ae26ac4248007132a106c1ee89af135a0554260415d936e0dd43328309135205740ad89b10aa625ac2e48007132a) (ReplayFast.packedGroup 6 0x59c0b4842f0bd6074408785631bae15040d6844106a6016c2f088d902e21a5a0d6c07100d637ec70086090c0e070c2b581ad0ff9070e036806f0fda47dc3fd41ad851a1fba0d1c7f518ea1faa0c7c417139905a60428167831e05a420e8166831f01b4038806f0fee207440f8c610e7a1b0c63a898882d305a41d8845700da01c4035806f031e1ff441387ef0a9e31d41b886f70d81063e036807100d601bc3b386f320ee02840bbc7ed18ea1fea0b4c06d00e201bc3f8880f1016318439e86c318ea1fa20b3c8030ffe201c05089b6826b160c07e412186b60d641f184d882271f142e491f681e3403464240ef924e1f0a056cd0518c10286038806b00de1d9c62c8c60813f007c1bc8400812f08540ed8249200501ee7af9061236100d613d8984805f00bc1e2807a805f01ec2ad85d9005e00d407d833b0eb21c9423880df23da05fc26482cf212900d6017807b036e17641328034805f00bc45a802f0ab622fc1aa88b280f701e42ad81b7097205ac07d85d7012e4984932834d150e05fc94080cb03260a1c0b9807b211e09f462a910f0eb2167438083ed1eea2bc204bc16b0dfa01ee07d80790097156c908402f8232058c2ad802f050a03ec0bf9211023211649308505133a0cec3b186d51e7e03f2017c11902c603ec142855b2292116462a87590e4a3c744f44025802e09940128037002e104c0254025805e009420a84131bba00dc0db83c31d5e3aac58781431d5100be00b8415006e104c132804b1c3200946ee8eab012e3ab4160802f036e0f0c757809f06ce01ec3219045062229fc8314097802e10541ad826518ee1de41624025802e09942098037082a005c60d8c2100960284012403788e200dc8894063841603c201bc0df082a001c00b841508e2105c1328c87026a00dc69e80148097028c0b1889a802f1054031804b002e105c10a85d707aa02b404b842c815b0db4031804b002e105c10a8007012e3fec2528413015a05fc059853102423ac2056c00707aa175c10a80170096018c20b8097085a104c7fd83fb02e2454c252817f007608941ec8c77016614c4090814b1d8e26c45a4910f02d1025e0598531007614ea031c04b0316085403185d7015a2e44089816701de096c2b1846f05de36dc04b411380c6085471040ad87aa08540318cbb0bae012c00b8307022602b420141218146226c59c812082270f5410a80631976012c2eb80ad00c6085423184711c42044c0fc416787aa175c00b804b00c6085465d8ffb015a105c27982950452090c69580af80ee0052056c171008a08945384097882e0c32031c04b07aa17f401d819b00c6089411f8f590805018e02583d50bfa005c031801f0076066c2f585ad0bf6175c28381ef03ea08940f1841308060e0c24480651511018e20985eb0bae302c2448c6d151200ec032404b882a08541168017082e08542eb83d5009617ec2b18ffb00c605dc04b852b096e0b2420983c30159025e02582150bf60c8a031c04b0ac617ec00b821507aa018c65d915f08260f0c04b80ad9fda0ca40164097802e105c29a4063802e012c20b8563016614ac11880df000e3fb409482f88097085409f85d707aa025c031804b02ee182a025c04b0bae085412d809700c60f541fe86050c1605e40f6927880c7085404b8ffb0096018c1ff8413002e105c2eb84b315120ff423a83c923a6096c1438db703f60db405680b30a623b3c7498ec11d2e0ac46e78ec4812f018c00b84170051012e1ff8017082e012c1b680970bd617f40578d91085502be2d68063033614ec12192350165025e1b68413082e10ac0b38b9080cb066c7fa80608097105c3964017842a31c410a801706863fea00bc5ad031e105491984150b5a063c00b806100ca025c00ec6610086012a00bc0330bd615840c692188007005c057801d000607e42eb83e1201a08743ba822c815f03bc00181f90bae0f8420881a30832007420a81ad083a40342b1843d09d5007600180af002e007400f81d909cd02be001801f002e007405741a380064992057c4cf09cd02b631980a3815a028a001c0af0bae0f84077841900060cd403a8331043a070c12d801f0346485c2bf41c3a4c207b40fd81c2800702bc20a8419083a0cc419b822501de0cd416780cb0072083c7938d851cb23ac40018f22841f01e407d82c31326275c308827f119102be00b801d0432050c057820f044a1caa10cc01f043203645934219802e03bc00f8cf1003e00743058faf04be005c03280b921ee1cc41858219006613f210cc581093a31b2107c2ff099e1e520edd1ff18d50766265807482b70ddc2ce815a839f134c66541cd99c23e320e1c0fd0a0a14f20e0c27b19b506ee0dd882b10ba054443041bb8382208c46741b98b7a1d920d8c529080905be33080330419057622d8c8c82131564392845b05b2103c39f40f1830a079a043c18d0cc900560788853036203f400a808702ba216c0dd816f04c61854084822710ae21540ec821882df06c40ae885b037619944218087037203f400a80f110a6154c0b785bd108e215c25484f50bee2104361907d108906ee04381b901e2214c0b7817f235e215a0aec087039e03f2043c1b9010e21440d8801508e603c442980fd0aa601e422680df109e2a54116822907ae2b1420b86e510b61d7c0ae41b981fa03c4429851710b6)) (q (ReplayFast.packedGroup 6 0x7242a88826810f000409c86bb0fde023c04387c4811f01b4037827d04ee08443f0408780da01bc61440718eb23fdc038806f18c21ef2005c00100e201bc883833a80130cec6198c38800303bc3d7800100161f0c004841b0f9d0026000800b001201b40378c310cea41dc63a87c880170024005814d0f09002e00482830f8601b4035800b186204943dc845d017d002e33e86d300161ea48ac80088017002414180010f86002c077806d00d601bc2e880fd040203fc10684330da20a84143825f042a3a1460c82548013002c3c74001810e00243e1808f0002063c40a80ef0fee0a0c036807100d60f3c1bf814d0f1902fe21087b48163053400a4001811e0024036807100de02c439e873b0d861bfc05f800101a2114c61380d3050631a485f854b1049034e3e180ef082e1fca068c00901de01b403781a28003002404787c30c2602c439d86ff017e1bdc39e867f0dea002c07880ef01a21fd440d80010b022022068c009011e1f0c058873b0dfe02fc36d80ef00da01c42298c270876165421087f310260a0c2a5869281631f0c004806d00e201bc05880bf18c2206c2108c27102502fe03680711032309c2098810816301c40378fbb016202fc630890a817f002407787fb103220841418453020e209a058c7130d8603bc036806f02ee1f0c038806f0a8e02c2047c00b00e201bc047870f0dea1e8463087a2811f1f0c004800b0f3601b40388c27082e1e62043c009001603bc0368071011e1e5c3cd8439017e1c3c3c886f50f86002c043879d18721e82047c00901de01b4038808f05061fd421c870f0dea1fec3e180ef00e201bc61c85470ff202c617a87ba811f116400480ef00da01c4035808f0fea10e4389867f024a053c3c5408f88b200243e1806d00e201bc61881510cea19f47dd86d30872023c0438817217e2062047c08f054500362de911680130024413800901de0034056c06d00de1fbc63a87fc801b0024038806f0d7e1bd461c85470f761f0c17a88248013002c038806f001200343d080ad01610036036807100de11640068c310cf619d437a907718c2028663a87ec801b03bc3e1807100de1f943fd827f0eee42fc14981ad010e1fe2004c07100de0024630873d0e761bd433f86c30dee00340588001014102c600580ef00da01bc3c98c750f2d003600687c3001603c407787f10b4e1fda006c07100de318439e86c30f86002c078806d18ea26242d387e8801303bc3e1800b01e201b403787a10fda1fec40e8c750d7e1bbc21188070012169c405400980e201ac22f91dc8003152c0068009000201b4038806b00de0a0c22f80b1073e311c85f8127024a0ecc0a680d305c10286077800b0f2e117c2a787c301e201c4035806f18c2028439d87f70dee184c2308c4706e640f41d9880080171f0c077841b001502fe147806d00e210e43869240811f0a3c3ed400b811e097c047800b00da01c40358df703863a1a047c00b022e01c4037829b017e023c3e487d7051e3bdc3f7820103d23c12047c117001602fc14d806d00e201ac0378c75051a1afc3618e8b1bf633fc2198783025638d475b808f189e059c089408f80da01bc63a86c10dfe01c423a808f0fba10e48f087da811f11d4036806f18ea1b0437f86bf08661af435a828d023201c42e4808f0f9e10e48f087cc811f0844047800100d601bc07f816900f2123c1f380d082d333a441340bf80da01c43e587e50fee1f6413e829321161b0436186ff0f0610e47e387f508ea4782005c11700da02fc23a800b02d21f2c3f287d904fa422c8508c4e82d3002c05f8475022e01b4035806f02261eb463a91f70d7e1724219816781fe1f82089c06d00de044c3e4400b801602fc82885d1190a01b4035919f01ae097c10a86651ba2408c7c58bfe801702fc828806d00de002c0b3825f1cf1059e3f2806d00de0a6c3ec82931cf5002e05f90510f5a11d4036806f23ee0a342e385c91cf60a6c0fb8e791cea09040058e40817f045c0b3806f02d205c474c80bf0fca05543c440bf80de05c40b480bf00d637bc09581b5233e0a6c3ec82931df106d608b817100de05a474c81b5051a078a0dac7cf0f9605543c34171822e01b403781710f9e1f2c3e48c750d761b34669878682e305c4038806b00de06d43f287ef01fe1a847b686db12121fb20dac11702ce05c4036806f04fa09d435d86cd0d7e1bd421986c303b206d40ed41e380da01bc13e82750d7e10cc03580ff01f9076e035806f104e03fc3fd41d980e201bc24782a30ffa31843fd41b580e201bc2a885450b2617da0b8c169017e06d40b881ad038704ac8cf4171836a05c40d641b5851e42e20d6c7d9051a1f5a0b8c06b00de097c6f54169817e045c84885750882173c78641358ade03f205fc117017e06d40108cde817f02fc037806d1d062eec08b925d041a39f409a8e76817f01b40378e7f022e02fa0b3c06d00d601bc3fb89890f9e31d435f843301fe207a05fc567177601b403780bf1cfa059c2488e6a82cf01b4038806f0fee26243e7881d18ea15446828542822f01c408b806b02d201bc6f6816703ea38020b3c16900e201ac08b806f1bda07cc6fd81c302e1045e0b38169035a2eec08b801f017232bc1ab41ad82ce07d40f98575038605a4036806b1bb206b46ed41c382ce12220d6c6091ba505c63048dfe82cf) (ReplayFast.packedGroup 6 0xe342c08f7d0092082469580c714060194029850080cb07ec34a811c80ab175401d8029008200ac02690ad0a92001c31282250196011c12f800b042a01542dc83f7079a42a43b580650a6a00c42b08209002a1adc5c980eb02fa04346ea86fb125a05345964065809a00ec020802904be089401590ad140601560038625096a12cc25685650a6a055c6ea808903bd01360148041044a011c12f800b0652001c29a872d0062158435b820d05b90106023803b005600a40058215000e019402090ad0652237c0de84ad041a0b7429b91ff051101060328029009a097c0348535001600ac023804d00ca01a430185ff0a9200a412f817f0076001c19481530c4a01040a58c1f1a5601b491a85b3094a11a41e38269023e0154311910f03064842036c243015d01a625684d114050196005802904be00ac0268047007601942998329093631b456340658052097c05f85d7009a011c01d82150a6201940b6817323fe028412d40658052013401580470016097c2988329093e01940c98b51151a052c003803b215a18942a48413017e175c10a8055046a0fec203862300ee01fa02ac0550029019601d8029009a00ac023800b04be14c419490ad0a92104c05f85d7042a001c0c2856303a607742be85e9046a307c064829f040e370c9084055800e1adc6958e2901f235ea029c24320f10136014825f0409011e014825f000e143201dc00f0056002c54086630936193c335868d0752014c2d285af18da10447ec80650c7228c4090864906c20b32015c02904be002c003803b0b5e17f4212802b002e100c1128fed008e193a01dc02904be002c10a8007084a00ac00b8ffb007608b47f68047029605d41e18049851614d2023c0a3006203fa01dc007084a00ac01d8225212e0f0c1948175099a03fa014c00b00521d140cd8049079642b413483c7001600a43a284a1033608542c08c3f0842011a024c00b00521d141e5800b00521d140cd90ad04d20f1c00580290e8a12840cd90b1009a011e29a8d2b003100a601d8ab480333c7c7468f228017006410a80690016175401484ad008e090412190311eb2134c65c82c900922f5c1fc8b3307763754104817c809300a400585d5003201a4023824321a240c2023c4ad0baa08540cd8cb91fa2085416483f915062cca014c00b0baa01a400c82150052012402a819b0456011c05b857b07f213e202ac05500510126024805584be14d2024c0490baa01a410a819b0592073c278809f22ea008a014c00b00320854034815300da175401482c9012a090c91a866f00aa03c400b8cca80ab16cc10a8054812b19bc114406d882e0bca005c215012a08b410a800b0a5e01a40c8853b0032025c1238ccb01660614036842c816701242978069032214ec07740979fa20256005852f00d2064429d8019042a025c1278094812f002c2978069032214ec00c8215012e09041268a790796104c2bd4097842a096400c800b0a5e01a40c8853b042a091c04ac2c90cdd002e0348095003202cc04b82430016090410a800723fe133c018857d0d4a00f40734097800e14541068069012a066c00c80b3017e3c0c35b8031099e175c04b40b384be12ec53c8ad3016e467a04ac53309a6199202ad10104590066068825f003214cc00c805501a2097c10a80070baa02cc8f680c3252e06842798047042a14d43b8809501762d2a061c25f0baa08fc29a84ad03f6141a059c007041a02cc06880550032036406b82151876011c2ea850904be01a40038101059215ec65c803101d637548ba80c30ace0a1c35b80fd134e297c1874101842a16bc1228107252d036602385d504be01a4003810101b225b492580e3006212b405d86b702dd036602385d5042a03641fc810704b6091427c41078baa08540d081f109e6486c8f485b88203001c10640ff8146034e0dd802f1135006602a8069042a00642ea80d30a760b24116804707fe0c12078c2c9000e4a2c8f6860b0af5034e00c805501a2097c00380d3251647b40a1825f000e47b4023928b02a6175410a8c3b070217bc5378303243648d403081010479034e07d80190baa0154068825f00d2001c0598d2b041a1adc73884ad0cc2157c155401980aa085454d805501a2097c0348215003202fc29d822d04be175c2128215008e147c208849d0af616048f240b3a19a01562eb80d104be01a410a80d300aa02cc26780ff047e03c430e80b281ff02cc2678f590ca103c600585b88167034c068825f044a02ca077c1950ee902ce059805500d202ba069c04901a2097c034821501a603bc0148a6e81df034c06880170092097c0c9853502a5034e26784d31405034610a8c6b042a07dc2eb8256817f03ec50f40a1850e028203fc07f242102b61ef84ad032502860858014812b158401981fc811f023c0a7814d165d023e43c81511129021e4de82d9139501be8d3895880db04fc7b3406b80020baa005c5a50b5a14ec5ba808b09fe1a9404a40098aa218da000c00b000201ac14e801100120004035829d002201b4037833b0eb21aec050400b800201ac14e80110016208419d87590d46076c09c87d080170004035829d0022002c000806b053a004419d87590d7602b2038c54b0d3101ae000806b1f7e1704000406b8f5e1d647fb807112161fbc0008759010e1a8c035806f027249840bf87d504fa))) (q (q (ReplayFast.packedGroup 6 0x18b43ac826f042a021c4cc8109132d021e13780fd008e0c6c043895518923d8414b8f3f074202a41dc813b0df21ecc01540878212255c56182968097021c044804b116a012c4578163007e22ca025c16306761d640258095028211744c2803f86761d8c36a828d052e00fa04ac163012a11744ab409586761d6403984b90b76023e52a869880970cec3ac899908ba012c50485851455012e07d80730095021e0b180fb00e612e40178a231312034c3b7407f8832011a03bc44f042d01ce0b58073142e00c4565407380e220c4311816b06761d6410a80fb0b821c0439285f500e608b418c80cb01ae31cc1f68009079a17ac27d407382fe3c745144071882a011a037c5590465010e09c895e803b00742fd820b03ce3fe400e85fb041607842fc86610336010c15a81f50af1007600e85fd0bd63fe40c0401d8336007403085eb06b617f404291b2803b0aa400e406d8c322e42031c5bd08ed01360c28058808302140038563009a043c031802280330064016403b88ca0022019c55306f5003e0028ea6801300244cd803b000d002600789db0076002401982f512b20a04047403b883a0022019c06d12e2010414e89dd01fa41cc2b7877f0c5a00cc01d81bf12b100ce0048033077610140d889bd0a123504016406d801201ae20e800a8083276c007c9df0066002403585d1042a003c332818b0396295c12f8041233e032c4e589bd02fe20ea007c00f12e200cc00484b9053a174452b8665233e097c06d81cb00da083401d8775077e106c7378079050e07341408958808311cc2b180850082016a035c971001f003c2de80fd12b2261c4ef82110671003e07e800f0aa60a3c2e485bd13be15ac680827b130d003e0048417089601ac004828f04620a7403c8613137a108c14d800f1f2d01ae004806b08b6105c4e5406b8f6e03f42ac8361006606dc2e48037010e01bc03589870b7a09ec34c869308f61acc83b807a80df00240a480fc80db156c2a98a4a80af144c0164011819612f2004c9e300ae04e44ed806d13be278c004801106761d64392808b1e3a05fc6928033008e0b94043406d93c61704004805700220cec3ac8ff70e4a022c019837d13bd015e4f180fd0012022c01d86a713bd0146148823a8013002402889e3004e00c419d87590e4a03ec02b405193c60024013833b0eb21c9407d805100af49840bf8f1d17b901464f18009004e12e401989dd00ae49942f7805080af278c004803313be009c19d87590e4a03ec78e809d026d01462ea834d24c22a1c1df82871ee900264ed898700ae278c0458c550eb23fdc35d805114962f740d4819f000e0024554806f17b5015e4f1808b00ae277c4f1808b18aa1d5c7b6875f0c5a01444ec8959016a01b2037c25d0051015e30b839513bd014609c89e2806702ac20e807f13c6105c003800b005a00cc45e89db1336272c1a88971002a053416b80cd2036456201dc06f13c100ce04a818d0ac200cc0c38057057e0fbc59b803b0016001c070811b04c20fe41bc835d22f2013c04c85e302f100ce07e8095031a01fc03b807300660e9431a85090a5203745da89fb0d4a2f7c2df80710a96120c3a381a700a2162a019c095031a01cc0e38227001600cc17a804e8067025403980330ac2025c0918079000e002c0168077133625c44ec8505051e0e9a04bc007001614cc5134073812a025c050802d0016001c057809f00e6272a057c5090a264a2c4ee40738b7e01dc34c877b012a02ac17a8073171a2a5c8398b1c80e716fc1d982d302ba3eac0ff8073159d02ae03f89e2814301fc20e89e2813f152c2aa8b8e812b01fc4f1841d0129025e48a8b7d08be248204ac077011f001c00580fd12e2266c03786ad13bd01fe047807f00ee03f44ac85571a29023e10d83510113107c023407f811e022404a855306761d8c36a8b0100fe24d437388988113023c03b821701120d4420f800a812b023c0058089027201dc04a8217083e060a04ac13912622bec047833b0ec61b540098b310dce225a047c139011d022609c8089011f058c4ed4089827216ec19d87590ec61b540448afb12620cac5e6926319a2004c598408981120a7419d87630daa025c047920f012a262204bc8eb125e30dc41b409586761d8c36a8cd1130d022607d85c100ee01fc10b88fb24c205fc153407f8aa6004c59a4077917a09fc4c3406d811609f43714013a4ca0d34009800b082a038a009d261031a249c0c2825d24ca0d3410a80b7052a066c161889d01f61e547d991d309e6004a034c415001501960b08ac1180501560428563078218fc074405384f64022026c4670ac602141a982e3072d003e007861a8093080491f4047800e002c008404185920ae2018c56f0a16129c2a98231067605143be82e7211e15dc3af907f0de218b483d84ed23060e74055803080770bb40f240398aaa30ba000c001201d00c60008cd88057000437640298a4a00e2005c02d001600a412f802b0076011c0208225009a42b42508049017e014c29980070c4a127c24d82150afa00c481e8055025231543af862d0bae17a48f0901103aa0a7c07e89f7068e271202ac57d0a66104c06440318aca00c435b842680a7152400383af0b023df42188c550ebe18b407e81b30b110126003803b00520104015804d215a1894250849b044a011c12f800b00aa) (ReplayFast.packedGroup 6 0x10542998b16800301c4001848b000201e400880171182262c4e785c11f7e1d6400d801304f609f44cf895d007e00248da80408027000c24580790025006e00089c1000617047df87610e0e1d7c31680fd173e00e41da907506aa09f48c188e508ea267c4ae89ef001202440c285d30c760f740c581150822094c64340178006122c03c81390042253c00b8021189a1d7c31680110036011c2f980270abe11cc7a482f1131a022c07e8237131d009e0018c4d0ebe18b4023898301fa0ed48c182f713190086008801b027200842f9827d004e255407e8c4d0ebe18b40238003076a460c17b8042804f31343af862d0272011c2af84731e920bc44af808b01fa08dc4b040218b8204e4001848b00f2022c22885dc803704e4001848b00f223b44578017802e3452008c00102320044476827f0272262a008c003091601e40008011131604e468a894f002f155c07e401181fa000c24580790022004e0cc8d148023000c008848b00f234542aa80131e92011a008c003091601e4000801113de010c2e08b428023000c2e1851100223c02009c001138204e451e4011833204e42284003808e000407e807f13ca04e44ad8557082a01e468a827d131100060b58001002e009a000c16b000600049118027000603ec25c8b9f06761d6439280130002006c01084c302fe04a42ec80110e02085419991ed0702032c1f68d11079a00242f584fb15d200c457240218022000c25489c48003004c19d87571eda1d647fb875b000612e42dd8b9f0036170400889c50002189c13d8b21192e099c29c400181f60cec3ac87251a4a0b4416d8f1d0b821d5c7b68ff70006168c0b2821300022c8464b826b0a71000619d87630daa1d5c7b680fb1aa6483c85280930caa0eb4053813d101a0002008c33b0eb21c0439280fb0bb2056c008806e8037000c009833b0eb21c9407d802f24c205fc03792650196009c0c2834d042a03ec25c8b9f06761d64392817f098612943808ba700622e8c2ea87711a220022009c013000626ea009c0130006006c10a8027066600cc19d87590e4a03ec010801d24c205fc0c284c3094a1e52010c0351331006e10a8013004e0ccc001803306761d647fb87250eb603ec2dd8dbf0d32002467589d31a4a3c741b4817f185a413c0d380cf02fa094a009c00300660cec3ac872501f616ec094817f1e3a004c68386988027000c09480fb06761d64392817f1e3a17d4025400382d6000c0238415004e03ec02c801b15aa499419d87590e4a3fdc10a82e300aa1d6c2b1801307821d0c00480511189004e013816b01f60cec3ac87251fee0854023841500060b8c02a805900362b5493285bb00f2004a00dc2e308e6021460b829523660b2c00d8021042a066c3ca4059882a08542b1822d15aa021472340558a9a12a478e817f045a36d456a400382d6011c20a8215004e0cec3ac8ff70e021c9407d85630972000c2a684a91a4a3c74167817f1b6a08b402c80cb1c8e020c01180bd016e017c949800900aa069c0f881f31fc64a5c68880ce80ab085411680b70ac60d2c31781eb00c2015202fc215045a02dc2b184b9068a30b40d3834b0c5e07ac90b8055a52e2a3a028c4530b82014489589d280a321f403188aa80071764013816b01f60cec3ac8725008e015420a87630daa158c2dd8051000619046e180130be22314661805e8027370c3b186d50eb61d6425c8627037232fc44e89490dce2c4a001c04700a20f042358027082a17640b580fb06761d6439280550026020c2b1800306be0e4a001c0470006009a028c5d9004e011c0b580fb06761d6439280550026009c02384150bb20144603861924c209740eb82ae80a301e419d87610e0e01443ac4013804e011c20a85d902d603ec19d87590e4a015402687610e0e158c723801304da01e4032846500a301446e1873303722fa40cb849480a3002403c833b0eb2014493240658ac609b43418c070c32097414c83168027009c0bf833b0ec61b543ac87010e4a03ec16784c5099216742f8801307d624a402fc89115e61b9c594405586360854118856306c206dc25c811908e6021402d833300e60f047cf86e9059e01542f5810f05fa008c112815f1cae017c0f8817b0262436404d87510a5a019426480f71139019603b80650cb2284403e407384ba0854199808500e639241cc40779c06367c32c90f080cb34dc6f480a500c901ce0428473030a48ba028c0cb0e023444025caf3125216145e340038006038c17e403f889a04ca017c33b0eb21c9407d8f1d02fe4982015c4430011009e015802709720a64930825d042a4a04200869b04a100ae025807704de05ac19d875f0c5a00ac62480fc805705ac19d87630daa1d7c316804b005e122c0438361008e0c6c137807700e600fc00a80fd1ec208042b882030772014437c87ab005501de025816b06761d647fb89a301fa06bc4bf404b80e612e42dd80470096122c0b5833b0eb2105403c808e80972544025894f04de01cc62a828d0ec61b54150808100ee021a040d19114a101de039894f051a09bc62a87630daa0a84023841512ae05ac51d876f014e41ac1d6813d08ea1d5c7b687590e4a17040ce83c10f02484403b85ff001202043a1863b0046057c0448a5d1a4a168c16882db04261f4c0004089992e2582043c16b01120cec3b186d50ebe)) (q (ReplayFast.packedGroup 6 0x340078021000d003e0088012801b0024033400781ea03cc07c8016800b000c00080cb000e023400880fd098e273c0018553006e25bc1478033130a001400d81c0800b000c01b80f902aa00146c689cd001a01fa003c003005e00fc0048003006e00440038067001600ec6b98f0700f2273404380408003000c07e8025002200cc0048067001601e401480010026003c03f89e5007200644c5400f8c3638e475d8105001e00f42f791fe805303f40088009001600c40198013005204d42be8f3a8053000c03c80288063000c03c8057002600a64c6802913ce006613d8018804b000c07e8011005e0024003800b00f2004c0128a5b006200644ad4031840233946634025800600dc00e8023004a00ac6938030808305546d48c4a801f08840074027804e003a01fc03712ae080407e400185ea0002009c0131eb500f600992b28077004c06a40398026267a01bc013133100d600988b48067004c14d40318026268a017c013041900ae009899c8053004c4d040278bce0002012c01312a1008e009897e80430004008841d000d007e00980010022003c0038067001606ac6c585e71e6e020c798401d802625a200dc00b00f1006604081a4802f00146a4400f800201ac0074013924e0002003c0070535003e00a8001124e0a6c009800f0031004e00082870026185415940139eb600460358000801b108c000400b88360002004c41d0003000c01880fd001a0024008856b0026002c00b80008017002c12e9261000e00a42be8cf9045d004e07e80110ad6002c003801300be006c17b8000803703f4008856b006200340048017802e009a009c5c7006200340048061004e004c00d827d0b7e135a00bc27d071d0036005831500f10026005800701fa0184006802f002e006c2e4800900020634270831500ea017c01c85090ade0ed43388293006100260058007004a004c006802f05b203f402383b5001200541f98049007e1c14380806500821bbc38c806f06de41d41a2802a8013004c006802f05b203f41da824b00be005c00d804700620a4c00a85d3003617240668041068200d4032806f08ea002200bc013001a00bc0059261031a000493280cb02fe20ec008400d811e00741a2800d009a00cc01d803d002e008400f807300a9008601183a300e2011200bc00d006600ec00e8345002e01840bf818d0002008419f82cf006d00860c6800102fe002c006804d00660144008801701fa0ebc71280310b1e01045ad80210036097414c90a9062d00de02c8036807b158c0c584f6806703f4008856b003a0d14005803300ba0d22019c00d00c200c40208013020609fc01c847901d9007607e800d002e002c030801d002215ac018827f0d22395437a8001193200ca010c0fd00c209fc1498042803b0104006c5630016001c07e8315003a375c0428473001a016c01082e3182e0d140088435007100d624985730c1d008603b82e8801b00746db82ad01820894027400b8026002c020802100c221bc366803d050602c4151400b806a011c010800d00c2004c00a800b0b7e00c40298155004900d601880fd001a00440258035077600042c7809c809700440058f490002012c2b180850ad6074401e8d091c8e09e40bf83c10dd203a416783451f41012e008803580960084013856b00690036018800d0041010e2e48d010ad60042006c01b001a010c023c02f08b6004a021c21104f60a6c0218061002a099467a86990e9a1acc00285c91a1a1a7a006c29b00860184034800d008e08341b2400d84f601840db83bb00022ff42e480fd0372003468091c50d661b0c2b5807a80d30a6c021807900d20eec132805b028e14d46958f1880d3011c07e827b0d5a0042004d26b0011018607e854b00210156088807c809f1cd40f34045817201f2012c4190071000e20b800300021054012807f01f900de1388010804b0f1420b8413008a00dc034826500c2329401240458006105420b8069000e14d4023820d009e3c0a012c003082e0094209806c805b356c0448eb480333a9c6be869f01f240147154003882e1054034804f082a105c001841318de01544894003882e1054034809105f6000c022804f1e463c7c00c802d067a3c9a022c09100060bec20a92a3082e022a001c093082a3fb426682230122105c0228225031a06240cd80ad0005024e20a84170902024620b83c501be105403484130786015413280611d5d023e2df80128117015c69584ad00bd00ae23a802a80af015c07e402d863a00b2044c3250059021e197802c81070c9c0164081876e00b203fc51900590026222800880fb1124004407786a60022039c3e3001101c61f2800880df119c004406587ba0022028c5eb0011012622784e4807f0aec7e09274806b012414685910b360712019c4e100bd005e0198413002d00ce020845d0025005e01a80110ad601e420a80070016019402891c7002e00ca01ac03f08b200d200bc459002d0196003806080c711e46dc4001800227d2030c0010145017e00089fa807b000401e405980020e6a02ac00101890146000917080970004075404780021ada021c00114e5010600088c8807f00044a54039800227b201ac00117d900ce0008aae806300044c9402f80022722013c00112c9008600089a6803700044be401780022382009c00113ad004600089fe8007) (q (ReplayFast.packedGroup 2 0x1bc097400f842211e403180f319f9003600880130002001406680fd00220034643802101ca16fc065800f025a04bc7fc844b08da01bc2398cc7079e005c2058eb908f2002401683c3003d005e06581551312256c4df827b011a05644f2400f802222c445985c9042208e435a86cf241e002c01e400d8002) (ReplayFast.packedGroup 1 0x1380150042003400080110046004c0018c870012019c0034003801a004400e8001000a002c00180cd006a032c03c802b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31066 : (runProg 6 (evenMask 217) (s31066,get4 s31066 0) p31066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4475,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1197,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1197,Z1197⟩,⟨Z2180,(R (R Z5869 u117 117) u120 120),Z2180,Z2180⟩,⟨(R u126 Z3202 126),Z7026,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z291,(R Z4838 u76 76),Z291,Z291⟩,⟨(R u62 Z1515 62),(R Z5440 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2415 63),(R Z6236 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3469,Z7341,Z3469,Z3469⟩⟩,⟨⟨Z605,(R Z4987 u117 117),Z605,Z605⟩,⟨Z1758,(R (R Z5563 u93 93) u120 120),Z1758,Z1758⟩,⟨(R Z2662 u99 99),Z6580,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3708,(R Z7692 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1956,Z5711,Z1956,Z1956⟩,⟨Z2885,(R (R Z6841 u28 28) u99 99),Z2885,Z2885⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4679 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z1317 90),Z5237,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2280 108),Z5988,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,(R Z7080 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R Z4887 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5469 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 Z2497 108),(R Z6308 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3527,(R Z7439 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z663,Z5013,Z663,Z663⟩,⟨Z1822,(R Z5605 u120 120),Z1822,Z1822⟩,⟨(R Z2691 u20 20),Z6680,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3764,(R (R Z7749 u28 28) u99 99),Z3764,Z3764⟩⟩,⟨⟨Z958,(R (R Z5122 u20 20) u84 84),Z958,Z958⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,Z5272,Z1373,Z1373⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4915 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z5513 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6420,Z2581,Z2581⟩,⟨Z3595,(R Z7466 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R Z5043 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z1864 108),(R Z5640 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2741 u61 61),(R Z6741 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3823,Z7806,Z3823,Z3823⟩⟩,⟨⟨Z1082,(R (R Z5142 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6899,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4777 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1427,(R Z5310 u120 120),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6144 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7267,Z3425,Z3425⟩⟩,⟨⟨(R u90 Z486 90),Z4964,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1736,(R Z5534 u93 93),Z1736,Z1736⟩,⟨Z2613,(R Z6493 u28 28),Z2613,Z2613⟩,⟨Z3642,Z7600,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z6788 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5169 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3104,(R Z6938 u80 80),Z3104,Z3104⟩,(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4523,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5222 u93 93),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5926 u99 99),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u63 Z3231 63),Z7045,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4852 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1554,Z5446,Z1554,Z1554⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6252,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3489,(R Z7357 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z621,Z4994,Z621,Z621⟩,⟨Z1762,(R Z5570 u93 93),Z1762,Z1762⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3715,(R Z7705 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R Z2899 u64 64),(R Z6849 u99 99),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5243 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2299,(R Z6004 u99 99),Z2299,Z2299⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4894 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1637,(R Z5485 u120 120),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R (R Z6324 u80 80) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R (R Z7445 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z678,(R Z5017 u117 117),Z678,Z678⟩,⟨Z1830,(R Z5613 u117 117),Z1830,Z1830⟩,⟨Z2706,Z6712,Z2706,Z2706⟩,⟨Z3780,(R Z7762 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z1032,(R (R Z5127 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5748 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6886 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1379,Z5287,Z1379,Z1379⟩,⟨Z2346,(R Z6076 u99 99),Z2346,Z2346⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩,⟨⟨Z436,(R (R Z4919 u20 20) u84 84),Z436,Z436⟩,⟨(R u65 Z1695 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,⟨Z3613,(R Z7481 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5051 u117 117) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,Z5657,Z1885,Z1885⟩,⟨Z2772,Z6755,Z2772,Z2772⟩,⟨Z3828,(R Z7820 u99 99),Z3828,Z3828⟩⟩,⟨⟨Z1101,(R (R Z5146 u20 20) u84 84),Z1101,Z1101⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5784 u117 117),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6906,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4801 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1450,(R Z5421 u93 93),Z1450,Z1450⟩,⟨(R u126 Z2386 126),(R Z6176 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7285,Z3437,Z3437⟩⟩,⟨⟨(R Z515 u43 43),(R Z4969 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1743,(R (R Z5539 u93 93) u120 120),Z1743,Z1743⟩,⟨Z2632,Z6504,Z2632,Z2632⟩,⟨Z3649,Z7621,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5089 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1929,Z5691,Z1929,Z1929⟩,⟨Z2826,Z6804,Z2826,Z2826⟩,Z3873⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2141,(R (R Z5847 u117 117) u120 120),Z2141,Z2141⟩,⟨(R Z3119 u122 122),Z6969,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4575 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),(R Z5227 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5956,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7059,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4864 u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u63 Z1563 63),(R Z5451 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,(R Z6268 u99 99),Z2463,Z2463⟩,⟨Z3501,Z7390,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5000,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1787 u43 43),(R (R Z5578 u93 93) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2671,Z6628,Z2671,Z2671⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1969,(R Z5729 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2933 57),(R Z6856 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4738 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨Z2310,Z6024,Z2310,Z2310⟩,⟨Z3339,Z7137,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4906 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1654 u94 94),(R Z5495 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6348 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R (R Z7451 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5030,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u108 Z1855 108),Z5626,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2716 u84 84),Z6717,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3799,(R Z7777 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R Z1047 u23 23),(R (R Z5132 u20 20) u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2041,(R Z5764 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1388,(R Z5295 u120 120),Z1388,Z1388⟩,⟨(R u62 Z2356 62),Z6104,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨Z462,Z4927,Z462,Z462⟩,⟨Z1720,(R Z5522 u93 93),Z1720,Z1720⟩,⟨Z2599,(R Z6456 u28 28),Z2599,Z2599⟩,⟨Z3617,Z7510,Z3617,Z3617⟩⟩,⟨⟨Z774,(R (R Z5060 u20 20) u84 84),Z774,Z774⟩,⟨Z1897,Z5664,Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6762,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7830 u99 99),Z3833,Z3833⟩⟩,⟨⟨Z1108,(R (R Z5152 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2102 57),(R Z5820 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4815 u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1469 u61 61),(R (R Z5427 u93 93) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z6192,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,(R (R Z7300 u80 80) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4975 u93 93) u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1750,(R Z5546 u93 93),Z1750,Z1750⟩,⟨Z2640,Z6524,Z2640,Z2640⟩,⟨Z3670,Z7641,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5094 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1948,Z5696,Z1948,Z1948⟩,⟨(R u63 Z2833 63),Z6827,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3877⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2161,(R Z5854 u120 120),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6980,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4635 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5231 u93 93) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5972 u80 80),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4880 u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1584 87),Z5457,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u108 Z2481 108),Z6292,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,(R Z7431 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R Z1791 u43 43),Z5596,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2678,(R Z6652 u99 99),Z2678,Z2678⟩,⟨Z3759,(R Z7739 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5117 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1976,(R Z5735 u120 120),Z1976,Z1976⟩,⟨(R u57 Z2940 57),(R Z6867 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1364 u28 28),Z5262,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u61 61),Z6036,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,Z7143,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4910 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R (R Z5503 u117 117) u120 120),Z1659,Z1659⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,⟨Z3589,(R Z7458 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1860,(R Z5634 u117 117),Z1860,Z1860⟩,⟨Z2723,Z6732,Z2723,Z2723⟩,⟨Z3806,Z7794,Z3806,Z3806⟩⟩,⟨⟨Z1077,(R (R Z5136 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2052,(R Z5771 u120 120),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6894 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z163,Z163⟩,⟨Z1392,(R Z5303 u117 117),Z1392,Z1392⟩,⟨(R u62 Z2364 62),Z6120,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z476 90),(R Z4952 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,(R (R Z5528 u93 93) u117 117),Z1729,Z1729⟩,⟨(R Z2608 u122 122),Z6472,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,Z7566,Z3632,Z3632⟩⟩,⟨⟨Z780,(R (R Z5065 u20 20) u84 84),Z780,Z780⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5670,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2789 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3859,Z7842,Z3859,Z3859⟩⟩,⟨⟨Z1115,(R (R Z5165 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R Z5828 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6929,Z3071,Z3071⟩,Z4319⟩⟩,⟨⟨⟨Z269,(R Z4830 u76 76),Z269,Z269⟩,⟨(R Z1473 u61 61),Z5433,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2404 63),Z6212,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,(R Z7333 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z557,Z4981,Z557,Z557⟩,⟨Z1754,(R Z5559 u93 93),Z1754,Z1754⟩,⟨Z2652,(R Z6568 u28 28),Z2652,Z2652⟩,⟨Z3689,Z7657,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5703 u117 117),Z1952,Z1952⟩,⟨(R u63 Z2842 63),Z6834,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3881⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2171,(R Z5860 u120 120),Z2171,Z2171⟩,⟨(R u126 Z3195 126),(R Z6999 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4487,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1202,Z5210,Z1202,Z1202⟩,⟨(R Z2187 u122 122),Z5878,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3207 126),Z7029,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z292,(R Z4842 u76 76),Z292,Z292⟩,⟨(R u62 Z1516 62),Z5441,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2417 63),Z6240,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3470,Z7342,Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z4988 u120 120),Z609,Z609⟩,⟨Z1759,(R Z5566 u93 93),Z1759,Z1759⟩,⟨(R Z2663 u99 99),Z6584,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3710,(R Z7695 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨Z2888,(R Z6843 u28 28),Z2888,Z2888⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4681 u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u90 Z1322 90),Z5240,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2285 108),(R Z5992 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3324,Z7084,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5470 u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2504 u80 80),(R (R Z6309 u28 28) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3528,(R Z7442 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z675,Z5014,Z675,Z675⟩,⟨Z1824,Z5609,Z1824,Z1824⟩,⟨Z2694,Z6681,Z2694,Z2694⟩,⟨Z3775,(R (R Z7752 u28 28) u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1990 7),(R Z5743 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6883,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,(R Z5273 u117 117),Z1375,Z1375⟩,⟨Z2342,Z6056,Z2342,Z2342⟩,⟨Z3375,(R (R Z7192 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4916 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),(R Z5514 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,(R Z6424 u99 99),Z2582,Z2582⟩,⟨Z3596,(R (R Z7469 u80 80) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R Z5044 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1867 u99 99),(R (R Z5647 u117 117) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2743 u61 61),Z6743,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3824,Z7810,Z3824,Z3824⟩⟩,⟨⟨Z1087,(R (R Z5143 u20 20) u84 84),Z1087,Z1087⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5779 u117 117),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4778 u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u90 Z1433 90),(R Z5418 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2380 126),Z6148,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩,⟨⟨(R Z488 u76 76),(R Z4966 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1739,(R Z5535 u93 93),Z1739,Z1739⟩,⟨Z2619,(R Z6496 u28 28),Z2619,Z2619⟩,⟨Z3644,Z7603,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z6791 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩,⟨⟨(R Z1126 u94 94),(R (R Z5170 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5840 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3106,(R (R Z6939 u80 80) u99 99),Z3106,Z3106⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4539 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1210 87),(R Z5223 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5930,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7046 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4855 u76 76) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1556,Z5447,Z1556,Z1556⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3491,Z7364,Z3491,Z3491⟩⟩,⟨⟨Z623,Z4996,Z623,Z623⟩,⟨Z1763,(R (R Z5573 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2667,(R Z6604 u99 99),Z2667,Z2667⟩,⟨Z3733,Z7707,Z3733,Z3733⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R Z2900 u64 64),Z6851,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4734 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5244 u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨Z3333,(R Z7128 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1639,Z5488,Z1639,Z1639⟩,⟨(R u57 Z2518 57),(R Z6328 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z683,(R Z5018 u120 120),Z683,Z683⟩,⟨Z1831,(R Z5614 u120 120),Z1831,Z1831⟩,⟨(R Z2713 u120 120),Z6713,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3782,(R Z7768 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z1041,(R (R Z5128 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z5750 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4757 u20 20) u76 76) u84 84),Z87,Z87⟩,⟨Z1384,(R Z5289 u120 120),Z1384,Z1384⟩,⟨Z2348,Z6080,Z2348,Z2348⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨(R u65 Z1704 65),(R (R Z5518 u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6444,Z2589,Z2589⟩,⟨Z3614,(R Z7482 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z764,(R Z5054 u120 120),Z764,Z764⟩,⟨Z1888,(R Z5659 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2774 62),Z6756,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3829,(R Z7821 u99 99),Z3829,Z3829⟩⟩,⟨⟨Z1103,(R (R Z5149 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5786 u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3033 57),Z6908,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4810 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1458,(R Z5423 u93 93),Z1458,Z1458⟩,⟨(R u126 Z2388 126),Z6180,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7295 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z518 u43 43),(R Z4971 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1744,(R Z5543 u93 93),Z1744,Z1744⟩,⟨Z2633,(R Z6508 u99 99),Z2633,Z2633⟩,⟨Z3651,Z7622,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5090 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u63 Z2827 63),Z6813,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3874⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2157 u44 44),(R Z5848 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4579 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1254 57),(R Z5228 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5960,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3302 126),Z7060,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4865 u76 76) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u63 Z1566 63),Z5452,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6272,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3503,(R Z7409 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5002,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1788,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1788,Z1788⟩,⟨Z2672,(R Z6632 u99 99),Z2672,Z2672⟩,⟨Z3741,(R Z7733 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z5730,Z1971,Z1971⟩,⟨(R u57 Z2935 57),Z6858,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4740 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,(R Z5254 u117 117),Z1358,Z1358⟩,⟨Z2313,Z6028,Z2313,Z2313⟩,⟨Z3341,(R Z7138 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5496 u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R (R Z7452 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R Z703 u94 94),(R Z5032 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1856,(R Z5628 u117 117),Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),Z6719,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3801,(R Z7780 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z5133 u20 20) u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2042,(R Z5765 u120 120),Z2042,Z2042⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1389,Z5296,Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6108,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z7239,Z3390,Z3390⟩⟩,⟨⟨(R Z464 u26 26),Z4930,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1723,(R Z5524 u93 93),Z1723,Z1723⟩,⟨Z2602,Z6460,Z2602,Z2602⟩,⟨Z3618,Z7520,Z3618,Z3618⟩⟩,⟨⟨Z775,(R (R Z5061 u20 20) u84 84),Z775,Z775⟩,⟨Z1902,Z5666,Z1902,Z1902⟩,⟨(R u62 Z2783 62),(R Z6764 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3835,(R Z7832 u99 99),Z3835,Z3835⟩⟩,⟨⟨Z1109,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1109,Z1109⟩,⟨(R Z2105 u43 43),Z5821,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6923,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4241 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4820 u76 76) u93 93),Z247,Z247⟩,⟨(R Z1470 u61 61),(R Z5429 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),(R Z6196 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,(R Z7305 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z547,(R (R Z4976 u93 93) u120 120),Z547,Z547⟩,⟨Z1751,(R (R Z5547 u93 93) u117 117),Z1751,Z1751⟩,⟨Z2643,Z6532,Z2643,Z2643⟩,⟨Z3671,(R Z7647 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5095 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1949,(R Z5699 u120 120),Z1949,Z1949⟩,⟨(R u63 Z2836 63),Z6830,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3878⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2162 u44 44),Z5855,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3192 62),Z6990,(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4639 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),(R (R Z5232 u93 93) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5976,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3317,(R Z7073 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R Z4883 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5461 u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2485 108),(R Z6296 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,(R (R Z7434 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨Z2680,Z6656,Z2680,Z2680⟩,⟨Z3760,(R (R Z7741 u28 28) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5119 u20 20) u84 84),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6872,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4747 u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1365 u28 28),Z5263,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u61 61),Z6040,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,Z7150,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4911 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z5509 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,Z6408,Z2566,Z2566⟩,⟨Z3591,(R Z7459 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R Z5038 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u108 Z1861 108),(R Z5635 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2731,(R Z6733 u80 80),Z2731,Z2731⟩,⟨Z3808,Z7796,Z3808,Z3808⟩⟩,⟨⟨Z1078,(R (R Z5138 u20 20) u84 84),Z1078,Z1078⟩,⟨Z2053,Z5772,Z2053,Z2053⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6895,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1393,(R Z5304 u120 120),Z1393,Z1393⟩,⟨(R u62 Z2365 62),Z6124,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩,⟨⟨(R u90 Z483 90),Z4953,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1732,(R (R Z5529 u93 93) u120 120),Z1732,Z1732⟩,⟨(R Z2610 u122 122),Z6476,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,Z7579,Z3633,Z3633⟩⟩,⟨⟨Z782,(R (R Z5066 u20 20) u84 84),Z782,Z782⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5681,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2790 62),(R Z6784 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7846,Z3860,Z3860⟩⟩,⟨⟨Z1118,(R (R Z5166 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5829 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6931,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4339⟩⟩,⟨⟨⟨Z270,(R Z4832 u76 76),Z270,Z270⟩,⟨(R u62 Z1504 62),Z5435,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2405,Z6216,Z2405,Z2405⟩,⟨Z3455,Z7334,Z3455,Z3455⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4983,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1755,(R Z5560 u93 93),Z1755,Z1755⟩,⟨Z2657,Z6572,Z2657,Z2657⟩,⟨Z3691,Z7665,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R Z5705 u120 120),Z1953,Z1953⟩,⟨(R Z2848 u23 23),Z6837,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3882⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5185 u20 20) u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u108 Z2173 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3197 126),Z7003,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5212,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5898,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7043 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z293,(R (R Z4845 u76 76) u117 117),Z293,Z293⟩,⟨(R u62 Z1520 62),Z5443,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2423 u43 43),Z6244,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3471,(R Z7343 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z615,Z4989,Z615,Z615⟩,⟨Z1760,(R (R Z5568 u93 93) u117 117),Z1760,Z1760⟩,⟨(R Z2664 u99 99),Z6592,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3712,Z7699,Z3712,Z3712⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1961,(R Z5713 u117 117),Z1961,Z1961⟩,⟨Z2890,(R Z6846 u28 28),Z2890,Z2890⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4683 u120 120),Z35,Z35⟩,⟨(R u90 Z1328 90),Z5241,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5996,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3326,Z7086,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4891 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5471,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,(R (R Z6312 u28 28) u80 80),Z2507,Z2507⟩,⟨Z3531,(R Z7443 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z676,Z5015,Z676,Z676⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨Z2695,Z6688,Z2695,Z2695⟩,⟨Z3776,(R Z7757 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),(R Z5744 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6884,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1376,(R Z5274 u120 120),Z1376,Z1376⟩,⟨Z2344,Z6060,Z2344,Z2344⟩,⟨Z3376,(R Z7193 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5515 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6428,Z2584,Z2584⟩,⟨Z3610,(R (R Z7472 u80 80) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R Z5047 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6746,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3826,Z7817,Z3826,Z3826⟩⟩,⟨⟨Z1088,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5780 u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3022 57),Z6903,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4195⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4780 u76 76) u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5419 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z7273 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4967 u93 93),Z493,Z493⟩,⟨Z1740,(R Z5537 u93 93),Z1740,Z1740⟩,⟨Z2620,Z6497,Z2620,Z2620⟩,⟨Z3645,Z7610,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5071 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1927,(R Z5689 u117 117),Z1927,Z1927⟩,⟨(R (R Z2821 u117 117) u120 120),Z6794,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3866⟩,⟨⟨(R Z1127 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3114 108),Z6957,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4541 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5224 u93 93),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5942,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7048,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4856 u76 76) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u63 Z1557 63),Z5448,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2456,Z6260,Z2456,Z2456⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4998 u117 117),Z625,Z625⟩,⟨Z1764,(R (R Z5574 u93 93) u120 120),Z1764,Z1764⟩,⟨Z2668,Z6612,Z2668,Z2668⟩,⟨Z3735,(R Z7713 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1966,Z5727,Z1966,Z1966⟩,⟨(R Z2902 u64 64),Z6854,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4736 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2304,Z6012,Z2304,Z2304⟩,⟨Z3335,(R Z7132 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4899 u76 76) u117 117),Z387,Z387⟩,⟨Z1650,(R Z5491 u120 120),Z1650,Z1650⟩,⟨(R u121 Z2535 121),(R Z6332 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R (R Z7447 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5019,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),Z6715,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3784,(R Z7769 u99 99),Z3784,Z3784⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z5130 u20 20) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1386,Z5292,Z1386,Z1386⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7213,Z3385,Z3385⟩⟩,⟨⟨Z453,(R Z4923 u93 93),Z453,Z453⟩,⟨(R Z1706 u99 99),(R Z5519 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2590,Z6448,Z2590,Z2590⟩,⟨Z3615,(R Z7486 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z770,(R (R Z5058 u20 20) u84 84),Z770,Z770⟩,⟨Z1893,(R Z5660 u120 120),Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z6757 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7822 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z1105,(R (R Z5150 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6915,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4813 u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1459,(R Z5424 u93 93),Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7298 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z519 u43 43),(R Z4973 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1746,(R Z5544 u93 93),Z1746,Z1746⟩,⟨Z2634,Z6512,Z2634,Z2634⟩,⟨Z3661,Z7625,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5091 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5694 u117 117),Z1937,Z1937⟩,⟨Z2828,Z6816,Z2828,Z2828⟩,Z3875⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5176 u20 20) u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2159 u44 44),(R Z5850 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3189 62),Z6976,(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4623,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5229 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5964,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3303 126),(R Z7061 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4876 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u63 Z1569 63),Z5454,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6276,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,(R (R Z7413 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5004,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1789 u43 43),(R Z5594 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2674,(R Z6636 u99 99),Z2674,Z2674⟩,⟨Z3754,(R (R Z7734 u28 28) u99 99),Z3754,Z3754⟩⟩,⟨⟨Z917,(R (R Z5115 u20 20) u84 84),Z917,Z917⟩,⟨Z1974,Z5732,Z1974,Z1974⟩,⟨(R u57 Z2936 57),Z6861,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4069⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4741 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1361,(R Z5255 u120 120),Z1361,Z1361⟩,⟨(R Z2316 u61 61),Z6029,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4908 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5499 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),Z6356,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R (R Z7454 u80 80) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5033 u120 120),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u108 Z1858 108),(R Z5629 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6720,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3803,(R Z7781 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2044,Z5766,Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4763 u20 20) u76 76) u84 84),Z159,Z159⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R Z6112 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z466 u26 26),(R Z4933 u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1724,(R Z5525 u93 93),Z1724,Z1724⟩,⟨Z2605,Z6464,Z2605,Z2605⟩,⟨Z3619,Z7544,Z3619,Z3619⟩⟩,⟨⟨Z777,(R (R Z5062 u20 20) u84 84),Z777,Z777⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5668 u117 117),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u62 Z2786 62),Z6777,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3854,Z7834,Z3854,Z3854⟩⟩,⟨⟨Z1112,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1112,Z1112⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5824 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4822 u76 76) u93 93) u117 117),Z267,Z267⟩,⟨(R Z1471 u61 61),Z5431,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨Z548,Z4979,Z548,Z548⟩,⟨Z1752,(R (R Z5548 u93 93) u120 120),Z1752,Z1752⟩,⟨Z2646,(R Z6533 u28 28),Z2646,Z2646⟩,⟨Z3675,(R Z7650 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5096 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,Z5700,Z1950,Z1950⟩,⟨Z2837,Z6831,Z2837,Z2837⟩,Z3879⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5181 u20 20) u84 84),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u108 Z2164 108),(R (R Z5857 u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3193 62),(R Z6992 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4659 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),(R Z5233 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5980,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3318,(R Z7074 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4885 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨(R u108 Z2486 108),(R Z6300 u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,(R Z7436 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z654,(R Z5008 u117 117),Z654,Z654⟩,⟨Z1819,Z5600,Z1819,Z1819⟩,⟨Z2683,Z6664,Z2683,Z2683⟩,⟨Z3762,(R Z7743 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5120 u20 20) u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1984 7),(R Z5739 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6875,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4748 u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R Z5264 u117 117),Z1369,Z1369⟩,⟨Z2325,(R Z6044 u80 80),Z2325,Z2325⟩,⟨Z3357,(R Z7156 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4913 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R Z5510 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,(R Z6412 u28 28),Z2572,Z2572⟩,⟨Z3593,(R (R Z7461 u80 80) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),(R Z5039 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1862 108),Z5636,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,⟨Z3809,(R Z7798 u99 99),Z3809,Z3809⟩⟩,⟨⟨Z1079,(R (R Z5140 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2055,(R Z5775 u117 117),Z2055,Z2055⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6896,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4771 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1421 90),(R (R Z5307 u117 117) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2367 62),Z6128,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z7263,Z3422,Z3422⟩⟩,⟨⟨Z484,Z4954,Z484,Z484⟩,⟨Z1734,(R Z5530 u93 93),Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z6484,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3635,(R Z7592 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z783,(R (R Z5067 u20 20) u84 84),Z783,Z783⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5683 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6785 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩,⟨⟨Z1121,(R (R Z5167 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5832 u117 117) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4343⟩⟩,⟨⟨⟨Z272,(R (R Z4834 u76 76) u117 117),Z272,Z272⟩,⟨(R u62 Z1509 62),Z5436,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2409 63),Z6224,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4984,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1756,(R Z5561 u93 93),Z1756,Z1756⟩,⟨(R Z2660 u99 99),(R Z6576 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3696,(R Z7671 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R Z5100 u20 20) u84 84),Z859,Z859⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6839 u28 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3883⟩,⟨⟨(R u87 Z1177 87),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u108 Z2175 108),(R Z5864 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3198 126),Z7007,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4459 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4499 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5215,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5906,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u63 Z3229 63),Z7044,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4846 u76 76) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R u107 Z2428 107),Z6248,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z620,Z4992,Z620,Z620⟩,⟨Z1761,(R (R Z5569 u93 93) u120 120),Z1761,Z1761⟩,⟨(R Z2665 u99 99),Z6596,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3713,Z7703,Z3713,Z3713⟩⟩,⟨⟨Z897,(R (R (R Z5107 u20 20) u84 84) u93 93),Z897,Z897⟩,⟨Z1962,(R Z5714 u120 120),Z1962,Z1962⟩,⟨Z2897,Z6848,Z2897,Z2897⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4711 u117 117) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5242,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3327,Z7098,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z342 7),(R Z4892 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5483,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6316 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R (R Z7444 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z677,Z5016,Z677,Z677⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,⟨Z3778,(R Z7761 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1023,(R (R Z5125 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1377,Z5275,Z1377,Z1377⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3380,(R Z7200 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5516 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6432,Z2585,Z2585⟩,⟨Z3611,(R Z7477 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R Z5048 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R Z6754 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3827,(R Z7818 u99 99),Z3827,Z3827⟩⟩,⟨⟨Z1100,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1100,Z1100⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5783 u117 117) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6905,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4781 u76 76) u120 120),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1449,(R Z5420 u93 93),Z1449,Z1449⟩,⟨(R u126 Z2384 126),Z6172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,Z7281,Z3434,Z3434⟩⟩,⟨⟨Z514,(R Z4968 u93 93),Z514,Z514⟩,⟨Z1741,(R (R Z5538 u93 93) u117 117),Z1741,Z1741⟩,⟨Z2623,Z6500,Z2623,Z2623⟩,⟨Z3647,(R Z7612 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5690 u120 120),Z1928,Z1928⟩,⟨Z2825,Z6795,Z2825,Z2825⟩,Z3868⟩,⟨⟨(R Z1128 u94 94),(R (R Z5173 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z5843 u117 117),Z2136,Z2136⟩,⟨(R u108 Z3117 108),Z6962,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4377 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4543 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,(R Z5225 u93 93),Z1235,Z1235⟩,⟨(R u107 Z2234 107),Z5950,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7051,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4860 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u63 Z1560 63),(R Z5450 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2458,Z6264,Z2458,Z2458⟩,⟨Z3500,Z7375,Z3500,Z3500⟩⟩,⟨⟨Z632,(R Z4999 u120 120),Z632,Z632⟩,⟨Z1771,(R (R Z5577 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2669,Z6620,Z2669,Z2669⟩,⟨Z3738,Z7725,Z3738,Z3738⟩⟩,⟨⟨Z909,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z909,Z909⟩,⟨Z1968,(R Z5728 u117 117),Z1968,Z1968⟩,⟨(R Z2904 u64 64),Z6855,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4737 u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5252,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,⟨Z3337,(R Z7135 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4904 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5492,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R Z6340 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R (R Z7448 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5029,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1837,Z5625,Z1837,Z1837⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6716 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3789,Z7774,Z3789,Z3789⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5131 u20 20) u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1387,(R Z5294 u117 117),Z1387,Z1387⟩,⟨(R u62 Z2354 62),Z6100,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7225,Z3386,Z3386⟩⟩,⟨⟨(R Z461 u26 26),Z4924,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1712,(R Z5521 u93 93),Z1712,Z1712⟩,⟨Z2596,Z6452,Z2596,Z2596⟩,⟨Z3616,(R Z7488 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z771,(R (R (R Z5059 u20 20) u84 84) u93 93),Z771,Z771⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6759,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3831,(R Z7825 u99 99),Z3831,Z3831⟩⟩,⟨⟨Z1106,(R (R Z5151 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6920,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4814 u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1461,(R Z5426 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z7299 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u107 Z535 107),(R Z4974 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1749,(R Z5545 u93 93),Z1749,Z1749⟩,⟨Z2635,Z6516,Z2635,Z2635⟩,⟨Z3663,Z7632,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5092 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1945,(R Z5695 u120 120),Z1945,Z1945⟩,⟨(R u63 Z2830 63),Z6818,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3876⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5178 u20 20) u84 84),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2160 u44 44),(R Z5853 u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3190 62),Z6979,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R Z4411 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5230 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5968,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3306 126),(R Z7070 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4877 u76 76),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1574 u23 23),Z5456,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6284,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,(R Z7421 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5005,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R Z1790 u43 43),(R Z5595 u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2677,(R Z6644 u99 99),Z2677,Z2677⟩,⟨Z3756,(R Z7736 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z5116 u20 20) u84 84),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1975,(R Z5734 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6864 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4743 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1363 u28 28),Z5256,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u61 61),Z6032,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,Z7140,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4909 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5500 u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,(R Z7455 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 Z1859 108),Z5632,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2722,Z6729,Z2722,Z2722⟩,⟨Z3805,Z7789,Z3805,Z3805⟩⟩,⟨⟨Z1076,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1076,Z1076⟩,⟨Z2047,(R Z5770 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4157 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1391,(R Z5300 u120 120),Z1391,Z1391⟩,⟨(R u62 Z2362 62),Z6116,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,(R Z7252 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z472 90),(R Z4934 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1726,(R Z5526 u93 93),Z1726,Z1726⟩,⟨(R Z2607 u122 122),(R Z6468 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩,⟨⟨Z779,(R (R Z5063 u20 20) u84 84),Z779,Z779⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5669 u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 Z2787 62),(R Z6782 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3858,Z7835,Z3858,Z3858⟩⟩,⟨⟨Z1114,(R (R Z5155 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z5825 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6925 u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4823 u76 76) u93 93) u120 120),Z268,Z268⟩,⟨(R Z1472 u61 61),Z5432,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2403,(R Z6208 u99 99),Z2403,Z2403⟩,⟨Z3452,Z7332,Z3452,Z3452⟩⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨Z1753,(R Z5549 u93 93),Z1753,Z1753⟩,⟨Z2648,(R Z6536 u28 28),Z2648,Z2648⟩,⟨Z3677,Z7654,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5097 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R (R Z5702 u117 117) u120 120),Z1951,Z1951⟩,⟨(R u63 Z2839 63),(R Z6832 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3880⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u108 Z2166 108),(R Z5858 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4663 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1316 90),Z5236,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2279 108),Z5984,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,(R (R Z7075 u80 80) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4886 u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨(R u108 Z2491 108),(R Z6304 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3524,(R (R Z7437 u80 80) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z657,(R Z5009 u120 120),Z657,Z657⟩,⟨Z1821,Z5601,Z1821,Z1821⟩,⟨(R Z2689 u20 20),Z6672,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3763,(R Z7746 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5121 u20 20) u84 84),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1986 7),(R Z5740 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6876,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1372,(R Z5265 u120 120),Z1372,Z1372⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4914 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1668 1),(R Z5511 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨Z3594,(R Z7463 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1863,(R Z5639 u117 117),Z1863,Z1863⟩,⟨(R Z2740 u61 61),Z6740,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3821,(R Z7801 u99 99),Z3821,Z3821⟩⟩,⟨⟨Z1081,(R (R Z5141 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2056,(R Z5776 u120 120),Z2056,Z2056⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4773 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1424 90),(R Z5308 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2368 62),Z6136,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,(R Z7265 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z485 90),Z4955,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1735,(R Z5532 u93 93),Z1735,Z1735⟩,⟨(R Z2612 u122 122),Z6492,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3637,Z7597,Z3637,Z3637⟩⟩,⟨⟨Z811,(R (R Z5068 u20 20) u84 84),Z811,Z811⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5684 u120 120),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2815 126),(R (R Z6786 u80 80) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6937 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z4836 u76 76),Z290,Z290⟩,⟨(R u62 Z1510 62),Z5437,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2411 63),Z6232,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨Z1757,(R (R Z5562 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2661,Z6577,Z2661,Z2661⟩,⟨Z3706,Z7680,Z3706,Z3706⟩⟩,⟨⟨Z864,(R (R (R Z5102 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨Z2884,(R Z6840 u28 28),Z2884,Z2884⟩,Z3884⟩,⟨⟨Z1182,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R u108 Z2177 108),(R Z5866 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3201 126),Z7024,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31066 ok31066)
