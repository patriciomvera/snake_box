import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543830624) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1035953265466703912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 6124994647185017716744) (lf 114912724082829) (lf 114912724082829)) (lf 13503516619794991923246)) (node (node (lf 106507) (lf 102266124582936) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 864791190456238134) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 565269) (lf 6051225687487578062860) (lf 565269) (lf 565269)) (lf 1933532)) (node (node (lf 10537312389) (lf 1035947767908483096) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 9150639005135377612858) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393756520526) (lf 1044926383752790048) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 981870487116922908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211393167559) (lf 981896875395989580) (lf 118211393167559) (lf 118211393167559)) (lf 1071984270166999238) (lf 3309935))) (node (node (node (lf 1335431) (lf 981894679258415176) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 900822191598796858) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 7674566185375712411656) (lf 6376005711) (lf 6376005711)) (lf 1657386792527724592)) (node (node (lf 918828891447050372) (lf 963870381587218456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499315) (lf 9150503894947532996662) (lf 1499315) (lf 1499315)) (node (lf 122060220711062) (lf 6051252713483388846100) (lf 122060220711062) (lf 122060220711062)) (lf 3260681)) (node (node (lf 963857191810515078) (lf 1117024657037197336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223011872) (lf 8855419045659984740416) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321697) (lf 828755801064947750) (lf 6510321697) (lf 6510321697)) (lf 3162439)) (node (node (lf 1302679) (lf 119858310889512) (lf 1302679) (lf 1302679)) (node (lf 5436416069) (lf 9150666036628746534988) (lf 5436416069) (lf 5436416069)) (lf 1117024664621465828) (lf 3424633))) (node (node (node (lf 4630814725) (lf 136348770959456) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1035937877001551944) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (lf 1007715)) (node (node (lf 1695903) (lf 900825483422728216) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 8412580091001303466042) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 7453205264187376533526) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 50031738740763) (lf 1080958479038808092) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 918844281589432392) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1044942877098541098) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 1335331) (lf 1080966172666970152) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747592) (lf 1117021358502264928) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 129207851638955) (lf 85770966892568))) (node (node (node (lf 581639) (lf 1116978477548142616) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 128654404042848) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118984) (lf 5682263784414951669772) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2039929)) (node (node (lf 1812127763) (lf 1080973869248479256) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 981886979791339578) (lf 12953526455) (lf 12953526455)) (node (lf 761947) (lf 828750302701420570) (lf 761947) (lf 761947)) (lf 3375401)) (node (node (lf 8043618172539877081226) (lf 7896071240443822080028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1044949475913236548) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 1351717) (lf 112156629106728) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 792724802137096230) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726061) (lf 136348502523928)))) (node (node (node (node (lf 155659) (lf 918834388870463542) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 1117019159478976552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 7305586267904576503816) (lf 121510062301325) (lf 121510062301325)) (lf 16175194319)) (node (node (lf 1155211) (lf 117659287601176) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 9150449851752004452406) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054807) (lf 7453178237092054122508) (lf 6376054807) (lf 6376054807)) (lf 3195139)) (node (node (lf 30238650343447) (lf 128649974775832) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581239) (lf 8043681241621995257920) (lf 1581239) (lf 1581239)) (node (lf 12913148743045081579550) (lf 127555698163744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391803)) (node (node (lf 2214846487) (lf 1053928081825988636) (lf 2214846487) (lf 2214846487)) (node (lf 7896134315035445444742) (lf 1035940071327137868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071983720075411622) (lf 3441009))) (node (node (node (lf 1597579) (lf 1053952273296474184) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 1080966176693944378) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (lf 132507191877809)) (node (node (lf 385031) (lf 1116992771199516696) (lf 385031) (lf 385031)) (node (lf 12550856883) (lf 1080963973644025910) (lf 12550856883) (lf 12550856883)) (node (lf 991319) (lf 7231844334202947633172) (lf 991319) (lf 991319)) (lf 3244301)) (node (node (lf 18143619768341) (lf 864776894657396764) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526449) (lf 1053947873035288640) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 7674638259462424887334) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 35736342732825) (lf 900819985864507432) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455614661) (lf 1117012562409160794) (lf 114912455614661) (lf 114912455614661)) (lf 1117024664621449416) (lf 3187075))) (node (node (node (lf 13221568645) (lf 1117019160754192486) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 1026932876770050124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 127555697967112) (lf 62127843418185) (lf 62127843418185)) (lf 811059)) (node (node (lf 2214731789) (lf 1026926274868150296) (lf 2214731789) (lf 2214731789)) (node (lf 1396180759362289686) (lf 7527172404258653405242) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 104576584816600607743361050) (lf 6493992586751244533782) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 7379517370382741323804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8855355999663247949896) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750594628) (lf 7674728336952530599984) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3359067)) (node (node (lf 3422871587) (lf 105559559241768) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 8855491123045232099428) (lf 58829979623499) (lf 58829979623499)) (lf 1062978719843958954) (lf 11543863320))) (node (node (node (lf 1630343) (lf 105557411561496) (lf 1630343) (lf 1630343)) (node (lf 1433771) (lf 1117018063457157220) (lf 1433771) (lf 1433771)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 2039992)) (node (node (lf 12013707411) (lf 1026932871938015256) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 8855419042361449857082) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 7453223280784909303834) (lf 6510321741) (lf 6510321741)) (lf 3522857)) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1080973869248675912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 65427854647335) (lf 3359079)) (node (node (lf 11611185315) (lf 1117004865827602472) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 127555160989744) (lf 1679437) (lf 1679437)) (lf 15906676941) (lf 1053928084040663068)))) (node (node (node (node (lf 548899) (lf 1053942377691824182) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 900819992575541302) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 5903651732698609958920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943791)) (node (node (lf 1155085) (lf 126455380754456) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 8412616117599299239990) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 7231844329804901122060) (lf 65426780905495) (lf 65426780905495)) (lf 3326211)) (node (node (lf 84023517438318590189256710) (lf 1053967664244621336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532079) (lf 8633977051981774651456) (lf 1532079) (lf 1532079)) (node (lf 14967070927) (lf 828753601907441700) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 6375596055) (lf 8855473069064303984668) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 117656804655190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 105564659777600) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 7231871349203642138632) (lf 14027448523) (lf 14027448523)) (lf 1085498367919587536)) (node (node (lf 81605370723245044590002182) (lf 963872580610506776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 794649) (lf 1044926382947483668) (lf 794649) (lf 794649)) (lf 3260687)) (node (node (lf 2214797335) (lf 1080949679992406044) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 8855464081656258527296) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 127555698212902) (lf 7181459523) (lf 7181459523)) (lf 3342667)) (node (node (lf 87045020344130017658339344) (lf 1026920777309929512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614601) (lf 1035953265466703968) (lf 114912455614601) (lf 114912455614601)) (lf 109412288176133265261609034) (lf 3416479))) (node (node (node (lf 11074183301) (lf 864776894657298456) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 117659287683158) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 1044942874816839688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691)) (node (node (lf 3288473609) (lf 1116998268757737496) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 8633977048683239768122) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 7674593214670058078230) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778560579) (lf 8412679177889687191624) (lf 6778560579) (lf 6778560579)) (node (lf 1603340847750348836) (lf 1071984266475061296) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162463)) (node (node (lf 12013838499) (lf 1116998268757737512) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150666050922397696102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7315742821) (lf 105562176487448))) (node (node (node (lf 40134926082057) (lf 119852807553048) (lf 40134926082057) (lf 40134926082057)) (node (lf 1958063) (lf 1117021361992040554) (lf 1958063) (lf 1958063)) (node (lf 14430134467) (lf 7305577262904345001996) (lf 14430134467) (lf 14430134467)) (lf 1007725)) (node (node (lf 14161207443) (lf 1117004865827602456) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1053944574500405306) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1044942876024799258) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 86322065875085) (lf 8043681221830785957916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8855464086054305038408) (lf 1630279) (lf 1630279)) (lf 131407277777123) (lf 3539303)) (node (node (lf 15369281669) (lf 1053962166686400552) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 9060483112)))) (node (node (node (node (lf 1204357) (lf 1026922978950807610) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508168) (lf 1053942379906416694) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898083468) (lf 828750301493461000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385)) (node (node (lf 112711552835717) (lf 837769590141796376) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281685164) (lf 9150485880549023481910) (lf 131954281685164) (lf 131954281685164)) (node (lf 122609976533143) (lf 6051225691885624573972) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 118208171532435) (lf 1080990361923141656) (lf 118208171532435) (lf 118208171532435)) (node (lf 864793395251757214) (lf 8412634137495366893632) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1004422578034032798) (lf 7231916400593078714404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473729)) (node (node (lf 14966595743) (lf 102266124582952) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 8855473095452583051340) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388489) (lf 3539315))) (node (node (node (lf 2483101701) (lf 128651921014880) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 963880282963492936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 828755799051681800) (lf 13893198023) (lf 13893198023)) (lf 1007735)) (node (node (lf 1302663) (lf 1035930175722176536) (lf 1302663) (lf 1302663)) (node (lf 12416491669) (lf 7379562422871689527354) (lf 12416491669) (lf 12416491669)) (node (lf 8120967241) (lf 6125039690877872898070) (lf 8120967241) (lf 8120967241)) (lf 3162391)) (node (node (lf 1677893641) (lf 864785696924631068) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 9150639008433912496192) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8191291208715307974694) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 105563922088092) (lf 864793387331960872) (lf 105563922088092) (lf 105563922088092)) (node (lf 128107132035209) (lf 1053968763756265568) (lf 128107132035209) (lf 128107132035209)) (lf 130307900137643) (lf 3539325))) (node (node (node (lf 1105927) (lf 1026906483658555416) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1080983768879988826) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 1044949471886704648) (lf 132505178595533) (lf 132505178595533)) (lf 8121147447)) (node (node (lf 5436219409) (lf 109957605818392) (lf 5436219409) (lf 5436219409)) (node (lf 12282388647) (lf 918836585008037946) (lf 12282388647) (lf 12282388647)) (node (lf 990912328639266970) (lf 7674638250666331865110) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 8855274910680699322396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6778626117) (lf 8412697192288196706376) (lf 6778626117) (lf 6778626117)) (node (lf 1062977070778040516) (lf 7674737355146901635140) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490145)) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 675621316220600340) (lf 129206375243971) (lf 129206375243971)) (lf 7315693645) (lf 9328918552))) (node (node (node (lf 79791760605869320014209030) (lf 128649974317080) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 62126769446959) (lf 837769592691966006) (lf 62126769446959) (lf 62126769446959)) (node (lf 981902380672499858) (lf 1044916486805815308) (lf 981902380672499858) (lf 981902380672499858)) (lf 892989)) (node (node (lf 1220629) (lf 1053959967663112216) (lf 1220629) (lf 1220629)) (node (lf 12550824107) (lf 9150611983537613340730) (lf 12550824107) (lf 12550824107)) (node (lf 121510666272924) (lf 6494001599448057430048) (lf 121510666272924) (lf 121510666272924)) (lf 3244337)) (node (node (lf 121506572181645) (lf 8633977032190565351452) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407277777063) (lf 3457387)) (node (node (lf 56628540153895) (lf 126450683084840) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 1044916486537379848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13503521126143666995246) (lf 128652189450280))))) (node (node (node (node (node (lf 155653) (lf 136350985674872) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1080989262411497512) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 6493929528659879837704) (lf 121509793849541) (lf 121509793849541)) (lf 132507192090855)) (node (node (lf 221195) (lf 105564659515416) (lf 221195) (lf 221195)) (node (lf 11216124826914795094032) (lf 8412580088802280210486) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1531274456344330260) (lf 6125012663782550487052) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 1958111)) (node (node (lf 85771907383428) (lf 1117012562409111576) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124061) (lf 9150666026733141884986) (lf 4094124061) (lf 4094124061)) (node (lf 105784551419033653416149022) (lf 7231916398394055458848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473719)) (node (node (lf 990879889489035404) (lf 9150566931048665137180) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007486189767) (lf 8855419052257054507084) (lf 127007486189767) (lf 127007486189767)) (lf 1071984270166999206) (lf 3342703))) (node (node (node (lf 1597575) (lf 109960223260744) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 102266124894266) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 1044923083607244808) (lf 7449747535) (lf 7449747535)) (lf 132507192107241)) (node (node (lf 253969) (lf 100062001020952) (lf 253969) (lf 253969)) (node (lf 1532083) (lf 1026920777310273590) (lf 1532083) (lf 1532083)) (node (lf 999917328870719638) (lf 6125039689778361270292) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293449)) (node (node (lf 963870385950048390) (lf 94568469299228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 9150566950839874437184) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510223393) (lf 828759099599880230) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 14966579351) (lf 11543511080) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 1117010363385905238) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461640) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1035953267949748324) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1080973873275338824) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 7674638242969750470664) (lf 16040845519) (lf 16040845519)) (lf 1007699)) (node (node (lf 1695919) (lf 918839882200645656) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 8486367067296275890234) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7674566193072293806102) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 50031738707987) (lf 1116987276057837596) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 8412634141893413404744) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 909828291610361904) (lf 15772442787) (lf 15772442787)) (lf 3391829)) (node (node (lf 2617548835) (lf 1116994970222805032) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 1117024657037197408) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1071986469458690250) (lf 9060024344))) (node (node (node (lf 1122439) (lf 11543052312) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 131952938975328) (lf 1450159) (lf 1450159)) (node (lf 131955422773452) (lf 5903624713299868942348) (lf 131955422773452) (lf 131955422773452)) (lf 25233924214)) (node (node (lf 5570256915) (lf 1117002666804314136) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 8412697184591615311930) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 7231844337501482516506) (lf 6241869901) (lf 6241869901)) (lf 3408169)) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 1026930672914923592) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 1044957172494745668) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)) (node (node (lf 55528088969251) (lf 1026932871938015272) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058124478226456714) (lf 882796794684669990) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175177957) (lf 136348770959384)))) (node (node (node (node (lf 286731) (lf 100064618610742) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1117021358502264872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 7453160220494521352200) (lf 130306155323533) (lf 130306155323533)) (lf 16175194287)) (node (node (lf 1269899) (lf 119858310889496) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 7527172402059630149686) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839052823) (lf 6051252709085342334988) (lf 5839052823) (lf 5839052823)) (lf 3227907)) (node (node (lf 47832447000599) (lf 131948912312344) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581231) (lf 900825485033406528) (lf 1581231) (lf 1581231)) (node (lf 122610245099727) (lf 7305793446681575456800) (lf 122610245099727) (lf 122610245099727)) (lf 3473723)) (node (node (lf 6375612447) (lf 1080949679992864796) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 1053954470105055308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789404901) (lf 3457393))) (node (node (node (lf 1335443) (lf 112159246516300) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1116994973712973882) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 1044925282630533128) (lf 6375989319) (lf 6375989319)) (lf 132507057856721)) (node (node (lf 385055) (lf 864793387331960856) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1116992771199860790) (lf 12282388643) (lf 12282388643)) (node (lf 712729) (lf 7305631310497920057364) (lf 712729) (lf 712729)) (lf 3162383)) (node (node (lf 13745439023113) (lf 900805692213231644) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526433) (lf 1080969471202164800) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 1044931881713664038) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 53328528777241) (lf 918834384642424872) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147973) (lf 9150612001129799385178) (lf 128106595147973) (lf 128106595147973)) (lf 1925227) (lf 3219847))) (node (node (node (lf 10000375941) (lf 85764591550488) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1053954474534322252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 1071957875511640072) (lf 62128917192781) (lf 62128917192781)) (lf 13651140118577370775602)) (node (node (lf 3288473613) (lf 1035933474257109016) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 8043681238323460374586) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 7453223278585886048278) (lf 122610379350219) (lf 122610379350219)) (lf 3375389)) (node (node (lf 87421711769747) (lf 819740900531290140) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847750594596) (lf 1044943977012838448) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3391835)) (node (node (lf 6644097059) (lf 1026926274868150312) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 9150639028225121796196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071985919098699946) (lf 100064618266648))) (node (node (node (lf 1122313) (lf 109955994943512) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1080990365949755494) (lf 16040452267) (lf 16040452267)) (node (lf 712787) (lf 6493920523659648335884) (lf 712787) (lf 712787)) (lf 1007723)) (node (node (lf 14161191059) (lf 1035940071326973976) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 7453232287984164061210) (lf 6510321693) (lf 6510321693)) (lf 3162411)) (node (node (lf 18143888187405) (lf 8633941003393546321948) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 1117002666804510792) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13208400242012121219142) (lf 3408231)) (node (node (lf 15369281699) (lf 117654187327528) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 5460866824533992112136) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909) (lf 11543863336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975456096310) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 918834391085056054) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 6051252706886319079432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 9887580933094851559428) (lf 128654404042776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131953275027628) (lf 8486403093894271664182) (lf 131953275027628) (lf 131953275027628)) (node (lf 122609976631495) (lf 7305631306099873546252) (lf 122609976631495) (lf 122609976631495)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1080989262411497496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1532063) (lf 8855337980866691924032) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 7305658340891777351716) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 10805829787) (lf 9150638988642703196188) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 8634103159368411021388) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 1089541) (lf 119855827910746) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 1035933478955040832) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 7305658325498614562824) (lf 14027448519) (lf 14027448519)) (lf 1085498367919587504)) (node (node (lf 1302667) (lf 981886979388424216) (lf 1302667) (lf 1302667)) (node (lf 12416606373) (lf 8855473083357955145782) (lf 12416606373) (lf 12416606373)) (node (lf 991305) (lf 7674638249566820237332) (lf 991305) (lf 991305)) (lf 3293455)) (node (node (lf 1677910025) (lf 1116978477548240924) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 87046200935750735069642768) (lf 1035927976698888232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147913) (lf 1053967664244621408) (lf 128106595147913) (lf 128106595147913)) (lf 109412288176133265261609002) (lf 3441021))) (node (node (node (lf 13221666949) (lf 900805692213133336) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1080981569856733270) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 7674737322161552801800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 15168323762)) (node (node (lf 5435957257) (lf 918844280247222296) (lf 5435957257) (lf 5435957257)) (node (lf 12416639143) (lf 8855337977568157040698) (lf 12416639143) (lf 12416639143)) (node (lf 999920078253867210) (lf 7231916392896497319958) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195173)) (node (node (lf 120407060603027) (lf 8043618171436002656284) (lf 120407060603027) (lf 120407060603027)) (node (lf 5167980613) (lf 8634040106774604464200) (lf 5167980613) (lf 5167980613)) (node (lf 128108474425541) (lf 936859785516154954) (lf 128108474425541) (lf 128108474425541)) (lf 3277151)) (node (node (lf 15235063971) (lf 918844280247222312) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 9150666053121420951658) (lf 120410416455883) (lf 120410416455883)) (lf 7315742797) (lf 105562444922904))) (node (node (node (lf 79790579942186610048679940) (lf 6442778648) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1450033) (lf 1117024660526923888) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 7453151215494289850380) (lf 14430134419) (lf 14430134419)) (lf 1007709)) (node (node (lf 12013756563) (lf 117654187327512) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 1080966172667281466) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853197) (lf 6125057710773940551712) (lf 14832853197) (lf 14832853197)) (lf 3326251)) (node (node (lf 121506572230805) (lf 900805693824106524) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608643271) (lf 3359083)) (node (node (lf 1026915284114751620) (lf 1080983764853276712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 5682263782215928414216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856929895) (lf 9328918568)))) (node (node (node (node (lf 1335429) (lf 1053944576715079738) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 1080963977670688822) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1695823) (lf 7231844327605877866504) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 864791188308672536) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 918834385984782390) (lf 3959873587) (lf 3959873587)) (node (lf 122060220809414) (lf 6125012668180596998164) (lf 122060220809414) (lf 122060220809414)) (lf 3178761)) (node (node (lf 118209782145171) (lf 1117019159478976536) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 7305703376888051138596) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 10671579287) (lf 105564659515432) (lf 10671579287) (lf 10671579287)) (node (lf 5436416071) (lf 9150621000632472748108) (lf 5436416071) (lf 5436416071)) (lf 136904835899593) (lf 3252619))) (node (node (node (lf 4630585349) (lf 128652189450336) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 981894681473007688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 7674611221371986198536) (lf 14966972619) (lf 14966972619)) (lf 974947)) (node (node (lf 1433735) (lf 1053944574500093976) (lf 1433735) (lf 1433735)) (node (lf 12349489316) (lf 7527136375461634375738) (lf 12349489316) (lf 12349489316)) (node (lf 6510157849) (lf 6493974572352735019030) (lf 6510157849) (lf 6510157849)) (lf 3227927)) (node (node (lf 2214797321) (lf 94568469757980) (lf 2214797321) (lf 2214797321)) (node (lf 6644359235) (lf 9150666030031676768320) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 1044949473899970598) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 10805821596) (lf 900822184887795752) (lf 10805821596) (lf 10805821596)) (node (lf 936859236700815496) (lf 1080990361923141728) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407411962059) (lf 3383707))) (node (node (node (lf 73735) (lf 1035913683047514136) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1117012565899018330) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 8781587002582412951560) (lf 132505178595529) (lf 132505178595529)) (lf 7986798679)) (node (node (lf 1204243) (lf 1026930672914726936) (lf 1204243) (lf 1204243)) (node (lf 12282388631) (lf 8412634134196832010298) (lf 12282388631) (lf 12282388631)) (node (lf 999919527894007962) (lf 1044942875756363798) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 9150422815860589019164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5167947781) (lf 8486484168583169130568) (lf 5167947781) (lf 5167947781)) (node (lf 1062977070778040484) (lf 1044943978355015748) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795)) (node (node (lf 12013887651) (lf 1053952271081603112) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 738672810515529750) (lf 129207314784459) (lf 129207314784459)) (lf 16175177963) (lf 125353386082328))) (node (node (node (lf 9195012228) (lf 131948911853592) (lf 9195012228) (lf 9195012228)) (node (lf 35737416572945) (lf 9150422830154240180278) (lf 35737416572945) (lf 35737416572945)) (node (lf 680005) (lf 8781316788803793485836) (lf 680005) (lf 680005)) (lf 761917)) (node (node (lf 1946361877) (lf 1080981565829988376) (lf 1946361877) (lf 1946361877)) (node (lf 12550824091) (lf 8855473085556978401338) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 828753601639006240) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 720662262378037388) (lf 918820092333621276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 8855491107652069310536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108608413863) (lf 3162479)) (node (node (lf 88858040197222780681601030) (lf 128649974775848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 5682272789415183171592) (lf 114912724082885) (lf 114912724082885)) (lf 110620845065368920025317422) (lf 131950724382760))))) (node (node (node (node (node (lf 286725) (lf 136350985707640) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1117018059967332392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 828744803935240200) (lf 112713566560397) (lf 112713566560397)) (lf 16175194347)) (node (node (lf 352267) (lf 109962706092056) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 8486367065097252634678) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 7231817308207136849932) (lf 1761367) (lf 1761367)) (lf 1949918)) (node (node (lf 1237015) (lf 125351037239320) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 7527172407557188288576) (lf 4362575901) (lf 4362575901)) (node (lf 12913153249393756454942) (lf 7305703374689027883040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522871)) (node (node (lf 1302559) (lf 1026906483659112476) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 9150566957436944203852) (lf 127008023060679) (lf 127008023060679)) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 1204363) (lf 1026930672914726919) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 1035930180420157498) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (lf 132507192074449)) (node (node (lf 647185) (lf 1026920777309929496) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 1035927976699232310) (lf 1466531) (lf 1466531)) (node (lf 794711) (lf 6493974571253223391252) (lf 794711) (lf 794711)) (lf 3326217)) (node (node (lf 963870386419851398) (lf 819740897712603164) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926222913568) (lf 1026926274868412480) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600452128) (lf 7231916401692590342182) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227975)) (node (node (lf 1826975) (lf 136350985551912) (lf 1826975) (lf 1826975)) (node (lf 4899512329) (lf 1035947767908532314) (lf 4899512329) (lf 4899512329)) (lf 1117020816129425608) (lf 3473785))) (node (node (node (lf 10000343173) (lf 1053968765970890854) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1117002670294368328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1044931879700398088) (lf 1712209) (lf 1712209)) (lf 1007667)) (node (node (lf 927837191354269830) (lf 963875879145439256) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1396146124410372118) (lf 8855301948771138011194) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 104576584825608357357961290) (lf 1044923084546768918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 6863008536317934354460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 8486421118188385828936) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 127555698294832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 2885984291) (lf 900825483422728232) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8855473108646722584676) (lf 1663051) (lf 1663051)) (lf 1071986469458690218) (lf 9328459800))) (node (node (node (lf 1237127) (lf 100059182333976) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 136350985551968) (lf 16040468655) (lf 16040468655)) (node (lf 131955422773448) (lf 6051198665889813790732) (lf 131955422773448) (lf 131955422773448)) (lf 2040040)) (node (node (lf 10134659219) (lf 963882476215304216) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 8486484160886587736122) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 7305631313796454940698) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 18143888236565) (lf 864776896805077020) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649893058) (lf 1035937872303882312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 65428391780423) (lf 1071984267817238596) (lf 65428391780423) (lf 65428391780423)) (lf 3506533)) (node (node (lf 55528088969221) (lf 1053954470104891432) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058123378647646346) (lf 127554489901094) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175177933) (lf 819740903416971292)))) (node (node (node (node (lf 548875) (lf 1026920779927552054) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 1117024657037197352) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 7674521149379438624776) (lf 121509793800333) (lf 121509793800333)) (lf 16040943847)) (node (node (lf 1400971) (lf 11543511064) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 8043681236124437119030) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 6125039685380314759180) (lf 52232641470535) (lf 52232641470535)) (lf 3252619)) (node (node (lf 47832447049751) (lf 136347495694360) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581215) (lf 8412616123096857378880) (lf 1581215) (lf 1581215)) (node (lf 14967070935) (lf 7674728328156437577760) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 2080595991) (lf 1116978477548699676) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 1080976068271931468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 1597587) (lf 1026932874555457612) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 900825490133680192) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 6494001586253917896712) (lf 7449731143) (lf 7449731143)) (lf 132507057856689)) (node (node (lf 647199) (lf 900822184887795736) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 794697) (lf 1044923084412551188) (lf 794697) (lf 794697)) (lf 3211535)) (node (node (lf 1677910037) (lf 918820090991149084) (lf 1677910037) (lf 1677910037)) (node (lf 12953460897) (lf 1116998268757999680) (lf 12953460897) (lf 12953460897)) (node (lf 6778806339) (lf 8781442903887011250214) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 53330676293661) (lf 981884780365135912) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 8855473103149164445786) (lf 110514274869385) (lf 110514274869385)) (lf 59930564976683) (lf 3375485))) (node (node (node (lf 11074117765) (lf 94568469200920) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1080976072298594380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 7305793433487435923464) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 5435957261) (lf 1053947873035026456) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362191382) (lf 900822186498523194) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610245066955) (lf 6494001593950499291158) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 102815008792731) (lf 9150404801462079504412) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 8043744296414825070664) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 7674755358550294872112) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987)) (node (node (lf 11208532131) (lf 1035933474257109032) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 9150666049822886068324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941613) (lf 102258473893895))) (node (node (node (lf 22541129293829) (lf 112155286634520) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433767) (lf 1117019162968784998) (lf 1433767) (lf 1433767)) (node (lf 745555) (lf 828743704692031500) (lf 745555) (lf 745555)) (lf 1007707)) (node (node (lf 10403111059) (lf 1053954470104891416) (lf 10403111059) (lf 10403111059)) (node (lf 33539064487963) (lf 1026922976333529146) (lf 33539064487963) (lf 33539064487963)) (node (lf 761933) (lf 1044926383350136858) (lf 761933) (lf 761933)) (lf 3195179)) (node (node (lf 85837127663781805736280084) (lf 8855301932278463594524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026932878448541828) (lf 8486529204579442917448) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13208400242012121219110) (lf 3424615)) (node (node (lf 11611185285) (lf 119853210615848) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 5682227753418909384712) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301) (lf 109960223064104)))) (node (node (node (node (lf 1106053) (lf 1116992772475125814) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508196) (lf 981884785868357686) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898132620) (lf 6125039683181291503624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 9887797105876965343236) (lf 131952938975256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564880044) (lf 8633977046484216512566) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631447) (lf 5903633724897170210836) (lf 122609976631447) (lf 122609976631447)) (lf 3482023)) (node (node (lf 84023517546408279848181766) (lf 1117018059967332376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499311) (lf 9150485886046581620800) (lf 1499311) (lf 1499311)) (node (lf 14967038159) (lf 1044926384021225508) (lf 14967038159) (lf 14967038159)) (lf 3408193)) (node (node (lf 10805829783) (lf 9150666010240467468316) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 8855464088253328293964) (lf 44535120453701) (lf 44535120453701)) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 872488965) (lf 125353386082400) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1116998272247857216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 7674593206973476683784) (lf 14966989007) (lf 14966989007)) (lf 1085498367919390896)) (node (node (lf 1433739) (lf 102261024309272) (lf 1433739) (lf 1433739)) (node (lf 12416606357) (lf 9150620988537844842550) (lf 12416606357) (lf 12416606357)) (node (lf 598041) (lf 7674755343157132083220) (lf 598041) (lf 598041)) (lf 3326223)) (node (node (lf 18143619751945) (lf 819749700650844188) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 8855473088855513284672) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7674728331454972461094) (lf 15772459235) (lf 15772459235)) (lf 3391821)) (node (node (lf 87046201075363972919787536) (lf 1080963973643681832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035269) (lf 1080989262411497568) (lf 128107132035269) (lf 128107132035269)) (lf 109412288167125515646877738) (lf 3473789))) (node (node (node (lf 13221798021) (lf 963856087935844376) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1117010366875762774) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1044943974328483848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121147495)) (node (node (lf 3288604689) (lf 963880277192015896) (lf 3288604689) (lf 3288604689)) (node (lf 12416639127) (lf 9150485882748046737466) (lf 12416639127) (lf 12416639127)) (node (lf 999920078253867162) (lf 7305703369191469744150) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 120409073885339) (lf 837755299040804892) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 9150548940839411433544) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 127556906319946) (lf 128108474425509) (lf 128108474425509)) (lf 3318163)) (node (node (lf 11476983971) (lf 981894675969933352) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 675614719150833672) (lf 129206509478091) (lf 129206509478091)) (lf 7584194661) (lf 109960223064088))) (node (node (node (lf 79791760533807327459983364) (lf 125351036780568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622121) (lf 7084387493895012302902) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (lf 1007677)) (node (node (lf 14161240211) (lf 1026938369496236056) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281242) (lf 1116994970223116346) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853149) (lf 6493992592248802672672) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 88521223348365) (lf 8412616103305648078876) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8634112164368642523208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643239) (lf 3391851)) (node (node (lf 1368103) (lf 1117012562409111592) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 5903624711100845686792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856897103) (lf 125353654517800)))) (node (node (node (node (lf 1597573) (lf 900825487650652224) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1116992774689718326) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (lf 1657386792662171728)) (node (node (lf 774704907278172292) (lf 900819985864507416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691405347) (lf 8412634131997808754742) (lf 3691405347) (lf 3691405347)) (node (lf 122060220809366) (lf 7231817312605183361044) (lf 122060220809366) (lf 122060220809366)) (lf 3211529)) (node (node (lf 118209782210711) (lf 1080992560946429976) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738221944865) (lf 963875879816708160) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338081) (lf 7674638258362913259556) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 1302683) (lf 109962706092072) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 8855491109851092566092) (lf 44535120453641) (lf 44535120453641)) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 1409392645) (lf 131950455947360) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 109962706288712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 828759097586614280) (lf 16040714443) (lf 16040714443)) (lf 974931)) (node (node (lf 1695879) (lf 1080966172666970136) (lf 1695879) (lf 1695879)) (node (lf 12349489300) (lf 8043645209526441345082) (lf 12349489300) (lf 12349489300)) (node (lf 8120967193) (lf 828750302432985110) (lf 8120967193) (lf 8120967193)) (lf 3277079)) (node (node (lf 1269787) (lf 1035922482765021212) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7896125307828606435400) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 828759099868315690) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 12886220958) (lf 102261024309288) (lf 12886220958) (lf 12886220958)) (node (lf 8560226109437932765320) (lf 1117019159478976608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407411962027) (lf 9060024331))) (node (node (node (lf 188423) (lf 1053928081825431576) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 125355869110368) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579145) (lf 1044957168468213768) (lf 132505178579145) (lf 132505178579145)) (lf 7986798647)) (node (node (lf 1543675923) (lf 1035937872303685656) (lf 1543675923) (lf 1543675923)) (node (lf 12282290327) (lf 8855355991966666555450) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 6051252716781923729434) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 8043618172539944263818) (lf 7379562406379015110684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681079912863791333380) (lf 8634058121173113978952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 7674755369545411149892) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375461)) (node (node (lf 15235113123) (lf 1080973869248479272) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 747685507328426016) (lf 129207314768067) (lf 129207314768067)) (lf 15906726117) (lf 126452897726488))) (node (node (node (lf 109960357789828) (lf 136347495235608) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446953) (lf 7379562420672666271798) (lf 62126769446953) (lf 62126769446953)) (node (lf 679957) (lf 6493929530858903093260) (lf 679957) (lf 679957)) (lf 1711434935858593852)) (node (node (lf 10182728842672787832836) (lf 1117010363385823256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550758555) (lf 9150620990736868098106) (lf 12550758555) (lf 12550758555)) (node (lf 53332690034767) (lf 7231871362397781671968) (lf 53332690034767) (lf 53332690034767)) (lf 3359031)) (node (node (lf 990879889489084564) (lf 8855355975473992138780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118210990497987) (lf 9150639012831959007304) (lf 118210990497987) (lf 118210990497987)) (lf 131407143526599) (lf 3244399)) (node (node (lf 88859811084653856798556166) (lf 131948912312360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 5903633718300100444168) (lf 121510062301387) (lf 121510062301387)) (lf 13503521126143666798638) (lf 136348770959400))))) (node (node (node (node (node (lf 548869) (lf 837769595577647158) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1080990361923141672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 7231799291609604079624) (lf 121509793849485) (lf 121509793849485)) (lf 16175194343)) (node (node (lf 614411) (lf 112161729380376) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 8855301946572114755638) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6376054855) (lf 7305604284502109274124) (lf 6376054855) (lf 6376054855)) (lf 3187075)) (node (node (lf 30238247673875) (lf 126450683084824) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581243) (lf 7896107289032050409536) (lf 1581243) (lf 1581243)) (node (lf 12913153249393488019486) (lf 7674638256163890004000) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359035)) (node (node (lf 2214846491) (lf 1035913683048071196) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1026932871938179148) (lf 127008023044291) (lf 127008023044291)) (lf 1071984270166769830) (lf 3408241))) (node (node (node (lf 1335435) (lf 1026930672914726923) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1053944578929672250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 7231862342004387381256) (lf 6375989323) (lf 6375989323)) (lf 132507192074417)) (node (node (lf 385035) (lf 1080963973643681816) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 1053942375477149750) (lf 1466515) (lf 1466515)) (node (lf 712777) (lf 828750302298767380) (lf 712777) (lf 712777)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 837755296490520604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187618913386528) (lf 1035933474257371200) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 7305703377987562766374) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 1318945) (lf 837769590141796392) (lf 1318945) (lf 1318945)) (node (lf 5436416009) (lf 1080983764853325914) (lf 5436416009) (lf 5436416009)) (lf 1117024664621465800) (lf 3539321))) (node (node (node (lf 11074084997) (lf 1080990363735162982) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 112161729544268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 909828288926007304) (lf 53331750395977) (lf 53331750395977)) (lf 811091)) (node (node (lf 1140957193) (lf 105559559241752) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362289702) (lf 9150449853951027707962) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 104576584825608357357961242) (lf 6125057705276382412822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 8633995070778330677320) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1071957878195994672) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 2886000675) (lf 918839882200645672) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 9150621013826612281444) (lf 50033081294923) (lf 50033081294923)) (lf 1071986469458493610) (lf 11543830552))) (node (node (node (lf 1368199) (lf 102258474024984) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1080989266438127716) (lf 11745452199) (lf 11745452199)) (node (lf 131955422757064) (lf 6124985642184786214924) (lf 131955422757064) (lf 131955422757064)) (lf 16712007864)) (node (node (lf 10403094675) (lf 112156629106712) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 8634058113476532584506) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 7453205266386399789082) (lf 794717) (lf 794717)) (lf 3457321)) (node (node (lf 18143888236557) (lf 8412580074508629049372) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 1053952271081799752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 1044949476047454278) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 1315073083908046852) (lf 1080976068271767592) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 936845487771353136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177901) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 1035927979182309430) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 837769597792239670) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1044917586049024008) (lf 130305886822541) (lf 130305886822541)) (lf 16040943823)) (node (node (lf 1663115) (lf 125355869110296) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 900819987475267638) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 6493974566855176880140) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532087) (lf 8486403099391829803072) (lf 1532087) (lf 1532087)) (node (lf 122610245099679) (lf 7674737335355692335136) (lf 122610245099679) (lf 122610245099679)) (lf 3522875)) (node (node (lf 6375596059) (lf 9150611967044938924060) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489772093574) (lf 1117004865827766348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 128108608659657) (lf 3539313))) (node (node (node (lf 1597603) (lf 1053954472319729740) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 963875884916981824) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 828753600028393480) (lf 7449862223) (lf 7449862223)) (lf 132506789224625)) (node (node (lf 647215) (lf 918836583665713176) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 8855464076158700388406) (lf 12550824099) (lf 12550824099)) (node (lf 991329) (lf 6494001592850987663380) (lf 991329) (lf 991329)) (lf 3244303)) (node (node (lf 18143619768329) (lf 85768349745180) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 909828290939273254) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 53330676293657) (lf 100062001020968) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 9150666044325327929434) (lf 128107132035271) (lf 128107132035271)) (lf 61030076604459) (lf 3391869))) (node (node (node (lf 13221601413) (lf 837755296490422296) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1117004869317623884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553310987325458780586000) (lf 7674728314962298044424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859763)) (node (node (lf 2214731785) (lf 1080969471201902616) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 8412616119798322495546) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 7453232285785140805654) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 120407194837147) (lf 7379535384781250838556) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 963880277863219272) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 1044946176036126768) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490139)) (node (node (lf 11476967587) (lf 1080969471201902632) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 9150639029324633423974) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584194667) (lf 102258473893899))) (node (node (node (lf 40134926016521) (lf 117653515862040) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 1080992564973011050) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7231790286609372577804) (lf 14698602707) (lf 14698602707)) (lf 1007675)) (node (node (lf 12013723795) (lf 1080976068271767576) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1035930175722487866) (lf 33539064422427) (lf 33539064422427)) (node (lf 761885) (lf 7453277323980437848090) (lf 761885) (lf 761885)) (lf 3260715)) (node (node (lf 121506840682651) (lf 9150449837458353291292) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026932878649892996) (lf 8634103157169387765832) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13208400238163494748198) (lf 3457383)) (node (node (lf 15369347237) (lf 1035947767908483112) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 5903588682303826657288) (lf 42336231399437) (lf 42336231399437)) (lf 8855504637150434525356) (lf 109960491499560)))) (node (node (node (node (lf 1138821) (lf 102263641866298) (lf 1138821) (lf 1138821)) (node (lf 1333088032240467976) (lf 100067101638710) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854107422429315212) (lf 6493974564656153624584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855513644349823500462)) (node (node (lf 95118293049477) (lf 136350985551896) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685166) (lf 8855337975369133785142) (lf 131954281685166) (lf 131954281685166)) (node (lf 118211661586583) (lf 1044917586854330388) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 1053968763756265496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499295) (lf 918839883542921280) (lf 1499295) (lf 1499295)) (node (lf 14967038111) (lf 828759099465662500) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 1319071) (lf 100067101294632) (lf 1319071) (lf 1319071)) (node (lf 4899528773) (lf 9150611993433217990732) (lf 4899528773) (lf 4899528773)) (lf 136905372803301) (lf 3473779))) (node (node (node (lf 1409359877) (lf 126452897726560) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 918844286689706056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 1044926382142177288) (lf 16040730831) (lf 16040730831)) (lf 1085497268139327664)) (node (node (lf 1695883) (lf 1026922976333217816) (lf 1695883) (lf 1695883)) (node (lf 12013838485) (lf 9150666024534118629430) (lf 12013838485) (lf 12013838485)) (node (lf 991257) (lf 6051252714582900473878) (lf 991257) (lf 991257)) (lf 3195157)) (node (node (lf 2214797333) (lf 837764099160358940) (lf 2214797333) (lf 2214797333)) (node (lf 5570601027) (lf 9150620994035402981440) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 7674737338654227218470) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 106113677910173) (lf 1116992771199516712) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595131529) (lf 1117018059967332448) (lf 128106595131529) (lf 128106595131529)) (lf 131407546245323) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 85768349646872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 119858310938714) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 7674755336560062316552) (lf 114912858317001) (lf 114912858317001)) (lf 8121147479)) (node (node (lf 5436088337) (lf 981894675969933336) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 7453277321781414592534) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 120409073868947) (lf 8412553052910864777244) (lf 120409073868947) (lf 120409073868947)) (node (lf 6778593349) (lf 981894676372734024) (lf 6778593349) (lf 6778593349)) (node (lf 128108474179749) (lf 130857454469230) (lf 128108474179749) (lf 128108474179749)) (lf 3342687)) (node (node (lf 12013854883) (lf 109957605818408) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 666609718919331852) (lf 120410282221763) (lf 120410282221763)) (lf 7584194637) (lf 9060483096))) (node (node (node (lf 79791760605864921497911300) (lf 126450682626072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 8043618185729653817398) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 8191020978444014092300) (lf 14698569875) (lf 14698569875)) (lf 893021)) (node (node (lf 7748434236364146507923) (lf 1035945568885194776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 8855464078357723643962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832738461) (lf 7231862355198526914592) (lf 14832738461) (lf 14832738461)) (lf 3211569)) (node (node (lf 121506840682645) (lf 8486403079600620503068) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 8855473093253559795784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407277777095) (lf 3441003)) (node (node (lf 56628003282983) (lf 125351037239336) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 6493920521460625080328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856897071) (lf 126453166161960)))) (node (node (node (node (lf 1204359) (lf 105562176749632) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 864793394579767354) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 7453205256490795139080) (lf 5436465223) (lf 5436465223)) (lf 1657386792662171696)) (node (node (lf 918820095354028164) (lf 918834384642424856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691405331) (lf 8855355989767643299894) (lf 3691405331) (lf 3691405331)) (node (lf 118211594469526) (lf 7305604288900155785236) (lf 118211594469526) (lf 118211594469526)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 1117021358502264856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223011888) (lf 981890278326222912) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332689952801) (lf 1044931881579446308) (lf 53332689952801) (lf 53332689952801)) (lf 3227973)) (node (node (lf 14966579355) (lf 117659287601192) (lf 14966579355) (lf 14966579355)) (node (lf 4899528713) (lf 9150639015030982262860) (lf 4899528713) (lf 4899528713)) (lf 9150666052579048063176) (lf 3408249))) (node (node (node (lf 2483134469) (lf 136348502524000) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1026930677746794568) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 7231916385199915925512) (lf 14966972615) (lf 14966972615)) (lf 974899)) (node (node (lf 1433759) (lf 1116994970222805016) (lf 1433759) (lf 1433759)) (node (lf 11946721428) (lf 864793389479493690) (lf 11946721428) (lf 11946721428)) (node (lf 8120770585) (lf 7231844335302459260950) (lf 8120770585) (lf 8120770585)) (lf 3293463)) (node (node (lf 50031738724379) (lf 1053936881274535964) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8043699260418551283784) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 127555698245674) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 12886220956) (lf 1053944574500093992) (lf 12886220956) (lf 12886220956)) (node (lf 1044945627757707400) (lf 1080992560946430048) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407411765419) (lf 9060483083))) (node (node (node (lf 319495) (lf 1080949679992307736) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 126455380754528) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199944) (lf 5534689831825006821388) (lf 114912791199944) (lf 114912791199944)) (lf 7986667575)) (node (node (lf 1812111379) (lf 1053952271081603096) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 9150503897146556252218) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321755) (lf 6125039693076896153626) (lf 6510321755) (lf 6510321755)) (lf 3326247)) (node (node (lf 8043618171440365453450) (lf 7527136358968959959068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 8855419050058031251528) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070777794724) (lf 1044946177378304068) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 1117002666804314152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 882793496149786656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906726093) (lf 131950455947288))) (node (node (node (lf 13422895238) (lf 100067101294616) (lf 13422895238) (lf 13422895238)) (node (lf 62125695639569) (lf 7527136373262611120182) (lf 62125695639569) (lf 62125695639569)) (node (lf 761925) (lf 7453160222693544607756) (lf 761925) (lf 761925)) (lf 1941725)) (node (node (lf 10537312403) (lf 119853210615832) (lf 10537312403) (lf 10537312403)) (node (lf 102816283967642) (lf 8855491099955487916090) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001951) (lf 7305658338692754096160) (lf 53332690001951) (lf 53332690001951)) (lf 3408183)) (node (node (lf 990879889489084556) (lf 9150503880653881835548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007083520195) (lf 9150666034429723279432) (lf 127007083520195) (lf 127007083520195)) (lf 127008828350631) (lf 3285391)) (node (node (lf 88859811120685952419553286) (lf 136347495694376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323595) (lf 6051207670890045292552) (lf 130306155323595) (lf 130306155323595)) (lf 13503521126143398363182) (lf 102266125246522))))))
set_option maxRecDepth 524288 in
private def p25942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3bf87528d131eac34446d38f561b4a33ec7b90cf91ece3db867c8f5f1ebc33e47ad8f5a19f23ccc7b50cf91e5e3d9867c8c971e6432547918f2e192a348c7910c95004e34880128d171a2c00946898d12004a6f4c05f1bd137f6070805d1bf937060468dc09b8702346e14d8780d2361a1efc08f07bd028604480a0840b019c10243e1811e0f821f2c08f07c908260338208840f019c103420b80ce082a11ec08d047908d60468234846f023411b4239811a08e26bbc08d1aed08ee046823a871701a41c5411f80ca047a092c0650249049e032812680ff018c03f409f8112027a091c06502450486032812082b7022c0ad4159811605620afc08b02bd0e36034838c871f01a41c7438980d20e226d3c3451b4d39861388e189bef01946fb4e5f8a8200c2724c065032a047a703c5ed049101ee032807a8e6301940ca8e488d8f020c363439180d20e42363c1490d8e089a377c5e104951b1e37786c68d571c4439841b381aa021c703852303661aaa72ec02d06d9396e045819f1c9939660ca80c49caf07340f94e55870a127a03ec063008e01f2358c0431b3d02c635880b09c0f10747034e53808e367a728c3b300f9393e21980c49c9b10d40624e499c92047a725c0650242392600c807a9c8f186c2284e458e421a6a361c6c30e451b5636a80b09bd309646f44e4389e235e2720c7230e5b1eac3964e3f811a097c06243e3811e0f8a71ec05b01621aac3d4869b00ee00146f64e098162382408843e7811e0f9a6c7cd8f08a938ee0338261018938e61d1844e812b00d404a4e35883a016c19c8e349c6f016c71ac39d06e91abe35780b09c671cec22846af8d5e1a7c03b46b58d6a02c2718c05b025e0442717c5af07a138b634f873e8d1b016c3464e2b8d5602c26f6cded03f91e4e3d887930c9538a631782969c4f016c107803900e5389628f84548dab1b540ff4e238c5e0a4a6fcc6bb0d89364600980b11bf21a22378c7550de11c7e3cd871e9b1b189c6c8472b81ca385a35bc7110e551ab635680b081fb02c42278d8d0d5500de01b805b019e059403a86b701f938861af8d809c03073470046a98d3e1aa26f1c0671bc5088e04282228e131ec438446ef8efe1bba04ec0890486027270fc7a10e2d1a3e34787409c3b198c33e879f0f621eba373c78d0dcd383605c8e0c9bc709846f1474b8f621d2a389c27d063d1c1e38387bb0e251e863d187a08d671acc05847438f621d0a34cc31f0d321c1a70dc02b003207cc15f46b78d6e1eac34e4e19886e031270bc06503420b5408f46eb8f521baa70ac1c70ace080236cc79b0db11a7e3cd869e9c1f01740588e09022d381e06c80b09c071eec3834df1808a3652353c7ab0d4d1bd637a82829af3192c33e8d790f211bb63258df10eb90276026809c8dbb1eac37646d59c0e1b62349c05f1c1d1a3e05886930d691a1e36a86dd0d0e1a3c34d87291c051c9635780b08d1b02c435586af0d0e1a3434d87251c07380c03b4e138f361c92708c6dd0eaa1ca2707c1c703f9366e19c848f06f51bde0238d9a850b0a14058428181260a0435387ab0ded3836022807a9c17023c21880c49c0b381405846bb8f361aea704c6bb1c0f1e6c3574e058d621af408742858d660a1437dc68f0df5380e00383748d731ea435c4de780e602c46f3869a9c0309b403382d3040937fe3bf86c68d9f1c843674df39be61b526fec18d021d37ee3d486d48d871eac36147218f521c826fcc7ab0d5906ce34386cf03650576045815c9bef039408f4df58d7237ce3d4869a9be31eec3c84deb811a37aa6f7c68f0db91dd63d887749bdb1b74058868f0d6537ae134823882c3022c0b04de9838e07ea0b0c0ed02c11bd605886f51bcf1ea43554de580ce09b46f1c1cd04091e2e033826d039a081a34ac6950f151c1604581608d2f1a5c3824de183ae07643294ddf8b2a1992389c7130641377609f816c9bb70a8415e4dd985c619a26ebc2e50cd137560e980308d331a643894dd38e261bf63dd86fc9ba313cc3404dcf82160b223cac1f9058d1d3e3ca864a8e1b1d3c3ad870c8e931eec3a44dcd8b2219926e5c59d0cc93726263864b0e9a1e8c3ca4dc79b8a194a146c28d01893716015802d0a89370e13482349b83099c11b41d183a2073c17f4dbf85fe02340e78269046d362e1a28d8a9b7b023c21c834507cd36ee36a87a90de936e621f81a3093214626dbc39b18a936d639386bd8efe1af26d9c38b1b6315cc3294daf85460aea6d6c0b7017a00c26d5c5d50aa236a633e87610f461eca0e9c1d103a6194a6d3c06908720e226d2c4430189368e07584789b43193424e4d9f80c601ea3a8c7a90ea1367607281029b37018c1dc807c9b3317b43404d97886a11926cac06300f9364e03183b700f9364619782969b1f1c846c6c7a90e75362e047843907bd3626047833f1b110ea6219806907520cf41c54d8987f610c41ef4d8788660ec41c44d8588e211cc3288d810575360e33e831f0f5e1ec438a4d8183e207ac0184d7f8bda35f627b86809af7138c33683c90ba6131433e87491af31eec3d64d7783aa08d26bac6630a9635ce3cf875f8f621d7a6b8c66d09c60f242644d6f89be131a6b6c64d0b0a1604137820492b335b4180830512b135b64b68303158935ae337829b06020bca1f9c5d709d20fca6b4c1f90429) (q (ReplayFast.packedGroup 6 0x3d8440c4f878112023419482469f0b19fc1254f838cb2198a7c0cca102ce3192407c6590caa203a7bfc4f11c393df632c8e1c9b9f1e8433148418cbe373a3f1c7e3096221027bdc32904953de6044808b057206027bbc67f02fd3dd60598025023d3dce2cb86648ae315c43294f718f321a5430e4f6f8bc21a027b6c5e704951c2e3bc870a9ed71e643b185489ed3092c05a82969ecf07bc1264f658f3e198a7b1c08f01163d7274ec08f011a3a727b0c52b0a953d7e38486fe8d531a5c3d3441588ca105204ac08f011611bc26c4035806a01d435480949ebb11bc28684da9eb7099c0ea82069eb309847a941db83b607743294f578ca6077417f4f55810a094c3594f53839a081a720c42506720dec72083d086830d041b6858f06cd3ace19e8eb29ea310a419c856706f53d3e2b383789e9b03846fc4f4b826604527a4c51b0a0d3d1e0cb80c49e8b06640624f4384be08fc7a0c1cf04693cfe01681029e7b175478a4f3b8aa235ce6b986628c7f019431f4ef588de3bd22a7c52b0a9d3ce679680c501160bfa1f6c3ed07d631ba79bc6950f493b6676c83729e6b04cc62f463f80d21282166c4410d090b16162863f05993cce1958f308de71c443794f31832e06f2797c26306313cb6046826901893cae6de8d8b1e53177c2e24f2784da0812792c0f305f614343824f2381ba03846304e0981e61c1234ec6890d3937e602e8e08828b06340a28df902213c8602a80309e3f14f43294f1d84a607141124f1b8186081c00d8d949e1710e47854f19833a0bf413483189e2f13dc04d81829e2b14a42a54f138ed21d72788c46f09a93c3e07381589e1b176c3404f0b868a0e2a784c7610eed0dbe2f1863686cb0d9400e836e9e0f1e6434a86209e0b193c2ae47b38e8e1eca781c1ef057d3c062cc85589dff0a8c15f4efd8f321de42da4efb84620bfa77cc5350b853bde27983db09a53bd60aa84d487eb112c2eb83f49de714e429b80309de317c43424eef85160312264c4e109913bb63058eeb8c12031270fce1f06413ba613886168d97380c3654ee784621712772c28f0c69132623684c88f23017c3948e131bde1c9400581fc8d4f13cc26c41b18ada1dbc3c8409383621a9c0494ee3809e027a770c3751c8a01da76fc1991c99045e02e848f01be36d408b4edd8a76170a76dc03b07320dd476cce4500e93b5e13183291c513b560768e488a17142c769c46f09a53b460cd80ed02b13b3e2f684169b2701246c94ecd8336047a765c55706d939f62ee8e7c9d93065419681bc9d8f150c72f4ec58afa194a761c5450ca50d1e1a483470ca537ce6f981fc9d831d4c2834ebf86860d9a75ec43307153aee3a7874d09893ae630486849d6f0a8415d4eb5887e0e42759c3ab07153ac603281a101893abe352874108a93ab60d1811e9d57012c0814ea98bbe1722753cdd3063d3a962ef8d7c9d47183c3424ea18342098c19482d506313a7e2ed8e9d8c0a171a74dc2650c4e0a4a72cc0651cb13a660cb81b89d2f030c22f4e95834a0c62749c5e50d013a4614882971d1f179c1264e8d84c606947264e8b8bca35f273fc1a51cfd3a2608180e905753a1e291844e9d0b17841264e618e221b7a368c1a100ca3982353c6a70da13a0e1a1836a9d030b6c3294e7f84e2369273ec5350b9139ee30c85a280f7385c00c807a9cf310cc1c44e778866117a73ac62b0d01091612286809ce705e4204809e9ce30cf41b34e6b8eb61ad434d86b71cd539be0e981f29cdb0e9c03c4e6b80ee001c1b94e69891e045a719c75b1c65192e387864a9ccf0a8c17f4e65838e37ec37581fb044e0b0c731c2eb0631394634f80769c9f110419e838a9c730c6471bc2710d0938c621983909c5f17841244e2b834237da712c5d51add385638d867c9c23117431b4dfd8bbe1a026f6c5e91af936de13880c49b671d242624d9b8d2e192a6b7c67d0e360c821a1c3430682194a3ddc0731bea37f2040c0451b3d00fe12a820d019600fc04047b98e721eca140ce1106e9020604082808f6f017c6f646d580be1b523dac0691b651a1e03086868f63034c71c47af884238923d5c0871c5d1ea60308e1481bf109c6cd403781be00da3d1c0691ca11e6e0348e4e8f1b06247184783883e38da04ac08101291e061d38db680ef016c03b407380b601ca03ac05b00e901e602d80788b6b19ac2da45b38cd616ca2d8c66b0b61131633684c4828b020c0a241fb80be07ea112c0850449051e04181468293020c0a4437780c20dda1bac06106e9024e0408092879b021c1e6437380c20dca1bdc06106f50de603083788403017c10041fd80be07f20ffc05f03fd045e02e811682230174088411380ba044a08ac05d0229043e02e810e8797021c1e543cf810e0f3a1f9c44b07e5089e042822687a3021c1e842f38cde0bca264c66d0991131e33684c68eff19b46b742f78cde0bda17ac66f05e91d3e3d1874e8edb1e8c3b647018f461c02372c7a30dc91d863d187608ef71ec43d747358f621cd2366c7b10d991a2e3cd868a8eb71ea4715471d8f521dea38dc71d0e351c3e38e870e8dd31c7437447598eb61d623a3c75b0e8d1ce63ad87388ef31e343bc476f8f1a1dba39bc78d0e6d1d8e3c687628d231eec34847738f761dca3b4c7bb0ed11c4638887828eaf1c443ab47418e221d023aac7550f01) (ReplayFast.packedGroup 6 0x3b470b4fd38bbe15041ec85c29fa30a442f382969f9f08c41244fcd8c9a37841308206819b0e841f880cd083e12ac7c88e130e7e12c42274fcb810603840c68d909f9317642a44d338caa14a469986629f8f12bc25488309f8b118c1dd47e18fae12bc05c87e09f1b159c7c64fc389ee060a686c1c31a19088e36b81fc8193088c3788f54812703240494fc18e2217fa7dfc4790ca53ef60c8848f02213eee6ad83a31acd3ee61078d1a8d1302140e386889f6b02e441f4fb3983630841ca8c1c9d830194031818b03222ff2347cec10e4d114e34784529f631ad43ab85069f5f034410882550eb637e434d800300e53eb61d28d5a9f57071c3db469384b21a4a7d0cc55072e31427cbc5e70d013d3636c81fc9a1b08347cb41b5826206240da4d0b81760a5a25fcd0b073a343225dc3a71acd072e05c84bb0fae12fc41f41c9839607243484ee18e4e384c35e87250012044276dc52b0ba2152a672c5330ab53116326849e986f311461b4c938b52169c299855c990f14a42a44bf389ba39d25f7cbef19ca05a46494bef82d6059464344bb817212e425d87e097db06347a6481d8fbe2fd45f5816717e51f7e3ef8bef02d230423efc16b02ca2fb23eac5e50bb60f8234ec69d00e91f4600880051dc1041e08481071b211f2e17386668f8317ac34040b981723eb43e140b99f6e1f443ef82110f820e9c604844500d2018c40e80b902661f5476d87ca98130b8c7d040b9817206f405d806519760a5c6e58fb2903b148c09d87d68fbf1f443e08445017201a403280630cd20b8c0de87df18122ff41cd8523103a3ebc76dc59507811f7e3e887c10172018c0de87df0fae148c60c82e30f963ecc2ca8faa8fbf02e40de87d10f82111405d806900c619a4096813117ea0ae46098fb3041a0f042ce8297182d1f463e08445017201a4033806500c606f47d983c10b3a1f443ef8c01026230523efc06700ca04cc09d8cb88fa302ec14b80b9037a019c3e887d70fbe148c13e8cf89a2709f41934cc78916331a3eec3331db51f6e034806700c630cc3e3cd130426349a3e0c0b91f6e06f4332866901763ee43e887c31f623ed46e5859b0b2a0a5c3ef87db0fba09f42ea86210f0e1d7c79e820f0fae02f40338d2919f2118c0d687c11afe1f1a7d8c7c30fa21f5c33280bb00ce018c7d884ad186a1f547148dcb185a09f43ef4fb185c63ec27dcc0b91f6e06f4334806700ca3eb47dc8133027204ec64a8cb90572083c65b4fb98176019c03280631f7204c409b8c01181a2fc415c8bff041a303c7148c029f7302ec033806500c630546108bfd025a2fd415c8c13041a308c7148c169f6f0b9c3344fb19f6216547d9cfb31f6b1f5c25687d49f6712d425888229f631f2c7d684b11f5f202c0fc88369f5b12c43f84fa7901620dc0fc87f08f971f0c7d387ca980b04c46024c45841a31127d5c0631845325e0978135192d207641187d5035e20727d4c06900ce181c2c34fa783f21f727d2c23f05213e8e27a86809a2f08441078d169e0b17ac0f78f0505753e86033806505420b7a7cfc06900ce3e7629985849f37367c00d82049f331a84393839d06e6001c03a4f9784aa1eda343c68703f93e566e983209f27193432881de9f230ccc1cb83729f1f070c7c6c25d03f93e2e2278e519ca21cfa38fc71f0e5d3e266d6838a9f0f11041c54f7f8a76172a7bdc57b1ea53de619f83de9edb133c3824e5d9bc208120a4c4c3029138c602e81910d6537262388d57869a194a285c4d11b150f4e27983d30a15355621e85bb069a0f8269fc067040e009c0624d338f3e1d7c2a44d2189ca19b414d813f1b912126303868486ab17641aa4847877e38c41e1484586ae210e2958548902b11bc2698f0b09450d561aa8548902719fc0bf817d0096028220bc3db082d1ee62998f6c87e713a43dc83f2901f17cc29785b090130d7c1b180308ffb006472e47f58fca19a43e4881b0fea1f9c2d047fb9a4234bc2d78d328feb02d401382050f92206c3f287f510261fec6f988468feb1f2440d87e5011e022404687fd1012203c73e85e10b921fd4125824d0b8e149c2ea827303c217c430f88110a95203e3fb80b7016a1fe430b85f31aad202640787c910361f9405b80b5011e02344048d3f1aaa198c3cf875f102a185c42285af1aad20560478089011a39f42f085c91086093429385d5101b07842a54809816a009c10287c910361f9405b808f011a37cc40486171cfa20542ea880c901302d401382051be620246ab48159012023c044808d1cfa1784406824b049a09cc0f0861f1e7a20463b087889013023c04685f10be6202440847fd816a009c10287e5109220543fe8df383f234c2404c5e10b8d20166f980768f931f2440488049edb163c2ac4f678cba14bc6bc4e9d8ab6193c15d482f8a5235e2416c6170d092066013820490131f9433448078bb63a723ffc5e30d011fa629d860d0b951f9617387e30ffe1f943e4c4b70f911f9619487e48fcf022404685eb1ecd1f96044808d0496091c2e6867f0bda17842f581e10cde3de43f3863b0cb2202440687e50a960c0c2788da88fcf19bc331879f0ebe1fa47b0882d100e1f9a3f4c66f0fd220bc403c3031efd1ffe17387e3100e19647b287ff011202343af8f8703c220647bd481b811202341478f6c903317342f085eb1036))) (q (ReplayFast.packedGroup 6 0x78409e80e11ae21d343b0854f02ef12c4447403f8bde1a0427a84dd05460c3c0b182eb060e41fc6df82ff062600ac01781db057e08746e0811f1b4605dc0bc84850cca165484e888b11260a6401f80e18962221a01fc3c9096200fc77e8ffd121d00fe63f80e119d6339c6778ce9007e322263fcccf1996330463f8cd7007f0c7401f4d4d84de3972157c2a3055e05546df8daf1a9a13d41878307172a129c84582e8894f129c5a784ab11b1353625782af02aa13d45ca88d50962129484588fc855f37b41574a458d2a1c62157cd4d055e3dcc4008a650966388451e4803895e2d82157cd4d1ee629142cc82af095e200a522c4ad095e29126e7c5f11a9f13ec3424d4d860e431453090c514ae431452383c91a9a431486482a32176428414c88011462268c77a827d096628f46a78a5f0caa373c4074d4f8b1e194c6a7834b07c9432e2388d80a19312dc48550c5895e353618390c514ca298452b909d148e0f2453182991462268c13e908b08ce28f42248d4c911712c444548938962224a863c4b111e143162588897095a422c44250c38b1a199279bcf370c4138862cc82af8546428485d8ef50bc60abc158855b02a23882860c4710ca542fe1718ddaa17b1d2426344a7894e12d447950bb820207c415f50b989f641623c2c7690f0942de2768b8ca16728c413e89a2a14f07342c24f0188760f822acc53321650ac62f18f00855f16642f190a70ab20abc15888088c13182422d8630a16b09bc10250b3870a1602822c5e3208942c62f1855ea15f11b43bf50ad814206021b3c01b005e0d9a853d0a71b7e156a84cc5330ca53bd629c853721312dae2868ef491c72dac47150ab895e12cc25b88d896d712c425a8b6aa1532aac2568a98a14f193c29c907ea14b139c2708ba8a14711b45d4509f89662a3a471c90d095a238a20ac089011e02dc20a4b5596aa427c25484b3169d4286045802720fd427e5b584a7174542761f19069887641a284dd093032e05f284cd0950062425e0a8907ea12b0abc158803082ff06f40bf5093837a05f2848c0c30a31423e3d687491ae1423619f83e0a117166c3324a4b9496174c2e78a4c888f112c2238b5ea11329c42e78a72a0c329c42e98a4e8ab31564830855e8f7317a43dc50878e2a0c9a525ca6f0bae292a842d08509c6137c5c75085975213a45c250838a7e194a840d081175213944c6508189be13ac4c1507d8c9a41f283fc2ff04d208da4b1c96309be259283ec2030b1141ee59684eb12dd41e62f185330b16156283bd07712fe13a44c6507789e213ac5c75075a0ea2c5c2788964a0eb13a4275895ea0e713c44974ee58bce3b926b9c5d11ae6210a838c1e11ae926062778980a0df1d54394506d840a16224c0c4e109ce26021b5c05506d541ae2578b569703138427684e7170141a621e8684a0cf13b43cc50658ed21e72831c5290caa35d2830c64f1b7d417e1c2849aa0bb11742c98630a0b7197470e50598d0a17c42d850578caa198a6abc34b1aad2db633385910b3a2db282ac55d0ab616641b3505389da139c277897aa0a3013404f504f835a35ba826c2730491412e106831ea093174c2e88b96a08f0d342a250458a66162c2ad504386b234ca820c3590bb234ca77ec5d31df940fe1a2843907c140b6236902ca07b072c411503b8cd614ac81cc5d1206f36a42a55035835a06a44825003a006259a819c1ad10b940c62ea8d329b9f373c3bb502f88e200c2816c66b0a5e19543c98f64a057120c3a38764a0531d2409f84c8a04f12bc2598b68a04b193424d47b986c21ee2811c19b01da056a810c30f0409407e6e483e6a03b1d1c241501b8a5217547b547b38f66120a80cc7750f0e187277ec52f1df9235625888d4a02f00c4158901588e6194a809c4730236128a808c3851739403e70a8322a01b16242c185950711402e1b0855ca01312b42528b529dfb19ac77e50078b9e2f32802c25f052d400e0d588c8a0030754133823c9fff06b459d4b55895a12bc2528b5491ab12b425288d49ffb19ac2e8852b1df93fee5e985d517953e2e0698f8a9d9701547654f9981a63e627a4c4211e913f3e0d28f24822f064408b454f8ba2153a7ddc4451f7537761818ddc9f5b17847e7468980be1a227a7c2611f353d1e1cf8fac8293063c0a448458ba2211220bc4f3082d38462168f4e828b098c7a340e181c205123d7c5e51c211eae06b87ae8f5310a43d5413584b61ea206fc06101bd00de09a80369fe7075c7f94fe180aa3f826c6c2651b19203e2e7880e9deb13d477a4ecd81da3b3277cc5dd1df13db60cf8f6c9f9b15d47e64ff980863652739c04b1ce535de1338d768d0f159c3434ff789aa194417f4ff584c2082a7f9c2cf04113fc60e682089fdf17542a44fed8a6a17742ad4feb8ca20b7a5e4cdf500e90dde19983768fa310f413585bf0c2d1a1e3e88686973b11bc286849a972b1434788454f86b2153a5c9cb95173a175c2ea8b92973b2e545e485d917392e562e785d30ba22e527f4c91306b223ba7ddc39d1f751e0617f823f1b7d12ee25d878118b112ee1cf84ba9fcf0d641ab89d29fcb204430f4f6d81ea3db27f1c35914b93f8611f85571fbf073c0f94fdd833e3c3a6eec4e51bb93f6e32983431fb314fc0184fd7867a39e27dcc5771f0d37060ea8dc08f8f1f1c1088fb89fab) (q (ReplayFast.packedGroup 6 0xb2a05dc0b90176163c81e40bb9f3e02e67da883d106e008c05e80bb0c2e17c432a81cb0cc6208c3d286950172207c13e861f0b9a175c2ea8801105620d41b08535218902e601188370caa198c3d2876f0be20c247d3856d0f3a1bf44058649058d008e7da8023017220dc32a86630f3a1bf4184880b1f4e0b1c14d8307102d34b62f08ee68173019c03480b90b11008e0338069004616242c381cb10461654693c83f017301a40328c451f8d008e41e881f04fa20dc0118fa7017220fc418c6550cc61e9c38d863f861e425c40b40239f6a20dc41e80bb052e019c40f827d1a5a17cc41c80691a4e15940328ccd1a9602f401186610b42169c331848b1df214d42ee87a510621b9c31f850d042a0f7c0f0900a9a9701a40338d511a96159c695509786020c7a83fc5db22393b3e04d8ece9f33174483f4f6789ea425a66bc5d119ad210e2e88842882f177c20b410780ba041a770c66b1ecd381602e8e049ccb0964732441380ba3b82208c4130cfe1042140c56705023e3276cc3a3007601d236dc6db0d4201cc00281fc800704bc7cc839d0d7a1e3400780031db144d60418bec9e6f3cdc331513384fa360a898c8490c0e162c74686329c3f387c331512f861a0c2c062512da25a2f4c2eb8b9ea25b173c2e98ba08513093c1268289047901260248d94809f013c029817aa25735dc2c451198116022488c512982363112893c2ab202942a627384ed1681427e84f90a8a24b064c3825123832e05ea890c24d049e0a2c11e50f783e243da88fc2a11e3d447630185c4a237139c2768b8ea23302cc0bf511789ce28c288ac0b50521444e2378652a223030c148510f84be09942e2510d85460af2885c45f0c6944260ce870480130444004875a81bb0374088510784d208f2882c5af0449440e1a583dea1f30b7c0d08120a13f427c25c90f8a197436480a90caa20309b410350ff887e0e2a87ec48f17d94366150865282a713d423b815321b23c0426c50d989ea436426a83e102a636b287dc14f09a943e654784af153143de6c090ed185d345e15586529a2343b43294c2f81fe0af2612cc2f184a345c68850f585be43ce0788652a05b0a6c81650f18ab6193c29b8539057e43be07f8030a1db0a94153803085570aac8764c3d88de4362617cc2f187943b61568030a1d710d422f50e9981e123c62a47ed83961fb27d7c05f1f5d05f60be9092a1cf0b0415f82a105d130be109820d185d439643384bd137931266248d45042234c2871c14b02f5438623982ad0ca5437e0f7824ea1bb437458a84ad165943762598d23895e2c2a61ecd231a2e30f208ec11d094503a607480eb0ca5436e06081bc82fb06640be4ecf89ee3b3a86cc4f509a5435e5778df3137943560de817aa1a71fc44058df3106d4346745868109ea0f7a867c0ef093d3fde1328296867f14d42f082310b8a0cfc0aa84f50d063fda19fcded067d43362268447167d0cfe29a85e1046217142e4843d07be0cfc862c1ef0ab942f625b88de87ff0ffc3404ead86ae291252aca550956225a24dc49f1d5a126a850cb0714fa042c460508f843a423a84bc15509b1423e1e285b4a1070cf41c6507f8a5616c27fed0bd0f593f9617482ba9fc70d641ab8b3e9fb31aac1e64f618cd6138c8474f578ca63bf629e8fd89deb420c018414d8b260532710c4711e3d00860108e21096e2232010ce210042299272ec607109218cc74686309c4312bc0108db38962225a677c5150d09032612980c899d312dc25488f291fb129447e4ccf85d236ba454c4b111511d4e1ac8357169117be1ac835716810abe3b386e91ad103866d9875c8043038401082af14b901c6038821a81c303840108a6089af02c43a9850281c3038466782af0ba2008452b8a471fc622341e484b50cca28f42ca8dcb1086297c2f78a62829b0e142c340e1854642846748fb709ee333c2e88021061e0c4452b8cef10022234270846d096a40ec5228a3d03c20d3c07082bf029a3b340b8817709ad33be0108ccf19d213dc7498fb7061e295c18882a319de19ec4468a1708da28c453184b5147a199407085950532268c0a6820b14be09f408f85f303f231fc30b8d2c9b83174413e8fe51ec1368e3b38d718e360c7a677c02b212d333e0aa8ccf19d133ae3b08f3c99d30084446802109562942673c0511cad335e29585b2999f11bc1518f5720fd29163358da91085008618380209127291418f474590221882010c0210e89135e26b8410804300844494ccb8a5e19742f98c8983f215b2416c51910590086273802098ff14541c084a089af36f480f85150941115e21e8d5707cd05de22b80c4807f00bc23c4021807e35f42f282a321420c44010814d061e054408f81770962129444441778cca165463f851501720312010c3110546428401f8d7d0bca41fc17f8313004205dc27b8c890d0a135c6ef87d0991314440624177854641fc17f81db08d200fc15780e102ed31fe34284a10702185a070c2a31afa173427b80e120fe0bfc84d8313004203e42a7834f1e5a115c1c080810775153e2a784829117055484d474d8962230201fc03f0e8b12b425888848bdf1d743b9880e807f0abc6e5803e8a9f1d143b1884281c341fc17f802b01c105ce1a3839081c300bc23c81da807f224c2f7868109ea222c23682a30bde1a0401f8173057e) (ReplayFast.packedGroup 6 0x1a12810c50d1a550f9689d83e5070a0b6c484853b0c1a434a16dc3e521d2241447383590cfe210c3ae8773227e1a142519021034200b429e90c105b6047a89fc4fb0a1a44f607088fea1a70e1482cc65305b316246f082d8a04316ac47390e9120a17c43098f9907c20f2447f850d09a50f96874890511ce0d64898864d227611c423788ff07ca434c81089090a560f2442180e10eba13ec3b99058a0430e1430685e1111616242e581d504da40846bb43e5a1d2241489b890b227611bc47f847111ce0d646ef88d908ce0d9422483e5121235762f0888c87cb16ac1e483e51ab944ee2538ce91bbe2432116c22d05fd44e6306858085b309b416c8204a26f223400a87d90bce39742c9859121a544c68748905002a17342ec85d10baa239c484890b0a76406414e884907aa06947965127854a0aea874d0e9111a44762f581ef19c943a62c7858d21a7423448650c58892188284bc2a3212e22d2846c4b311b141fe8938030a0fb181c2c585e3226218c226cceb7057a014400a87d90612231c26c853d0a7e00c408d82df0afe44a226cc4d900a21f6400a865301d24304018907d070a42aa26cc1e10fb200542f8860d0c0e242448586631b82195c48284d911e534ae30686849a3f1d142a84d15888610ec76e4c378c1a160a615cd15186e30aa68acd150422083c68f4d159a2a084c6954e8d856a0bfa38fce8d0d090d7619a83cd0e3e0d72021c04301410386270846d0a560d647e483c901c140f629d907e8abf17a42af50198c063b7270cc08d04d63862641c16b02ca320a343c42d0d0d3f1e135823c9f6b19747d8c1f904891a6634c8d6a99c735141068d30990b32140b4816519213216642816b19c5327e64f8c709937326c6334fa7993a059c6544c9f9956059c64f4c9b9936059c6514f9f98de319c638842d03860ccc1cb8280905316bc414481990320312602c13b18093de609d813118053d9609d813117fd3cee10886da9dcf37841034ec183b608d2743c43b1ef139a60ea8579040d391e28180db0982056a6d9c1db1b8515d62ba86529aa30ce4212837497f704ec0988bfa9a9710c484642f585360bd2693c19f02b1333e0d18124825304a4636485b930e216c0d7896884cf0754133820498bb098414b4c3d88720d141c84961801a00443db485592c206bc0d6885492c323140d58960984b0e6c74343f38bba0fca111c6890445308e2f3824898130f6c353412381ca048a5f9c26f04152e7e0d0812493cb107422844d98a66432a26ac64d09aa13641a68f0091171a1441fc50d107b10ec1ef4839896e12bc44648379b66299241ac53b0b0520ce239849e90630b846ed482b86061dea3bcc2e11d6d02ee29587630ef202ec2a54823a03216c240fc50d18791c3638684c6902f175c4f2480b979620062ec8b9e8fe317942f682988fd7036472347db8926076a357c05b0d5d1f5e0468089048e1faa3dfc57b1d6503760c8848901b91ebe2158f908d3b107c2458f908c7f023413380c48adb109419c83728ad708e411a81dd0b8514b60c88e68880310c4200809f003a0f7a1f9c5350b890b2e3028632853b18142e2427f81a201da13dc6a100e909de29d8d2c84eb175c1f941f789ea222a095cf970041041e22283ba817b0e646b040b99b523f2202cc46f0a1a128a011c12b0252308a00ac7f10046005441f81cb1b96208a00ac0b9106e195433080bd103e198c3d2879d0dce1bf400a82731062202c7d38d69048a07846678816802b01641878023100202f440f81f70bce205c33783010c6a072c4118023002a166441a80b9106e195433187a108ba20ac2ec8bf30f2d016605c88370caa02f440f86610cc61e7437e880b1f4e1e943b781cb1046008c00a8599106a14a42b7856d085a1e7c373875f0f7e019c0318059058e0b1414f829d020e07841748c24820f153410b8215066600ec13a827b020e1a72122c29b058d07de0e58823004600542cc8835100202e441b86550cc61e7c2f885e7034e181441c40bd8046005405e85f110020a3c2f380b9106e072c4118599106a14a432a86051072069c3b5856d06123e9a0d3c5d10ebe1dd478a80bb8176335a05ec8010046072c4118ee508ba072c4118023002a166441a882b0bb202e482188368177078410e8248802b02e441b86551eca072c41180b9106e008c00a8775017a20042f3828f01761ebc2f88605105620e429785d30b6616c410e83c90492092c419824509ea027a05ec801017220dc32a86630f4e1c6c3d2876f103e008c3df806900ca018c02c80bd0be2181441c852f0ada15ac7d381f7061e205c1808683063e0c8413d8211034e317476090e908563ec205ec0230bce02e441b86550cc2198c3d3871b103e019c31982730c7e0ba486940bb8bce0a3c31940b98046072c41185931f51008e13f80230cca20fa011c0b91016072c411827f107a02ec41a85d5004617c403480630cb2198c3d286950c3e187422283bd069e1f5c79d80bd04ed02e613f80b900d2019c6048d270b0909fe05c81cb1046165441f84b70fad09de13981e1041a1f6a05ec83d004617c42ea86590cc61e9434a861d0c3e09fc3cf8775039602e42b087bf083e02f419983751c261cfc306844f10720fac7cc40bd84ee09fc32c86630f3a1bf43cf875f0baa3cec2a481e303ca0834324852d020e)))) (q (q (ReplayFast.packedGroup 6 0x21412e805f05020dd439187291c2637bc09a82c300da4564392406d819e01b4631868901b639228accecd18c2061c7998c6280f701ec63651578ace0ccc216837a83cf07140f34c938b1e17ac649515587563ee2409c5e51025454e0628eed1d7210d431a43f18cd60fc2471d0ab11c5347667a85231a39218642b84af10c145460288102a29f12c457a514d895e2c9287dd05720ca32d265ec4931bc1306660c8133197932d6294856e992b04cc09c813b192920de41c883695cf13d487d43f18cda19bc57343ef87e232d41f78c7487e30fc41f58c72923f247c2588bc09ca3034c72889e4a29706242458114818f107c291839b08a901d6211807480ab01541b64035818e00d28a4c3eb13ca16bc8a3c73d0e5a0f328a2c2c3026927961f589e480eb034c1d384551c5a01d28a1cf5b1eb2093241ac603106945066fc8413227f003c1b9513d9fea099c81e513b833a0bfa89cc40921d544de89b9139035e06ac4945139939206a4497513790e621a40d6884aa26303cc0ac47df82721f7a874c3050602253a869c2e7160943261ce839518a1425e20184cb1d0d3d862e98f609d1f02240468e8ea11b0c04807505d811202343774f818bca41727bfc0b501660c6266ec08f011a3dfa64cc64f0b01322e7c08c9882d3322c66e81691941399e044808b02f602cc0de4c9f89d60c0c33781ad201d32360b48c8c97df2fbc64f46c3811a022c73340df81be1b0c0a450718a7644e2826c46f09b5349e33585d309e21dea269c02d08ea1a9c69384d2963f139c4c644df89be2b84275895289bf139426f895492c7258c27584e5163d40a6046808f1cf93f76118809f04993f6e28e83249c3f14343424dc186b2210a40dc81b0f911a5e34b87709abb038c48346ed8dda1522644c5291ed529160698ed88dcf174452246578cb2387a31dc5151d7114f625784b7120d136625790c88967160c2c483850b5111fe32e8c8885c314ec30685c485b70c046b5831f043a4132111c1a50a31038e874890505c21834484852b0cd617c41119137121621cc07182db22621a0426e82e7118e09f430f87870ebe1dec2a4830506b2215c6be88e685c3223434284fb226e242c874890510e60b6c89882e1118e09f434084dd066e22d413b89090cd6360c18288571afa13d489e88e6866f19bc1808d8285c30cdc111c2e1114643a448280e305b644c448682e91f061a043cf87a5111a137423f8685060e13ec45a866f0ef60c0c42b8d7d09ea239c47f80e1044624241e28edc88ff1a5489b890b05b644c487489050be2183430f8909017709cc05d4457a19e126a19bc2e701c50b8607182e3121a33a42598873226e242c07190e9120a0b84463827d05c6243444682a122620cdc2f8860d0c3e242485587870cd6210c808834f06b211fc22b88e70ef63b3c1828856866f44dc25990e9120a44c416d8337111a038c0f082e305c2439c46384d91212211446c83850fb2005431d853d0a7e195c89480308caf012c31ec24d200a093a31dc2d30b11136615087d9002a14ec2e282311dba444c80a90c1045e22d41e288ff006219bc18084e102021eb48148856896721cc89b890b01c60b84463827d05c62434150888d05b644c43b1875f0ec21e943c386630c3e18e432b85f111e612cc484853b0b8a08c488988b511fe0c0427087968967038c874890510e60cdc171890d226e0b843b187a50cc6195c47991311216231c13e875f0f0e1884222863d0ece1ba40f090e701f212cc10c806b074e23641c29011077623fc1a784e10a9d12ce89b80e310e60cdc17082e32262242c463827d0ebe1e1c31084450c3e17c448687630f4a198c32b863d0eca1d1c0f090e703ea423447980f90fb200541c290110b1223fc27084830a7a14fc894834f006201141dd4337a26e242c874890510e6038c89887d9002a0b8c17082a1121a231c13e83370a563b6c6e08d750ece1d7c2f886570dd21e1c479821b042a188403581f5088a0e9c46c83850b120eec32691291fb6015402990e6866f44dc485827d21d224148988561121214ec30683370ece1d8c37487a5042a198c0fa84b30cae162446c838511e50cde2a8854b0c76198c3d286e70d2a086c10a861f0c42034c76c825d08461a6c38e86008513136c76884a281c7038c334890c81c70b6c3ec801501c6242429d860d0b8a3b7414488a30542194c1a58eb71bb601440e782a981d200c2144c2db01c624243068edd078a1a1434084fb099623fc111879f1f05088e26e874b08da1312071c2a921d22414295913101c6228c1508eb703c221cc76d87631aea1e9432b84d911e5038e44688b51aba43a4482852b0cd616ac89b890b05b644c42b08fdd0ec6210c2a581e100820aec16082a501c6231c340828902f2012c74440e385361964331879f0f3a1e9c38487930dfa1c6c6b582f5066e091484b8253038e038c13e82229fbb19643d286629abb43a4482852b0cd60b6c15488b506060c0442b88c706121a046be88a309ea239c32c829b11fe0d6423686ed10850aa687489050a5644c47ee86590cae228c47982a910e641c43af8d5d0a9541c63cf84d89fbb43a4482852b226241c46d74d5d83c236ba1f2c6a71fba134a16dc2db0bda223216dd137121643a448288e706b20f9446c846706ca11246b0913b1aba242489f82db0aee) (q (ReplayFast.packedGroup 6 0xd147dc4727891231da34ccc6918d6160611f8e22872b0c0434c41d783b608f20dac0d501a201be631804717d5003e007828118b9003e0378d8d001d01be62f804718c631e40988c5d0586160463d8c5f017e075c63881b50ac2081c00d802f00de36520ebc0bf03ae04562bd8206801f317c0078185017e2fac0ca8395019e04547a586bd0d4201e4039839f007231e46388f7b18c916063d7801b1b3e0e545f58c5f025e1df21cac19718c504565f5800f017e0654244848b18ee31c40cf819918c2318c63c80cf1ef636343dd803918c9003e05f8395001e3e6c08a9168872b045462f80bf032a2fac6cf801b0502081208ac395022a2fac0ca800e872b02fc102801b072a367c0ca8bea872b02fc102802f001e0e548bc8c78872b02fc105918718e202fc102801b001e36541338c69010a0764105818518f610b412d85810726011c63183b918ea122c06b9140822b04542b08c790af215ec63d8c71036b364c63782c322b610b4199839506ea1c9c0ce81a50d7a3c8c2968c76822b02fc780406f808e318c6c99179077231bc6388c75229636d434e400f817e003c730820a801f003c0d08c5e801f31e42bc8c7b0af631c42168beb00de003c0d28c7680df2fac05f820504ce0734632821318d63a445f58c6d04260ca4635400f98e2123c63d8561030a0b0c08a86c10d6e365c1bd806f001a003c702825b03691ebe05f9187040d0dde1bb8c6e8efb2fac0c281cd18ca00e43be8197034206740d28c6318be3c8c63b80cf091201cc6fa81108efb31941098c790efa31aa347c4870d1e1eba0cacf35027606546314d97891e0de26c6c2c318bb02fc0eb82048efb030405f86270af23a6c30b8f5b1d091cc611f82928d9f0b0c10243b78af631e20f3c48b18bd07162208390836b3a1c63441a384c23d64105916d18c9049e0238c6301ae0dc41c983b718de3e7c2918127018e186430d8c6b18ba0c6c0d18c5f0d3a1b3c0da41a385023d3a093c0410666035c20f80610e7e1d04709869d1f220dd462f8485090e158463b8f5b034631a404281c504b61a2c35a80db231a049a023cc7922f631c40238c7b03ce31ac6c68c6c83cf011c63d81e70856107c63b8c75077218946cb41e79b2631bc8ae8c67008e31ec734877d1f22079c3948c5f1bde1cc41618e531b7631928c8c347071536ee0e181fb041a31b46358d8d18f11bce30d80d904a209b41348c6718d21ccc3f58c650d2636ec3794dbd98f6030c211842d085e10a463a8c7118ee31cc1c28dbd207a11926dec50d1b79463e3da8c78a31b06248b4518b8d0631da8c4c11f18bd1b4e242848f0da53b560c8818f0316317c6308ed518c545968b28beaa30f15e463c5185a2de31d28c1c42318e9460603481a5087e3cb28bfc3b318f145f62d5823c8d7701fc1dc8c7880131cfc39d86bb001145ee1d9807ea2f30ecc2bd8f1b071545de00b808f18e631e46ca83b918ea0ecc8b18c70a2eb018c062517384aa09646358e3f18d145c673c916f875e31e28b6c20f22d731b416b8c669e430d0c790516998da0b5c62f51638736458a8b3c61b0269458e8b18c771b260fb463780d7083a367c00c8c250e7e384c2b6869d090a317c0d18120a2c7364c1f680d7083a147c227873f1c26458a734c25104a6095412b8c6918ce39a463d4e4b841a070c12a841f00c20364221843d18ee31cc0438e4b18c6062c3928e130736458a725c087083e01841cd8e4b0e52384c6f7872503f606440c782c318be3b546305165873631ac06c8213007201dc35186fb0d361c848b08c7b088610f463b8c7322c7121c2b6516198d6084c06c82570c360a0a064c0c908a9457e1948c6c8da7049c62f41d7839a075c15f41e7a2ba319c12a80611b2631bc1998c6d1ca6367c03f8c6500660ee40e1820d18ea107c06c869d1f961c8c3948c610da637bc0fd82c303ce0cac78c8c68a2bb011c63d826f0af23c06103801b1b3d011e780804718d53c06636832f1e61011e6cf8d9318de1df42168063003a011c632915d18ce01fc1c983b91f2231d43918e130c36036436e873f08a211541f483ef0a3631dc0cc843b1e0218fc2d58f1d18d1457610691570ace1ca46f78f8ea2b731d47eac3b900fd392e2b6877d890a122c62f81951c951c7606980768de7083414144ff8e66319c06c871d0e761df4709842d073a115406485610f150a0616b8c6c81930e7421687831c6a0de40648c7309fe0a0463b422584b6089437985fa9f57097c14886511d9708fc15f4e8784ce39861698c6c8bf30ce419a8c7118de0eb4024429585f209a411f8781052a16ac30786190bf231ea719c0851f55352e78c8c60900b02140438c6918e610c479646f78dee31e23f5c20d042231e46328beb0e661bdc63a47338dea394c5f546f581b209741088689873a1a1a2dac3fb1a950fde12a805f0de90cee7ea8c6c850b000400588048503107c142877d0e3a384c39d83750fd60cc4008833307d20a04637428584ae186c20f85fe850331e412b861b083e3a1c78084d10b563184765818d18ca317c1408c670ace08342fd8e6103f90a0616e915918d9032600682570c36036420f80610d6a38cc3a0871108aa17f4274833906660cec008800d01b2107c0308bd70ba60fdc39987370ee61e642da82850602032209ac68318f501b62168567038e) (ReplayFast.packedGroup 6 0x110463b84db18e631ec0c784c30b5e0da44f840d181a231d40548c67019e02ac63481c70836017c0768c610106029c06d8bd70d9231ec221843d18ee31cc0c784c307360ce405887250d6a1edc6ff8e130d56158c2b48149028e15b41e883cb05de0bc4246c48d0b5a390a364c1c7083603b463080a71f1a159c36f8e330d6e063c3628c770672161e21d8c7281a3033c0558c69083602a463380ed18c2029c01284330da210d46388c7b18ee159c0c78e32819f02a463380ed01e201bc0578c7518f610cc21a843118e2136c364858717d603440678c6b1d92318a2c3cc6100de31d42188c73086a31dc261843318f627bc7ea858693df319c0378c75086631c42b389ee8d931fac345cc6b046f31b476b8c78815702ac39d8c6c8157106c0548c6700be03b4630808301de029c05886b30e4a1ad46ff8def0eaa384c35580ab18f61a2c21c843118e231d42b386c500223e343f58c6b046e16ac2fd861922be0a5a11bc02b1d9608da362c41b07360dd2345c0ed18c2020c053841b0152319c02f80b11bfe1ad435580ab18f61c9470980db003200ac6398369047a0bac0a48c77087e10d46388c750ace0ce471a837517d60e4c6ca436998e631ec20d8083014e017c35a86ab0e4a384c35987550b563be41b484c318ee10fc21a8c7118ea159c19c85fb06ea11241e64369883600b400c83d1079e0ce419a83e918e231bc1b483ab18f102ae20d80db00561104221843d18e231dc63984c302920ce40554505804a007c00780c4884f009400f800f08360312140c5bb0ca502be00f8025001e01bc062843718e902a614080a881570f44175917c815300ac10240a7814e094401582051cc2029e007802504a2029c00f80c4814f319c12e8c7b087a31cc2208c710672110c63b801f179231d412c8c6904aa31ac05780ab0152029c12880db0056183c11b823d047e0bac17e8c6518c2070c26181490d8a1b243458757007214145f5851f084d2f2612e8c7b001e10dc8b947518b7a194a39dc2d522b1140621c81950a022faa19dc191031e317c19d8c608a03146c210806f1db21a6c35287510e821ec41f48d8b0982140226bc00f02410d1602d80690a361084037800f0e4a1d6c34f873b1db21ec43d18f3507d2023c1a284391b16130426b848507222f240928573003211dc68b4bc980b6146c037800f09ae12241c6c12118bd07661c68cbd18ee076428d8c7b03aa31a4017801b17920e2c3df839318de2fb4795846f1bc12fb6211844518e60fbc3d185af066a451a5e4cc7b18d210e41c08c730b9616bc39e87bb9b2a2faa39ec51b074e2d9a1c6c02f072230f40e2838d083610fc6398c7b18ee1cf463381d518d216bc63c83b307562fac63783ed0a360cd48a387b08e7b10fc63b841b18f20e4c1d983ab17d631bc1f6851b066a00ec3d88f8b0e7a083c3968c65079a073c3d7c5af18d11eae1d78e788d3b168463c468f84ca3bb4184829684ff084413f45038a3e062c638841f0d1d041e047800f0876041c131917480eb1d5c35b8c6f00de003c03a8c71083e031c34e8f91184a186c62f8485090e0fa463d8c771aaa048466782ad21e501d61c9852300de01d463b842103161eac227861b18f20fa463d8d8b0aee130461e84850a0501d6637852318f20ecc3d78beb18f600ec09d861b00e91ebe1c9852300de110403483b30aee3acc5f58c6f02763b6435287410f46023c73f47a380de111463983ef083a113a3c6c7a318f106ce244813100be021c0c584210a4601bc007825503661ad45f68df902c61d5c7238c608efb121426085028a5b09c40238c6300c6003c19491771dd60a5a1bcc20d0dee31920d1c39d085a068c0c88c5f04c6457c296856106f114b6131839d085a14b41bcc06f052e1864243851b1b1e0de2296c56718ce0b747fa41a3873a01bc216806104b60214058875b0d6a1af434d86b70efa1e342b38c671eb23fd463282c3007201dc0d18c5f091e44fc296478d810a096c216877d00c201bc3598def0d6a1adc1ce800f0d1a365c1bc8c5f090a068c633914502491df6030806f0d6637bc35a86b7073a003c2b087831b2e0de40088c5f090a0494161820122d51aee2d7860085cb096c88241358ac204d463382611fea0a5c14991430bd616841728c6c826b159c09a441388260dca0cbc19718f21a6600e87a2832f43fc0cb8581876e319a0cbc43f0712126462f8493090a43fc00786bb18ea065c0378c790aee1ed463d825d226a3c9463041978d7631d42118c7b1f7231e20c2c04701a704c4631400f801e31d40c2819718c606840ce81a518be3c8c63b81310912044436087571e9101be06980d700dd109e0238c62832b31bc7598c78801f31e40078fd517d5003e0078c6700be061463c8197034206740d2819518c6317c6308f2318ee033c04187af0b0231c421386990d7a1e3463684851dae3f5c6358c6f04aa084401d8de68d3331e40d28c77032a068462f819d1e46065c63180cf0f5e1604638842718c2020c0078c6700be06143508e2718ca1a640584427885e109c63d877d18e51a660078c67017e096412a86988b0306746308083032e318c06781a518ee068462f8f23032a31e40078c67030a02fc215848f1f7a3ebc87e86bd18d609643508c691c4e160463247af87260ed41d78c6f18e200ec5e48fbc8efb))) (q (q (ReplayFast.packedGroup 6 0x159c0548c5f031a020c02e80a70d661ad46f786b70146044463587eb07963e345f58011000a0dec0858de6822302a462f80ab18ce31b40008c71085a0634053808300ba1acc3aa8567065217fc30c8296814700040518c7080e30004638842d0156319c2b380a9027a317c0c6808300ba029c06d8bd705860ab407b846901e21acc35a8e051c1e1b546f786b709221fac1008011038607241ba86e100e103c60008c710152317c06d801f004a003c03780c518ea10d42188c77022e31ca055c02b04da398410240a3885a028a052c00118e2028e0548c5f0106063406d80a70916383a005c43318e900060788beb0002158405582c30152317c053802d003e00940cb8c6718da002c0518191031206340848c7718c6318421f832b01e603d478c814518d231ac0e3821103fa37ec34d819500f1002e0548c5f0156065c6338c6d01e22fac05280010ac20b0c02e80a7005a006400f8025001e07fc0058c6b0f360ca463a831900de4254088820f18f231942b985770ca631ec07a8c6101061acc3aa86010b561e02088c02d004a007c00c80a918be02ac05380010ac202940788beb03fe0b0c0078c6d001631ac1948319212a1e6c63a806f00ba38cc6348f1918c203dc04184730f6e38f435981c307261d5463282950711002e0548c5f18da03c45f580a50002158405380db005a06d4108800b0882051c1958c63025e1b6c35e8111090a0e241c982851c79051e000800b0afa110405381b5014a15840788beb042238cc63480ab03fe0b0c0168019003e0094015800f06323c6480b8c610712020c0a3400b814e06d405280010ac203c45f582111c6631a405581ff058631e413d83f70016020c18d8d4a84f700042b98c7b005a006400f80250056186430d8c75075e1eac23990171b6608f42f0868108ce0ff476e400b836a0fdc143800b1e9a1be20ffc26304d231ac63481b5042238ca0cbc3b7000103c68bf80191b2902960528beb08360004016801f004a003c0628f2d04e236f463d8d872305029605480f11e6a0292078c00118f215ec2bb8c6718f608442118c6b046e31d2052c0f1014a02b420d80010ac202a462f80a701b600b403c83930712121408886bd0db61602078c0f118ea044e2118421231631ea078c02d0836036c05680a918be1a6c35c8111090a45bc1c440ef9e5a31a2000c02d01de0e2c8c2802d01de0e2c1c980a918be007c012844500de03c463b811317d63cd400080ad031206346318c61028a31ac63c83ab18de3b64352874122ce11441f4850b07dd000601680ef072202a40898beb1e6a01bc2428c5f01b6044400086bd08461a8463d8ed918de455463c4113805a03bc24640f180de00b4077838b0152317c0c88421000245fc5f54001805a03bc1c58393072212140548c5f014e036c07881111bf21af4000827a81e302a479a40ef8152317c05380db083610fc21c843318ee31cc63a8191010e01bc0788df901de317a078c0a918be10fc39340ab8152317c05380db0156106c21f8439086631dc6398c750322021c03784891c1d02ae00c80f10f7602ac63581b5005a03c41c58561071202a40538f3502261af479d858081a7011c069819681e302a407886bd0d420b5c5f581ff18ce02ac635916f18ea3cd40da8ed918de1efc63c41ff85ae2fac07886bd0d421afc6f78393014e06140ff42d781e21b043a08393008e0ec41d68c6318ea31bc29187a300ea07fe0558c6a821f043c03b4185842209fc087c00503f503c60548c5f01e202b40c4818d0156318c6308c6b008e03cc07a8beb021e319c1088113030a4612089c0a918be036c2428f35022506160558c6b014e00b41c885611d8a07fc63d86df0c363f02087c26d0a0903c60548c5f01b6043c077c1851e6a2faa055c2630a0902a605480ab01db09c463d40d19b3e2faa055c0a90156098c63540ab8156319c01580ef01e231e463682d70aea0822055c019015608443f58beb0f1a31c2055c1b501a202a406180ed18c2020c01680ab18ee10bc1b48beb079631c41e88561091b45fc1c543d1879631c40da8d0d18ca45fc03e43cb836a159c6868c650e661bdc63a436981a2017c0768c610106029c3928e130d6637bc007836918e2159c7c686d500220b0c1bd848502490da606880ed18c2020c05380a9018603c4077802d029206561c9918e829338f4357856100760652055c02d0156108c2168c7518e212648b840ab80be06d406880a901da318404180f101de029c01686b31bde02aa0a3c3931c7902ae061826918d2071c7c680ab18e1034605480c301da318407880ef014e00b400f80250146063c0c38c7718c639fc023814504da31ec5f58c6b18ce08440558c71019f0e7c34340ab893202aa058c39b0d0e2faa055c3910ca615cc63c40a9804a007c00780c50152319c02f80ed18c2020c07780a701b600945eb841b019e02ac63480d106d231c42d68c7b0da2110c21e8c7518ee31cc0c784c307360ce405887250d6a37fc70986ab0292051c362856d07a20f2c17782f10ac615a424645ad8fd631ac63682ff1d410da606880a918ce033c0558c69038e106c02f80ed18c2020c05380db087e10e42208c7718e631ec0c784c30b5e1ad436386ab05d61ea42fc8beb042231b47508c6a81a302a463380cf015631a40768c6101e20344638843f0872) (ReplayFast.packedGroup 6 0x39a47ea8c7500de011c631807b18be062402e84230c36034c6388131018e122c00440a982620e6c05440d38be2034c0428c6923021a12069c3b300f6317c07880d318ed03c67ea8c7500de108c03d8c5f00ba03b46358e69008e318c0c486b50eae31b40788c670766186c28f845307d203cc6398da70efa362a079c0ed18d63f5463a807b18be011c0d98c6281e30ecc2bd91791e363fcc1a490c1071d03b603f8d9318de3f5463a804718c60ecc638850322c631dc0838c7281bf000426b40a98312122c209406198e2319c0308c6501be31ec37a8beb18f2049c03f406184aa0184037841b0e6631ec21e844318e631dc0438339073602a43928e13090e0dca054c001001e062c0c88c6318be011c2438beb0ada1ca435b8def0d4a02a408740df84e6392c8b240db98f610f4639844318ee0e6c19c808700c201bc20d8001001e0754634825301a21c9470983730da6123c8b440d19daa06448b440b18162110463c81d9022902c60078d3e815f000479a8e1718d902ae1088255036a0004007869f0db201e40c28f3501530b0c08f40a7867a06d422a8c790c36455463d407598de00ec1d38445042201ac8b38e5118e601d41e18f0a80eb1a943a084391e163acc03a8c631e6631b2052c39f074a31c463784331d65028e29a855c80ef00e412b81b50d0e01dc633869b00ce1bac00782571e3a1a1c634863f18cd00ce21b8c79001e028c63c8c6d046e31ac0528fd517d6095402f803318c606d421b800f0276029c05483b518de00ec13887c3018a02ac045818718c102ae21b800f018a20140088de6815310dc00787ef0fda36da052c437001e020c633821106f22faa019c437001e011c5f580330422028e633808384de15e469f4033836a189421b80a3006631a434d86eb014a319c13780828067011c5f584370002029c03c80771e6a00cc01d80391c9231bc63282d1076a155c74140a7874a0e7c6378c710aee3aca052c00f1bf61a4c2b082710656185c2d58e648147011c5f58625086e003c046826b1c32396403481cb18be31c479a848b00f239142b68c730fa216fc2b085b506ed020e00780670af218fc7a9861718d231942d58f1c80e31784127401f8e0a3182008c001004e005c014808f18e631e42128c710aee0ebc7c44003859e31b2000c02d000231c40088c6101e603d4001841b085a10ac2128c7b18ee31cc268828107cd000e00f8025001e020c63b80af0006369463d4003810631dc05780a3014a0044630800118e202a462f8019003e396c63a807118c6000c068407180e202bc0418c77003e004463080db18d6396c63a80a50156319c053800118e2159c01280471e8a0cb41cd8beb0876444414b8e11041e31cc30c872918ca1d5411f87af0bf501c6057808318ee007c0088c611cb631d40008c710156319c2b380a3014a02a462f80a700e2062463180470161036e0008c710156319c2b3808318ee02bc05180a50152317c053801f004a1fac038818918c6011c76f8beb0dea31d2057c0a50156319c0008c71015e09c463d856704c609a46358c690fd61bcc3498c750dbe1adc7a8915718e6362463740af81da0044630808318ee134463984c1014a02ac633800118e2159c72085af04d231a2052c00118e202a40f340a3803e0094007806f018a10d463a40838056020c633826d0d9e020c633826d0152317c0c8800118e2123c0088c6101ea03cc05380db0146383c042808718d231cc17e90010b82194a051c02b01e2158410340839a9e020c63580a918be06440008c71091e004463080a701b6003c13280af0146383c05282c318c60cb418c81510371028e0088c61005a00ac042808718d2028c63940a5810631ac13280af0152317c0c8800118e2123c05380db1bf204bc094852d17d5020e0548c5f03220004638848f014e036c0da808317d6011c63180df18f602940988df8814b00ac042808718d231cc05285bf1f8d037e0da80a918be06440008c71091e029c2b387eb00e1029600882fd18c1020e0da80a918be06440008c71091e004463080a7005a00ac10880710ace31ec0418085010e31a4639826b014710f42df823d02ae0f9a041c0a918be029c0c8800118e2123c06d8f351bf101c63c8896106f50046038801118f6007c012800f04ca02bc062801118f602a462f818d01060004638805d014e106c21e8443086e1ad46398c7718ea1adc0514071802231ec0548c5f031a020c0008c7100ba029c63581b5014a1ad435b8071087a110c21b8c7318ee31d4051c339091e0e6c1b9407198d606d40548c5f031a029c041805d014a1ad43ab86ad0dba028c63682c300e2004463d868318ee037c63480ab18ce071c0008c710152317c247801118f60634053802d001e142428384c1098631cc1f383df0b5616dc11382eb06320cac63186810a3e0ff463a40df800231c40548c5f002231ec635868318ee123c0da818d014e020c02e80a50d6a1d5c01685090982130c63985bf07cd02960088c7b000231c4215918a814731ac03881b5084e0292038c0ed002302ac63380a918be0634041800118e2029c2b3842d002201c463583cb03fe2faa038c2630023000463880ab18ce159c0548c5f01b6007c012800f00e2004403781b5018a31d46358435086231b463b8c730652398c06f4011800231c421680ab18ce)) (q (ReplayFast.packedGroup 6 0x13040a0801e80cf00146388433002201a4001800718ce09540048beb042206d400780671c6603ba033c003000e319c12a81b5008e31cc043800917d600440028c71086608440a48c790ac20292032c00500cd011e0028c71086601a40048beb0006001c6338211001e3cb46348c79075e3c2c2b080470d2631bc6fd803b0d360e9413f4011800a31c40898c750022019463d842918e645bc7854065801e00146388069002231ec2148c731c16106c7968dbd22de369a008c06518ee00146388069002239fa032c421085e019463a4061858600040078109231100160028c7500c201960198c7a80c300245f58003000e319c12a8211036a033a002c3710006001c633825500122fac10881b5001e1bd4030839d083e31ec0368c69011a09ac062806518be01bc3de805b0eb61c943578e6b0d361b640028079021607ea036c00718ce00245f5800304221bd463d837100c209c4036806f18be3ac40458c61031e462a037c191231501b60038c67038e021420f800917d60e740018255042206d402d8001001e1d6c3928e6b0d361b64242807903f6042c1c6400784da001a033d16f18e1011e036903d0b69002e1598f20800f019c001800917d6003c0038c751c1631cc0238c710016084c6328e0118d9011e0038c7500ce003c21980c5005231e42bd83af1d79002e0038c7500ce000c0048beb001e002c63b84350c7e0314634803318f616bc023839300ee31947a98cdd0ff1011e0048beb073e1fba005c00917d60e7c2128087000e31d400181b500122fac0198c7b04ae034434686af0ac200e47a98c64800f31e4001800917d601bc638841f001615842bc8c7b04ae186c03d80070426319427f85fe800f06d40048beb008e001c3c187290df60a0a03dc61b083e00245f5839d036a1a6c35287210e820322005c06f18e2000c139800917d6003c7a98c650072084c02386a30df6458410380db1a7d000e6358c7900061a2c63a800b18ce0984037c57b0161002e3458c7518d6000c034800f0106002c211841d18f631cc132808f0189002e6368c6b18f2002c63d8329018d002e6358083000601a4007800b015231ca005cc6b001601ec63482590d1631d4037800917d6016c05680850d6a1c4435d40ad810601ec63481c718da31ac0018069001631e400780ad04c60ca406280c7052e023c63d861918e616bc112408380f631a40e3825900122fac636868b18ea01bc635800300b6106c21f8439088231dc6398c7b01061cec0c88c5e8107021435986f105c901ee0048beb010631b41078c6518d60ca403d40838d1631d40378c6b000601a4005800f18da034c71f8083083610fc21c844118ca31dc6398c7b0386021c7c7825d1bde03b43db40d398da1a2c63a806f18d6000c034800b18f200245f5805b001e31a404282590d2637bc13180d3018a106c21f86b318ee03b639d8e3118bd034e634808f0fee31cc2b985770b9631ec2d787f881071a2c63a8c6b000601a463c800917d6003c71f80d31fc210e430c8c6f18e600ec1d18e50800708dc001406d876a0fec2304003800631c40058c7900122fac0078c7500de0e7420f806d18e638d4709873f010631a40468e3b18ce457c07686190c4e114463d83ed04ba03cc7f0820f18c9020e8af821d00da31cc638800917d631d41ce800318f2003c0878c671f9a098469f80831c76172c14b8593105231ea087c00b00122fac71a87230dba31e40e380c705ca31ea036c06d22be041e131829681db003c6858e3e81a7097c398406d8006003c0478e3b18ce31c4636832918f2189c63d8c750c5a1a040048beb04ba03cc1078c6500f631a40d18c7718da107c1ce806f0016425c63783330fba01b479a407b84be3e92001cc71001631e40048beb0186106c069867f01da457c0638e29052e31ec63a861900f6319c7e6914301e2164c2c5810718e610ec63b81a318d23eac0018652820f00245f5839d00de38d4709873f13ca114463783e906c901ee20d800917d60974079820f18ca08fc63481a3038e01ea079c00917d601bc34440f184ce378c12640eda2be4442069c0c30d02457c7e8407b844a31dc2d78586808f0e7438e400b8016319c63c915f018e31ec2b38c71008e01ec63a862f0866119203dcc7922be031c63d800b18ce159c6388561008e3c2c639842900d200245f5800f00de01ec12f8e3f05220a5c21f823f0c3231dc632820f00720e9c28d8eaf0e3901ee0378c7922be031c63d800b18ce159c6388561008e3c2c639800917d631a42d7807b18de0cf475990ff018631dc7e885c70e7901ee2d78445085200ec1d183ef066a0d748a485471cf5011e1c9800b18ce31e48af80c718f609741d783ab18ea31bc023807a818f189c7fb407b801e01a471f8c6900f602a60478263018901ee63a800f17da148c0de8c62808f10fc21c8c7718e6021c1d58c6f072600245f5833b0689002e2b08c7904c23d647ad8ff5001631d43178e29052609342f58dd70d39002e2b08c791eb631a4007804718f6098469f800b18e200245f581a318ee04d4316807b2286444203dcf590ef23fd2023c2611a7e02dc7fa80670d1d002e13080b10015002663c800918f6011c63883b30d323ee2023c0ed18d639a47ea8c7500de011c631807b18be003620f818902620e6c24580a9001a4502004c0ed18d6) (ReplayFast.packedGroup 6 0xccc4be84eb171900e601c820f1f150da60ce82fb22610aa61b48da080c7018c02282a887eb11bc24e43ef895e2afa1f6c17b030613d488443e7935e12bc4db43e58bae1eb21aac52906a90f4611781de879f3fb41b085a6828b051419043cd835a04fc1d443cb9d4e3ed21dbcf951f690ec617a8f5f1f69057e0af815d204603d401680c10716128a1d6c19f02b90ea638382f4873b443c14b438f896212b4429433d867a089c1c5438d8896188212ec59304b90e263068edc86f704c45f84379926609f44ca43778456171a07bc64f0c9a046c07b437595ba176457b43738baa175c56d4369a1fe31121aec4ef027e11b438682f4869309b47f5434589d6413a19dc65521f50ce657a84eb12b50cce27484f113150cc614b8246865b32b40118cc4865744c46e3815885fb12bc56c42eb93c617544f342e5920a174448442dd85ba2d0425888d285bb12b425a88e685af06bc0d4895485a311bc2868b951da21272167c2cf1226174448e42cf8baa173c48842cd91d21754477423d847a2ca44c481a912110ab648588cf035a217a14ecbc31ffe265214ac6051c3d0a4e32881d6844f145416641c78a76071a06bcea5044d003606b800c85230b9c733428787ae134a0ccc1990379054e0158152850b17b46e842838b2220d2140c53b186d09fe1478c2281bb04b406e427b8bb60a720cdc5db203105860cd816084f30ab487a426f8bce4482132c7d521a109862f1905480bb01747e541538032054a12ecfa91cb9096627483f484af174c6bc425580a23752129c253073e0e6c1cb8c4e84a7094c1d283a118a5094e6ac83a7189908f611e81ab035e25aa11ed033119908ee337908c846f09e42fb861e825713d409542279afe0082112c27d201d08162888eb88387070c77240778bae01da100c29b108107fe272813f1ff907f6294847e83f70c1489941e78a5217646d4835483b3068416e8df683ab144c34241cb818a144475141c98a1e2b9a0e3c60d1dba172c2f08d7683871a0489c824e837314ec29f823c836b0f6c1f284770206014c02584168367235425341a3893e039424d41978b2e063a0cac2df04da3b9a0c7c5e30ab5063644284b11479062e1718eb6831304fc18181a91bba1b2c17a4185827e0bd20a4c52900e5051e15090ca825f17c470f4117895a045c41b84b1025e22142cd888e828b374c163412f8962218c2ea84b109ce186433482e705c62214441887f053216544488529025e07e4440831104162f840a28305109a0084752888708961d1403941459e0e1dec2919086814717740514117822e20da09ac66f05361e4a097c65d0a521754337830105361eb480d847b0d2104a613e899c822f12c408b41278a1a11bc77b411d8f121db423f411790c609f47db8882801300243268c08822b174475641138af22fca088c6130d09043e1b0855e821b24e4180893681e73f9c07989e28217006c0158102821309b474a40f39fce0d4c4ec40ef820203fc77e40ed80a63a0a075c66f1055037e20c84f307ce104206dc051009a0602069c3590a9d0346075902e819f3ec434b847e819316cc38582f281630a8488f8ef4815f3bcc0f7800e815b039c0ad409f8096027a055d0cd088e2e0a054c02f046a08ec1358fd2814f0f6c74f40a58b223972042c085014a305c1078cf8814b084c1068c14810b33d4609821119e5020e2f3881280f700ac00c81f280f31784118824c80ef112c30e4069820201a203ad0ed057d01ce1ac8fc880df0e147ce406d9126187a034c1ed1dfd019e28b811c80cb12dc25584b11745018603088fd121901862578ce880b7239c25788f0808f02fc103403b8baa14a430e88110a9100ce6028c18803f0a9c07f8f02802317cc30e400f8bd61572004c3db1d51001e2778b1e800b022431382651c760c3414b4003833a448a000c00518e200cc000843f067631da000c00917d6007c79a800518e200245f58003000e319c1088033003e317c00780691e5a31a400880010d3637ec6f4810d10dd007e00880de800300440008c75000a31c40048beb0006001c6338211036a007c03c8c6f07260cf41c44011800231d40028c7100d200245f58003000e319c10881b5001e3cb463480110ac21a4c6fd869b015e39b2008c033000231d40028c7100122fac001800718ce08440da801118be064463b8f35074e01e463c8eb300e90046242800118ea00440028c71000e319c00181b500122fac24c8c77015e0e9c28d8501015631cc39f844f014e0fb2019c03318d200146388069001e3cb40008c7500220014638800917d6000c0038c67042206d4220843918f631cc30d808707ed00ce0008c75002200146388003000e319c12a800917d608440da805b010a38cc7aa87250ac21d5434f801f18de0cf40198f0b1f0e31cc63d85af0c3617f2019c00917d6000c0038c67072602aa00fc03b07461c72000c033000a31c4219806900122fac001800718ce08440da800f00ce3cb463480010ac20ea4637803b003e1cbc34f86d900e601846f4401f80ca00146388433000215841c58331008e31cc63d800f00d23cb463485af00220f341f48e768003011c6398c7b000a31c4219800f00d201940338f2d18d216bc0038c67038e0044001825500122fac10880010d261b5c36f86dd0e5a1c4411385fb05d6186423083e9079e))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac3068389038e1fa426885e11b860d1c3ed843f20190b6626b816c807f00ac01f416d82da0a062d490710502362c0e3416d880e07d42cf80ab0c9a0d9416c867f04ee0d641e282ed0b862d7c341816c878b440c2158ea285b313b40fa859f01561414234836504ee0d641e2806d08860b645bf8b770caa14a4376830905362a5a16cc2d90699110e036844319122dda221c06d0886406c587444380da130c1a643c589da02ac2cf83c50d02178413b8a4314820d6416cc2d919e10f161808b0d162a410c58741f583ea19fc22183c48a1f143c2ea806d2265143e18090d28a1301b464443c589ae07d433f83c5088714ec30683891b1641621e2c3c5080f101c5a543c583ea02ac2cf836504ee0bb45bf84af16d10bb6177835919e21374236850505da0b642338b650896358216cc06d0a52321c80d82d90eb90bb61ac82ed069b2de4178c4af16c90bb626e806d0986437216cc06d05da1a4432a865d06122a6212dc3031c3907d60fa8d8b04b641a41ef834d09ae194c30682d884b7096c7b78a3684b707d46c5825b0b5241c212dc1f504b60bbe8358b6084b7096c2cf80ab06ca01b423682ef15a62dfc5bb8b710ea619542948cf11a820bc437642ef84b6138c2cf83c506ca01b413b835919e2350428282ef04ea110c5b2425b8b721a020fac1f50fd2135c12d4439860228b212dc1f51ede096c51b43c78caa387212dcf6f0fd20d9451d80ab0b3e09dc2d5806d08da0d646a0816d19e2357c1e3850505e21a0c2e58d650a4e150412d86ed21fe356c2b284391aa1141656a84af159909de13b8b7289870c0480d444380da406a21cd06f0c0110de29486ec880f12bc5a04277895e2d8a0fac2690d021784760416d9ac6357c2618cf082570d6480d40ab8bae17645b8406d80da19ac0b68509162202ac28286450c7219d41878a9516ce04ac4bc81ad06421c5c38082c9201204141fa416d815601b414a81b282af199469585a2828b078407c8efe824b0054763406d8a0a0c4c18780ab0a120a8c036814502ae3bfc03e812508de0fd470f8ecd0ea20bfa092c8c1214204945ea813917b1055e284814502ae2304055850500da141c58289c516260c3c53e86450e560ae46f883f5160e42844208bd517b61c0c1098695083e2c2a0abc1450a12055c3348b1482af198428481450a0a0c3c53e806d054602ac3228639138a198c3ce86fd058e07d40fc8b0f0c1a14ec14086530b1216a42378442828b01b42828157028a183413b8a42828b2774282830f152e01b415186450c7219d45bb81f9058e051437f88e10d9a06bc0b68a4282af02ac03685070cea055c43588d304fa0c7c38c8695083e23620abc0ab0a0a141c187867502ae09f418f87170e02101c54780ab0c8a18e41648841020a2d3c1fac50d07e9101e33a827d063e1c6434a87170e02141418780ab0c8a18e420f81af1516051442081f9167a40845a2416d8156141433986751df604f40aa8973035203ec0b64157802a02ac28285070d860a8c4e9840704e626747d68efb03da07a40ab8e5f0851101e33a831f0e321a5420f89d680db141418780ab0a1219ac322867516222a545bd806d1c3e2d4c4ed827d063e1c5c380884111bd01b63358b7b0a122c442f8866b0ce219d44ed827d00d902ae21b87170cda2d5c2848b090cea0c840d689710cda2d5c40180150cda14141878a8d062219ac5ae80ab16be176c20388210b2e02947458b5913aa082c5ad83651fc607e45f14437802a19b43358b5d01562d7c2ed88210a0a191431c87a10e02198c5b080a5061e27545ad87951519101e00a866d0cd62d740558b5f0bb610e441084370a0902ae21c8685015619b43358b5d0a0a09cc51d85e1046234b434083f70b8e1504203883c815719b42828439061e2a34342861916ae1424584866b16ba191431c86710cea0c7c38b87190e021a541648621020a02ac7e98a3b04ee34b487f84a5188a2d3221cc66d0a122c243358b5d0a0a17c4306860516b62d7c1878a8d13aa19c4320827d087211fa285c5411079142618385048597176c16545078bbe3742282c66f0a0722b42588acc8a0335fc51044ff95ce38e2179c6850be20bcc32485b289cb44940c144d78b461992269c2d304cd048600a810121dd03ce2c680f281cb039409044d18a76178489585ca899b07bc2f58e9c898319b470e44a78732343a248c4f90d01123e0428f79027604c47b2820d180100563f084b10029123660b81331975121e1078ccc890b09f46b44461813611562f6824e88a7078477f40b98bb214a405c445186020bd2223c5d91c3900462e78010882f14ec3068588846705541198efb082e3d9a119c651084e08cc17f40bd888e316405e8d66889f193c32885851a9a3262135c5c30b9209ac760429384d20a4a223cfbb21923152221cda71df1110666584398f0a187a0e6c539039a156a21bc3110c621a141898e4c88633ec43549056885f210c7848f9882d70694342416582ca322a0b4c5af1a8505960b4816b02ca3202216c17b00421c12215c4cd0876440a032d0c120fd0186032806087ff0ff41ff44298ca6109e23b8475006110961a5911e88470394706812088430a5c0618464883f175c1c6441b8cda138c80d4419881a3b8a20bc3dd2129104e274907287f717842a1822f0b890fde11886ee8667) (q (ReplayFast.packedGroup 6 0x35c06e81b316d60b7407084b111be05b446b40e196ce05b45ab40dd802a01a436182a30bc208c477d823302a2049406e85c8819713cc5ca40ab824a34b2053c0f3039602ac06580a709e60384237850d052a21240ac827481c3032c05384f309ba09ec28181cb0362238c055827703aa032c28180ab11c6072c0d8827b014e137413b84a501c1029e0e580cb05a209ec28181cb0362032c053815701c209642528285147109660658503039606c413d80a702ae038425281d5967a2d4c0c2c3590dcd0386070818482b306740ac84770655029e00a827b0a0602ac06588e30bb6201c05380a504b23e5c0ea425980da2d3c5a085ef16ca11ac2ec82591bb22a3a13dc503039606c405580cb00da2c344ba8b6304fe13cc5a1827b16a20a545b785d3068909de30286850a26132c13b8e9e84ff072c065827b05a22d4213dc4a516c5072e4718fb70156032c74581cb09ea3e5c0ea846f0a1a387c40f884909fe3554740881483ab129451c41cb89ea3e5c51e40a7802a181440380a704f6075411581ca84f7179430283db014e09a42b5427589b640fc5ce41ff89ea3c320d8c30106062572094c13d172902ae4718fb70156032c0948285148504a6094818d8e9a2c2a0abc4ef09ce25ca094c18d0baa140c0ab8128831b28fc0abc0cb050a02aa094ca3d09ce04a419b40ab815603ce7db88e2815707d485480cb015614340d940ab81561754065850311c601b434285f101e61dec38a81571ee20614225852306422c120c2c5ef0dce2d9a079c5d5060210e41818b05161625741ac84f50d021784588852b0a92204403b40ab8a062c340368b4309da0c040558b710ef61e1c5b180f3083d03861428a3c8197238c7db818d11c6032c0c285e50a0603846ec827b03622c244b88b5716b6275454681ad076d06c6036846d044207fc5878a7d138a2574294829b0cba07e46908dcf036107fe0ff827484f700547bf80a484eb2d9454983cd12ed07fe236806d0a5207fc09f8275151e12c444e42758536197432582f483ff01b44958949053619740e1cd9b1f6906360658e8b030b238c7db88e3019609d40c680e100da06145ac8b5f1612070c5ab85d506890616110818503eb2da425888e0830b17b434084dd1afe038403685d50f5a07d4701818500da2574899892a83eb11b42f6868109ba0384036877b0e2a376453e81f5151e26a40ff827d1fb509d65678acb15a62ae42ea84e100da09d43bd8715144209d46bf894f159a06b468989ba84eb140487441f5942235fc4a441c392e235fc51d419b8bda026c12640bb8d2a175405d861e81c310e42f680e081e709f44ec40e186020c0c6be895c8197032c070827b05b203cc5a38b3f15922d0c176846d03360bbc5a2419b83ea14ac32e819b0be2070c34240f381c2032c13d82d904fe0c2400a80f305e220841ac85d900da2a341778b5b04b211ac13a42f186b217640b682f11bae2a52178c46d00da09645ba82ef8b221f2a13fc4ed00da2d645678b6f08da174c1e482ef04fe0c2454842ef85ce2db213fc52f04fd0b6630285db100e1a1410f82811dca10d40a0427b84f60b72147c1e103150a06134856b078a36ca13fc29b0cba1d3c75d8777217109ee07080cb044209ec079827f16120c045ae835909da1b9a13fc3590bb213b40b68b1104fe37345ba427f86021422079c0f3159509ee3028685034a087c13bc2691bb20c62110c8db09622d8a10fce9f0a1609ea070c0e1080d070e295806d0d221d7476d81e1146e179c14781c283eb0a6c176419b80da1d3c34887770eba335c76d821d03c209fc51b41918c0e0882070c0cb0a0a064413b821f0c0e2124184830b03360384177419b8bb614ec0cd8d151b1607d41ef421f802a087c4108b61095209d65a6863b225d087e13b83090bb201b41ac846d043e2de454c82598a520a6c32e86ec843f0c2423682f106b2176403685290caa1bb4257829b151d07d6017906c83230bbc28280cb04ee087c0c880e1909213ec07081f48323437418083590bb2138c0c8806d19122dd210fc0cb0c0a087c110c53b0336362c1e29058843f09dc10f8d231629087e282830106b21764271806d0f2e1d84643834c8287005438f40f382da2b4206ec3c50ca5032e06e8b930502032c59f8ac9168e03cc7db8b048283005489740f396862d240a0830109c21b9c33486650a1e03ca0a0c06d060213845a487990d2a2d142f982d90c3d032e06e82810712032c0a08fe316ba13b437383011f6e2c220a0c0cb02da138c06e8b9305020e245bd8143028201b489989da82870c040a0cfb71621032e06e8b9305020e2484e8b6f08562d641e4846d09c62dc4413882500da0f943cc8f611af6380c3b987370d2a05040a184fb0d0a17c417985b10442087c5b1853104ea13f412c841f06b6032c6c8442b96b20f241808b0d05ce2dc42338b630896354a1c4cad1159e05b456542818502101a176c30915150b6613e89d282db0f241ac816c85030bbc06e827706b206440fad0bd16f906461e4816d885e373c07040dd82da037426b8d2b0a763db40cf8e090ca50376140840702da02ac2cf836504ee05841ac8cdb069a0d6409e8c870ec61e9406e905716c103763b287470eba1d24276846d098e120c244819101ba1b043ab8f4908ce35820b6c1f50c9a19440b683c505b2) (ReplayFast.packedGroup 6 0xe941d08c588af331441d38d6084cf19fc2ae40238046303a0b2c165041e15e2089c26702260fca362c5c50b8e023c09246c183f215e2348c0530a110d96036836504a5095602881d30ca6095429b81f282d305a4108869082d334f40b48d468d7f1afc61a839b18651afe1cf83a71a6d06ee05f81ba8d7b1b0c15180148d77316c62b85af18751ae67a38fa08a8719342a146b78a5e17cc06742bb85760af40288d9c8d6b0e1422b849f05760af423991508aff15fc16f46b39f6e247a2fdc68320b10cae78281ef0bf60b0208ec11d00ed0bc678f832b05e1097e230819b04be075a357c359162d1a2e25b868a83932dac0e4462d89ce285a2f7c62d0bdd1ab62578a168d5712bc53c4657835a195a352c4ed09ce2e2a351c08d0d4302247b446478ebe1d0c2a4864709051a7e3378e1c8d3b0234044824c8d3712bc4aa45b588da16d22cfc58f0b3d1a6651883011445091682582448d2f3a3c0624693827e1142348cc47189616bc61c436389da291a1afc1ef0fce3c1415d835f06c60a32347c1e900e902b617f913b01591a363f381ef003e3c0c32782a504ee003a02dc05b096e12bc484405b8aea016c41c4689895e22d22ffc3051099043e2cc810e80b717fc25b868d0cb2198485588610d160c14331879f1a4e1a2402d468d896e17fc335866110c2132c2e8868b060a13bc7be468b895e231a344c36105d23c122ffc4b70cb2198c3cf87750cc242ac0308689099617442958d731aea0d3c0f085ff06b2016a344c7e703de439c7f2810106f91a1e0d58a308ce706a430e464b920e112c475463f870e126a31cc461200a066a31bc1f919f513ce2578a8089a7134c081412989e604a21bec45706fa0a32213c517084d18c63f385eb0ab6193c168d0bb05a118b61828301128918764b681af131517f62fe903520062c9226bc53309ad01a6361806884030c0410043b186020ec2218c65508610cf619e90828ab3163c2ac406f8b1e01ba17cc5d5190d0a1e279828682a700b40a9429385f20a4a067c65d019d06d627981b481a71764069461ba0f2324a30cc5cf104518062f08fdc815f1f9c05742ab8556157a2ffc19b211e3b3a2fec96710b206bc4c245fb80a63a222fcc303126917de5138303127d17962f283050602213a2f7ca750606251a2f2c851060622aa2e9c96506062afa2e5c5cb15760c0c4af45cb860a0c044a845c186860c9e029836c812b025423783268b7f139c52e425986260c4412c45b99b3e0efa28dc51b133116de28a81408b5b16b44ab8305158116d609a879e8b6725041818a288b5b0c0418189668b5307ac1c7459f80de42d42ac45939bca0e3a2c5c46d1dc1160e30a85828aeb12bc2ba4587895e2aa22c2c5cf102d160632c8655155915f65198301144915e664d8c83191a337a2bbc66f0cd626fa0e4c1c90a1a38e22bac4b7114515ce32782a5054e0ac613b82b08adb139c2768b868ad724f41818a248ad312bc55244cb896e132a2b3c4e709da2a6a2b2c02d08e2126a2b1c0d10345115e32884568abf0aec16081010519153e09082be8a8f048414682bc8827104c4f084eb12590e3e152838e8a87429c0c644e389c6092229fd11d00d914c62f48dd083ab11cc0ea452d80a6040a28fc66f0cd62bfa28dc3031245010e0de80430305146627384e114ad07160e28eb50d09143e1f98e7d0a17183c1ef450981d2040a282c50d1da5140e27384ed1711140627390b681cf039c6df44ff8bd6437a27ec0c308c5139642d81a9035a241a271d0510495136e0ea8537028d135e29b82a888b3116406244d39b8a03a2268cdc521c1132e257890487db08cc31b410d821a0fb41818a1e898f00bc00e81f2839311bc0e444a989ce13b44f04489862e0c5422d447785a60af222dc45b0189018e03182be88d7007479f43ed860a043204bc019012e0fb2221c67f0c6510fe1a383be81630d340584439a0260caa13cc27921f1054623883268157039c0814069854601a477d8151015510d6788846f1d9a1272140c6050bb60a02214c429109110be28c8e388857181434281a5063209a410f42818502087a214c1a521220c62213c5150189101e7b28c1287cb145408843db89ca06021e2c60f018908060d78f950401000e0018e38871f042c15f438982b602b403d8efe814f18ec0a0406d814e0c1c053806d06221b0c18981b306b718ec0624015802a10a21a6c015084d019600a806484ab005412a4075802a01d2057c015015d034600a80d08657005477e4327802a3d5a077c01501dd0c8600a8d10814b005405240b1802a02c217ac0151e41002e00a800a85e700548a942f1802a345a177c0151de50bb600a907c85bb005440c42d9802a3bb2168c01521e10aae00a90f6828f00540a3428d802a43b213fc015055505de00a817684f7005484a4277802a202213ac0151e59096600a8f38846700547774221802a0a320eac0151b0106c600a8d84818b00540624031802a00c20c6c0151ad9055e3b5847e81bb1dd43b5406d831a07d411085d501ba055c0ea806d060a1dec38a81b111b221ac0d68d1283630c1403681b083ab03741c78972839709f420f41b1835235ba0acc30503520c9a06ec8e3014e035c11082a301ba00840d98b6b01c219a433285a31a56183429d883d0ca6172c24984d30b1103862a090c081bb))) (q (ReplayFast.packedGroup 6 0x1ca439645ad86020c1434d44438fba082a218c66d0cde2f940fc8ae486e7175c2ea8373172210c454e432f80b6082c19783cf0b420ba40df91371a110cbe03087290826016c10587dd065d096e12d85ef150629fc05c8a8484b7110c32c8e1d04b6172c82085ac8887175c2ea8b18865f0bac19789cd137224a44e386c513960ede18180b8865f0cbc2c789b3135a26c44d5866d01710cbe1808305124d0bae2eb82ea8417082c02d844284170434105832f053b2f4455b8b03141a2cec14e83b6865f082c03089a5065e082c51a820b134a09f4030865720ee1ebc39483b10dc206b43be46578f520cbe093832e84171a4c32b8a1b0cb2082a32bc10d139e27f44da865712611a4e34986ad021a3e0c3d3871b0e2612bc51847a18f2e1e842b4c5690cc50f9e7be83e68d2704344cd8923132e195c4d1420b8cc61e7437e820a89c7179c145826909c6092c2048634867327fc0fd8b2c844b270c4ad8af506722c0c56381ad0449186e4db8693126510664c981fb14150d9e88e85eb03de10ec3e0861b06ce441c20c824c8d27274434989f48b1f19643db443b8b1e44721c1c60d0a760e0c21d81c70b111fee25e88668ff314ac2978a0081bb203c06e8cca8fef3e0c8328cca8fdf04d43f6c6ff1f690b6656f897f17362c6c16c8b848e6f016c89680070eae1d5439b82db8ef61eb438a876b1c060b6c3de473796022c0c2e787368fb70ba419546eb8fb62be208ecafd16022bd45818adf0a520472122c6d30ef61e5c37f87150ed61d843de82450dd51cde3ab8afd16020ce458187371995069e0d38af88d6f08247f89126834f2f2c5e68bc70d6e2ac20abc52b034e055a3f5cab501722a823f0c4af135d12462f08491079f07bc1e780a28fbb07bc7f685a705d20d7a05cc359017117662ec85d50fa210c45cc47db975628144c78bc715620b6459943b187622bd21d4c1ad07511f560d684a687632cb45d489ff131a04fc1d847d18bb20baa3e5c60506160c3422d8ee48f872874536865d0f851eee0f582b088871efc51a81cd800e1eec4a141138bba082408981cc865f110c51a420b945229ac7da8a1a83770cbc0dd820b18551f0e50e8a6d145604d43b58cca8f5728745368a650f56293a08ec5f302390bbe29a8691014509b6136820a85630bbc15843b195562ef41d88af48f7f016c4d247bd80b62a2459b8b3b19962ce23ddc05b0eae42243be81fb05391ede3318e1d0f3e19b4320866f0db61d7c0398ad68f5f0cdc4ad4443943a29b4515894314b60b6609f83b084430b6411084428f5717cc297811c8f53293c2eb8a72886b13d421a47558eaa25bc1818ac689c3138452d479b8cda19bc45946d39ff61744803432d8df60cb43cb87610f361bec19686d28dd71bac36c47a395ea12b456a479b96662cdc79e8b3a8f2b0c5c062479399d61e5a369c7990ec61b4c3be47918c0a1d12362c66d0cde2af22e4c5c90b8618447a0450b8d8a142c2e4478d91e2246c45f835909851e1611584268f0723443c0c4b116591b7e2398dc68da71b4c0d78bbd0dbe2f0a3bec6fb1add04ae0958b3a8da72484369891a8eef32147d380008ee73e5c2f38179049d1d6e3f382ee84cf099c3abc66f0cd62c02133c6fb223641843cc8d6f0ec606bc5278bb71b822f020bec26702f9100630286350802170a3aac3050602256a095c12b16651d4e2e285c70a820f7a3a8c19d02b91d3e1518eff1df605c403c474d8a262b9a300c601009601e23a3c53d099640c426c47459d2a1a123a0cbb50bb22e3239fc3431f7d1cf61df86c68e7720f434247378ed21eb211ac1250062355c2e185c90c2208d2386c1af0e191cce8899047103d1cc63378726886f11b41ac84368e5f0424695400988a200246b545698caa19642b4472d8cda19bc2578ae08e5314341fa81a11c710a0630282810d091a2625b86888e4f12bc579470d835224ea378c70d1129002610e813d001112fe8248800894f2344378896e87473ecc25f83a3094d1c9609f8bac84b72cbc56189690baa096a391c359205601ca095cb3702562c6a390cb3906022c0238fc38508ad1c767858e4f0b850cb653985d514d1008e196802317f11c464218c87122d1c362ea888e8e170d1c6d681728e0f02841ed470391a20c0445f46fb94560c0451a46f98e0a05fa379c6ef0de62f32054c54101520f6237bc24d02f21a0237ace1d1e6e2562379c5d50bb22e82378c1ab03522cb2377c5d70baa2e5a166c2cd0bae176448945ff8bfe220a375cedb1e7a2f3a2ddc17307750f763078cee86bb2aac4c6835d17510c862868e1f069a41341ee85bb06411b86336866f15d51b7e79e8bb68dbb12c453146db8cda19bc57146d997a640ec5e643d987b23aa236bcbb70962245236ac53d20c6132a369cf3d12291b4648d84b117791b3e2258f068d9b1b342eb85d514911b3653385d914991b2e49084b11785075e123824f0bc2075a24fc347093d151e2af81e903da151a364c02d0c7d15fe153811e82d305a43fd43a58542142415d857e87430e841d283a71a910e8662183a1187d126e6c5802d093515e62bc806c8d8f1ae4036416582ca2072196cc97065912ee2aa81d58ca643040ea4399897639c42bc416797de20741cc8c8500021b1c0b38c9c82a340540a880308d8f32a41cc8caa8bf717ec25145798af2) (q (ReplayFast.packedGroup 6 0x381a031c00701e600ac1b0853100c21fd429a8491014602a40f8828d03a900ae00380f300c200ac80880630176018400380f300560e1408e905307ca15941ef811f0d6606340c2898302da263a0c2c303030a1b5a0c6d0c7171d04ae1938055057d047e29d860d038e12ca08ecaf5096222fa031c4d900c2001c01580f3070a047408f80630a1a417a08fc18d0a860e3a08ec00701e60184015838500c611bc2868e1f094615c40d0857e80c70184003802b20a602ec27c86810b9a018c2ba8659020a0c0c3db4105896e2182031c0f3070a13e434085cd0d56018c32c8f830f3e1e943ce875f0d2a1bf417e871f0192145c08e811f020a37dc16482bf0c92203208fc0f3070a31142c485931e4d04762b085f100ee12dc6ae40c9a04a12841869015023d018e45b84bd15d900ae03186cb000e01843fa80bb0b4209b4031811d019200ac3a886d1025607364548aaa82570a6c33786f320ee19740fc8ced0256260c4c7843712fd069e1ac86ec825719bc181813f170a02e45d5411da0ee28244e18933140a27a433783b681932bf453d8af515be2be40fc844b023a34ec1ee846280c7136403080070fea018c015c0cb061a0fd4768811f005600641904063800e018405d85a10fea13e434085cd01e603242ba84cb0a7a34cc83181f9069e078419d838f106e0dc42f0856508ae0efc2a28062825317cc1e4844b0c31032617580c91366269c4928655060604a2064c2eb0cb2032409590e5060612f4425412b925e0c0c4de40c9882603243fd812988261a7a064c4c113d902ee00380f300c216a42cf87f50176032c27c87c1019229cc4d287ab14e103761e480dc8193001c03080f30b52167c3fa80bb019613e434085cd0f82032419985b30b0e147c7be40c980c2001c3fa80bb019613e406486810f821734094856b0bee1fdc2fc8a0e82530fc482987a0819711bc2868e1f04e2185c113843d0511032603080070fea02ec2bb858520a613e43e0851b07cd02ee07985dd0a6a1a0427c846f0ca60a941538369064209dc0f880a2800f0184064800712b202ec105805b0eae1b4c4ca812b167502ee05d800712b201840948ab71606265459d8bc3075204f409f80cb175d04a606480bb0f72001c81340bb800e032403081291676016c05d820a8253001c4ac80c900c204a4105805b0eae1b4c4ca812b868a2f0a094c00700c2032405d805b06ce29ca05dc5330c1a1cbc77c812b0b11001e0648061034e1d540e6820b0eae08ec3698007158e2a244b78b3916660a6c83d867d0f5a1e6451a870f0e9217b405d81290e522c8a094c13f05ee16bc26440078476069c0e680610192082c36987570eaa0894003877b0cfa1c54387812904fa1ebc19c81ad064504a64db861b0252114211dc0610192073410581a70eaa08ec4b78b3916662c6c2788184847707340d386ef00c2032410587570eaa41dc112823b04fa07ec3d7423ba0ee1d5433e870f0e52186a105c53b0c1a1cbc25941cd8192073410587b921b9082e0d381cd041603241b38a34839b069c105823b0fb6073211dc1a7019208ec3dc89df095a27fa11dc20b01920d9c3df420b819214cc0d380610c1a1cbc2ac83f31df2162410e812b04d20a5c11d89a521ba427c3d1827d0729069e064806100b614ec306872f0b1212cc03783f31df208740958127034e082c86e423b83de003c20284fe8417427c13e86591f060e543d384df0e360c7c33a8679060a43a437a844d12a9069e02d872f00de069c4e284b91391069e306855907e608740d389af097226a20d3c6590cc61e7c3848d6b137a12e44dd412b870e183444540c984b61d5414e825b0eaa082c03080c90fb6001c0958b33158e2cdc54489d10baa19bc294865d053635e4122812708da2c8a095c25b0416032400387db0bda1d5409587570da6089411d81a708321e6405d903b0be6078416d8ab48477282449989ff1416281427585f301761e62095c0610416032412d8755024e0f3c84083b10dc21bac2ea867d044a1c3c30d827d193e1eba064c25b0416032454489d1025617ac0f784430e6d04ae12d80c9163625bc2788ac70cde1d5409540c984b61d541058061019209f411d85eb03de110c3ab912d20ee1cdc55086cf155508ee3aa823b156a29ec4a68aa1156219bc27880b8847709f439490770dde1d541d886e10d9e0b62064c25b0eaa082c50489b7138624cc4f4829b09e2175c19785eb03de110c50589ff0a5e17cc06481ad043a0924139823a865f24cc27889c30cde28243aa80b91409096e105806100b6096c1978373024e0f3c1ba8b35150e2b145988b210caa415c29485b486eb161c32c86630f3e1e7438486fd0e4e3ed4228872513210dce197825b00b6110c4ac83330e620dcc5598a9f155e195422343738cb23df433186a906ea3ed42ec8bc4865f096c4ac805b00c2273c4e089b512620cbc09389fd079a27ca197c25b138219bc49889b5140e256402d844313ce280c27887d120b5096e02d820b00c20cbc12d8127079e1b144b1837309e6196470e84af0ba50dce2ea914c84b70cbc02d844304b619bc1f7425ba0ea096a197c32f00b6082c030827d06e6049c1e785a10b02260421885ad0f4110c6336866f17d229dc7fa84308b0309f433c85d50b02198c6b887a686e70cbc02d806120a6110c1b985ad0f42) (ReplayFast.packedGroup 6 0xc1c17440e785461b0c6d7910d00a2073c0688fdf0ca6095429a80e6830b3bec36f41418f8e30cc1068c40826b21ec225886c8227282c335811282531814165863508b6169208fcea50041041608284a6823b402c2d3411394161fe449989d1140a0c1481c410584fa0de418286d881b7211c5aa40c985d2443205ec0bd077a01b2055c2e9221a36bc02880aa803f0a6462489a4800f007c00380610a1a10d2053c1d31d85028606d90ac80c718441e2402b8bc23e8a00fc0a10056001c00f8d7f0f92018c52a83e50281018e0508007003e35fc27b8dfd1d1637b45348a71134a29cc2958a5b08da1f0a00fc007005620dc050801f00c6063436b811f02da247a031c0a701e5007e41b802b01e6001c00f8063019206440824063800e00ac41b801f01421b8407987f50f961bcc031811d02262e6c5508b85172e14a414d865d08da070a089c02b0142001c41b801f01e61fd43e5811d0de6018c36b83590da2321c3ae86fd1f6a0732031c6e1136e270c4f489f5140a018c504401f81e61f9c21d8113003d047e48184b11751028600380a11afe20da050c4af014212dc0714105805603cc1c283e5023e15941ef40c99a560e0c11140a1805602843fa80c8814300ac0508061020a15d43fa84cb0a7a15a43d2876f03fa17c42db8684820b43943f086590cc61e7c3af84d9099614f417c852908f604d2054c7410bae2e1a050c02b01e6028421d8836814300ac07980070142029e2f586810d1a0d7c0bc832909fd0286082800700561fd405380a1015229ac50d8a6f205a2962054c7f50142292c05380a915f5028607987ff0bc616642b9860905a242ec11087bb014206dc07f90e2815319545c08aff15ba2ba429783c908da198c3cf874b0eea42e426240a78152029c0c28a171432284c0948a14830b1fdc2578a60825314bc0944105800e00ac3fa8113003e20e2053c4af14bd007e29a80f30f96029c00f81ef0d1a028c15a83d104ed02a625789a280c714a4236865d0536069a017c77b0fd900ae00382e900c6016c0548e8b0fc600bc424842907ca145c18c8263037a00ac04187051c1230ba015c607005500be031800700b602a4745802f030a0ba41f886b70f06018431d83e30376041418090850ef61bfc0d087eb1f6a1b420d0cab11f6a2f1a0c2d049101504161809085141226dc4f489f514161fe432e829b08da095a017c00705d202a4031805b0fc60aac017802d003a0ac447140a980c60fc4003805b05d202a40c284f7020a1f8c85280610362026c2a3802d1c4211c40d083da83631b4c44b8a65146a06bc3be41a1856e097a082c00709ee0ba43dc85e9082a04120c2c0070152018c02d82e9030a1f8c47180610362151c0d08a3483630e142b241a184ce225a0c2c0070152018c02d82e90fc60416155806103621b22054c00700c6016c1f882e90d6e02a4369810509ee1f8c8528061030a068404d8547005a11c41ed825f056e37241a18ece83430ba42d0829919c60cb20c2ca09136e270c4e889f514160a6c180858a820b02a4031805b0da60fc484287830dae0684365878d04fa0cdc8a740a980c60ba402d80a70df6225c84484e107e226943bd876b0f7a1df40d78a6480c7001c0318e8b0855018e03082e9000e018c29d860d0e5e082c2c48cdd070e0aaa031c00700c20ba403186e10fc6429408281c7030a02a419681e10abd071e2d090a50fc61b8417487830dae1b2c0d0827d1a8a0a642f085470a820e720d0ca09138627a418080b880c70ba435b8063020a16842ba8df30a79018e17480070d6e018408285a100c613dc88c8839030b177c27b809b0a8e00b4238854101c20f641ed822b073a0adc0eb4063970206142ba868b0b1e0c0403141858fa20bac5014105800e01841748535205206c42ee80a70556041424d826a820b0f3c05482aa814f0d7c2d384cc805709748854007800e01840158f63014e0184394802b80c2001c0d080a7000e00ac30381051f02238a082c061000e00ac0d082ed1092145c18c8269207a016c36b875507e213ec27c84bf1f2e0614082835c8057001c015881b0056001c064c0a700c100ae174802b07e2016c3aa9081037e0ec406486d1020a1f6c35b86eb038e260c4a6899308da0a6c32e85d1105d071e0df82e9038e1f5431b81cc820b016c1748751020a250a064c2e9158e22fc4ad80c9035a03ec104810b194d06ee56f8afd138629ec5758b0103f20f24697402b800e176c3c886050056098c13483f3059618d422e85a4834302cc05a881b063106163aa8ac712b60d1457a4105837e1f54670813f14b503265638afd138629ec4ad81ad0c6d02ee0ed910680570a043c8860509c63e5a003c061000e03cc01583850176005c0128f750fca040c15e86510c9e17ea05dc061000e03cc015838506161c7c21380c880c712bc86b402b830a001c030826d0056032c3a880630b4206843448105037617542654063800e00ac2d48063220e02ec41b40cb824e032a0ddc66f13020c0c3d041a193021b840dd86d10dae14a40d0898312662534236865d0fdd06860d081c793fe12c443e41a1839a0c0c2ea852903f233b4698813f1752240c0d580fb206e340465881e1034106ee57e89c314f6256c57a88bf03f206ac07d8d311962340415c81a1810206ea0c2c4d90d9502ee0f7832b0652)))) (q (q (ReplayFast.packedGroup 6 0xd1c729873c815b1ac439e40478e0a424a011c2b903d607bc15084db04aa43e4023802280df00140f78836805702240de842c804703940db4015800e0c3c0028055000e005401183151d163c342ed88070c0a13d418b868502523d0c10f402380aa3a9402a80230202001c00280150b420a842e0806f005600142638e6f08de02ba037c00700de02b41848224815b001403781e900aa008c08080ff000e00542d08125009901be0038055000a005401182a10b820ae408085a1098e07cc72b80af004e0b7c1ee83151d61008e02a8ea500aa20dc0158055000e20c441b8225000a07a40f680150b4207841508b81009a149c2a08125025602bc07b814b00de1bcc37080ad1b3e008a037ce5300dd02be00281bb16a902b681b86d680470584011870280df05842d081e10daa0b34011c1bd004501360028007054201940c88b5503a6394c21f403f87b601343834015854242ec0f781eb0a6a40a4184806f002a194c01680ff01ea370c18b909309ee143a002c007061e015400382a1057e20dc0578005062a3a3c7cb85e70dee13d488380bb007e18ec3ca4005906e001c3bc80550c72015405c84f5000a16840578837000e0a8415f87790b8202b426a817101a60204064873d068e0682069c24703ba441a056c0070542194c8898475015902e600280af106e015400382a1057e03e43bc83f10c722e0406f86d7031a1b4405c87030e42034c25890a281bf2e045c983f101be132c345874706020d6417e40af906e015400382a1057e040407f85e1015e3a2c74786051f4604942e1865306961cea057c055106e00ac02a800705420afc07f8101106e1de40eb8125000a16842f0811301c20194117819b0a15001600382a100aa20dc31882bf020203fc3ad85eb0fce02bc1a18031000a063c3ab81c7023a194c234834f01f21de40dc8703229e0c043c041b9a23644b43d9418f800e0a8402a8837057e040407f875b015e0d0c0e3865308d203e40c781b8800b0f441fd822f0c1e09340028248838f3a2c13041b9869e04745c0853d0caa198c3cf8743090506c62738a62834f139c4d140ad800e015415082bf020202b20c7d11300c1043e059810e8227001c02a82a1057e03fc329873f08f22d541a38081077d043e05a80b71a7e367c0e740ab8d721894129406f8bba40a411a4055800e0c3c003806100aa01bc08981ed01560ae42848103074a44a2037c00700aa01bc055810f19ce044e003820b00dd043e299850903e2082a055c06f000e0a8423b406f80c201540c7806f000e0a840d8806f106e07b402a8061000e0a8447183850156444c2868f63087102ae030805511c60e140038831106e01bc0f481ed03de0a847108229011a022405a80b7052e367c12585ed02563f12037c05500c2001c41b838f00de0c5c18a863b1092181c7cb850d021e13e429d81b91c0e044c137406f800e20dc75b877921ce0e3c037805500c202ac4719107038e069c03084b30c2a0a5a0e3ce07013e091a0d3c64d0e5639520c7c607029a238a087c1a721b102ae29d860d096501be030805500de238a02ac0550f160154055810b2201015600382a100aa06c40874113811208ca087c061000e071c18b83150c7601540ed810f0226134a087c05508d6001c03081c70c76081c087838b1d6e08ec0c790b1225214b211dc46b0bc6088c2ae872b0551088e2a98690840f015423581db00c2001c0e383171e1e18ec1f087ff1eba13e20edc00700c2071c31d8315062e088a0e3c055000e0a840d88055038e20dc0038779040e042c88381da838f001c3bc8055106e075c03082ef0b42042c2f082a111c608ec10385e10542038403882490456071a11dc5c1013e093c04080c90785071e04c80310f2a109c1c0901283630ae415d82de81cf1ac47ea841081bf0f1c29e405580c2001c15088371e060afc0f681e900aa0c5c18a863b1f2e179c073823b09f2407c06f80290686071c0d840df81ce18ec114808911c6117406f834f0fc6132c29e84af0caa35cc41d40e781c2201c14a822880ab20dc00382a1057e07b478180610b4201541a383430b7201f4363405585423c0c11d823f0dbe0afc0f481ed106208a46d6808d011202d414b8d9f049617b402a84630786039a11fc2a1057e07a40f6883101c20894114c0310452019211dc3f505aa376a114c0f7062e0572112c0b5052e4172111c807018908860bb83c084170b4c75b4207862a0a5a0d0c3270b420f0c0d041db8492091c2f5804b09a5075e0468089016a0cc20e9cd9f108d073e61587d6839b009c0148544838f17b412182f2838700940148478823b17a408e855a8377394c42341b78c9a0a8413c8349040d06463fe873e8227005c062410586860db400d854481b70d0c09540c989fa0a5a056cd9f01b502ae003883121cd001e030800701560a8c3618191020238ac1838fe505d220dc0f4854701a2127a055c00700c202ac286830708de0a8c32982e9221a38ac6d040ab800e0a8c0558307015a0322055c007015608a403086c3020a0c4c1ad4105800e064471580ab0462018418382e900b636bc84081e103de08fc08286b511c504160df85a11a8a044c0828d08836311642084191800e064488641a7892616220d0c5a701cf01b435c8ebd0af102ae00382a301ce0c1c05582fe81cf018400380e70323) (q (ReplayFast.packedGroup 6 0x48c15c81b30b3a166c2ca82e704da0544067807101ae047406180c101f1030e15c814f02e205e40618e8c80e305440a38071037e02141568143020a09f425288c6828f06fc06040cf82a20c4c1888299024a052c03082851059030e12086808183123c0a3404b8102012c09182b9056a06cc173859b019e16542ce80c11afe03e2060c1510b82030c06083ba823b436c08e40cf8b2a166c2ce814d04da033c0a3c4ab028d05461a381c48183118c0608318829f093c1238f191eed033e2ce859b0b2a123c86d8173023a35fc0674105820a122c66484871805053614c81251afe05cc0a5c5c101920eea061c0c309fa16ea0a3c4b113d504762e08fc48097020402540f982522252067c4ab0962294204fcd07191e340c0668d04809706cc2ca846b038a042c104812305720ad42ce859b05ce033c1dd8ed701f2012c038c873094a21ba025c1bf08d6042c04282ad00e2151488385090096091c0944071837e0214156809f00e103e60df846b0216082424780f90a8a441c284804b048e0472038c0710253045c44640f9891e03e404fc09f1ce637f207cc0710239033e0df846b0216082407c85c10d22149c2a281b51bfa177c2068403020e01c46e181290b8e17c406788628287215447940cf912221fc06788808253123c49189a1133626640c4899681ef03dc517410982121a12092c0c3052d04764d1899f132e266c1008998823718a40a140bf817e0a5a089c4ef1095044602982b51bda3afa087cf0303de193c00741058282346a07bc27d14a503d60d581a916150146432886910ce212c1d48872807f376c02881eb007e051a072cee90d09037e3bb839717dd00fe326853704fe00fc01840d397ce3c1a062c60d082e3ca469587e9070e20fa056c203015902f627384ef127502ee3c590f881730d6443640af8cde19ac45d40ad8c9a194413c40a18a52152464487650c86407204dc4e706c502360cd846104560a5a03cc511022101862ef823100f20264030808904f644ec12c806307aa171a011c66d004501be2ea87408037006c34740678542115a032cdd9000901862a083d880ab0e240ae404d86361392023c66f0985010e00b810e807f046c0ca40338f8e0504614402b89d23c1a011c66f12a5007e23990cf0ca500563308004800f193c29b85390a9d00160038055002a13dc00283092231001602a80151d1600140038309106e007c31c80ff054207a409082f5084a3b3a00fc01500aa20dc04d8007061213dc01f4015800e015441b801509ea3e5c00f4015906e0014003805505420184710801500560c54184863b1092181c18b86970256394c21380230fc606f415c8043006607646dc814d00da117c1294043895e1f62015c837000e015400fc01f0612023488c867f0d41008e059808b106201ba00fc00700aa001441b8061002a0a84710812b003e04040778121040612cc30988e3070a118c6cf83ba803f001c1508055000a20dc0308309002a388487381ed03d200c40a88473023644a472a8db100fa01b42338398802b0a8485d85eb03de4264299855d06823392002c007061e01540118d7f000a005415c8055020203fc015802309ee001c15083091cae39bc87c831708de1c1400f86b102fd007e003802b000a015400a81011cde0ae415080ff1cae43e416f8497062a0c5c0118e8b061213dc88c85a1003e0884855401580aa008c27b80071062005404d803f9e2e06040c981bc802b001c4188055004600ac27b8015000a0a84263807b014e01842378317008d00ae0118ded00a9008e00a8005000e0154150804d062a3d4c01580ff05720b7c87c83170c76008c2e0883703d23e5c88381791ca63e141198029014e125424b86850c4e1cf2011c007000a013418a8f5300560ae41848055020203fc0f78023222a367c01f8c490f8a12c43f9403f8fc61664855402b800e001400a804d062a00ac01f8025005a134418b8e530ffa2d5422d83bb1d6a3ae41c8403f8056001c4188055000a00540268315054200fc27a883703da07a4729806500860c5c31d910900de0312021c70b00863a0c39e4065800e015401f8005106e005402681e91ca607b427a802b10620c5415085a500860c5c88480670c9a0194037c08921a9019e32980a7039a04141a3845b0775010e38580670ca61cfc0e1804280cf0734082804389120eea01fc02b000e20c402a8005002a01341508f970d02028401f84c7029e0814053812b0086133c237868502e6188c39e402b800e013418a802b004a0c5c1ad80608057015402687ff09ea00140f780071062005403380b30055019e0038005009a01540f582a121760ac426d8b54809b0054002800700aa0a8403785a1015e170441b81e90612013433f8179220e3e1472986a1019204841a380bc809b001c02a800500de02bc1508309106e07a415c80152232013409084750e6606543a680e4809b01540578005106e07a403780070542170415c81010b424464090804d068e19340ca80b900ce02b407f86f88173108c39e40af80de168400a8005000e0154418883703da07a4057867f09ea441c72986a1009a371400281e903da001c150803105ea0d1c39e40af800a20dc0f481ed000e20c403785a1002a015488c80af02a6371402640af80aa001c4189119000a20dc0f481ed00de1684150803105ea) (ReplayFast.packedGroup 6 0x242a054c1f90ac209b429785e7015217c40aa847f02ae1dac3b882730c4e18a43ba86e9043234ec05685b081533e5c2f38685034a02e43a28f2f01e209a431a859d015102e67cb83110d0a069405c8427036502e633f859d08b618241f6402f860200ba04ac09511463edc463827d111a037433c8301060a005442b8d7f0392239c47f80b9017a0cfc0f081531209037613e83cb0e26005438b86e50eda35a466581e1017a242205cc0dd121100fe002803f020a07d201fc00501e6221401f889d01c201b201fc0b911be00fc456806d03de02f201fc8c100f209f405c88df06020f2c01f88dc81732214079806d0172053c0fa8079118209f42e780050b1a23742f9861f0f121db4665889d01c307bc0c540b9829e07d403c88c104fa173c002853f11ba17cc333861f0f121db466582e3113901e603c80e11afe218a03cc11301ce21b4002812b10f213b409a807910ea175433587970ec202e4422901b0162377c43b412b90c621b408980e701c204d403c8875007e178443b8fa310e202e420d4113800a21cc0b080e11d1621b4274812b022621da0b0c0e10cda19ac43881ff10f104ae03c887510da04d40f38dcb0161044e3e280a50bce218a070c00502fe372c0028fb710e605840028ddf01ce44dc0df886910e6044c09a807910ea12944378e250cda19bc335887110ce21e409382a301c202e40958bde826b00144318181109605fc33d867900f221d44398d7f10da02e47db88690602219c0a287871b96377c073813510ee01dc00885f100d221e20c0c303060a219c183886882ff02c42568872828b1d7c32381450aa101e603c88732116058625680b081cf05844fe40279b26039a00dc0270035033e0ce80ce82f309c427141738bb610020b8c471093d05ae150837c82bf0eb40af416989da1c8a0b0c4b110f502c6058886a81f312ec036402b889600aa078c683034a3cbc31940a9a272092a037c06f015101962f684611d56093a00ac005002a3edc55f4015863601940788aed002a2bd44de80911b9603e2078c0f9002a422c57a409181e2024207cc161159903c68618aed02d62bc42e88abf15e605a413e80f1060a25546bf8ad91b821d7c3c390c501f105ae306816b02d2178429d85c504561d120b5c5910bb6180c141913d0c6505a634c90c315da03c60028abf15e609f40048da301e22bcc7f7835701f3377c56640f18baa19046c1409195e62afc13e85d5116a288c0048091050a35fc570895505ae19b4182900e8123024400a8af481232b6457985d704fa29e418d8aef01222b348458aed06b2054c0aa81e10be217cc57887450bc2041c07c409195b22bcc2eb800915de29e40fc839306a6112486284670f0e1e243af87350dca1db41aa83f9042a08646658aed012207840358af10bd6093c07880a30a6a1c7435f4161896a22d2030c8831f5a0184139838d1185057629481f90ade122c162415583fa3c4c643413d9ee6001209bc6650009047e1578f3c8213372c00240fd9b9603ca07cc269049103be2f9827d088102f677f80610e9e180205dc0a504d902c625889d6815b291471680f8810f021c20e83eb01f9026e21983af0f69020e0418680812b00544864079802a21f2003c007032d013e2ea87ac807f178469582e10c1a34540b582748013001433482e7000a04dc88b803f0c5a05e40d881a70cf602f40bf809b023e058438987150e1200240b8827d079605cc03c8451027a13745ca87190d2a1d7c1ca821d0cee44646f685bf1db6187c0f085f1009e042408080ef02ba0f5c806403f826e05fc05e84dd2232062c85f82a105c6040407f8095017600fc2378e6e812b0b8c15082f1016202540564127824e0f4c28680e4826f05fc0bc80bd1afe137433b867b0a0212a47b787c10d4a15b4295818104fa05542b38da3026d055628084a9030209f426e80bd0f8215b47b786a50a5619dc33d82c3039244646d1854b03c21c4c38b87190eda1a54665861f0a0617c403c804f0d0a0404077851302aa042408383190b06162413a8d9f009640fc0b4415582aa0a8c11686bc8303139c2768b1682ff02f45c08d7f0a3105e626e8f97017a3a2c04d417389ce297a0b8c4e714c105862738a22817b260482982850179025e04b82ac82bb1a9c7c9834c82a70d641578c86829f0014082c1050cc905360cc80c28297052c1cf839b1841052e68783a71839051e099813b058a374c19241418cd2001209bc28f0a9503d633f863c809b216c02681ab164d031607a8972812f18740d586731655014642f88bd193e233a027c0050cca3bfc00282c1057e0a9c70b81370282193c32882e70ac216542c8858d036601b403383e507ea12747dc857b2212145c0838275037a01fc23280c51e56030c6ae8051009e025c1d0813f8182218a028c2cf07e2179402880850a4608f42fe82ad0a421aec069852b042640da028c5e510e2219c028813f109505061738f7f051904de1538651000a04dc31f81b2826f16541bf844e8247008411c411d8baa1e4a082c59700d903e620e83eb0f61033e17d8e088183030444140cd820a0334067820d0282122c60040cf9852122c5ff40cd8f8e084c1088cc681873254061812d026e2ff2061cc9506f62fd2038c08100e1030613e8894813f027c66a8cd918fa0334669409f8262027a038c2b50096))) (q (q (ReplayFast.packedGroup 6 0x19a4332800f0756019c84580db001207841738b9d003a06fc6ec85651b260d3c2ca80071c2e030c62280790f3600ac340840300521a8c00d800a805317940f086f101821724014805a805717942e685df0bda016c060802980a236ac447401d857e036c6be8d7f09ee035c207807b07b5003e00286690cca001c0d9800f0052168c00e8043000e003c00286650052168c6f68467005600fc6ec86690366007417381c900fe028c1298227007a039432782b5019e05f2015c0050cd2003c1738665000e168c6f684671e6200aa021c33d022200ce03382be8043001433482e71bb2008418c402b800a376433481b3000e19942d1801d04da01fc01982b5022200ac01e8253016100ce002866901860afc1538e16803b0014334866505720acc2aa829103a9003e00784b1003900ae002866903660b9c00382b90e5637c426b8033091d0076021800f000e001433280290b463764136802b0cd20b9c0df801d096a07d45b28b0b12e62a3c07d80a903f22d9c65182b90145010e00780050cd20b9c25a80c4803b001c00286650b4606cc19e80050cd219946c985530446030c00f8e16801f00146ec802b0cd206cc1738007001e025c05c803a801f00fc00380050cca00a42d18dd904da00ac33482e7037e003c6c9833d0aae052c2108084801f001c00286650052168c6ec826d005619a417381bf0366010c113803d0716193c159801d001e365414c8084808700fc021810f0532030468183971a09010e15c8df1010a10841d1403d844e464201dc0951ab900ce007829880530014332858d00da00a425680e280530014332858d005100ae03c84b50161001e00281370b3a001c03c813d0051001e09e8005026e1674036814105c6001c02c80fd037e00ec02180330c5e00f41518eff009e00ac1294033800a050407e8007037e00ec02182e3026e1644136813d0b3a01b402c80490546013c0194049800a050417181370b2209b402c80fd000e06fc01d80430b3a06cc09e806d0e52057c019804f0c9e0ad40b284b502e60222019c1b300ce00cc1cb839f057e00ac61f8c31041a309a021c00502820b8c09b859d036618ec09e806d0b22001c02c80fd1ff237c46ca80491dfe0074394815f0716037a01dc005026e167409e806d096a00140038137027a167403684ad10ad00a625a806c802f005c4268883035a223200bc70d0d0e24e2003c059000a03f401d8017000e165c82291150085005e01d8e8b00b200140a082e301fa020c03e8017005202cc05a80b70d8644546cf82dd0e8a073c312859d1f720d92041c00501061992049c1c92211020e33f8e8b000a03f42ce862b0c4606cc03f83650d0a013c7e78f31010501f67458059000a050417180fd1f46029403e8eff085604dc2ce806d012612d403c4093896a0226256805a80fb001403e866480e701cc4f0407d9d16050415a80050b820404171872b017600ec02c859d00e2013c6ca806d0aca311431d80ab06ca048413285c31d2e048c0ef403b9d1601640a080050bce1a74003803b056a1dcc08d8081026e167402783648077001402c85e702820b8c745803b01fa3bfc15f87910e8a0a4c12480c70cc901ce4f689f702da27ea02cc0591d1604240d9863b08be00140a081090566013c03e807304a6041202dc05b120d01ce0a082b300e6001202cc141000a016415980738686372c7b9836a80b301cc02c808920a21024749408980e60164358809d011204240a082b30366013c129806d01f20dba039c00501fa3a6202cc00500e6372c002814105c63b3415981b3009e01643a883131066056a039c141056601cc18883130d8604240d9804f0126116409b8e75173a13e2049c1410566001436181090366013c03e825301f21992039c0051b96050415982b9000a0b8c07e81b300fa013c0a7825302ce199439480ab1ee639d427c874500120ff413481791d3e043403d8e170186216408a885c809f00140d9863b068e37341c5403d8c4e098c3a2403b8bce38dc145860b0c6a18cc2ce90ea80570ad40764013802a001401e884f09d6024c45e8013015e22ec2e7802b0f5a1da4256803f1bbe422c45c88b700f2047466581e103162262015c03d00560012009c03d000a004c015cfb70bc9004e0028665000a004c45b859b0171004e04988bd000a175405c8595117201e4009803b0f3600ac13e80728077024c45e844b094a0d64458812f0075004e00280b900f2165445c88af0026141c3cd4013915e14a404988bd0baa16ac01e884f09d600143e787cd009e406c08e87490ed207840f181e51102062c1428899116619740fe846d06a217c42fa8d790d0a0a7c27d80131fb21312049c093000900f6002803d0127372c05c403d807a2202039cfb7115500f645e80e1117202b445d8163000a17846bf8f6f1f4622bc26e88b30bae112c23684ad007e422c45b80790a5201cc1ac803b02d21d743b2875f0be21d2439c87590f0e1a141fc81cb09f600f48578525030e024a056c0e1015a22e2070c0051bbe02e6256803e815b02e44598005015a03847b988bc81c3001405c88b3015a422c01f852f089a17cc30c83c91bda22ba056c8b7015a05b445740b98ac216ac27a84a511621414286906901ca3e5c44040ad9afe2202054c5cf01dd016e46388a300b6243448487d9120a0b9444680a901de) (ReplayFast.packedGroup 6 0x214444d865d03f2006c37f876b199632d47da837100260eec20483f71199006e2ea875f01d63cf42298012802f000413980050cd20b9c00f81bf1bb21994007859504da422c00382b9056a006c247808504fa030446587d31136231c2f68d9900ca381c12781f90a46147403886df1ce61e1469c4001800a19a4173801f037e3764332800f0b2a09b400380170046000415c8681003a006c0108e73049e045a000c0050cd20b9c00f81bf00163764332800f0b2a09b400380c3000200a604b88a7123207e4651848119f90006002800f0cd20b9c00f81bf0186005c01183e900163764332859504da422c1c9800700520a146cc86a3006200dc2fe85d50072148c252862110aa1e1c3c4875f0e961b94000821b03c20afc02b816a800300d401580008073001433482e7000e02fc0928285001e376404e80991dfe0afc0b5842e806f00dc2408ca317ea083c01a8ca1013a000201bcc1b19fa00d41078c91013a33da018c1bf006232942408d02806306fc06185fd0baa148c31087870ebe1d2c0188bf7090230fa018c52307d200d40158cb308120002015c51d006e120423e877f05f22402014c005022e1992011c0050cd20b9c00f81bf1bb2001c01180c310ae242c6ae88a3118e0c1406e888c8047001433482e7003e06fc6ec8665001e16541368007057201c400e801b091e00ea00bc0050cd20b9c00f81bf1bb21994007859504da422c3f885df002e016c06182b9091d005e2f685df000a19a417387f10b9a007c0df800b1bb21994007859504da422c003801705720acc26380a70186008c00485ff1b7e01440578f070f32111434a83bb0c3e05442498ef0802f06fc00b80848047022c2f680050cd20b9c00f81bf0016199400785952116001c061800900520c4c1888eff00aa05dc2638127004500a62f680050cd20b9c2ff85df0b9a19942ca800700a21d440578f0701960a1c2228023838a0eea00fc00b000a19940078595211619a41738dd9000e35f46bf84f701ae3a9400f909b00523f0c35880c300f20304011805a8053001433482e71e61008e002866905ce1fc46bf8dd90cca1654136908b1f86102c1dd8021056601ec0498150804302142918d1d1a52083c621401f800a35fc33482e71d4a035c6f584f72232001c6be87f100160fa46ec8665001e1654136908b07260ae415a80ff0202012c0b8809307ea31fc018901f01ca07040ef8f93004e145c622809b004210441288175003e039c2478894803f007c0118079022e016a011cf7917f60354011813b0262301a011c187027604c46068c011816148c02f8086803f021403c801f00462ff465c8cb71986330420e81170071008e0998c21182e101c60f8c1101b2010419a841d00b9007e60d8133197d002e0028dd90cca003c2ca826d0cd20b9c1d5800b05720ad43958053003e01c40d18833188a040c6bf84f701ae3a9488c8deb03be034200fc0050cd2002c15a800f21161702005c0050cca364c6ec866905ce002c5cf801f1e62030a010cd7f1d4a008200fc01f000a37640058b9f001e19941da83ab0b2a09b4845866905ce01e40118029120a243c47a88a5119207e405489111d4a23a42258cd1091634da014c02300f2007c005834f000a199400785950cd20b9c6ec8007007a0be401587670ebe23cc45088c50dd21e1c13e80a9083e00a447c88e503c20234444403d8baa01e40028665001e165433482e7120e232c13e803d0c9623ac68f84e903c20cdc77f8012807b0014332800f0b2a19a41738d7d1afe035c2ef857d00121b9c48b402b804601e400f834f000a19a41738dd905f21d7c3c3802b1136228c0e5889f1afe21fa015c023069e0be43ae87690dfa196c0ae8078804701e400f800b000a19941a78dd9001e1654845800711f6229c48989190cbe22546bf82cd190e1d7437e876902b9007e0028dd900162e7c332800f0756364c2ca826d211619a41738007037e030c03c8023007a007c47d88a70056246201ec90f11ea2294015c1f91972122c67f401f803e078400286651b2637640058b9f0cd20b9c0df80c300f2003c1a785950baa15443ae87670dfa1da4374802b005323dc45084851189008e0028669003e07843328d931bb2002c5cf82e7037e030c007834f2116001c04b85fd028617542a8875d0ebe1bf43b487870baa01e40028665001e165433482e71bb200a4291862104fa232c011889a805301e40028dd9005100ae03c80051bb21294014cd5d1146008e32e815c803f00143328d931bb2002c5cf866905ce06fc0618079001e0eac2ca826d003e02140668142803f001433482e7003b001c083400b801e001433283ab00ce002c15f401b837e039c04b808480170014007908b0cca0eac0338b9d003a165400d80050cd22e740338dd906261b0c00f883302b60744005401f9c2e3b340c2807a803700143348665001e0eac033908b01b600240f082e7173a00740df8d93069e37642ca826d000e1d4400d807b003e3664293840d005200fc02181bf0012008c01e802b096227da011c66d0ce219bc01186db15ca1f7c05040438962262c00a8ba715522cac3ef8188807f12c400a83010ba500f60df802b09622ec44c286c1154500ae0048daa805306fc03c80130bca1e6c014854d0eba1bf46d588a71f6a2462014c90f10b21b04452401b800a)) (q (ReplayFast.packedGroup 6 0x27844fc8359008d0036337800900de0cdc017827d1775002e0088009002e0014007908b0002001c037800b1bb219942ca826d0cd20b9c00c81bf003600344828bb5176217f44c2827d03f20c140ac8bdd1c29003600286650cd20b9c007908b0b2a002c0008011000e01bc00c801b002e000c01086ff0e2a1dac3c3800d120e2eec0268987060a344a006c0050cca19a4173800f2116165400580010022001c037801b0012005c6ec826d03f2197465a82c7058a19140068359171a07ec4bd400d837e004c67e827d0c4208dc006401b837e27dc4f089f9226e24bc1ac8149060a2f7c3b1906680330a8c008800300020014007908b1bb219a400c801d00f2006c039401d8032004400b8005001e422c000800700de000c3328595003e00843b5801d04fa2e345dd8ba703fa05b42f88069177d008600480070ebe05141ac8b8d171202a479e8b8b03c202f200fc2a3002e004400180050cca003c2ca908b1bb219a40038905176a2ec4054801b1765007600b8005001e422c0008007002201bc00186650b2a1e1c00e8bb51762187c05485f100d22eca00ec6e3002e004400080050cca003c2ca8007003a242c5c68bbb174e07e4294846d043204e40b4401d8f0e1b8c00b8005001e422c0008007002201bc0018dd90cca165433482e70c3e17c4034805b003a2e240548b8a803b00740fc8ba502da2ee200ec1470431005e002800f21160004003801100de000c33285950cd20b9c6ec89af154a2aa45518a81153609f400483590292011c3af8da301221e1c182861f129617c42f98069154d004e0df809719f900460038011000a19a417380130962233a009c0110002001c28080e7001600146ec8665001e1654136908b0cd20b9c00981af059a3fa448c88a7122607e42948be31ed6148c18e8d3501923492009c011000e00146ec80130962229a009c0110002001c28080e7001600146ec8665001e1654136908b0cd20b9c25882cd1fd2246400b81f9002633f418981bc80230044258807880373dbc05e8efb0572394c766816f01850066002866905ce376433281c900e207da00bc66f060235ba008c0170022000c00080051bb2199400785952116139c258827d000e0b34475889f11d202a419b88ed002602f40f0811e802f001433482e70022000425888c2802312c427485d7000600040028665001e1654845866905ce005c0f08011121e232c13e81cb066e1e1c009875f017a0d643884011800a19a41738dd900221e243808019114a23240548fb5122202f40094019800a376433482e700221e1c3af81488023112c2eb81cb083e01dc00882730be22334717868500c208ac74a40178896175c00286650b2a422c33482e71bb2006c00b80191e7a0ae43ae875f0dfa1e1c0e58011113623347da80610025006e22585d7121e232c13e83591a3d00662258005211619a41738dd9002e3cf43ae875f0dfa1e1c0e5841f00ee004444d82730be223347da80131dfe0fdc0349050802f2294464827d0031000e0028665002e045c00140199ad2107c374878e800700146ec8669001e422c001807b1c2e0ae40f08001000e1b34332859505ce039c5358a1b112a299c78a81f90eba1d9c3b486e903fa085c2f8806b029a1a1200bc00714c6001433482e71346005c00286650cd20b9c007908b0b2a001c00181e11346376403d8e1705720a64136801914be047c50b4019954624145d881f9195e04b4666400380060004002800f2116001c33482e70532002c6ec86650b2a09b400c801d003e006c25881171fd1007e08b80e6803b0004523801900060014007908b000e19a4173829900163764332859504da268c00d848106b22a8c4828bb103f232bc616872b0266333200dcc3f1a4a083c68c4019800a19a417380070cca04fc36e81172165005e13e8a3080070204002866905ce3cc4007866507661ac41dc8001001616548458dd9000e3bfc001810d0036005c5cf80188037005c002866905ce001c09f86650036001c01040039dfe001433482e71bb2060c0bd8003057e13d40cf8e08803300243668299037e027c009802b0cde034c3cc83370c961d8c46481491185005e00780050cca0ecc019400180160014007908b0cd200043958e17054e386c002908b0cca16546ec8b9f0cd2385c15386df0bbe04640168019004a3b3439582e71df601d471c84991ca60eec1ff817700c60dda000c0050cd20b9c00380010d62008c00b8e5308a9005e0008e53000a19a4173801d00f2001c060800f21161bc43328001004e376400f83b3011e005c77f80290057014448540298252199200ec005000e19a417380010046199400f800f0766002c35883b9037e394c22a809f003a006a011c6b10532366472980f4803b0074002866900021ac4173800704e6394c22a8021895603da00ec0050cca19a46ec801f0002003c1d98027011e005c0338e53057d006e07381171345005e022810b0ac601c2000c0050cd20b9c00f81bf000201e406182b5057244dc332800f0b2a422c6ec8071003a005c24689a3000a19a4173800701ce19946ec8071056a0ae41398117002f019470380e90dbe08c411585bd0e890006002866905ce007c0df800b1bb21994007859504da001c00080170186002401480050cd20b9c00380c11b32422c13986650b2a376413e88c91196) (ReplayFast.packedGroup 2 0xb8005001e422c0008007002201bc0018dd90cca165433482e700122cac59288c713922c5c59386af029205543ae85f10be612ac37e868516522c747da85e10a2a387c04882310ea500260088009002e00040028665001e165484580070016005400680e713ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25942 : (runProg 6 (evenMask 217) (s25942,get4 s25942 0) p25942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h112 h123 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4226 u22 22) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5178 u84 84),Z943,Z943⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4770 u22 22) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u22 22),(R Z5436 u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6918,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u90 Z483 90),(R Z4878 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1504 62),Z5582,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2422 u63 63),(R Z7421 u52 52),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3575⟩,⟨⟨(R Z703 u94 94),(R Z5029 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1796,(R Z5725 u112 112),Z1796,Z1796⟩,(R Z2660 u123 123),Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4484,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R Z5223 u22 22),Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z6788,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R Z296 u72 72),(R Z4804 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5462,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2240 u108 108) u123 123),Z7068,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3355⟩,⟨⟨(R Z541 u76 76),(R Z4901 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5629,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u44 Z2467 44),(R Z7568 u28 28),(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3642⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5065 u22 22) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u44 Z1829 44),Z5750,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2714 u84 84),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4668 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R Z5253 u22 22),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6832,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z331 71),(R Z4826 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5515,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2295,Z7196,Z2295,Z2295⟩,Z3430⟩,⟨⟨Z615,(R Z4934 u22 22),Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5656 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z7665 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨Z811,(R Z5112 u84 84),Z811,Z811⟩,⟨(R Z1869 u108 108),(R Z5848 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2764,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5294 u22 22) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u72 72),Z6885,(R Z2079 u72 72),(R Z2079 u72 72)⟩,Z3071⟩,⟨⟨(R u1 Z398 1),(R Z4846 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),(R Z5559 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z7297 u28 28),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3508⟩,⟨⟨Z651,Z4982,Z651,Z651⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨Z2613,(R Z7810 u52 52),Z2613,Z2613⟩,Z3778⟩,⟨⟨Z864,(R (R Z5141 u84 84) u112 112),Z864,Z864⟩,⟨Z1920,Z6407,Z1920,Z1920⟩,(R u126 Z2807 126),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5185 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,Z6757,Z1965,Z1965⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4775 u22 22) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,Z5441,Z1210,Z1210⟩,⟨(R u44 Z2196 44),Z6926,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3319⟩,⟨⟨Z499,(R (R Z4885 u76 76) u112 112),Z499,Z499⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5590,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2427 u63 63),(R (R Z7451 u28 28) u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R Z5038 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1813,(R Z5733 u112 112),Z1813,Z1813⟩,(R Z2665 u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z5232 u22 22),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2914⟩,⟨⟨(R u7 Z312 7),(R Z4811 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1274 121),(R Z5491 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z7074,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,Z3375⟩,⟨⟨Z547,(R Z4908 u84 84),Z547,Z547⟩,⟨(R u95 Z1637 95),(R Z5634 u112 112),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2509 57),Z7583,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z770,(R Z5090 u84 84),Z770,Z770⟩,⟨Z1845,(R Z5821 u112 112),Z1845,Z1845⟩,(R Z2718 u84 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z5262 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2042,(R (R Z6846 u28 28) u52 52),Z2042,Z2042⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z336 7),(R Z4832 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5521,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2320,Z7204,Z2320,Z2320⟩,Z3449⟩,⟨⟨Z625,Z4954,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5660,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7707,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3733⟩,⟨⟨(R u1 Z825 1),(R (R Z5120 u84 84) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,Z5857,Z1879,Z1879⟩,(R Z2770 u125 125),(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4755 u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5301 u22 22),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4853 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5563,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2362 62),Z7314,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3515⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨Z1761,(R Z5690 u112 112),Z1761,Z1761⟩,Z2633,Z3784⟩,⟨⟨(R u90 Z895 90),(R Z5146 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,(R Z6527 u52 52),Z1924,Z1924⟩,(R u126 Z2815 126),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4356,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R Z5210 u22 22),Z976,Z976⟩,⟨Z1972,Z6764,Z1972,Z1972⟩,(R u127 Z2866 127)⟩,⟨⟨Z247,(R (R Z4779 u22 22) u76 76),Z247,Z247⟩,⟨(R (R Z1229 u72 72) u84 84),Z5448,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2209,Z6938,Z2209,Z2209⟩,Z3327⟩,⟨⟨Z515,(R Z4890 u76 76),Z515,Z515⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5594,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2441 127),(R Z7491 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩,⟨⟨(R u7 Z723 7),Z5048,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,Z2697,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R (R Z5240 u22 22) u112 112),Z1058,Z1058⟩,⟨(R u71 Z2007 71),Z6810,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4817 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z7105 u52 52),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,Z3386⟩,⟨⟨(R u44 Z553 44),(R Z4918 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1659,Z5640,Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩,⟨⟨Z779,(R Z5096 u84 84),Z779,Z779⟩,⟨Z1851,(R Z5838 u112 112),Z1851,Z1851⟩,Z2740,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4738 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5278 u22 22) u112 112),Z1129,Z1129⟩,⟨Z2053,(R Z6861 u52 52),Z2053,Z2053⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R Z4836 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨Z2336,Z7222,Z2336,Z2336⟩,Z3470⟩,⟨⟨Z631,Z4968,Z631,Z631⟩,⟨(R u42 Z1720 42),Z5674,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7732 u52 52),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3750⟩,⟨⟨(R u65 Z845 65),(R Z5125 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5866,Z1897,Z1897⟩,(R u62 Z2777 62),(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4760 u76 76) u84 84),Z161,Z161⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5308 u22 22),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2123 121),Z6894,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z428 65),(R Z4857 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5568 u112 112),Z1464,Z1464⟩,⟨(R u62 Z2368 62),(R Z7375 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3524⟩,⟨⟨Z683,Z4994,Z683,Z683⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,Z2640,Z3792⟩,⟨⟨(R u90 Z910 90),(R Z5168 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1937,Z6731,Z1937,Z1937⟩,Z2825,(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4400,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5218 u22 22),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1976,(R Z6783 u28 28),Z1976,Z1976⟩,Z2878⟩,⟨⟨Z292,(R Z4799 u76 76),Z292,Z292⟩,⟨(R (R Z1234 u72 72) u84 84),Z5452,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2233,Z7054,Z2233,Z2233⟩,Z3341⟩,⟨⟨Z532,(R Z4895 u76 76),Z532,Z532⟩,⟨(R u95 Z1600 95),Z5602,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2449 u112 112),Z7514,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3617⟩,⟨⟨(R u71 Z740 71),(R (R Z5059 u22 22) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z5744,Z1822,Z1822⟩,Z2704,Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4658 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1073,(R Z5249 u22 22),Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z6819 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z327 71),(R Z4821 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),Z5509,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2259 44),Z7189,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3422⟩,⟨⟨(R u44 Z561 44),(R Z4924 u22 22),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1672 1),Z5648,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7624,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5102 u84 84),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1863,(R Z5843 u112 112),Z1863,Z1863⟩,Z2755,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4745 u76 76),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5289 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,(R Z6876 u52 52),Z2059,Z2059⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4842 u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1378 95),(R Z5535 u112 112),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2346 u125 125),Z7243,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z646,Z4976,Z646,Z646⟩,⟨(R u42 Z1729 42),Z5681,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2607 u122 122),Z7798,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6103,Z1903,Z1903⟩,(R u62 Z2789 62),(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨Z166,(R (R Z4764 u76 76) u84 84),Z166,Z166⟩,⟨Z1191,(R Z5424 u112 112),Z1191,Z1191⟩,⟨(R Z2131 u106 106),(R Z6899 u52 52),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u62 Z3192 62)⟩,⟨⟨Z440,(R Z4872 u76 76),Z440,Z440⟩,⟨(R u95 Z1484 95),Z5575,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7412,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3547⟩,⟨⟨Z696,Z4998,Z696,Z696⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,Z2646,Z3806⟩,⟨⟨Z926,(R (R Z5173 u84 84) u112 112),Z926,Z926⟩,⟨Z1950,(R Z6746 u52 52),Z1950,Z1950⟩,(R Z2847 u63 63),(R Z4176 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5180 u84 84),Z958,Z958⟩,⟨Z1955,Z6753,Z1955,Z1955⟩,Z2852⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4771 u22 22) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u22 22),Z5437,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6919,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4881 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u62 Z1510 62),Z5584,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2423,Z7436,Z2423,Z2423⟩,Z3577⟩,⟨⟨(R Z704 u94 94),Z5034,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,(R Z2661 u123 123),Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4486 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),(R (R Z5228 u22 22) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1987 7),(R Z6791 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2905⟩,⟨⟨(R u7 Z304 7),(R (R Z4806 u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5488 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2241 u123 123),Z7069,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3357⟩,⟨⟨(R Z543 u76 76),(R (R Z4904 u22 22) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5630,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u44 Z2472 44),(R Z7578 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5066 u22 22) u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z5800 u112 112),Z1831,Z1831⟩,(R Z2715 u84 84),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4676,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5255 u22 22),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6834,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z332 71),(R Z4827 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5516,Z1341,Z1341⟩,⟨Z2310,Z7197,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z618,(R Z4935 u22 22),Z618,Z618⟩,⟨(R u65 Z1695 65),Z5657,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z7691 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩,⟨⟨(R u1 Z814 1),(R Z5113 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),(R Z5850 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2766 u125 125),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5295 u22 22) u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6886,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z405 1),(R Z4847 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),Z5560,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),Z7299,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3509⟩,⟨⟨Z652,Z4983,Z652,Z652⟩,⟨Z1754,(R Z5687 u112 112),Z1754,Z1754⟩,⟨Z2629,(R Z7815 u52 52),Z2629,Z2629⟩,Z3780⟩,⟨⟨Z868,(R Z5142 u84 84),Z868,Z868⟩,⟨Z1921,Z6419,Z1921,Z1921⟩,(R u126 Z2809 126),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4342 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5188 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z6758,Z1966,Z1966⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4776 u22 22) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z5443,Z1212,Z1212⟩,⟨(R u44 Z2198 44),Z6932,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3321⟩,⟨⟨Z503,(R (R Z4886 u76 76) u112 112),Z503,Z503⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5591 u112 112),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2438,Z7461,Z2438,Z2438⟩,Z3594⟩,⟨⟨(R u7 Z714 7),(R Z5039 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R Z5734 u112 112),Z1814,Z1814⟩,Z2693,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4526 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5233 u22 22),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R Z6804 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2916⟩,⟨⟨(R u7 Z314 7),(R Z4813 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5492 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z7075,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3382⟩,⟨⟨Z548,(R Z4909 u84 84),Z548,Z548⟩,⟨(R u95 Z1638 95),(R Z5635 u112 112),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2512 57),(R Z7586 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z771,(R Z5091 u84 84),Z771,Z771⟩,⟨Z1847,Z5826,Z1847,Z1847⟩,Z2719,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4733 u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5264 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,(R Z6847 u28 28),Z2044,Z2044⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 Z337 7),(R Z4833 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z5524,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,Z7209,Z2323,Z2323⟩,Z3451⟩,⟨⟨Z626,(R Z4959 u112 112),Z626,Z626⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7716 u52 52),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3735⟩,⟨⟨(R u1 Z827 1),(R Z5121 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,Z5858,Z1893,Z1893⟩,(R Z2771 u125 125),(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4756 u76 76) u84 84),Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z5304 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6890,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z422 65),(R Z4854 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z7326,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3517⟩,⟨⟨Z663,Z4987,Z663,Z663⟩,⟨(R Z1762 u106 106),(R Z5691 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2634 u52 52),Z3786⟩,⟨⟨(R u90 Z899 90),(R (R Z5158 u84 84) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1925,Z6713,Z1925,Z1925⟩,(R u126 Z2816 126),(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5211 u22 22),Z982,Z982⟩,⟨Z1973,Z6779,Z1973,Z1973⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4780 u22 22) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5449,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2226,Z6939,Z2226,Z2226⟩,Z3328⟩,⟨⟨Z517,(R Z4891 u76 76),Z517,Z517⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5595,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2443 127),Z7494,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3614⟩,⟨⟨(R u71 Z733 71),Z5052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,Z2698,Z3835⟩⟩,⟨⟨⟨Z35,(R Z4622 u112 112),Z35,Z35⟩,⟨Z1067,(R Z5242 u22 22),Z1067,Z1067⟩,⟨(R u71 Z2010 71),Z6811,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z324 71),(R Z4818 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1316 90),Z5500,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z7123,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,Z3388⟩,⟨⟨(R u44 Z555 44),(R Z4919 u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1663 1),Z5641,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨Z780,(R Z5097 u84 84),Z780,Z780⟩,⟨Z1854,(R Z5839 u112 112),Z1854,Z1854⟩,Z2741,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4739 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5282 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,Z6864,Z2054,Z2054⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4838 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1372 95),Z5529,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2342 u125 125),Z7240,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3489⟩,⟨⟨Z632,Z4971,Z632,Z632⟩,⟨(R u42 Z1723 42),Z5676,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2589,(R Z7754 u28 28),Z2589,Z2589⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R Z5127 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5869,Z1899,Z1899⟩,(R u62 Z2780 62),(R Z4000 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4761 u76 76) u84 84) u112 112),Z162,Z162⟩,⟨Z1182,(R Z5310 u22 22),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4869 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),(R Z5569 u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u126 Z2382 126),Z7398,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3525⟩,⟨⟨Z685,(R Z4995 u112 112),Z685,Z685⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,Z2642,Z3801⟩,⟨⟨(R Z913 u84 84),(R Z5169 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,Z6732,Z1945,Z1945⟩,Z2826,(R (R Z4164 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5219 u22 22),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,Z2888⟩,⟨⟨Z293,(R Z4800 u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5457 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u108 108) u123 123),Z7055,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3351⟩,⟨⟨Z535,(R Z4896 u76 76),Z535,Z535⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u44 Z2459 44),Z7515,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3619⟩,⟨⟨(R u71 Z742 71),(R (R Z5060 u22 22) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1823 44),Z5745,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2706,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4660 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,(R Z5250 u22 22),Z1074,Z1074⟩,⟨(R u71 Z2018 71),Z6824,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z328 71),(R Z4822 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5510,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2260 44),Z7191,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3425⟩,⟨⟨(R u44 Z564 44),(R (R Z4930 u22 22) u112 112),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1675 1),Z5650,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),(R Z7625 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),(R Z5103 u84 84),(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,⟨(R Z1866 u108 108),(R Z5844 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2757,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5290 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,Z6877,Z2062,Z2062⟩,(R u57 Z3032 57)⟩,⟨⟨Z387,(R Z4843 u76 76),Z387,Z387⟩,⟨(R u95 Z1379 95),Z5536,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2347 u125 125),(R Z7270 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨Z647,Z4977,Z647,Z647⟩,⟨(R u42 Z1730 42),Z5682,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2608 u122 122),(R Z7801 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R Z5134 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z6179,Z1905,Z1905⟩,(R u126 Z2800 126),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4765 u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1199,Z5429,Z1199,Z1199⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6900,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u42 Z453 42),(R Z4873 u76 76),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u95 Z1485 95),Z5578,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2401,(R Z7413 u28 28),Z2401,Z2401⟩,Z3550⟩,⟨⟨(R Z699 u94 94),(R Z5005 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,Z5702,Z1791,Z1791⟩,Z2649,Z3818⟩,⟨⟨Z938,(R (R Z5174 u84 84) u112 112),Z938,Z938⟩,⟨Z1951,Z6748,Z1951,Z1951⟩,Z2848,(R Z4180 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4248 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5181 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z6754 u28 28),Z1957,Z1957⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4772 u22 22) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u22 22),Z5438,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2189,Z6924,Z2189,Z2189⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z493,(R (R Z4883 u76 76) u112 112),Z493,Z493⟩,⟨(R u62 Z1516 62),Z5587,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2425 u63 63),Z7437,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3579⟩,⟨⟨Z705,(R Z5036 u112 112),Z705,Z705⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,(R Z2663 u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z5230 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2910⟩,⟨⟨(R u7 Z306 7),(R Z4807 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5489 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z7071,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3359⟩,⟨⟨(R Z544 u76 76),(R Z4906 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5632 u112 112),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2478 u64 64),Z7580,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3645⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5071 u22 22) u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u44 Z1833 44),(R Z5818 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2716 u84 84),Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z5256 u22 22),Z1121,Z1121⟩,⟨Z2030,(R Z6837 u52 52),Z2030,Z2030⟩,(R u57 Z2944 57)⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4829 u76 76),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5518,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2316,(R Z7200 u52 52),Z2316,Z2316⟩,Z3445⟩,⟨⟨Z620,Z4952,Z620,Z620⟩,⟨(R u65 Z1698 65),Z5658,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R (R Z7695 u28 28) u52 52),Z2556,Z2556⟩,Z3712⟩,⟨⟨(R u1 Z817 1),(R Z5115 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,(R Z2767 u125 125),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4753 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5296 u22 22) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u72 72) u112 112),Z6887,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4850 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,Z5561,Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z7300,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3510⟩,⟨⟨Z653,(R Z4984 u112 112),Z653,Z653⟩,⟨(R Z1759 u106 106),(R Z5688 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2630,(R Z7817 u52 52),Z2630,Z2630⟩,Z3782⟩,⟨⟨Z880,(R Z5144 u84 84),Z880,Z880⟩,⟨Z1922,(R Z6443 u52 52),Z1922,Z1922⟩,(R u126 Z2812 126),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4348,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5190 u84 84),Z971,Z971⟩,⟨Z1968,Z6759,Z1968,Z1968⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4777 u22 22) u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,Z5446,Z1217,Z1217⟩,⟨Z2200,Z6933,Z2200,Z2200⟩,Z3322⟩,⟨⟨Z512,(R (R Z4887 u76 76) u112 112),Z512,Z512⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5592,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2439 127),Z7463,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3595⟩,⟨⟨(R u7 Z716 7),(R Z5040 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,(R Z5735 u112 112),Z1815,Z1815⟩,Z2694,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5235 u22 22),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6807,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2917⟩,⟨⟨(R u7 Z315 7),(R Z4814 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z7080 u52 52),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,Z3384⟩,⟨⟨(R u44 Z550 44),(R Z4910 u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u95 Z1640 95),(R Z5636 u112 112),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2515 57),Z7587,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨Z774,(R Z5094 u84 84),Z774,Z774⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,Z2729,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4734 u22 22) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5265 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z6856,Z2047,Z2047⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),(R Z4834 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5525 u112 112),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2332,Z7216,Z2332,Z2332⟩,Z3452⟩,⟨⟨Z628,Z4964,Z628,Z628⟩,⟨(R u65 Z1704 65),Z5672,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7718,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R Z5122 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5860,Z1894,Z1894⟩,Z2772,(R Z3993 u76 76)⟩⟩,⟨⟨⟨Z153,(R (R Z4757 u76 76) u84 84),Z153,Z153⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5305 u22 22),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6891 u28 28),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z424 65),(R Z4855 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1453,(R Z5566 u112 112),Z1453,Z1453⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z7330 u52 52),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3519⟩,⟨⟨Z675,Z4988,Z675,Z675⟩,⟨(R Z1763 u106 106),Z5693,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2635 u52 52),Z3787⟩,⟨⟨(R u90 Z907 90),(R (R Z5165 u84 84) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,Z6715,Z1928,Z1928⟩,(R u126 Z2818 126),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5214 u22 22),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1974,Z6780,Z1974,Z1974⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z270 u22 22),(R (R Z4781 u22 22) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1232 u72 72),Z5450,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2228,Z7038,Z2228,Z2228⟩,Z3335⟩,⟨⟨Z518,(R Z4892 u76 76),Z518,Z518⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5596,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2444 127),(R Z7499 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3615⟩,⟨⟨(R u71 Z736 71),Z5054,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,Z5740,Z1819,Z1819⟩,Z2700,Z3837⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4650 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R Z5245 u22 22),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z6813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z325 71),(R (R Z4819 u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1317 90),Z5501,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u42 Z2257 42) 44),Z7158,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,Z3390⟩,⟨⟨Z557,(R Z4922 u22 22),Z557,Z557⟩,⟨(R u1 Z1666 1),Z5644,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z7607,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩,⟨⟨Z783,(R Z5099 u84 84),Z783,Z783⟩,⟨Z1856,(R Z5840 u112 112),Z1856,Z1856⟩,Z2744,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4742 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5283 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z6867 u52 52),Z2055,Z2055⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z4840 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1373 95),Z5530,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2344 u125 125),Z7241,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨Z635,(R Z4972 u112 112),Z635,Z635⟩,⟨Z1724,Z5678,Z1724,Z1724⟩,⟨Z2590,(R (R Z7757 u28 28) u52 52),Z2590,Z2590⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R Z5130 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z5963,Z1900,Z1900⟩,(R u62 Z2783 62),(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4762 u76 76) u84 84),Z163,Z163⟩,⟨Z1187,Z5418,Z1187,Z1187⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u65 Z431 65),(R Z4870 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u31 31),(R Z5570 u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u126 Z2384 126),Z7400,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨Z689,Z4996,Z689,Z689⟩,⟨Z1788,Z5698,Z1788,Z1788⟩,Z2643,Z3803⟩,⟨⟨Z917,(R Z5170 u84 84),Z917,Z917⟩,⟨Z1948,Z6733,Z1948,Z1948⟩,Z2831,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5220 u22 22),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R Z294 u72 72),(R Z4801 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1250 57),Z5458,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2238 u108 108) u123 123),Z7060,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3352⟩,⟨⟨Z538,(R Z4898 u76 76),Z538,Z538⟩,⟨Z1620,(R Z5618 u112 112),Z1620,Z1620⟩,⟨(R u44 Z2461 44),Z7517,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3620⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5061 u22 22) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1825,Z5747,Z1825,Z1825⟩,Z2709,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4662 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R (R Z5251 u22 22) u112 112),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z6829 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z329 71),(R Z4823 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5513,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2261 44),(R Z7192 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3427⟩,⟨⟨Z599,(R Z4932 u22 22),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z7633 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z5108 u84 84) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1867,(R Z5845 u112 112),Z1867,Z1867⟩,Z2758,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4747 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5292 u22 22) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2068,(R Z6881 u52 52),Z2068,Z2068⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z389 1),(R Z4844 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1384 95),Z5539,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2348,Z7293,Z2348,Z2348⟩,Z3505⟩,⟨⟨Z649,Z4979,Z649,Z649⟩,⟨Z1735,Z5683,Z1735,Z1735⟩,⟨(R Z2611 u122 122),Z7803,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R Z5135 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z6299,Z1914,Z1914⟩,(R u126 Z2803 126),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4766 u76 76) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,Z5431,Z1200,Z1200⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6906,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩,⟨⟨(R Z461 u26 26),(R Z4874 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1487 95),Z5579,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2403,Z7415,Z2403,Z2403⟩,Z3572⟩,⟨⟨(R Z701 u94 94),Z5009,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1793,Z5703,Z1793,Z1793⟩,Z2651,Z3821⟩,⟨⟨Z940,(R (R Z5175 u84 84) u112 112),Z940,Z940⟩,⟨Z1952,Z6749,Z1952,Z1952⟩,(R Z2849 u63 63),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4316,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5184 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z6756,Z1959,Z1959⟩,(R u127 Z2856 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4773 u22 22) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,Z5440,Z1207,Z1207⟩,⟨(R u44 Z2194 44),Z6925,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3318⟩,⟨⟨Z496,(R (R Z4884 u76 76) u112 112),Z496,Z496⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5589,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2426 u63 63),Z7439,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R Z5037 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5732 u112 112),Z1805,Z1805⟩,(R Z2664 u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5231 u22 22),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2911⟩,⟨⟨(R u7 Z309 7),(R Z4810 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5490 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z7072 u28 28),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,Z3373⟩,⟨⟨Z545,(R Z4907 u84 84),Z545,Z545⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5633 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,Z7581,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z758,(R Z5088 u84 84),Z758,Z758⟩,⟨(R u44 Z1836 44),(R Z5820 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2717 u84 84),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4700,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R (R Z5261 u22 22) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,(R Z6842 u28 28),Z2041,Z2041⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4831 u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5519,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2318,Z7202,Z2318,Z2318⟩,Z3446⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨(R u65 Z1700 65),Z5659,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7696 u28 28),Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5116 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,(R Z2769 u125 125),(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4754 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5300 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u72 72) u112 112),Z6888,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z4852 u76 76) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1433 90),Z5562,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u42 Z2360 42) 62),Z7301,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,Z3512⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨(R Z1760 u106 106),(R Z5689 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,(R Z7825 u52 52),Z2632,Z2632⟩,Z3783⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5145 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,Z6515,Z1923,Z1923⟩,(R u126 Z2813 126),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5208 u22 22),Z973,Z973⟩,⟨Z1969,(R Z6762 u52 52),Z1969,Z1969⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4778 u22 22) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,(R Z5447 u112 112),Z1223,Z1223⟩,⟨Z2207,Z6935,Z2207,Z2207⟩,Z3326⟩,⟨⟨Z514,(R Z4889 u76 76),Z514,Z514⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5593,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2440,Z7469,Z2440,Z2440⟩,Z3596⟩,⟨⟨(R u7 Z720 7),Z5045,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1816,(R Z5736 u112 112),Z1816,Z1816⟩,Z2695,Z3832⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5238 u22 22),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z6808 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2923⟩,⟨⟨(R u7 Z316 7),(R Z4815 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z7096,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,Z3385⟩,⟨⟨Z551,(R (R Z4914 u84 84) u112 112),Z551,Z551⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨(R u57 Z2518 57),(R Z7591 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨Z777,(R (R Z5095 u84 84) u112 112),Z777,Z777⟩,⟨Z1850,Z5835,Z1850,Z1850⟩,Z2735,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4737 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5266 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2052,Z6858,Z2052,Z2052⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),(R Z4835 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨Z2334,Z7221,Z2334,Z2334⟩,Z3469⟩,⟨⟨Z629,Z4967,Z629,Z629⟩,⟨Z1712,(R Z5673 u112 112),Z1712,Z1712⟩,⟨(R Z2585 u58 58),(R Z7721 u52 52),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3739⟩,⟨⟨(R u65 Z843 65),(R Z5124 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5864,Z1895,Z1895⟩,(R u62 Z2774 62),(R Z3995 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4759 u76 76) u84 84),Z160,Z160⟩,⟨(R u71 Z1174 71),(R Z5307 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6893,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z427 65),(R Z4856 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,(R Z5567 u112 112),Z1455,Z1455⟩,⟨(R u62 (R u42 Z2367 42) 62),Z7347,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,Z3522⟩,⟨⟨Z682,Z4989,Z682,Z682⟩,⟨(R Z1764 u106 106),Z5694,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2637 u52 52),Z3789⟩,⟨⟨(R u90 Z908 90),(R Z5167 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,Z6716,Z1931,Z1931⟩,Z2821,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5215 u22 22) u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1975,Z6782,Z1975,Z1975⟩,Z2874⟩,⟨⟨Z290,(R (R Z4782 u22 22) u76 76),Z290,Z290⟩,⟨(R (R Z1233 u72 72) u84 84),Z5451,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2230,(R Z7051 u52 52),Z2230,Z2230⟩,Z3339⟩,⟨⟨Z519,(R Z4894 u76 76),Z519,Z519⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5601 u112 112),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2446 127),(R Z7512 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3616⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5058 u22 22) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u44 Z1820 44),Z5741,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2703,Z3839⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4654 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R Z5247 u22 22),Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R Z6816 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z4820 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1322 90),Z5506,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z7188,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,Z3413⟩,⟨⟨(R u44 Z559 44),(R Z4923 u22 22),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u1 Z1668 1),Z5645,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z7613,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨Z787,(R Z5100 u84 84),Z787,Z787⟩,⟨Z1860,(R Z5841 u112 112),Z1860,Z1860⟩,Z2748,Z3878⟩⟩,⟨⟨⟨Z87,(R (R Z4744 u76 76) u112 112),Z87,Z87⟩,⟨(R u7 Z1139 7),(R (R Z5285 u22 22) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6869,Z2057,Z2057⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R Z4841 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5534,Z1375,Z1375⟩,⟨(R Z2345 u125 125),Z7242,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨Z644,Z4973,Z644,Z644⟩,⟨(R u42 Z1726 42),(R Z5680 u112 112),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2602,(R (R Z7768 u28 28) u52 52),Z2602,Z2602⟩,Z3757⟩,⟨⟨(R u65 Z851 65),(R (R Z5131 u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6031,Z1902,Z1902⟩,(R u62 Z2786 62),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨Z164,(R (R Z4763 u76 76) u84 84),Z164,Z164⟩,⟨Z1189,Z5423,Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z6898,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3191 62)⟩,⟨⟨Z436,(R Z4871 u76 76),Z436,Z436⟩,⟨Z1472,Z5574,Z1472,Z1472⟩,⟨(R u126 Z2394 126),Z7403,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩,⟨⟨Z691,Z4997,Z691,Z691⟩,⟨Z1789,Z5699,Z1789,Z1789⟩,Z2645,Z3805⟩,⟨⟨Z924,(R (R Z5172 u84 84) u112 112),Z924,Z924⟩,⟨Z1949,Z6737,Z1949,Z1949⟩,Z2832,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4442 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5222 u22 22),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R Z295 u72 72),(R Z4802 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 Z1251 57),Z5461,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2239 u108 108) u123 123),Z7061,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3353⟩,⟨⟨(R Z540 u76 76),(R Z4899 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5625 u112 112),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2463,(R Z7520 u52 52),Z2463,Z2463⟩,Z3635⟩,⟨⟨(R u71 Z746 71),(R (R Z5064 u22 22) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1827 44),Z5748,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2713,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4666 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5252 u22 22),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z330 71),(R Z4824 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5514 u112 112),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2262 44),Z7194,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3428⟩,⟨⟨Z609,(R Z4933 u22 22),Z609,Z609⟩,⟨(R u65 Z1692 65),Z5655,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5111 u84 84),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1868 u108 108),(R Z5847 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2761,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5293 u22 22) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2078 u72 72) u112 112),Z6884,(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z392 1),(R Z4845 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u123 123),Z5540,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u62 Z2351 62),Z7294,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3506⟩,⟨⟨Z650,Z4980,Z650,Z650⟩,⟨Z1741,Z5684,Z1741,Z1741⟩,⟨(R Z2612 u122 122),(R Z7806 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3776⟩,⟨⟨Z859,(R Z5136 u84 84),Z859,Z859⟩,⟨Z1919,Z6319,Z1919,Z1919⟩,(R u126 Z2806 126),(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4769 u22 22) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6911,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z472 90),(R (R Z4876 u76 76) u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5581,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2408,Z7416,Z2408,Z2408⟩,Z3574⟩,⟨⟨(R Z702 u94 94),Z5010,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1794,Z5705,Z1794,Z1794⟩,Z2655,Z3823⟩,⟨⟨Z942,(R (R Z5176 u84 84) u112 112),Z942,Z942⟩,⟨Z1953,Z6750,Z1953,Z1953⟩,(R Z2850 u63 63),(R Z4200 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25942 ok25942)
