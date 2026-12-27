import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22367 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6715389547731715719196) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 7231790284410349322248) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772278987) (lf 765702103586127908) (lf 15772278987) (lf 15772278987)) (lf 132507124990160)) (node (node (lf 24740957921293) (lf 1026919677798449204) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 7453277314084833198088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 130854232637544) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 10182836931262867980292) (lf 1008908577555415098) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 7305676342096147333132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826911) (lf 1008892087498440732)) (node (node (lf 88521223397517) (lf 8486511196778003169364) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115489988768) (lf 720658410730946582) (lf 106115489988768) (lf 106115489988768)) (lf 131407143297191) (lf 105562445103168))) (node (node (node (lf 1204363) (lf 1026906483658915868) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 7305586267904576503816) (lf 15503646887) (lf 15503646887)) (node (lf 14832771213) (lf 7453376409769309945894) (lf 14832771213) (lf 14832771213)) (lf 2023651)) (node (node (lf 647215) (lf 8634085131775761973300) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 74773770518536) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 936856481612562500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 1035933474257174592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986125593821334) (lf 936825695286984716) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332622901280) (lf 94567328825388)) (node (node (lf 2080595991) (lf 1053968763756265558) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 891795196571336726) (lf 15235375299) (lf 15235375299)) (lf 60480320979018) (lf 126453166161992))) (node (node (node (lf 11074084997) (lf 8633895976193365557292) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 828750301493461000) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7674737340853250474026) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 3288473613) (lf 954863182198407222) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 8191291192222633558024) (lf 12953460881) (lf 12953460881)) (node (lf 6510288983) (lf 999913473465630800) (lf 6510288983) (lf 6510288983)) (lf 3211591)) (node (node (lf 14563844233) (lf 1053958868151468104) (lf 14563844233) (lf 14563844233)) (node (lf 103916399583387) (lf 7305658332095684329492) (lf 103916399583387) (lf 103916399583387)) (lf 7181475939) (lf 1035926879402246196)) (node (node (lf 106113677910173) (lf 1103490770423824406) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 891813891624452122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177901) (lf 119855827861590))) (node (node (node (lf 1368199) (lf 8855446056262632734764) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 828753600028393480) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 891820490707484740) (lf 53331750363153) (lf 53331750363153)) (lf 1949918)) (node (node (lf 1812111379) (lf 1026920777310191670) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 828747003226963980) (lf 12148170915) (lf 12148170915)) (lf 122610245066907) (lf 100064886702087)) (node (node (lf 120409073885339) (lf 1080987063388209224) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084401006900703232156) (lf 7674737328758622568468) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57181383442468) (lf 1053942377691824182)) (node (node (lf 2617548835) (lf 6272523563778688778248) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 792721502327144480) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994831) (lf 1080983766665396314)))) (node (node (node (node (lf 286739) (lf 819740898920677404) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 7969660047360073564168) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 7674737337554715590692) (lf 129206509461699) (lf 129206509461699)) (lf 132506990543024)) (node (node (lf 9887652990688889487364) (lf 954862082821095476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 101164197068808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 972886377069330494) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 117108525670547) (lf 1080966172667084858) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 972878683977744396) (lf 1499191) (lf 1499191)) (lf 15101321435) (lf 1035913685262712860)) (node (node (lf 88521223348365) (lf 8855464092651374805076) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 828755799991205910) (lf 4765294659) (lf 4765294659)) (lf 1108012517094375590) (lf 1080969473014235200))) (node (node (node (lf 1597587) (lf 1035913683047989276) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8191029983444245594120) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472298791108) (lf 8781541983078813581350) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1859763)) (node (node (lf 1695889) (lf 8855464075059188760628) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 7969876220142187741192) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 7969903275824812474438) (lf 52232775721031) (lf 52232775721031)) (lf 3195173)) (node (node (lf 12282159251) (lf 8412670166292385923136) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 675621314945531924) (lf 12953526455) (lf 12953526455)) (lf 123710025179345) (lf 1035922481624170540)) (node (node (lf 6375596055) (lf 8486529214475047567450) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 6272613645666841002010) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407411765419) (lf 131948912115723))) (node (node (node (lf 13221601413) (lf 981879282807144492) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 7453205256490795139080) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 936842187961401386) (lf 14966989007) (lf 14966989007)) (lf 966760)) (node (node (lf 3288604689) (lf 1026920777310076982) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 8781623031379431981064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5973385289) (lf 3162443)) (node (node (lf 828750302433935496) (lf 125351037157448) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 846779546229620890) (lf 7305703368091958116372) (lf 846779546229620890) (lf 846779546229620890)) (lf 15772459235) (lf 1080962875944468532)) (node (node (lf 123708011454623) (lf 1103490773510832196) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457193447558) (lf 101165405372442) (lf 126457193447558) (lf 126457193447558)) (lf 1957999) (lf 125353654517846))) (node (node (node (lf 1122437) (lf 819754093999734836) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 7674593206973476683784) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 909835988728627270) (lf 16175079633) (lf 16175079633)) (lf 3227907)) (node (node (lf 12013707411) (lf 8412697182392592056374) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 6272613637970259607564) (lf 12282388627) (lf 12282388627)) (lf 999920078253801626) (lf 126452897726475)) (node (node (lf 8043492070650799079562) (lf 1053968763756265544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 909808495569223700) (lf 34638576148511) (lf 34638576148511)) (lf 130307497435301) (lf 102263910105146)) (node (node (lf 12013838499) (lf 7305541231908302716936) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 891800691847708704) (lf 57730333745221) (lf 57730333745221)) (lf 16040911023) (lf 1035951068926492768)))) (node (node (node (node (lf 1138821) (lf 8633895967397272535068) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 5682272789415183171592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415749) (lf 972867686445547556) (lf 14027415749) (lf 14027415749)) (lf 811091)) (node (node (lf 95118293049477) (lf 8855392017465150701620) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 936849886690279432) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 7453376426261984362564) (lf 48384216547396) (lf 48384216547396)) (lf 3162391)) (node (node (lf 14295474325) (lf 1080966172667199546) (lf 14295474325) (lf 14295474325)) (node (lf 531458844581576742) (lf 936825693676224524) (lf 531458844581576742) (lf 531458844581576742)) (lf 14967070879) (lf 1080949681804935196)) (node (node (lf 8117288054694580748428) (lf 1035947767908483158) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 936849887629803542) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 119856096297032))) (node (node (node (lf 1409359877) (lf 8855464061865049227292) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 828747002958528520) (lf 11879620745) (lf 11879620745)) (node (lf 1062970471896088716) (lf 8191291208715307974694) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2007253)) (node (node (lf 1302663) (lf 7822257256844736544822) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 7674737322161552801800) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 8191327255104513048646) (lf 52232641372183) (lf 52232641372183)) (lf 3260711)) (node (node (lf 10134659209) (lf 1080969471202082880) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 7969687075554907602964) (lf 12953526453) (lf 12953526453)) (lf 123709622460577) (lf 98965106786356)) (node (node (lf 14966579355) (lf 8855491123045232099428) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 7969714100451206758426) (lf 15369674949) (lf 15369674949)) (lf 1062978719843958954) (lf 981901276059746388))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085690412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082649251) (lf 720650714149552136) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 7305793455477668479024) (lf 16040714443) (lf 16040714443)) (lf 2007229)) (node (node (lf 11879456909) (lf 954863182332723254) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 7305577262904345001996) (lf 3557187619) (lf 3557187619)) (lf 1794139) (lf 3277151)) (node (node (lf 972878685320429704) (lf 1008926169741606984) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107373) (lf 891813891221798932) (lf 12685107373) (lf 12685107373)) (lf 15504007363) (lf 954863185621057590)) (node (node (lf 106113677893777) (lf 1103500669249847366) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964805) (lf 7674737332057157451802) (lf 48933166964805) (lf 48933166964805)) (lf 13503521126143398363182) (lf 131950455947350))) (node (node (node (lf 221195) (lf 8486322028001467220020) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 828755799051681800) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 108864000032838) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178761)) (node (node (lf 12013756563) (lf 8855446061760190873654) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7969714092754625363980) (lf 1482805) (lf 1482805)) (lf 1810651) (lf 819740903148535836)) (node (node (lf 1286173) (lf 1008922871206690900) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 999880488116797460) (lf 4362584096) (lf 4362584096)) (lf 9003074083391570215076) (lf 1008908580172857402)) (node (node (lf 15235113123) (lf 8190984947447971807240) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 7674737335355692335136) (lf 48933703852041) (lf 48933703852041)) (lf 62129856716849) (lf 1035953267681312868)))) (node (node (node (node (lf 1138823) (lf 954848888547246108) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 6272568599774962565128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713357) (lf 1071957877524906022) (lf 13624713357) (lf 13624713357)) (lf 2023669)) (node (node (lf 6346382602072256233604) (lf 1053941275965440052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 882780298319216648) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 891820485338775620) (lf 119311307530437) (lf 119311307530437)) (lf 3293463)) (node (node (lf 117108525670533) (lf 105558888218688) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986675685277862) (lf 7453376395475658784780) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 53332690018337) (lf 94562832187399)) (node (node (lf 8117414157133615890572) (lf 1080987063388209238) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 7969876227838769135638) (lf 13624729795) (lf 13624729795)) (lf 7047258185) (lf 125353386082376))) (node (node (node (lf 2483200005) (lf 7822239236948668891180) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 7969687068957837836296) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 909828291207708714) (lf 5302214727) (lf 5302214727)) (lf 974935)) (node (node (lf 1695903) (lf 7822284278442500816950) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 7674755336560062316552) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1071965570348154950) (lf 53332287348821) (lf 53332287348821)) (lf 3309873)) (node (node (lf 10805747849) (lf 981901273039798344) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 7453205263087864905748) (lf 34638576050203) (lf 34638576050203)) (lf 1013431976446263456) (lf 981883684142137396)) (node (node (lf 53330676293661) (lf 1103500665089097736) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 7305658335394219212826) (lf 47833655337027) (lf 47833655337027)) (lf 1941739) (lf 1026937272601968724))) (node (node (node (lf 319495) (lf 1035922479141011500) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 7674584199774221926408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 936845486496284720) (lf 1712209) (lf 1712209)) (lf 134156258083004)) (node (node (lf 11879587985) (lf 8486457137089800208438) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 8781316788803793485836) (lf 3959840803) (lf 3959840803)) (lf 51683154018330) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 1080983764853276744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 7305793440084505690132) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 981884783653765174)) (node (node (lf 15100813457) (lf 5534653800828964536328) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 738678306798600224) (lf 57729796874311) (lf 57729796874311)) (lf 16175194343) (lf 1026940570868416602))) (node (node (node (lf 1269899) (lf 954862082686779444) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 828759097586614280) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 972891881070067792) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 46731190509587) (lf 864793387868880954) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557064724) (lf 7305658327697637818380) (lf 3557064724) (lf 3557064724)) (lf 15101304989) (lf 954848892238331932)) (node (node (lf 18143888187405) (lf 1080980466318360660) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 693636810148102166) (lf 106115557105825) (lf 106115557105825)) (lf 61029942616103) (lf 1080966174479351866)) (node (node (lf 55528894341157) (lf 5682263782215928414216) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 972865487422292000) (lf 58829979607107) (lf 58829979607107)) (lf 62129386946608) (lf 1053968765970890854))))) (node (node (node (node (node (lf 286725) (lf 774704902646890524) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 7305577260705321746440) (lf 12148121765) (lf 12148121765)) (node (lf 14698504387) (lf 792723701350400036) (lf 14698504387) (lf 14698504387)) (lf 132507124990128)) (node (node (lf 24740957888517) (lf 1035926877187407924) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 7674638242969750470664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 891820483057057854) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 1026922976333332538) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002839869819446395028) (lf 765688909446594572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690034775) (lf 1008892087766876188)) (node (node (lf 103914654638235) (lf 8634085149367948017748) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115221553312) (lf 7305649325995941199894) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720846534) (lf 1008911878707740736))) (node (node (node (lf 1335435) (lf 1035913683047874588) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 7453160220494521352200) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906513037) (lf 7674737338654227218470) (lf 15906513037) (lf 15906513037)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 8855446060660679245876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7305793433487435923464) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 972885278631592004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211553)) (node (node (lf 10256777031044682629126) (lf 1080969471201968192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 972854492306014220) (lf 106115288719541) (lf 106115288719541)) (lf 53332622835744) (lf 1008900883591462956)) (node (node (lf 4228112411) (lf 1080990361923141718) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 936831192845123606) (lf 1613893) (lf 1613893)) (lf 60480320978986) (lf 128652189450312))) (node (node (node (lf 13221568645) (lf 837764093523214380) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 720650711330979848) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 7969885246033140170794) (lf 7449862223) (lf 7449862223)) (lf 2023607)) (node (node (lf 5435957261) (lf 100061330079798) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 936823496263729160) (lf 16174817457) (lf 16174817457)) (node (lf 5973401673) (lf 1071975465952804952) (lf 5973401673) (lf 5973401673)) (lf 3227975)) (node (node (lf 14564139157) (lf 1080980466318344264) (lf 14564139157) (lf 14564139157)) (node (lf 103366643826858) (lf 747678908983590932) (lf 103366643826858) (lf 103366643826858)) (lf 7181492323) (lf 1035926879670681652)) (node (node (lf 123705863954589) (lf 1103490770692259866) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486173379) (lf 936849887898239002) (lf 127007486173379) (lf 127007486173379)) (lf 1941733) (lf 119856096297046))) (node (node (node (lf 1630343) (lf 6863008549512073887796) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 7231871349203642138632) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 936856486981271620) (lf 15101206735) (lf 15101206735)) (lf 16510730462)) (node (node (lf 1812127763) (lf 1035927976699150390) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 7305604284502109274124) (lf 12148170899) (lf 12148170899)) (lf 122610245001371) (lf 9328836615)) (node (node (lf 120407194820755) (lf 1035953265466703944) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244535) (lf 7969885233938512265236) (lf 35738356244535) (lf 35738356244535)) (lf 55531914428452) (lf 1080963975187660854)) (node (node (lf 2886000675) (lf 6493884492663606050824) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 891813892027105312) (lf 48933703852101) (lf 48933703852101)) (lf 16040943823) (lf 1026943869403299936)))) (node (node (node (node (lf 548899) (lf 7822239228152575868956) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 8191020976244990836744) (lf 15369412773) (lf 15369412773)) (node (lf 129207314800843) (lf 7969885242734605287460) (lf 129207314800843) (lf 129207314800843)) (lf 974947)) (node (node (lf 95118293082253) (lf 8265096207105371308084) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 882806691161735176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981901281160872082) (lf 108858631045182) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178773)) (node (node (lf 117110136283283) (lf 954865381355978810) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 999900281742016524) (lf 30239992635415) (lf 30239992635415)) (lf 15101321423) (lf 1035913685531148316)) (node (node (lf 103914654638221) (lf 8855473099850629562452) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 7305676347593705472022) (lf 5033730115) (lf 5033730115)) (lf 1108016365720617126) (lf 116557292929096))) (node (node (node (lf 1597603) (lf 1080949679992782876) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 675614717875765256) (lf 11208532105) (lf 11208532105)) (node (lf 990906280788394124) (lf 7674755353052736733222) (lf 990906280788394124) (lf 990906280788394124)) (lf 1728691)) (node (node (lf 1302667) (lf 8855473082258443518004) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 882780300735184904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 909835983359918150) (lf 52232775720983) (lf 52232775720983)) (lf 3162407)) (node (node (lf 12282224791) (lf 1008911876090413120) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 6272586620770541846548) (lf 12953526455) (lf 12953526455)) (lf 123710025113761) (lf 819754097288069172)) (node (node (lf 6375858207) (lf 8486529217773582450784) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 828750302701420570) (lf 14295802051) (lf 14295802051)) (lf 1071986469458690250) (lf 131950724382792))) (node (node (node (lf 11074183301) (lf 1008900880974020652) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 7674566185375712411656) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 972870984980430890) (lf 16040730831) (lf 16040730831)) (lf 966744)) (node (node (lf 5436088337) (lf 1035927976699035702) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 999873891047030792) (lf 1466419) (lf 1466419)) (lf 6510288969) (lf 3195211)) (node (node (lf 972865490509791368) (lf 126450683002952) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 102816283967642) (lf 7453277320681902964756) (lf 102816283967642) (lf 102816283967642)) (lf 15369789635) (lf 837769595577647158)) (node (node (lf 10805813393) (lf 1103500669115629636) (lf 10805813393) (lf 10805813393)) (node (lf 126457663250566) (lf 999883785980330010) (lf 126457663250566) (lf 126457663250566)) (lf 62129856929871) (lf 126452897726550))) (node (node (node (lf 1187977) (lf 8043600170231632674868) (lf 1187977) (lf 1187977)) (node (lf 26391299309604) (lf 7969741112153366380552) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101206673) (lf 936857586492899398) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 14161191059) (lf 8412724203990356328502) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 828750301761896460) (lf 12550824099) (lf 12550824099)) (lf 990912328639266970) (lf 131950455947275)) (node (node (lf 8043618172539944263818) (lf 1080990361923141704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 7969930269934786052116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1099008066820260036) (lf 954865384912748602)) (node (node (lf 15235063971) (lf 7453115184498247565320) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 87967910051872) (lf 48933166948361) (lf 48933166948361)) (lf 8855513644349823500462) (lf 1053965467436007520)))) (node (node (node (node (lf 1204357) (lf 8855256896282189807644) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 5903633718300100444168) (lf 1368103) (lf 1368103)) (node (lf 14832771275) (lf 7305676356389798494246) (lf 14832771275) (lf 14832771275)) (lf 811059)) (node (node (lf 10537246853) (lf 1008905279020646452) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 972878683709308936) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547348) (lf 7674737355146901635140) (lf 48384216547348) (lf 48384216547348)) (lf 3211543)) (node (node (lf 12147925125) (lf 8486529196882861523002) (lf 12147925125) (lf 12147925125)) (node (lf 531458844581576726) (lf 76972793774092) (lf 531458844581576726) (lf 531458844581576726)) (lf 1008928926708908190) (lf 810742500255236140)) (node (node (lf 8117414157133615939732) (lf 1080983764853276758) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 101165136936982) (lf 13624713411) (lf 13624713411)) (lf 7584161895) (lf 123154362794056))) (node (node (node (lf 2483101701) (lf 8855473069064303984668) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 7305604282303086018568) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472298741900) (lf 936839988938145830) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 2007221)) (node (node (lf 1433735) (lf 837769592020877366) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 7969885227341442498568) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907479) (lf 972886378143219782) (lf 65427317907479) (lf 65427317907479)) (lf 3309863)) (node (node (lf 12416376981) (lf 8486529200181396406336) (lf 12416376981) (lf 12416376981)) (node (lf 1515701) (lf 8781343814799604269076) (lf 1515701) (lf 1515701)) (lf 1013431976714764496) (lf 98965375221812)) (node (node (lf 14966579351) (lf 1103464381204840456) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 828752501724708890) (lf 14295801989) (lf 14295801989)) (lf 1071985919098699946) (lf 981901276328181844))) (node (node (node (lf 1105927) (lf 954857684774584364) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 8781370829800298774536) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 882802290967740464) (lf 14966972615) (lf 14966972615)) (lf 1941725)) (node (node (lf 14026940557) (lf 8043735279319965663286) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 7453151215494289850380) (lf 3557187603) (lf 3557187603)) (lf 52232909840411) (lf 3318163)) (node (node (lf 972878685320413320) (lf 1026940568519524424) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107357) (lf 101165002719252) (lf 12685107357) (lf 12685107357)) (lf 15772442819) (lf 954863185889493046)) (node (node (lf 123705863938193) (lf 134703462809670) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259987013) (lf 7969885237237047148570) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090855) (lf 131950724382806))) (node (node (node (lf 352267) (lf 8633895980591412068404) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 7305676339897124077576) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1071965575314260038) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 3557179428) (lf 720652913172807692) (lf 3557179428) (lf 3557179428)) (lf 14832853149) (lf 819740903416971292)) (node (node (lf 18143888236565) (lf 1026937269984608340) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 1071938082557460500) (lf 4362469408) (lf 4362469408)) (lf 1099008066820014244) (lf 1026922978950807610)) (node (node (lf 8338730055520019054755) (lf 630578721601978376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 7969885240535582031904) (lf 57729796874249) (lf 57729796874249)) (lf 62129454063665) (lf 1035953267949748324)))) (node (node (node (node (lf 1204359) (lf 85767678918684) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 6493929528659879837704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14832771269) (lf 7305793449980110340134) (lf 14832771269) (lf 14832771269)) (lf 2007267)) (node (node (lf 385041) (lf 1080962874132316212) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 891787497708175368) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 8781541999571487998020) (lf 119311307530389) (lf 119311307530389)) (lf 3326231)) (node (node (lf 117110136348821) (lf 981890277923422272) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986675685277846) (lf 7674737324360576057356) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 53332689952801) (lf 94567060275244)) (node (node (lf 2214846491) (lf 1035953265466703958) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 882787997316579350) (lf 14161600707) (lf 14161600707)) (lf 7584161865) (lf 125351037042699))) (node (node (node (lf 4630683653) (lf 819749695953223724) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 693629116385280008) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 101166479114282) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 7600842271574581133446) (lf 864791189785149494) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686381) (lf 7969903241739952013320) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603593) (lf 936859780147445834) (lf 48934106603593) (lf 48934106603593)) (lf 3309887)) (node (node (lf 12416458901) (lf 1008922871206674504) (lf 12416458901) (lf 12416458901)) (node (lf 34088820293674) (lf 7969714097152671875092) (lf 34088820293674) (lf 34088820293674)) (lf 1013430876934635680) (lf 1008905281637974068)) (node (node (lf 10625756950164884652048) (lf 134699302060040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56629748359235) (lf 828755800259641370) (lf 56629748359235) (lf 56629748359235)) (lf 15906726061) (lf 1035944471856726100))) (node (node (node (lf 581639) (lf 1053936877918928940) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 7969732104954111623176) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412361) (lf 972874283515314224) (lf 53331750412361) (lf 53331750412361)) (lf 16510730462)) (node (node (lf 14027071633) (lf 8634031089679745056822) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 7305586270103599759372) (lf 3959840787) (lf 3959840787)) (lf 50033282596890) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 1026943867054456904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 7969876226739257507860) (lf 12685058221) (lf 12685058221)) (lf 57731139264581) (lf 1008906381149601846)) (node (node (lf 15101075617) (lf 5682227753418909384712) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 7305658338692754096160) (lf 44535120453641) (lf 44535120453641)) (lf 16175194319) (lf 1026940571136852058))) (node (node (node (lf 1400971) (lf 98961818452020) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 792708305369038856) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 114361558171728) (lf 5839151171) (lf 5839151171)) (lf 3178765)) (node (node (lf 29139004465157) (lf 954865381221662778) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 7674593209172499939340) (lf 99517816152213) (lf 99517816152213)) (lf 1810645) (lf 85770967367708)) (node (node (lf 17594132414484) (lf 8412697198885266473044) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115288670369) (lf 7305604289999667413014) (lf 106115288670369) (lf 106115288670369)) (lf 57731273252903) (lf 105562176553024)) (node (node (lf 10773348923200854310916) (lf 5903624711100845686792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 828753601907441700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192107185) (lf 1080990363466727526))))) (node (node (node (node (node (lf 286731) (lf 810733699665920028) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 7453151213295266594824) (lf 11611185285) (lf 11611185285)) (node (lf 15772246211) (lf 909828290805055524) (lf 15772246211) (lf 15772246211)) (lf 1085498367919390896)) (node (node (lf 80999653353768227677749252) (lf 1053941275965325364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 7969786148149640167432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 909835981346619454) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 12147925139) (lf 1035930175722291258) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 792710507210866700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 105784551419033653416149022) (lf 1026906486007955484)) (node (node (lf 103914386186389) (lf 8855446078252865290324) (lf 103914386186389) (lf 103914386186389)) (node (lf 869298094524989600) (lf 7305658333195195957270) (lf 869298094524989600) (lf 869298094524989600)) (lf 1108016365720846502) (lf 1026926277485690944))) (node (node (node (lf 1597579) (lf 1053928081825792028) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7674521149379438624776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672909) (lf 7969885243834116915238) (lf 14832672909) (lf 14832672909)) (lf 2023603)) (node (node (lf 1187979) (lf 8486529193584326639668) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 7453367386077380771848) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 999906876395864132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 10256777044239291965446) (lf 954868679890862144) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 999876090070286348) (lf 12416639157) (lf 12416639157)) (lf 53332220182560) (lf 1026915282369413164)) (node (node (lf 6375596059) (lf 1080992560946430038) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 972859989864153110) (lf 55531042054213) (lf 55531042054213)) (lf 58830449360938) (lf 131948912115719))) (node (node (node (lf 10000375941) (lf 954857684640268332) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 7231844327605877866504) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 891806191687614506) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 2214731785) (lf 981884780365283382) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 8191327221019652587528) (lf 16174686353) (lf 16174686353)) (lf 53332287332425) (lf 3260743)) (node (node (lf 14563942537) (lf 119852807929928) (lf 14563942537) (lf 14563942537)) (node (lf 103366643826842) (lf 6494019607249497178132) (lf 103366643826842) (lf 103366643826842)) (lf 6913024035) (lf 1053941277911760948)) (node (node (lf 12953329823) (lf 134703463465030) (lf 12953329823) (lf 12953329823)) (node (lf 113263053914246) (lf 972878684917268506) (lf 113263053914246) (lf 113263053914246)) (lf 15906676909) (lf 123154362794070))) (node (node (node (lf 1188959098322862084) (lf 819754093060210740) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 7305658325498614562824) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 972885284000301124) (lf 16174948559) (lf 16174948559)) (lf 3162371)) (node (node (lf 10134659219) (lf 1053942375477067830) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 7453178237092054122508) (lf 12550856883) (lf 12550856883)) (lf 999920078253867210) (lf 9060401163)) (node (node (lf 120409073901723) (lf 1053967664244621384) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 8191246162823429537812) (lf 35738356211759) (lf 35738356211759)) (lf 57181383196708) (lf 1080963975456096310)) (node (node (lf 11208532131) (lf 828739306377019400) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 972878685319921696) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 1026943869671735392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535038512355262492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 666607518621007880) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768067) (lf 891802893152731172) (lf 129207314768067) (lf 129207314768067)) (lf 974931)) (node (node (lf 10537279629) (lf 8412670159695316156468) (lf 10537279629) (lf 10537279629)) (node (lf 3288719399) (lf 891813890416492552) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 114356189265982) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10537312389) (lf 8265096210403906191418) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 101164465848332) (lf 34638307581975) (lf 34638307581975)) (lf 15101321375) (lf 1053928084040663068)) (node (node (lf 121506840682637) (lf 1008926169741606998) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644342851) (lf 7305703369191469744150) (lf 6644342851) (lf 6644342851)) (lf 9076870067985174806694) (lf 116557561364552))) (node (node (node (lf 7158066364012550996100) (lf 8412724189696705167388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 8781325793804024987656) (lf 12416589991) (lf 12416589991)) (node (lf 1062963874826322060) (lf 909818391173873702) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1108019663920054450)) (node (node (lf 1433739) (lf 8855491096656953032756) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 8781532959386884407304) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 7969930297422576746566) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 819742003734659206) (lf 1026926274868330560) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 7305604288900155785236) (lf 1515703) (lf 1515703)) (lf 123709890961617) (lf 837768496066019380)) (node (node (lf 10805829787) (lf 8855464099248444571744) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 7305631313796454940698) (lf 15369543875) (lf 15369543875)) (lf 1071986469458690218) (lf 116557292945492))) (node (node (node (lf 13221666949) (lf 1035922479140896812) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 7969714090555602108424) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 101166881767472) (lf 13893198023) (lf 13893198023)) (lf 852056)) (node (node (lf 9731940489) (lf 1053942375476953142) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1071931485487693832) (lf 3691421747) (lf 3691421747)) (lf 15101272277) (lf 3260747)) (node (node (lf 972878685320429716) (lf 128649974693960) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559227) (lf 792714905257377812) (lf 12953559227) (lf 12953559227)) (lf 15369789603) (lf 100064618414134)) (node (node (lf 12953329821) (lf 134703328591940) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177349128326) (lf 7305793443383040573466) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856929839) (lf 126453166162006))) (node (node (node (lf 1138699) (lf 8264961099116549947444) (lf 1138699) (lf 1138699)) (node (lf 26391299309580) (lf 747672311913824264) (lf 26391299309580) (lf 26391299309580)) (node (lf 16174948497) (lf 972886383511928902) (lf 16174948497) (lf 16174948497)) (lf 3293443)) (node (node (lf 10403111059) (lf 8486511180285328752694) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 7305631306099873546252) (lf 12550824083) (lf 12550824083)) (lf 15101305051) (lf 774704907143184412)) (node (node (lf 8043618171440365453450) (lf 1080992560946430024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 936830093333495828) (lf 35738356162593) (lf 35738356162593)) (lf 1099008066820260004) (lf 102263641784378)) (node (node (lf 11476983971) (lf 7674476113383164837896) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 7305793446681575456800) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 1080987064931844192)))) (node (node (node (node (lf 1335429) (lf 837755297430192156) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 6051207670890045292552) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027415693) (lf 891813892429758502) (lf 14027415693) (lf 14027415693)) (lf 679987)) (node (node (lf 11610988677) (lf 1026919677798563892) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 999900281473581064) (lf 4228243495) (lf 4228243495)) (node (lf 46734747664404) (lf 7969885260326791331908) (lf 46734747664404) (lf 46734747664404)) (lf 3227927)) (node (node (lf 14295408773) (lf 8855473085556978401338) (lf 14295408773) (lf 14295408773)) (node (lf 531454995955236886) (lf 7305793435686459179020) (lf 531454995955236886) (lf 531454995955236886)) (lf 1843297) (lf 819749699509993516)) (node (node (lf 8117414157133615939724) (lf 1026943867054456918) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 999881586957074454) (lf 14161584323) (lf 14161584323)) (lf 7047274569) (lf 123154631229512))) (node (node (node (lf 1409392645) (lf 810742495758942252) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 7453178234893030866952) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 972868785957175334) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 1695879) (lf 8412553067204515938358) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8191246156226359771144) (lf 132504104607919) (lf 132504104607919)) (node (lf 4353854988144777773126) (lf 8781623065464292442182) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195179)) (node (node (lf 12416458903) (lf 8855464081656258527296) (lf 12416458903) (lf 12416458903)) (node (lf 1581241) (lf 6272613642368306118676) (lf 1581241) (lf 1581241)) (lf 1013431976714764448) (lf 954862086377865268)) (node (node (lf 999887088878043286) (lf 1103489669972656136) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15369543813) (lf 7305649328194964455450) (lf 15369543813) (lf 15369543813)) (lf 16175177963) (lf 1008922873824018516))) (node (node (node (lf 73735) (lf 981879282807259180) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 828752500516749320) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 7969885249331675054128) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 11879456905) (lf 8265096208204882935862) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 7969660049559096819724) (lf 3959873587) (lf 3959873587)) (lf 51683154083914) (lf 3342687)) (node (node (lf 1269787) (lf 1035947767908483144) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 891794094777942036) (lf 12953559221) (lf 12953559221)) (lf 15772442787) (lf 100064618528822)) (node (node (lf 123708011454621) (lf 134704670769240) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 891797395594592282) (lf 40136939708425) (lf 40136939708425)) (lf 16175194347) (lf 1008926172358901850))) (node (node (node (lf 614411) (lf 8855256909476329340980) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 7674611221371986198536) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 936859785516154954) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 1220629) (lf 8855464076158700388406) (lf 1220629) (lf 1220629)) (node (lf 3557179412) (lf 7674584201973245181964) (lf 3557179412) (lf 3557179412)) (lf 15101305045) (lf 85771235688476)) (node (node (lf 18143888236557) (lf 1035944469373567060) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 6272586621870053474326) (lf 106115557171377) (lf 106115557171377)) (lf 1892455) (lf 1035930177937129530)) (node (node (lf 1351717) (lf 8781280757807751200776) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 891800694129475616) (lf 57730333745161) (lf 57730333745161)) (lf 62129789796432) (lf 1080989263955099748)))) (node (node (node (node (lf 1335431) (lf 981870486714122268) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 828744803935240200) (lf 12282290339) (lf 12282290339)) (node (lf 15906513093) (lf 7674728331454972461094) (lf 15906513093) (lf 15906513093)) (lf 2007251)) (node (node (lf 647185) (lf 8412724202890844700724) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 936823494652968968) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 909834883848290372) (lf 119311307415701) (lf 119311307415701)) (lf 3162395)) (node (node (lf 117110136283269) (lf 1008911876090298432) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 7969885229540465754124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287299617) (lf 94567328710700)) (node (node (lf 2214846487) (lf 1053967664244621398) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7674737329858134196246) (lf 15235342531) (lf 15235342531)) (lf 1925227) (lf 125353654517832))) (node (node (node (lf 4630814725) (lf 8264961094718503436332) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 6125039683181291503624) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 7305793452179133595690) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 1140957193) (lf 8412580088802280210486) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 909801898499457032) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 972888577166475338) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 14563942549) (lf 1026937269984591944) (lf 14563942549) (lf 14563942549)) (node (lf 34088820293658) (lf 720657311219318804) (lf 34088820293658) (lf 34088820293658)) (lf 1859683) (lf 1008905281906409524)) (node (node (lf 87046201075363972919820304) (lf 1103490769752735756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 7305676349792728727578) (lf 47834058006599) (lf 47834058006599)) (lf 16175177957) (lf 1053958870366240852))) (node (node (node (lf 1122439) (lf 1080958476085805100) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 738665112659066888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 108863999754302) (lf 62127843434569) (lf 62127843434569)) (lf 2015470)) (node (node (lf 14027202705) (lf 8855392018564662329398) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 675616916899020812) (lf 12282405043) (lf 12282405043)) (lf 122610379350219) (lf 3187075)) (node (node (lf 102815008792731) (lf 1035951066443415624) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 882786897804951572) (lf 12685058205) (lf 12685058205)) (lf 57731139018789) (lf 1008906381418037302)) (node (node (lf 123708011454609) (lf 5903588682303826657288) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745223) (lf 747685506053357600) (lf 57730333745223) (lf 57730333745223)) (lf 16175194287) (lf 1035947770391609434))) (node (node (node (lf 1663115) (lf 981883680853655604) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 7231916385199915925512) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 999917876880851032) (lf 6107586627) (lf 6107586627)) (lf 3195149)) (node (node (lf 46731190509573) (lf 102260353335354) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447573) (lf 747674510937079820) (lf 103916265447573) (lf 103916265447573)) (lf 14832803997) (lf 85771235803164)) (node (node (lf 17594132414476) (lf 8855419056655101018196) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115490054320) (lf 8191048005539336503318) (lf 106115490054320) (lf 106115490054320)) (lf 61029808136231) (lf 105562444988480)) (node (node (lf 12148056227) (lf 6124985639985762959368) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 7305658340891777351716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507191877809) (lf 1080990363735162982))))) (node (node (node (node (node (lf 548875) (lf 6863008536317934354460) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 7674512142180183867400) (lf 15369347237) (lf 15369347237)) (node (lf 15772377291) (lf 101166076461092) (lf 15772377291) (lf 15772377291)) (lf 132507124760752)) (node (node (lf 9887580933094851559428) (lf 1080962874132201524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486540) (lf 792708308187611144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 936857579513495614) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 14295408787) (lf 1053944574500208698) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 891813890684928012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12913153249393488019486) (lf 1026906486276390940)) (node (node (lf 103914386186381) (lf 8486529211176512684116) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 747680008495218710) (lf 1597507) (lf 1597507)) (lf 1071983720075411622) (lf 1035933476472012864))) (node (node (node (lf 1335443) (lf 1080949679992668188) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 7969669054559328321544) (lf 11879637157) (lf 11879637157)) (node (lf 15906414733) (lf 891803992664358950) (lf 15906414733) (lf 15906414733)) (lf 1859795)) (node (node (lf 1187975) (lf 8634103146174271488052) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 7674728314962298044424) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1071964470836527172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277089)) (node (node (lf 10671546515) (lf 8265096213702441074752) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 7305586274501646270484) (lf 12416639157) (lf 12416639157)) (lf 123710025212113) (lf 1035922481355735084)) (node (node (lf 4228112407) (lf 8855446081551400173658) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 999881587628425238) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407411962027) (lf 131950455947336))) (node (node (node (lf 11074117765) (lf 94563771940908) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 7305631303900850290696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 8781541985277836836906) (lf 14027448519) (lf 14027448519)) (lf 7919698008)) (node (node (lf 3288473609) (lf 1008906378532159542) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 972852293282758664) (lf 132504104607889) (lf 132504104607889)) (lf 6510288981) (lf 3293511)) (node (node (lf 14564139169) (lf 123151745466440) (lf 14564139169) (lf 14564139169)) (node (lf 103366643761306) (lf 765693307493105684) (lf 103366643761306) (lf 103366643761306)) (lf 15504023779) (lf 1053941278180196404)) (node (node (lf 15100813471) (lf 16443179112) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177349128326) (lf 999900282681540634) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1941677) (lf 123154631229526))) (node (node (node (lf 9740205138888510980100) (lf 7822239241346715402292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 7453232278088559411208) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 107764488405060) (lf 132506252353743) (lf 132506252353743)) (lf 3195139)) (node (node (lf 10403094675) (lf 1080963973643943990) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 7969687071156861091852) (lf 12282388643) (lf 12282388643)) (lf 999920078253867162) (lf 123154362793995)) (node (node (lf 6862900449933387776138) (lf 1080989262411497544) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 891794097059708948) (lf 34638576148527) (lf 34638576148527)) (lf 125909316706469) (lf 102263641669690)) (node (node (lf 11476967587) (lf 7231754255613330292744) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 999900283084193824) (lf 44535120437257) (lf 44535120437257)) (lf 16040911055) (lf 1035951068658057312)))) (node (node (node (node (lf 1106053) (lf 8486322014807327686684) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 8781316786604770230280) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478159274122) (lf 936838889426518052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899)) (node (node (lf 11611021453) (lf 8486457135990288580660) (lf 11611021453) (lf 11611021453)) (node (lf 4228259887) (lf 909828288926007304) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 118754235842622) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 12147990677) (lf 1035930175722405946) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 891789696731430924) (lf 65424633159703) (lf 65424633159703)) (lf 14967070927) (lf 1080949681536499740)) (node (node (lf 6936696433977169445004) (lf 1026940568519524438) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 891813891356016662) (lf 5033746499) (lf 5033746499)) (lf 7047274597) (lf 9060401224))) (node (node (node (lf 872488965) (lf 8486529180390187106332) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 5903651732698609958920) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472298791052) (lf 8781559997477323096102) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 2007269)) (node (node (lf 1695883) (lf 837769591081353270) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 7453376393276635529224) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 936857581124190278) (lf 65427317907527) (lf 65427317907527)) (lf 3227943)) (node (node (lf 10805764245) (lf 1035933474257289280) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 7453178241490100633620) (lf 12953526453) (lf 12953526453)) (lf 123709890896033) (lf 864790093830291508)) (node (node (lf 14966595743) (lf 8855473108646722584676) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7453205266386399789082) (lf 125908377182403) (lf 125908377182403)) (lf 1071986469458493610) (lf 116557561380948))) (node (node (node (lf 13221798021) (lf 1053936877918814252) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 8191075019440519381000) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 891809487940730928) (lf 14966972619) (lf 14966972619)) (lf 2007261)) (node (node (lf 10805715085) (lf 1080963973643829302) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 6272559594774731063308) (lf 3959857203) (lf 3959857203)) (lf 15034163412) (lf 3293515)) (node (node (lf 972878684649324680) (lf 131948912230472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107381) (lf 8781442893991406600212) (lf 12685107381) (lf 12685107381)) (lf 15772475619) (lf 100064886849590)) (node (node (lf 15100813469) (lf 1103496271203270726) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 7453376403172240179226) (lf 44535120453701) (lf 44535120453701)) (lf 110620845065368920025317422) (lf 128652189450326))) (node (node (node (lf 106507) (lf 8412535051706494795828) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 8781397851398063046664) (lf 24741830492172) (lf 24741830492172)) (node (lf 132506252353681) (lf 999907981276201030) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 14161207443) (lf 8634085132875273601078) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 7453205258689818394636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832853205) (lf 810733704162213916)) (node (node (lf 8043618172539877081226) (lf 981901273039814740) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362584112) (lf 972858890352525332) (lf 4362584112) (lf 4362584112)) (lf 1099004218327990436) (lf 102263910219834)) (node (node (lf 12013887651) (lf 7969624018563054534664) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 882793494874718240) (lf 57730333810761) (lf 57730333810761)) (lf 62129856913457) (lf 1080987065200279648)))) (node (node (node (node (lf 1597573) (lf 864776895194464284) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 6124994647185017716744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832722117) (lf 101166210678822) (lf 14832722117) (lf 14832722117)) (lf 64877763379250)) (node (node (lf 11611119757) (lf 1035926877187522612) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 101164197412872) (lf 7449468967) (lf 7449468967)) (node (lf 48384216432660) (lf 8191246189211708604484) (lf 48384216432660) (lf 48384216432660)) (lf 3277079)) (node (node (lf 14295670933) (lf 954868679756546112) (lf 14295670933) (lf 14295670933)) (node (lf 828762948696850582) (lf 882782499758440460) (lf 828762948696850582) (lf 828762948696850582)) (lf 53332690018385) (lf 837764098019508268)) (node (node (lf 8117414155484147122316) (lf 1053965465221333078) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 7305793441184017317910) (lf 15235326147) (lf 15235326147)) (lf 7584161893) (lf 125351037042695))) (node (node (node (lf 2483134469) (lf 819749695013699628) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 7674539163777948139528) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 792726999885283370) (lf 6376005711) (lf 6376005711)) (lf 974951)) (node (node (lf 1433759) (lf 8855274924974350483510) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 891787499989942280) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 999907975907491910) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 14564139159) (lf 116554004594760) (lf 14564139159) (lf 14564139159)) (node (lf 1531963) (lf 7305631310497920057364) (lf 1531963) (lf 1531963)) (lf 1013431976714698912) (lf 98965375336500)) (node (node (lf 1318945) (lf 1103490769484300296) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 828753601236353050) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726117) (lf 1008922874092453972))) (node (node (node (lf 188423) (lf 1008900880974135340) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 7305649318299359805448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 891809490222497840) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 14026940553) (lf 8412670160794827784246) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 666609717644263436) (lf 3691405347) (lf 3691405347)) (lf 51683154083866) (lf 3285391)) (node (node (lf 50031738724379) (lf 1053962166686400584) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 81370840285204) (lf 12953559213) (lf 12953559213)) (lf 8634112179769926238370) (lf 100064886964278)) (node (node (lf 12953329809) (lf 5460866824533992112136) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852103) (lf 972862188887408666) (lf 48933703852103) (lf 48933703852103)) (lf 132507192090799) (lf 1008926172627337306))) (node (node (node (lf 1155211) (lf 837768491569725492) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 7969759126551875895304) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 111063023288394) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 29139004465171) (lf 8855473083357955145782) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140413874196) (lf 738667311682322444) (lf 29140413874196) (lf 29140413874196)) (lf 1843421) (lf 954848891969896476)) (node (node (lf 15944730714125) (lf 1053958868151484500) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 828747003898052630) (lf 106115557171361) (lf 106115557171361)) (lf 61029942616135) (lf 1035930178205564986)) (node (node (lf 55528894275619) (lf 5534689829625983565832) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 936836690403262496) (lf 1663051) (lf 1663051)) (lf 62129789796400) (lf 1080989264223535204)))) (node (node (node (node (lf 1597575) (lf 1008892084880998428) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 7231799291609604079624) (lf 12282355879) (lf 12282355879)) (node (lf 14027366541) (lf 882796793409601574) (lf 14027366541) (lf 14027366541)) (lf 2007219)) (node (node (lf 385055) (lf 8486511179185817124916) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 972852292208803848) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 7969930296323065118788) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 1026926274868215872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675685179542) (lf 891789699013197836) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 53332622901328) (lf 954857688331354156)) (node (node (lf 6375612447) (lf 1080989262411497558) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 7969885235038023893014) (lf 14161633475) (lf 14161633475)) (lf 61030076604459) (lf 126452897726536))) (node (node (node (lf 9463472261) (lf 8412535047308448284716) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 6493974564656153624584) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 882798992432857130) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 2214731789) (lf 8633941017687197483062) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 7969930263337716285448) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 972891875701358672) (lf 53332287348809) (lf 53332287348809)) (lf 3178821)) (node (node (lf 12416360585) (lf 1035944469373550664) (lf 12416360585) (lf 12416360585)) (node (lf 32438948806682) (lf 8781370836397368541204) (lf 32438948806682) (lf 32438948806682)) (lf 6913040483) (lf 1026919680415924276)) (node (node (lf 10805829789) (lf 1103489670912180246) (lf 10805829789) (lf 10805829789)) (node (lf 56630687899719) (lf 828759098794573850) (lf 56630687899719) (lf 56630687899719)) (lf 1974509) (lf 1080980468130512980))) (node (node (node (lf 1237127) (lf 8634085127377715462188) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 6494001586253917896712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 12348883006) (lf 62128917192777) (lf 62128917192777)) (lf 2015454)) (node (node (lf 1543675923) (lf 1008906378532274230) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 6272586616372495335436) (lf 12550840499) (lf 12550840499)) (lf 122610379350171) (lf 3219847)) (node (node (lf 102814874558611) (lf 1053965465221333064) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 7453376399873705295892) (lf 12684992669) (lf 12684992669)) (lf 57181383442500) (lf 1035927979182309430)) (node (node (lf 8265006124671624773776) (lf 6124949611188743929864) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964745) (lf 828755800662294560) (lf 48933166964745) (lf 48933166964745)) (lf 16040943847) (lf 1053962168901124186))) (node (node (node (lf 1155085) (lf 1008905279020531764) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 7305703361494888349704) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 118759604682840) (lf 6107586579) (lf 6107586579)) (lf 3244301)) (node (node (lf 46732801187861) (lf 981886979388538938) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 828755799320117260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810589) (lf 981870490002604060)) (node (node (lf 88521223397525) (lf 8412724220483030745172) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115490054304) (lf 7305631311597431685142) (lf 106115490054304) (lf 106115490054304)) (lf 4353927054535982596134) (lf 105562176667712)) (node (node (lf 15369281699) (lf 828743704423596040) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 828755800930730020) (lf 13893198019) (lf 13893198019)) (lf 132507057660081) (lf 1080992562758418538))))))
set_option maxRecDepth 524288 in
private def p22367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c351c67d0d45367e36b83b69b3b15242d8468f8d1e19fa6b2cd6503751b761c884530789015633a868f0d2a1b7402a4d9b89f6128a6ccc02f00c9365e689800c9b2b0b5419e4d6182461a4434542858b6215242aa821085030a1432a82809abb062c04c4d538b7219626a8c67f1a9f19d403246df8b760a1a36ec1030976048a36dcd4f00c91b6627b81de8daf0e5c1ca862c8d9b01946a786cc863f0b341794317862e189418f467980b219e210dc05904351b5605f8d60874f11f41d346d3833a354a357c43b1ab91a1e0ce868687fb067435743ef80de3542033c3f107dd015602a806682b301c40ac408980de02220adc07102b502160378084878301d41fe405b80b60f02091c0570245049602b81248243015c09043fb80ea0fea043c06f010d19a636d86688d1f1b6c34746818dba1a02332c6dd0cc91b2636e86c88d7b1af436a46d18da61b62354c6d70da11a9e36b86a68ccf1b7c333466b8dbe1aa2006c66b001919a6334800c8ccf199c00646658cca00326a4c0591a911b3607180570d99358e0cd8d629a5f0d3c6974d2580f63492691c07b1a45347e03d8d1e99db018c6764cf981b633e22b6c62f0ad90c0e3198302860b18cc182422580c2089212fc07b04bd095e03d825684b301ec12c425b80f6096a671c07b19c5097603d825c894718c4251412d80be04b204cc077013115ae317856a8ae718bc2b9456f8c5e15ba2b8c62f0ae1129e31884a6894318c425044a58c621292180c63306010c1e319830685ff18cc17f4cdb80f2336a0b4c07902d1059e03c816682db01e40b643c980c60f221e5c063079534463198d109a1b0e646864ccb80c2332a6c9c4230cb1364631f86169b1f170c32c4d6380e203840b981589673154c0164191818e358a0c7c1910cae063a577c35b0b8e0a0a569caef02ea05cc5694aef95de05dc59c4d7d834601641868d7c9a0714ac68143cd80c60f32672c5d50cc11aee36986ba8d67195c1be469d8dba1a72336c00d0cda1aca343c0df0241064e03d8ce4827f04fc0c9421980b20862051c6870145361602c8d849a9700346a5867e9b1b0ac405d4d8b856602ea6c4c30d0d710006000806580aa019210dc21b014535261488d488d971b7c3654d8780f60a6c05d42bf857e02ea6aac0a31aaa048a207c07d081d356e18680029aa300bc04446b78cea1ada6a5c6db0cd11abe02a81228d031a0405146799a960862004c30d0011085e02a803300c9002614a800380aa19e436986b3042e00240018d508cf3015433c86991ab5086e357821a9b0b038c0d0807306720c340ac8d7d1b071a5434f46838d06028a6c0c29f0c0135fe33a867e9afb038c0904d4588f2140c26b424780e6091a13dc07701a209ec6a24d7b83b614ea336c6d30cd935e6097837e8d131a240514d77859e0bd26bac32906f935ce19683189ae3089c18c4d6f88d218126b6c33506f935ae2c786488313033c0c44d69859e0cf2066c44b017500fe066803e9acf0b3c1794d658d4a19d636d86749ac7016401880648cfb1b7c33e4d45808e026235ac6df0d691abe6a286ae9abf01646af4d61833605d405180870d021b7433d403f80ee00fc04c46858d0a028a361c6db0d85357e0f182189abb0e3c25883c09ab7019400081209ab3111405d4d579aaa028a35cc6b901451a5636d86949aab1a546a2c6db0d091ae63438d13024119be33786b8831301dc0c48d448d231b743484d5380ae00cc0628d4780ca028c6a386708d431b5c35046cd83420482355c6dd0d551ac635086d70d9905ae03c816a8d2f1a5c36b86b09aa304840328d4f8d221b74338468d8dbe1a32376c1750dd9342e03e8d0a9a9b19bc35945a18a8216826a5c6b3014619bc3444d4983c6085a6a3c6dd0d01351602280989a87082c68d416f80f205ba6a0c5d90cb934fe2cd86469a7b02342194d3b82ae05ea69ac6331a6934e6260864a9a6f11d4249463d8c7a0efc25a4d3585ba0c020f5c1eb005934c61a78d309a6706e41b84d31866634be31882df022e0c02696c4f10cb134ae1a2834705d6096215ac2c7056a02ea694c0270052155a693c4ff011a074c0ca4d2583e20a8c12c4ce98c3633a2691c2a104b111fe27d85c3076210a21d3c47708fe0e9c00686bf0dba1992690c475092107a60f481e70691347e0f3827704ad347603e844d0732103a68dc633065e0d5417f4d199a322afc1ec8ab29a330fbc56183dd1561345e22981b30a2534561ab865887df0fbc1eb8ab6878b018c1e24d138dae1a5a688c34f05be0bfa687c0af016a00b20f5c1e903d618b2686c063089a0f12685c44f081d34263008609053e115c05d4d0781d6122a682c4f7085d340e2248d01835e144a67fc4f7086533f605380b103bd33ee2e3865899f314ac224847099ef0de467ac0d9059133ce297865899e3149c32c4cef8c66082c2b943c780c60e441e34ced888e0f12675c4ff06be1962674c35919cf13fc32c4ce58546096a671c1ed04ad338630e8cdf8b8e337627b865899b703cc0b44cd999b226144ccc4bd1331336626084c712f1335e31d864a99ab120c242802c99a7192c668c60f05e5333e15485f8999b0b541b1833a999707b415082249993140c23c84d4925724ac26084c3123924ae48c84cb1255331e66388c30996237a663c4c10986231a662c2a904d5) (q (ReplayFast.packedGroup 6 0xa163188e7709ea1d640ab807d00ee004403d807917762b8412182670ec22ecc2dc8e0905090cf638a83671cb60cd4344870d0fd60b5403b807915fe055c19f8ae116ee0994133833d177e2ecc1868227176d2bfe38a83670e1a1a243f58e770fae076c73b8335099a2c24574c7c309861e423f5c70309ea1fac31d8b350b861c4470187068fd713d4318865906aa1bbc16a863b1ace0bd4737864b03ea03d438384b70946189c2b6475783b60e12386c71506ce0cd4344870d0eae1fac57f87b704860b54574833e95ff090c16a807700f60cfc5c48aff02ea076c5ef4b898c7637843e347eb8e1a1fac3ef87bc95d3055c57487b28fd71fac31d864b09921e8a3f5c70d0fbf01f403d8d9d00ee009400887de8eaf1d5c37c47df8b723a1a3abc63b1bc21bf2386c71506ce1a2427b865305aa18ec03e807b0e061edc27887d708ee055c38687eb1caa16c2386c2d517511a26344875d0e1a1f7a1b4c5bd0cb10d9e03b807906ce2e243ab835906d11d5e1b387570c76192c26586f497131d5c5c485150fbd2f9627f842e97131d5c72c86f88fbf0b5403b807906b207340ca818f09e603d408782f517c91d5e28a807700f21bcc1ac870d1cbe1d4c0e68195031e13cc07a8e788e1b0d6403b807906d313f40e6819486cf3a341b387531cee1d640ab8d450ead0d9e746836719ae13043d743679cee396c19a87151d1a0d9c28a80af015601f403d85130cbe18846da436786ce0b5431d81710a2a0da473b8b890fbe1c346a287ce971302bc05582430a82168c2e485130cc10da603e80790f7a090c2a0833f0c2e055c23981ab0f650d9e31d807d00ee01b403d80790c9613041b387cf1b3a1f221b3c2d50486394c5dd8b8915fe30e41b48367010205d472684350876148a746c4c719ae131c32586390ead36be2da8dae9d17082c2b64e8989da2ba238ac7150c76192c39084c30e392cd62df8b349d0f0edc2184e8581ea39ea741c63b0c913a0610382809cff0d5c03b807b057a39c273ec2cd05e91a261ac807700f239f22e8c43d0ba21b443444e6f83f2359a59ac07d00ee11a42174b2b8a821582574c07d00f214242744acf80f62cac567817502ee2cd2567cb2b00ee01ec567817315d11c36737870c9cfb13e40ea81949cf7131c6fa4be58e7a1cd45f287389cf3124c23b87589cef01f403c84ef1ceb12042754e6d86b639b2739c4590be939c62e082869753090c19f4b2b80ee01ec03c8adf175205e45954e6f82ae1f7a6d7c07d00f636ba736c203051139ae31d83129cd318cc7044e6788e210ba732c2d505e9398e3d984c70fad39860e6837e9cbf1d4c263875c9cbb01dc03c84f9039e065272dc021015604b272cc4c719ad2f962638bc588ee124a584c07700f22f14584817517c9395e2ea860495e305dc5784e558a7a185a729c243067507be0f781f10c59394602c81e10cc9393e21e838f0afa016a726c0e31aa9392e03a843b0d01392606080c913b9147628c851d1581036606c81af0175391e14d82711c8b079c12b4e438b32165c4b54e418b2616542c789669c7f11dc26b4b4f8b2e15925a5c5410ac52d165a58b4f0b3e2d1271ecd1d1c7716e42d64e1b8cce19ca6aac0571aa9360e06f8177034205646c181228d6f1adc1234d57809e00b22a8c5510c8a18b2226c44d1c3504960ce8d57024938e616e835d060138de17283429c6b13fc04b81989c67076c1bf4e3188ea12e42494e2f8a7e185a716c53f0ac138ae08783009c53080c17f4e27822e0cc41804e2589ea1962711c0e702cd38861d184909c3f189c2b54e1d8902128270dc399079909be0fc826e9c3316f43044e1789de12042514e1585be0d22709c481094938461d884a49c1f0b0c3014e0d898e192a705c35504160c1a704c3550cb1381e16e83029c0b0ec42b84e038b2e1922700c4bd092537fe2a485aa9bfb07541bf4dfb89e2101c2724df98a9a00b26fbc2c3070937d62498df38c1a192a6f8c60b0abd046608c84a49bdf15342a5802c9bdb120427242bf866a0e0a157c2af057d37ae1a886589bd317742ed80bb038611bc29b4de78bba02ea0e9c6390c95070e0e981c30175379625b8de38222128a6f0c4bd0c95377e311865e9bbb093c2d64ddb8b9219726ecc5490ad9375e2ea86009bab0b3c19f4dd383ce09626e8c32f060d373e31a864a9b570adc1be417d837205f26a6c44908de02ea2d2c5410b492f2e23b84da8d8f016436386c31a9a0016342800504312e5603a843d0d012df603b80cf01752de632a8657085106ae27884ea834b103c1c98cfe8347068c0d081a48347068c5bc81a91795068e0d381a303562df235dc0db1b5506960d281a317290dae2a785aa851f0a3c1b686890d760daa6e6c4f90331372e03c850b0a1202ec00d81689b93171c2184cdb89c2336a351c0850d4606ea6e3c1a7061a04826e2c0e7035a05fc0b34d9d8b6e36726e1c16702d603cc2724dc18cda086259cc555167136fe2688512873b13f432c439b873a0e6c3164dbd86ba0bfa6a4c4f708510de618680df1a921a5c090418d86f219620c5c18d031619626ddc5db0cb536e616e82fe9b6f0dd432c4db58b7216c26d9c5490ad536c62da8daf8baa16ba6d6c5ff0cb1366605e8d989b5714ac0ef4da989f619626d3c5bf0cb136962a785b09b4703940964da18376) (ReplayFast.packedGroup 6 0x2dc6031805d02862a325aec7e3016a02c40318a0f196213ec75284a08fc73b1c2c5806316e21f8c22c806300ba1ed426484cf16b92dc67638b710f6a1324267806319663adc2ca87e696e33b1c2c580630fc712741d887e30b32283c6594b658c1e0bd2507cec7141d2d765598a0b94160fc41f98cb2941732b41fa8cae8b17018c02e858b1406282c5b08b5387e62d9a505c58b1d8e282a507c4c30f89282e02e806314062d9405a80a716ce0fd45b1852908e217462ca8e5f0fcd162e76380b5014e018402f85d107b60f541f083df16de2db45ae8b5316862ca45b885290dce11c4208841f16d22b5c21c8e5f005e02f43f3857d0b162dca4fdc1751d55275e50483d7140d174602e8a0b00be27dc4ff8ec70ba227ec0a38a0907ae12b4503852b0f89174602e8a0b00be06dc0a585d10a52275a2e8c05d14163b1c05a80b10dce1f1428984cf077e120427787e7094a17444ebce97140d174602f805d13ee067403089fd016a029c02984710bda1764208841f141e28144eb8297017e1742763c51509963b1a566c3d3154d2ab656683d315593b1e230851e9d8b151c2b64ec3806e1b523f8c5950b321fc2759c4ff1d653b0602e82389d7f18cc6734ebd82862a4275dc0710da93ae603a86d29d6b02d405383df1d6a32fa75bc0b5014e018c6568eb59cbe11c2759c333023d162e2fe8b4d051a162c0a38b3c8b17014c0ce8d468b0f162c31085869d632d441f08b529d5f018c756cead07ea0f7c6384ead98da0f8463f4e9b899e1274633cc6707da0f546384c6798c20f846334c6398d60f546314e8d9b5a08f2375c0b10036003c0c287d1069e047a230c06300ba3a6c3758a8d07e23a34636846116a2317624e84ce88c31bac0318e9b00be2e3c0308c1508c2037c75686710d22371c62e4ead80ba018c546803100c93aae0178d51010d1a3e0bc868e8dd71bac1f983f10c992eb67558bad02ee2bb2755c17902e62b8a708c4fb1c213a9e20385aa824b0c3414a81248dd7132c22f8e9b00ba018c55a86eb00c2299402f8a2108b611840298ab30286051c5018a4701be067475386b91d530c3454d4ea780c2018c02e8a65052a2a6a375c05d00c626dc03a80710dd62abc51985bf09c63a7a752c4810a253a8e0f08bde9d37117c74d83d907ae0f6c22d846100ba2a5c5638e950286283406f805d07b201841ed8a6d1d2a0f5c56386eb028e3a4c0ce8ea3052a2a8274dc3db07b2116c230805d152e01741ec806107b629b474a83d7158e050c0a38a0d1d26037c0ce8e5f1542014c18682950d723a6c1df86e89cbf190472f4ea380ba018453680531d431ae41868aa09d3f02c400d8169132605ba74ec477092128be74e89dd02ee28ba74ec17902e6276a347c0870d1e040a74dc6e51aa93a66031805d151a0f6454b4e9780c6017450683d914053a56031805f00ba28ac1ec8a209d27018c02e8a5107b2291a748c5bd0ad53a3e1ab82bd07093a361ed83e718c113162e28d148977171432c44b9897612e4262878e89771e4c25d87c49593018c02e8ac90afa2aca696cd2d1d0f02d405385bf08e138d61af8e349cf30a9c11c4e5f80c601842ec858a99cf0d746734e5589e61962704c06100be0b941904da580c601846a0c5470b11349e23a863c989b018402f831698730a343634bdf851a19e25e5c35106892efe0f0829704312eee22a83cc8da303840bb815a8d9f190c32e44e189c205ba2e7c3c10b9e1b4436749a58132264e1a98ce692630e84316491181de04b2415c4d102e20cdc0ab816b146d1f460c28e228e2b0d7c0ca8dcd01ce05ba099c6390c6a04cc4c982238a12197a099c6390c16183431a860f0c7618dc5dd893113461f4c3e888e70cbe1974280850d0a1617242f485df0176269438a891102660d3c1a883531136217441582f305ea168c26b826302e60dca099c2e509a21f4c3e88343068a02ec235813304b2023c2e38bbe826702ec013822302d20c8418c81c3011a04cc6e64715934a1c5432a85c710ba2ea40aa81571a4e20aa38ac46b134a134438a8ba910ba023c5dfc1a51a091c5623584d102aa055c415808d034a1c525ddc9a30fa61f4447387650a1a142c32e85e90bbe02ec4d281dd177e24445dd835906ae20ac42e815717512eee47389a30eca143432e85e90a161f4c3e880bb03ba2eea5dfc34d17770cac1bf4bb78ab6191a5d9c15709ad2e261a6865896ef17645bac6410cb52cd631b864696130e9457fc5410abd2b7e30684928fd713e429b47658c86197a3b0c5610c1619223aec5470ad51d6629f855e8e970d7c2e38097050d1c5627b846b011a349c32a842e8de7133470b46e180fa01ec6d2436780da01dc03d82b704060a0219ec203060d01b6036833d0ef20d9c3a546898b2619221b3c63b0c92166c3b4433d804602b419e83670449148e2808522867b0b0c19a806d0e9608dc0fa833d04160c7c396433d866a01b438b833d0eee0d9e2ec85bf1c1d0cf63b982c300ee01ec2c782db98762c341328c4c85b3170c1db42858c823502041c6350cb902061aa82fe80db0cd472d871506ce1a2419e86f30eba0a140368e890eb101b63a9815708ee2f2c26b843b02ae1b8403b806d00f601e438684f70eca1f7c3b0824307f22b7c5ba833f0102020c0d4861305b60b642d186670b9a1a0a386c4f71669))) (q (ReplayFast.packedGroup 6 0x2e7424f84ab0f59110e09d85388007061402f84a900060f841ef8ba50066110c254800307c20f7c4e786e518b5273e0308c34800712a40318061000630941fa8c26800712a4031805f00061f8e5cf83f51741000e22184a900c6000c187cc5507ea315a001c28d0952031c01981a908861f8c4e7850100060c3c4eb83f50c91275e03189d716c51b9621f8053035212c43728001818e0a343408d550ce200024e7c9cf00c2017c0298a5f07c2149c62d8c35174a104420f80c7051a06a465e8a0f1645297e4e7806300c2017c0298c55173e30942c580c703520a34208841f19522c74507ce4b005e19c403249cf80c60fd41ef84c30f8a14645b3813b17e91f8e75784a980c601743f189cf088600cc5078a7b027612a4031805f00ba297a53dc06300c2017c02e8053150a2acc5138a6b087e06a456383d30af62aa4208841f157627bc35780c11871283e0198501139e275e09d8534939f018c02e89d68887018c02e8443139e275e5018a0907ba28324e7c443139e0f841ef8b6e939f018c5b183f516cd1f2e03187cb139e2d8c1f88b60939f0f7c1ed8b6a8f97018c02e89d71405110e019818500c6273c7568501016a029c031806100be08bc09d853508e217f42c3844307c20f7c61a8ba5198612c42be87ca8887018c030805f0b16104450783f518162fcc5cf8c25196a110c6544a0f80c6018402f8cb9181a309c5d08bf51956110e22182971d71273e28080b5014e018c02f805d139e04ec29a84710bfa283c5598a5f9442291c25585190f89283e03080630b0e017c02e84a9144e29ac56484b10f9512a602e84a907ba1f1428c8a50939f018c02e87e3951a2a4c1ee8a968fa3018c52f87d107be0f6c63c47d198da0fc4635466b80c601742c88a7a8b17162c64a83f51931162e1f58e968a4f0f541f083df194514764e783e7139107ee280806300be01745238ab30a3a288425587c4830b018c02e818500ce07ec54a8ab083f70f741ef8ac2830b06142938a94830b018c02e8d19158d00ce763858b0fc6283c0c281fb07b60f841ef84f716e232fc1ea83df09ee19ac1f080631946107432c8aa11d5a02cc05880a700c2017c1ba822f18222fe461a8ba5006603140ce80650ce219dc35586a703761f4416485fd198615f45df47d186a209f43e88b2302ea2f5a5b8c18503f60f7c1ed858b0fc6283c5b88c79027614ea5b8c58b0fc6283c0c281fb07be2a841f0806100be2fe461a8ba518b603140ce828d1ab6323a550c52b027631f24e5c1f905f119ae55a89ca8b230f7c293c3e107b632fa0fdca0f030a018c50587e3141e0614550806300c2017c293852b16e231b45cf8c2517e62744062819d19660fb464a841d0cb207ec62a828d1ab632220fdc06306ea08bc605803300c6018461280b3014e019433886730d5619ac0fd82c90bfa32d42bc8bbe83f70784130827303f6310c2c88c638522357a5b8c18507ea1f8c5078aa10a56018c5fa8c8b00be018c5d0819d018a01840048c269543018c65883f5196d2a560318a0a9503069c6ad4185941e018c02e81851a322adc031805d14f73464563806300ba34641eb8ac294bf018c02e8a8d15260f5c54841858fc6283c54a805f00ba14ac0c2815094b728cc526c35102cd28ee0308ec084ef2adc1e88aaa830b283c031805d030a09dc1f4cab305fb2aa41e98ac684ef0614031805d04ee2a8c1f48ab684ef01741e883dd155506163f1858b141e2a5429580b10036003c00e8411083e107455a8cf105fa28ec1178a7b030a047c1d8821104ee0d443e88a4c830b02cc00e835f030a0d4c12b8a4d80ba3924030805f1c122a045138a6b149a27bc51c8a7715422a7a51dc58b0fc6283c54a8411083e107455a833519e211a429580b30162029c6318a5f0fa229ec164827300c201740298e09147629ac5268abb13de296c51c8b71153d3826031806100be01745108a65148e27a45198a7315362a860ba8d849477018402e805307ba29b45288abd13e6297451d8aa116e30a545b84a7b80c6017453d4a5f8166029c1a882c914bd318e030805d1cf12dc603a84391d852a06030805f00ba0f745158a6d14a22af451d84ad051a067403a84391c9929ee5438a7f07ba2a1252fc06300c2017c02e805314fe297c5428a3f14362a044f184ad00ea10e405f812514f52ad600f800f0c6218bc1db4a9580c601745628ab507ba2b2a507c7e30b1601745078b710a52050c54a4b718b16283c5b88c6300ba050c54b4cc182c231be172834498c701741ec8ebc96e3283c5b8858a97cf190c7044a0f8fc6162c50783d507da0f9c1d1806317ce14a465b4be780c6050c6314a0f8fc6162c0318a0f0a52050c5f38c6b18bb0f8463d4be780c60f6c5e3c3f318e12d761f98c989617007c00782d8941f283c0a1813d17cd283e0318a0f028631ba507c3db07c233042968a0f093a3292507cca5018a007c00783b70c5e170c20f865902861bac5e389fb16151f8e2c587e3141e2d7402e8c5d02863a6e54b83d315152d7603181431d35283e3f18ec7141e0f6c1f08b5d1d6a1f9a507cec700ba3a943f38595141e2b1a752c0b5014e018c02e87c509862b1c72f84711a312d761df87c48fc73b1c031805d0fc62d743da84c9099e2acc64a8e9787da32ca5aece970b162d743f180630286319a74bc58b16ba) (q (ReplayFast.packedGroup 6 0x3554123845b066e06ec0b3817314651bae02e8063148e02d40538e8708e217b437587b1006a00ec4f4841f15451ec633e805d00c6017c51080df00c22994029868b13d2107c551841505562abc539876387161b92155c0a7001e0264130806100c60174532827514fe0a3406482aa8d1705e434546eb8d1a19f402e806300be288452380df00c2299407a80b300a6003c00e81711c6a1b1c4f4841f082a2a8c557803b071604043728075001a0bc453981e104b2295c6d982108dcb01cc0f186668d8f00d4345c0bf010d109e031805d0316051c559418b89920174031805f096e03d4058801b0ba21a2c4f4818b146605a40c0814a8317017403180f50ba21a2c4f489b7014e003c0c580990b8e1bec21387c102ae37ac3b6442780c60174210842515620f8c551418b80ba018c02f8a2101be068409186930d1a1a2c4f484b701ea05c4081803b1546052c213805d00c626dc0c5468b80ba018c02f8a2101be1a2c51981a11ac21b92345c03500ba018c02f8a2101be018453280b1003605a40b881030d161a4436345d1896e385c3d6400b80ba018c2e88ab10016019c55946e5806a05dc081400b80ba018c5468147000201740318a8d0016174437286ea8d8b0174031805f1442067406f806114ca1b140dd86a50d2a1b1a362c06300ba1b12375c06100c60174532805f14422adc2cd832d1d521d8a372c05d00c62ac452380cb00be28840ce8515136e13dc2df86590dca1a5435281bb0d8b05e436289e88dcb0174031805f1442037c0308a650d8f371c54d46c58162029c031805d0036003c0b8817314b60262361c1791b411746005846900c6017455b85990b2a166c3fa87fb0c823692259c05d00be052a02dc0bf0d1d002e0058e87016a029c238805d00c600042618ab301ea2adc26784fb1cbe016c3f8449f8c4e1292092c4fb00b70ec470f84a4801701740318ab1151a017c51084c31566051c523805b0a3612cc005405b8986118431c800b9a7e1fb42e88646800f15ec14680c90d8e016c003800b17bd000e031805d024a000c55141258d822aac1e78ac280072ac41f28ab680030494000806300ba000c74d8a8c80070494001806300ba127c0a18a028d830f64566449f8002049424f80028d5f017c02e86a9943e1a161e98a2a893f127c02e83d30286280224fc05d02862832221cd6500c9049624f83ed0dca0494221806316cd049600081248a0f2d74649449f80c600043728c610006050c5ac449d8b7a1d7209dc063193104960318c668067017c5cd40018276000c0a18000805f017c02e819f0352284a000c033005e10fc001806100a61274000849f0962141c1f08b6d1686104420f853116d22b5c59e8075017a04945ab4507896206a428a843f00c201740298a0713fa2834208857b140a1abc36286a90a0d127e02e805f093d000602e802f0066017c00084b1093f27dc1f08b2880031274019802f0276000c24f83e1093e10fc05a80a700c2017c0298b6d16862ca4208841f08e206a45b48ad700ea0e3c3428e4f16e617f40008b4c8d0b02f403a8061168602cc029801d0d821b0c365867d0d0a0f041f782910b3a098412c8b46893f017421f80b100c2017c029801b140e27dc4fe841b0822107c502838f141a15ec35786c10d960fec26884d313f210ec0b4814703311276017805d07b60f64506402f80c60174017849d16c22d4c501449d8276110e0a1800283f7090c666402f8276000c01981fb028614b40318ab5083a1964298802f166d10ee058801b02de0a3e1a98168805f01740318a0300be2c9c06281a90a2a14040588411083e11a45af8ad100ea10ec0178443165a0a3c6e181711b410a3e02e80631406031402f8b2700c22d0405980a700a60cdc1a6835105922d545a4830d051d07ee00180330a0204ec031814308222d7c2678ab5083a106c24c84e5076212dc0fd87d90b3219320fdc06309a63a7c596413b956a0e8c00184b7006602d4053806300c201740fd849f083a1274208841f02762d4458387cb08e21ec43758e8c8f63018c6348501178213a426984970f611f2e02e8063151a02f42988be30cb21bac4fd8bc08277127c24e8411083a07ec02e8ab50066140402f86e513fe287454784b10cb21bac51884e902751b9600183e1095712dc326449d80ba000c031849d1d6227fa24fc05d093e12ac62e8a908957127c1ed8e98893f01740318a8d178e31aa0fdcab5000600cc031865309ee106c27884171d3e127c0fd8b5118d631a45e084d3027a1f5428d8be2893f01743298ab509e23a7c20b841b09ee2a444ff8a8f1462134c09e87d50a3629020fdc653156a13c474f8417083600cc02f83db172231d45e184b10277134c3e04003800607ec09d849f0836018c02e84ab151a0fac63044ab87be0f44545449f827607ec001806300ba2a4c636841b07aa319209dc00309ee07ec001841b09f604ec255806300ba28245b183d516b504ee001865303f6193c32b8d2d1d3e108427f84fb08361164019805f00ba006c007813b023e0cc4255849f0dca12c451383d517311b963e286fb0efe14e60dc8524895712e4254c4c30f59127e031805d15662fcc58e8bd3088703144fd41fb800600cc28080630036003c3e887cb088604ec33581fb095232b41f38c95093e3aca254c06300be12e41f583f11926) (ReplayFast.packedGroup 6 0x32c02a800b0002017c0318b9d033a037c0628031030a019422186730a2a1a34081848d099d032e02a800b0002031405880a700c6018402f801b001e05c40bc81730196308c5ce8b1b17a2067404c816704c20cdc0c5827b04ea3024620821703c20a4435b418b80be018c5ce8061184609fc12340cb8016018c02f83f31742002c1f9806300c2309c000817100160fcc0c5817900c6032c58f413b89e210ba065c0b1003605a4065805500160004053800f013206ec13d827507e60f9c0318435027610641c58c0d188a01d421e413b87e60f9c09d443580c610dc21a838b0832138c64b438b80c632aa0ddc19d07e60314031827f08b60e2c0dd84351955116e053800f0132171c058801b02d213c403184190a3a19621c5c0751ab6321213fc063051a0a5462741bb833a031401880531a8d062e0b9806317a9032e02a800b0002018c053806100be003c0c580cb02e205cc0dd83e707e60e2c5d68bb9179a026420c827904fe2f3c5de8bb500ea10d45bd843d85221b4a0ddc0631636061c5e840cb80aa032c28a800b00020314018806300be06ec5ce8423833a110a0ddc00b0002032c0c58515018a00c4031805f07e60e2c03286770d4e06ec0ce819b16f50e2e0318187163d062e02a8657019614dc280853b0caa000407a80b1003601fc0bc818b06a6063c0b784e31a09062e25b84cd0dee1bec23a86390969032e02a800b00020314018806300c20e2c211807f02f2032c0c582ab18462f44366830d190d109e155870088470154211838b00160004062803100c6018402f80650ce219dc34886a7084e10f46118b9d17a235f4643443d80160004062803100ca19c434e806300be0aac19a8333065a1e0c39d875b059a10f45bd8e6b033603840b9836302b110f6062803100ca19c434880a700c6018400780df033a110c0b8817301322ee41a88dc71ad21dc2213c0550716002c00080c500c6032c5d68b1b033a0aac0dd438b8016018c0c3838b16360fcc58f4423800203d402f805d02910e2e0008179030e032c0ce800b018a00c4058806300c2006c0c582ab1846108c0b383410715108e03080631846067406280b3003a0d4c1af82570717310414882479ab6321a0c5c19d018a110a065c00100c6017c5c78b9d15b60aac06541878162029c00d800f030e293404c40cb8166018c02f801d02f21c041a9835f04ae1c8c5c5826504ce2e341178b8280ab01540ce800b0002017c03180c500622e841f68b9700ca107c3398adb0cfa1a2a02ac00b00020314018806303163a1c0658055048e0e2c32c841b08460fb4213867f0d162c7a213c0c50062353a211c06300be2c545cb868b01be19fc64186951b8d0e2e07a806300be18bc3278ab5138227244de819901be05e434783a50e09091e7438063083e108432c863113920fac26789d080ab002c031800100c2015457c841f18360fb4613405580be018c0308b8501be031401881790d161a3c33f848d00aa133c61240cb8196002c00080c50062018c12383ed05262c7a123c0cb00160004062803100c601841238af90527354434542478196002c00080c50062018c03286710ce61a7433e868b05262c5420882468527018c14983370682358c57142938166018402e801d04ae347c1398238848f0314018806300be014c03286710ce61a44355867d0d162b6c58f8b191602037c1fe83f505221b946af8e4b08f618f2065c651016a029c0c584711d0e002c00080c50062018c059806100be014c007801d083e105406580650ce219cc34886ab0d1a091c13f89a504ae319c2c5822f096e0a4c5cb8c1b18a2324461e80df07fa0a347258d5f1a4e040a149c03100c6018402f805307da309c5d08cab188a037c3b142478ca2031403180b3014e014c007801d14760aec2fe89a504ae091c149838b172a32441f68caa8717326c1f68cb885270a5c1488c46848f018c030805f170a30846098bfd185201d4149843d0da5062e0058001018a00c40c58d4f0d49062e28a800b00020314058806300c2017c00d81bb02e205e40c58af9175a2b6c0b3824706822c3c1bc8b00848f02c40b8801b00c60004005818b175a05a42768179048e107458a83ed163d091e03189bd0cb1062e0b9817100c602c400d84f7083e1054065818b02d2091c4e48d92848f105427b806307d6091c30e89d10a521392123c4f71b25062e03189c31b25032e0538171001e02640b980c5006202c4031806100be014c00d827904fe0d440b38bcf176a2ef45e68bb916f60e2c10b80df0dca19ca005c06300ba000405980a700be26dc5468a2101be002c0c58ab3084e291c0ce81230d2a1a9412380cb156214b422d80bf019227a453f8d93084636dc13e84690591116e296851500ba018c02f8a21033a26dc0dd86c502f2364c4f440cb8a2a0174031805f1442067406f81230d2a1a944db80a7001e032c0dd86c502e205e44f48cdf0131091e02e806300be28840008a8d0016109c523819d01be048c34a86a50d3219bc68986930dd62ac406582ab037605c40bc824713d10aae28d8460848f032c02e806300be28840ce80df02461a643378d1300c229940538053001e0264130824714e60aac13a845f08ba29fc373828d0145091e065805d00c6017c510819d01be048c34a86a50d261ad40308a650162006c039829103c6)))) (q (q (ReplayFast.packedGroup 6 0x1c403a805d030e105451a40c18d2603043414003800a000a060c3bd0245027e002800d00aa0024000800300ba027c03285fd155a018403185870bfe017406f806100a608bc2b987f114da2aac52e857d071200ec0f086e90cda2efa032c147016a029c23880890a5a14a42e38064813f26ec1e989b4811302cc05383350591019605980b1014e017400d8db70cb20b241af827d06a2059c51786fb0e1e12c42cd8aca8017017452283d314a100160068055028e00241ea83e100ca0014005841f17dd002e002800907c2003402a814700c22f740028009000200c4006805501be002c1f0814700a62bcc05e809f045e2f62005c005001a01540048001028e002c1f08be08017037c0c886710d22371c1f08bea800b019400483e107aa0004002841b08420482002c06500120f841ea8001001a02d405980a700a60074044800500163a1c23885ed0182107c20a814b0bfa273464e8ca70cb210e41c7857d052e173c13e859d0b3e096461f414b883e314a090c0c5162e05e475540c1818a00c436d805307c2037c1fe8dc707720ef40658b1280170674062803101be145429481210d8603040058b248243031420f86db00163292044c06500120f841ea800101120032060c0c50db502260628031096e037c03080890182104457e8c2d02031a2c3478439071e19ec3648e9d07f5031e2208439185d03060308c1e8113018420f8c1e80cb00240008031001a01540a3808901820314063810100ca0f6c1ea8061183a037c05a80b10ce21a44364800b07fa30c41dc83bd0832144c61584d107f5040608080c507c20f6c1ea803101be014c6508c0f00ca078433886730d2210641fe8cbb077201d4333410180a600141ed83e1045e3162002c19d018a037c0c8828d0ce219d434886ab07fa0efc1de8004818f0f6c1f0810116420f841ed8061186607d40628031018d040606283e107b600c406f806100a60404619809f181d040606283db00c22bec57a82170ce21a446e38b10818f01940bc803101be014c33886730d221a34343810106160bca04fc06f013d03061ed83e117ed027e0f0809f042e0ee470d409f83c201bc05e82170ce21a443558e5102460eec04f8218811314541ea83db07c2051c0448c5919420f6c1f080a700c2003c6198bf7018205c40bc8b21083202641178cbb04ea303c03a8439087a3122060c19d018a00c42214089818e0f841ed803101be018403286710d2230cc6e38c8c810f05e40b98ae6801b002400683df07c21932006c009001a12b40448009001a0f5c04384f7000212b407a84c90ba203d405880a700be017400d800f0f5a1f040a581cf09461bec0b4882b146e1db46c189ed01320d4467040878002003400484ad01ea021c044852f0a5613243d68ddf0945022626587c4810f03d4259400d800203d402f805d02960024335805d137201845358055001200040448e87001a0ddc54f8659061a0cac19881cd09f61d4437880ff0e55003602e80090162029c000808903be062c09089ef00de00d40b88e87036e26e40308a6b01be02cc029801d010e2b1468184d10cb2060c1af83531472095c0d086d114ee1a7c35081e30d2a00341dc8122810f000401a80df001212c4005877f0d2619f404380c106e5048602e841f05f9022606f80b100ba006c28a852b158a06a421f84b100161a6c0e786bd0df614142688169147205dc26989ef082a2aea02ac05d00aa022474c8a908113017402a80091d36000402e805f00aa287406f8009083e279401a8411151e10e41c780890d260482044c06f00c2017453080b300a60074365867d0cce1b941e081e114e2167452a825904c209c404480c114f1048602a805d00020184530805f143a037c6e38a88819700d403780df033a1a2c05f867f0cf61a543348681042a048202ac00900c60f6c1f08055017a319c63d841f16190156000803100ca00241f083db000200c4059806300c2017c029801d0ce219cc364867d18ce305c5c98c7b01be104420f8c77161a10e41c783c101121b942ce826104b230ea005c1a90962048a004c0630016002463380cb001600040318009138a015401880b1003631c41f98c6b083a14c420d841f160e02f403286730cfa021c0b8817719fa2f045c481668197002c0318ead00130154005800100c60024123830f048e0004005827301be018c03080cb07ea309c0c886710d22371c645427380c6017c3f14247828e01520d1c2a906e5032e063806300c2017c5cf8c2519120a3454040098346032c00441a386f6068a0ddc50707ce0fb465741a38166029c2df85c70591040e117856c80130dec0c5810300c602cc05880a700c2017c00d81471416091c0dd81df0d7611a467b827306a2059c00481a307ea309c5d08c4506f2322a0ddc35f0375091e05a80a719e636b423841bb82e2018c505837b0316040c05980a700c2017c00e82c91b5a060c1a9825700120fd46138ba1188a2f546c28c8a8013018c030805f173e2c746448c25017a0022081c063028e040a0c5c0b1014e13fc36c41039416107c2c540cb80c62ad44e983ed1391015600580550206018c0658bf48207018c57680bd00be2dfc0308bdb17d200260d3800881970fcc1f68bf1083e2fb202ac055030a002c1f980cb0002031401884230205061628a82aa8207018c02f8ba080ab) (q (ReplayFast.packedGroup 6 0x31631283428183076c29a40bf8c72191a05ac1d50fd5029e320865c81470b9418c40a1819e357204fc5490b6e15b204dc04b023d021e0438af1176101ce27a84a280cf0f6c0dd40658a8e160a02ac0551a31018e02a8ac300ce2b1a02dc881127a03fc41040558b22282a029ce4112c500e607984e0806b06c47114033898e191a018c1ed1a4500be2dc8553080a16aa00fc1cd06b20dfa006c2750017012404c40098c6e1922003c4b90f6a13043d64003859a185a000c05f0012000c000800707be0f845d2400780be017451383dd1455000602f805d000601540048001000e051c509400787c2017c0a38b808003002c003805f0006002400083d507b60f84017800d17463a1c32c400d80be003420d8b9a801b017c5d140018002000c02f805d001a27640bc81b70016001c00480f5001e109c5128e87003e106c354401f80ba017c4d98658801f13fc0cc400d80ba000c02f8009001e017402f841f0d51002e001800900be017400583d50d09002e02a814700be01740018009000202cc0308053003a002c50b8a13001a287c00f8a25083e10444ec8a23006a05e421c838f0d1619ec34e86c907f60f04268859d08762844070819b0daa0564148833704be286200fc0031d29002e02f83db07c22e8c1f0805f028e00cc5c0805f083e0f8401880c505262b72003c00300120004005801f000d00be02f8ab5137d007e1f085290a62017c00f802f033e2e9a017c05f1701007e1f0853100be2e041f083d500be007c5cd805f083e2b7200fc0c5006214540bc8442800f002c294853100be01740018009000226cc5098a29005e007c0c880390242001c4ec4039887e017c02e841f030e287c20a8a110712288c070817309a60fec358815a800f017c02e80030016002400f85310a5228a40178a130a5a14540008035017e05e4515800704c21a8a003c05d0006017c0308a17001215ec21f89b300aa02cc0538007142a0784751867914360a5c6db82c90bfa28b2003c05d0006017c0308a17001215ec21f805500a608bc50d8007051a2f7c25780a304360b5c35381bd06da0c4a00fc41d0d5d002e02f805d0006002c007ce9514490036059805f00ba0074039806f00e228644ec8a1104f20d0412b400b8012000c02f83db07c22e8a002c6ad0431000e0048001001a12dc02a80050006002c00783d90c99003e0a380df00ba014c00f800f00ca0edc266805b00c6028455c8a4b00ea0e3c04f809b01922a0c1178ac314b215ec01c81e11b81027e0ce843900ea037c02e809f150608bc5618a590af6078433c82951539027e0ce838f087201d405a80b100ba014c1468183018212c4365809f158102860a38065003e003c1db84cd00b6018c06f80b501620174029841f13d6277403a8439071e032c0ce89e301920a340c180c109621b2c4f8809f9b7e0fea031c06100ba29a420f89de80b7003c00f83b7091a037c030805d006a018c02d8a3c80c701fc05a80a700ba014c0508a4b149211c421c809f00c628fc724814b034e290a031c06300c201742fe8a510b0e1fc204fc28d052e28fc2fe8a5280cb051c030805d00a6027c0328a690142292a032c09f156a0e8c0a384b700c6018402e8053083a106c1d8810100ca17f42348dad0b0e031c0508a510af614943f340c780c2018c2c3803500de037c02e8053147a299c53680c714de06740bc80bf0d160e3c2bb87090cfe19ec1af8ce706a619a436486810e4e1d043ba82d107820a647294101806a12dc06f806100ba05c451e8a67017e04020b8c07f00ba014c0508a3f149239241468439029606a45278529099d052e02980a100de037c02e86b9061a290a050c03500de037c0ce80bf01421a2a04fc14701be02d4058806100ba014c04f841f13d627744ef807508720e3c0ce80cb13c603241468183018212c436589f107f614a46df40cb871e10e420d805d00c2107c4ef814713ba107455a80b300c600740328db713e617b42fe84691b5a15ec4fa85870fce0a5c2e78787037216742cf870913c20d4c12f409f828e017452589ed013e2a0c04e8425028e0174525819d00c229a455a80b3003a1334585865904fa062c12b8a7506f22a7204fc19d00ba2ae421c807500c229a406f805301920a3435c830d153902761d884ce801700340018411000a01540a3800101be0024030805d00a6106404e800b013e29a4525819d02f202fc36380a18cfe19f434a80c1024602841dc80ca813f000401a8005001a01540a380c31d2606740c286c280170014004805d0015027602e806f001727b41ec89f2800700140068055028e000406f800900c20174029809f0006052c0b8800b033a105404e8a6314fa279c14680c902f21b1c33e80c0813b10540ce80df00ba014c1c4803b07a6078c050809d018219f434589f283c7105402e89f300c2017402980cb14d90646296865882e3002400680050006052c04f8055028e000406f806100ba014c0b884390322298c5228a7d15320a340ce80c91b11064602e83d314a20f4c02e8a8707a6018402e8a6d0192067406f805d00a60a34750417180ba05c20c5c6510caa029c00783511349060e0ce80c91aa9052e0a5807500ba10540b8caa507a62af20a5c06f00ba279c1e989f2824301c40378073016602c402e801b003a04844ed89e10682095c1af81668243) (ReplayFast.packedGroup 6 0x1ad413e885708c2237a332c77f000e199435e46d599ae21b235ec9710c721924701858f130a0a144c04007800e131c35e86d519a607e466b827d061a20ec395885c8dab1dfc00383530d6a1b52375ccd710e51af6263835302c213cc6fa87b501ea18ac0cb84eb0126100c00c40078efe001c37586bd0e570d4c3218c6f0eca19740ae872a8dd70d4c0b08c6f0d7b1dc435e81f910a60fbc41c46bd99a6130418f88d0800f1dfc1a980070d7a31bc0aa86eb098233643b688888dd70c3437546bd8ee21af42608cd90edb25dc42985970b21001e1a9816118de1ed400386bd861a1db2003c16109e618ac275807d000e1af23dac1610f691f7e2df89928fb31f644304563874614f42b1467d85ca19f405147d991e21184451400f8126003a35ec4f302c20d4c20187cb0d791f566a289728fa30e8c2b147cb821a024c0cb47c58a82168a3dac3530689113e227851288a3114422e840e8f6313f40b08e748f5b0e6c1e64787854609623c1c3331a211dfe16f815b8666056a3bdc3a3041615ba28dc049032d1386304851b0bb613823bac2a90bed1dc643383ef11111db666b88dc8ec7335c43a475d88b2140428f46bf8b92196a332c27d11250ea633286bf07511d6e28087648ea316f476247418b7a15ca00fc335003d1cee28084d48e6314045bb472b8bb6144a393c04304711c8e325860d09211c5610685728e1f0eb42b8470989962602382c63b0c6e2362380c4ff0b86005c04983b507651bde37b892680330d4c1a2834700320bac36846fb8df6131c26588788df721fc264888a8def132c48b46f191aa1324463450580ee01f405280af1ccd006603c80190d8d018e28284c700c51bae4be8d4512f11ba635e83428a0b141437446d18da21b02374c971098624ea373c3c50b0d1b9603c83448dab131c36a463f81b618fa36dc4cb0db3130443d46d58c961b4e31d863910d11b4605982588d9b166c44146cb915a166c44246c990fe166c45146c7868a0d1c03d86bc8d8b01e403d83468d87115c68046c186a6134e35e802d02be0d1209ac6430d520d0c09a84d28d7b0bac176802c8d7701e403b81968d731aac32546b786a61ad617286918c861a441a146b18c7618e445d46af868e0d1403d86250d5d0ece1d984308d5f34ac1a386ad85461972355c6390c76237a354c2e50c8619f419040df8686037c31646a78c56188c18d43698c5e0da20e8c1d107011a9632282210a8e1612351c4b7094d0a5631c82948d4316242c2845588aa0f1234fc62f0b86264a34ec15509b51a6e2e183b10eb91a662c980088d2b151c2b7467b8762170c33d46938d26165c2cd89648d2726c42cc896c8d2300c46b9468f8c721922346c3b10d17170c2b5468788c223ba342c5c11bd51a0e26084cb12991a0615982348cdb07e4336467f8b1e191a063c4fd018d19f601883428cf715342b5467999ae219233bc4c3132919b617b866d0ac519d61d18afe8ce715340ff856c8ce32d94325466f8a9a08042b6443f865a10fa336c3a301ea1292335ce7d19ae03d425b84a28cd316f4300466791ae164441c465185ca0d2a31fc4ff1a7918f60e787ea8c3b156c30b443f844210fa2ffc4c70bdb07e466945d1882618022e7c02704b1169e26388ea8b2307e4595458b819e0262259c4f7096514c630a82f6852b130c325416582ca0a52297c8d703222362296c63710e114a62b9856d076a37e2293c3bf12fd1496161837c8a3b06e41b9451b9b021822283c4c7103d141625e84c9128d138616280ba89a700c405144b988d214da25ac2f905ea185430784950aba1922259c4690a6512c666b8870895f132466b44ad858a362a246c4690c0111ee31f8d6a88c307e418f445f891e2d2a22ec39f1261116e0fa8ec48887187432c4441869a31ba21fc645014510d61668434887b131c21dc6370c9510e626384378b1e2cd221ac1f505e5109e5998b3f02ea2b62212c44508a21812211c0ff1be90316062865e8843335c435417d80fe05f220dc4c30c8d1056196823686db06e41b643fd8b2e166444343b3881e1114219411989f60ecc08c43fb9b8a14d21fac4cb0986265a1f7c4c119ad0fb62658cd687bb00043bd43d3897a131c4ca43c184420c621dfc4c112e50e860df80ba84ff0e8420741f183e209fa1dec5c90d9d0eee2cd86488773130c4bc438f897a13244a6438b898e12f44cb43898b262cd21bdc4bd0992253a1bcc4c713310dde06d847086db140c29043418b2e17da187c4c7061b165c326430b96ca192217ec47704e10b5e07f847709290aae15d860480c71304265893680ab015403142a18372148214cc4751c010a5e31c8d38852b377c273429381fe39ea146c4690c1109fe0f3856c84fb12f40e94279809e10ca139c0ff1cf909c607f8492848f07d417c421b81fe0bd210cc5951355085e1958316842b000439841ed8b2e209a0f1c1b908be14920cfc2bd033d06f60f682a104bd06a615b819f86ae35b20cec2b90515066e27c87148323163c004418b8362372a033c45900cd061e02c86e4830b0f8436041838a4e162a0b8c58f1c85056e1ae8e2a801b0344006415989ee1f7a0a5c3551c4d04861978e0a817b02f41f74101869a0d12079c5b71bfd00e60d8803881c306c466d40df8b4e3492065c2a119c5032612c82a30536181a063c1110949))) (q (ReplayFast.packedGroup 6 0x38e20d3c311062a069c09145518c6615424dfc471080210c24dec657094526ee0e2838293670d544d949b9858635b24dbc32b039a0e0a4dac3231a6926ce1918db892fb15044be85608d8f013c14d40ed80be1b1c076802c8afb15f42bc8c708493094c124800681b706b403c80db1ab126c62a485ac934b175430149998baa16b24cbc54f12e11ed631287b4932b13f46f1498f82ae35124c2c3d51941260e16a8363062125f63e281f504820a0a4bdc5d501e525c62dd8ddc8f2700043c9485d8b6a21720e1c0970385043e1ae810e88430d54210425189e60942420c5c31c0919be2e2866e885b0d3c420442b89de38720f5c42d0ca610aa020c04103d522b627688ac92df081c762494186b638a2498c6410bd21972493c35b0cb104b609682e306012496286853691e3239431c88f0921b076446d48f18c96130c46648df899a01ca46dc5db1bcd036614f80d8917707741c040c1899a0302456c5090a6d22561a6837e9123151c745438b8716250426589828b1b16b4065858c911f01dc03e843087d3060c1f44229863608a4190488b892e1cd238ac5bd076a1c5243ac64504421a8218bc54b075e15aa10ec317044e15b43148621063507ce10e81f290e319142c4486b89fa044435d48678222073c2668535031e00e4251455185ba154222fc45f097a132448c4861980e2c341338c3a90bf0ebc24184a490bb174c2d647fb8b7a15b214dc07d0ff5096e14d825a90b70a6c12b485583ce0972420c2df060120f6121826a9057090c6ea47fb872600b23fac7f51202132448647f5898e1fd2378c6f10996230426388c68feb132c47d40ef863a03bc31643f387b20fcc54647ed8ada18a417f47eb9096131c42247e385c20b8c01647df85ce0ba4016410989fa3354016810909451f5627c8658837f06640cb81bf02dd1dfe04b8be4821f043c18346f78dee1324263891c8913132447e40eb85de18b2074c0e901d618b21d0c2e90631072e0e583a0838713fc6e441378912139a00cc019096e070c09b46d19136130c44343ff87fe34120e1c35305ca1b940038e370d9e1a4415181c287ff06941ff8d0a8d5b130c44c4137803212dc00384f906a61ab4318865909f204440e78137094d1ab63bf838f0d521ab426484bd1186118443d46ad8d5a1664261859111111ab635688788d531aa426484bd108d1aa642984c310890e3e1c78941098625da22fc9170986249220ec41d099212f44a2441d92de130c49c425182c213aa09bc41d0a7504660e7853a80331aa400384f9026e18c41a9865904a218ac25184a102320eac20e801902fe14ea128c00709f20d4c37286910686070c12882a30cba188c250811907561b420e1c45f09f204d4299853b0a16070a354c007099a04da297c3910791117e00e825888430cbc6fb4137826e187c3ef87e2874b073c28087ea826f1f8c41581370a5e0e943fa8cd70bda21ca1d2c13710561ed421087ed19ae3a741d2845f10c9108621087d48cfb15043f8452f8fc604dc29787fa826f1a4400383530dca13e4354864317ce1d94343867d039e04da297c7e30a5e20ae31987de8ff7335c41c47e3800e1bae18686b48dab1af432346b78eda0bfa35ac1330c951ab623088c08d230d4c0ae8344826f353409b46878bba197209bc1370a7519b6285866088c713e46f4865a8007150400142cb8d5a0d0a09ac46b08c602ea003c135000e1a7c16583ef932a130c4ad42cb826a1a7c00381d31329001e1f780070d3e04d417282df0c5613f416582970cd623821f7c3530d221a7c09a829707de132c4a442cb90de335c2608894826b19b409a82df0596228442f82e50d0d0b2e09a862b000e13f46f286d5000e1504336813505ca0b2c31586b7107a1ad442b46d5826a0b7c33682e50da919b609a862b000e13f46f281350cda1bac17282cb05e607e43fa46eb8cda04d416f82e50dd519b600384fd0a8204d417282cb0c561f8c33687ed0982132c42347e3800e04d417282df0db61f8a3ecc4b719ad1ade27e866c826b1adc1a9813510ae1ad4348883c8d6b335c355c4c3109504d635a800705e21adc31881350d5619242cb87df0fb11fc631d80028d6b1ad435b815b0d73224c261887e8d6b1adc1a986b50d711dc61d584a48d6f1dc43f884c10d6e001c42d8461026a23923b8c7f10996130435b800709fa211c25b81f905f22d2c07a87708feb335c42047f18d6e0d4c2f686910fdb074c66b883a8fcf0cd41bf46b78d6e056c36d46b78d6e056c00387e38c621b4c32385970fbe1d8a3eac1d310a904d627e83531c6e044409a8241033201fc13747d183f20be417980f50c261f4425247718746129a3b6c1fd041200b21dfc3351bed001e003869f077e25fc13e89948ccb18e431d88e0877f1a7c00383bf098e0d4c3b6866504fa2672332c4c70ee2190c6378e3702aa090413e864b0c161834332898e8ee3131c1f7476d86a6058463783ef99ae074c47043bf86a60fbc4bd83bf11ae31bc0aa87d4877f0efc66b43ef86a60584637897307de235a395c58f1c59117e0fc89cb08be334a332c4d70cca168a35fc4c719a63a742ae864c884317b421046bd8c161582333cb2b0bee098c3e2452f8d7a219c46d852f0cce0a142cb88dc8d7b18ec23d84610c92223c2cb82851121199628086be800f001c1a986bd0cca) (q (ReplayFast.packedGroup 6 0x1dc03c85c3004213fc0c78a3f0329008650d80af015a01f4010801100f6047c16b85eb0f761c2c07f8b4485af151c37a868b0f1a0e8c16b43bf8e521c2c3a1877702ae20aa16cc2d90f56164c4b787a085b316542cd896f0ff9091e1ae84fd0d7504ee388813a83570c9c7034179943a1da20b9c3631ca504ee03e8079048e04ec0b980f502f21bbc0d584f108e613a428083bf14961e142138e8905b1109e51985210caa06e432586bb0c721bf21dfc4f11d1228a209dc13b13820d9a123c2471d121cba123c7b309921e420b9c17302f3109c24a85bf084e04ec3c8859511221f720b9c13b02e6194c278824704161e220b9c6ef00fa01e40d5847302e6170c2498a4a82e7223c1d18e891452125c525413b80fa01dc010801100f205cc07a813b02f2047c4f983bf09e6065427583530c4e109c338859f1aee1dac25e876e8b3f167c39a46718ce21d244458597074615ac39f4739947a1e742ca87f2848f1e243f08ec50b261f720bcce77092a39dc0b980f50e721cf41238e770ea205e43ee473d9cee1bba388ce770e2105ce0b9813b82760efa397c72f097a131c3e3472f8f5e13043db472d8b32166c3fb47138f56165c3ce413b884e04ea16cc7ef0b2e1f9209dc07900fa13c42748e7700ee00940088cf902760b640f5442780f201f427881ab08e639dc03b80250e1a16fc09d8ced00c61c4c213859514661e32389c6270c462732213ca330f750efe39c86ef0e1a1c4473184270fb61e442ca87dd077e1d42388ca4309290efe0fa8cd282e705cc1df86ef8fc2166c3c843bf82e60efc24ac7db084f16643c843bf82e61ce41df8ae900ee01e40c786ff010e13343eb82970f850efe03b8079031e1bfc21387b282f316543c8417380ee01e40c78e7702f20efc50d85bd02e61bbc39a8747159e12542cfc4bd0e6d125603e80771d121cf424a872f0a72116409d44959cfe1c4c121872c82e701dc03c818f02e61254385859f08751be615d8a268b3f39dc37c84bd0df9125673b84950f7616543c644959cee109e07f849482e71d440fa807700f2063c73b8a4d092a03fc0b9832d063e1d4a1dfc07700f2063c73b8a491cee05e421383bf01fe167a1dfc73f0b1e1d0c1df87110e5d0efe00880231cfe0efc161821113c628aa388ce770e6a3a245bb873d0a02131c1504427884e39dc39a82990e6d109e73b84270b3f1ee42cc878c884f0a6425a87c882f339dc03b8079031e05e452584270b2e1cfc38380ff1d121f9471887c8884f01dc03c818f0e92109c38841799cee01dc03c818f02f21d2438887bf084f03fc74487ef1c621f4a0bcca1b1cee01dc03c818f015e02b42c987bd0bd61c2c3fc87bb0e862b3c0bc859f01fe109a3dec59b0f7a293c3b4472d8e5a293e03e807b00f20d1c1a586570c5613aa526ce771493292437c47bd8b3601dc03c818f0dea151c5678a4d059e2b3c50d8e7713ee293c121821b0f79293e73b821b0e3d293650d874713ee090c3894a438b86290a525c7bf0b2e1ee2524c27d0df9291e1aa89b5936a0d9a522c07700f6170473649dd80ee01ec7364087810e27720bcc07d00ee01e45698a45175e05e457244958b7a0bd430a82cf059a0be40fa8573074612543b586510ea5291603e807700f22b4c5974a4389f60ec44474a3f81ea0d4c17a82cf05f21ddc22d8a3e94831d242cd87328f131f842cb87da8f0b1e142cb8788947f1dcc2cb8778947b16642c787a09473140c28f449d8dba127251bc6270b6128d612187c49467388444746e5869a1b92518c2bb0c0528be2e38cea86cf28741b34a2d80ee01ec7384a2b86ae0d3403641bb87c206ea514c5c30a09289e03b807b1d01288e19a8a228ca301ec03c8650944b19145104a23943e0c540364a1f80f601e450f4a21844216243148318943f0d341a34a1d80f601e41a78e1493f719042a789fa8a53170c294441584420aec20a49d18406043a24fc4fb0762127c42044878052121c272c1ab13a2139250dc07b00fa3672100c54d04022102141c35b04060a0a05ecd7f0179286620085aa942f3a0c4604a158bbe1972509c46f140d28460fa8d66941f164c2cb8986941b2624505c58f13150ace15985dd0c05282606c8600940f076429d4a058a9e177c2d64a03854e25f21cec63106be0e72500c5df0a9e19042c243c185ba0f024ffc1f90ec127f6153834093f7177c2c149f98bbe1b3a4fbc2070b8a15b24fac4fb0762128206cc45701b127ce3298655032927c62cb882e93cf26ec367838303ae236a4edc4c71d3925be2e2896e90bb153c42e417393ce276c0b949ef8b8615ca4f6c4fd094927ae1928db893d311a46a445d38ba60daa4f3c17902e52796319862c888f17ac22b865e84bf0a8c12f43cb888e0f2a4f1c329044208da4f0c4fb094d277e194838293bb2b545988175167505ce575817315c1276e0bb8baa8247038c09149d983de095a4ebc63b13a718e446149b189ea26c24e8c1b102cd26c6266853a89db16f470741878b6e26c2002c18700090c561ab8daa834f0c540d380571b2d139e276850909cd273e08b8306939b17642c149cb839a0d641df49c98b6a383a1cbc333072d27163f1802d020a0c024e1c34f06092706193864305ba0d544da8d7906351b562cb86d4872f16f4105867319de15b41818397009a041401643118236) (ReplayFast.packedGroup 6 0x305a078c16701e202c427884030fc5194e329811886471d9419180d885a313dc2348609085e03440054039849e061a01ac039006a0b44251400b885e002c21447bd8caa28c23dbc643044501ae03582348f6727d431388408727195c32a83928eff06c40b5451988ee055c71f84930a3234ea34bc501054119be1fb84558bbe0daa229c28511050a0610382bb0e82180c337809f1c32107c140417b82ae05ea1e4c863100e03fc458433b80a631fa152cccb044a0a940c341ef906222a421189888247365419d81230d2e318a0b6c6290c4a18ac0f781bd04be1612078c0f102d904561e28453079211545ba4107820e045401646ad8d8a34aa243c4ef0d590f663a8877e80430f6401044038806121a0e8c35903a100662ac8018882f037420b473589ee1cd23b8c51504c913a62e384e882e303740b845d389f61dc2275c33313a1138e2df89e8889f0ca418a41ad8b6a26620bfc17f03590fc62db8db287d716d42e9404180ba0102077c2e901dd0f8e27c886687bf13fc3e541658a2205920d0c4e3089d048e0d0812287a30d4c1af885a879f0f8c1e783df07ae0f4455343e389d60fc41f583e315610fc664983f1154513ae2758c948f47171c5bc8a028f1312f469047858a3e135422c83f705f10e762e0839c8eff001c2e389928a8b0cd444a43a98a7e15141d4477d8652198a20dc41b11420a5c44c47498bb21b3a3a3c50f1b751d161ac87488d9724446d184a28837226431c841b0d96192210bc221042d1ab621584111bd912ee31784ba8837106c3a2874709c311bc0e381d911b61982060c4f5018112e63188e2488df13dc25c441b8a1a138420d846f0e8a1d1c46d8cd70d9e21ca270c6ad1109106e20d860108361d143a3850d09c1106e44c85bd114e18e4442859908351dde286850b056a236c0ee838289d713ac656417b81fe05ea20bc44b082d0a06145828106a2097a3b5c3570a491d7e50486088ea713ec25042f7859e0bda3a8c5b91325198e06c865e884316dc21045f1869a0df2291c5c90be2148c3314269856a09a22fdc5fb0cb112fe25f8a388bcf190428585e70cb503661bf837d01b219723a7c39b078914a6013802b0a520eda3a4c32b1cc11d0e2ea86ce8e7f190432f473d8096011c0cb41df814a02ac0ef413b866613d408b84a30c56120c242813a835b039c0d6816880a7014c2cd85990b2a26ba39cc5b91d4d1cd630c842684bb00ac12b825d054600ba396c333021d1ca62dd824f06a20a22389c5bf19b91c462ea865c8e170ca418d46f9890621d2377c5c1057a1822373c35b0fc60c122f4c56f0ae618a432a83048b3f0d546e8458385ba0c9c089830284cb0994041433998be30ec19c8bc884cb18e42c1859f0bb209942f4898c8daf0d6c10189ea8d5f0d54338c2dd13660c8c6b8837c872710cc2178393081d184e27a853a8bd313dc2f445ef89921932147c28f068517a62e48e730bce17a431c85ef0a1a1f043e180bb0c9a12dc50345ef895614ca2cfc6390c6e26422c1c6390c6e160c13285d91321160e2cd86391289099609989a684c709945828af704c62c0a29ac65506f9113e0d8844e89e70d646fe44eb879e0f9c559426f85e6284c05d41e580c207920bbc2cf03f220ac121826f02ee0bda274c4f109a718cc49343ab805a33541d589ec89a316e42e38006896b034c04c449d8b8e1dfa134c359070109961328c3704ce300a132c26904ca30020b8c29f0bfa0b22029c17100a5125603b83530126134a220c4010b720daa21ec2df138507960f283f8884f171c68a44218a9215c2066c0dd019900c65e580310695033614f80cc882f17f423843f98dae355a095c12b06350f56162860901ae08fa1e7c3cf15520f6c64f43cf879e0f5455f43bf8b820aec1414337882e36da17cc4ff08510bce2858dba823f013408f42d987260eda169c1c70a690b460d884df02d5059e078816682771db4181402187b60f3c55540058042001409d82d305a21e543d0843d14861e32169c70d004104ee2ca8021000a1be42de8a1b0276134403b802514861c3416887f90fd21eec2658e9d19ae0e8c3af8cef0766194427f83be85a3151c2ec8b770c8212742c142918ea200ee1128238800b0b642cc83370e3a0b6400285990efa0044011833700760bc410882d903f2166401082c30e72278c18f874e8077001416c859900421ce43be8733148e0d9c19884210586088409c823c800b00440118337084e084409d802105b216642c7807d00f61ce438e873310ba11840fc87a30e9e0bcc17c8b4b065a088416882d300762fec5ff8c0505220fe40024427943a0cdc16c8599004202bc012807b0e721c743b4885d0f46090c3e28ccd0b921d3c11086e6866f0b642cc8021066e291439942478236091a19bc02105b2163c2e0807700f60aec516828106a207d430185d91ace1dda16cc79d052a1f22010c0210e5a1c4a16bc0ff0969008650d80210ffe166c3d1402180421eac52187bf0276165426487fd1d3a151c0c7c3a30d15008616c80790b36063c01082d70ed2110451142d78b36164c16b81f502760cdc121806d107a0a9c2f785a30c260cfc0ab89b70de905e61a686ae8043166c16c818f0b2602b405282c90efa0aa40108179107a07d416bc5c31d8a1e820c7c59b0e39008609d8a4106e606dc2c9859b1486))))) (q (q (q (ReplayFast.packedGroup 6 0x250c49e8597071e21e450b8597089e27fc422438f928624f42cb878d06aa0c8c50b404980fe0124029800501b216942cb838f07fa0ef442881f90cce0c7c4674667800219043b286cf065614d451082171262177c68e86dd1a2e06cc09a8b78877b165c4ac844f119e199c1de842f05fa209a333c59706f2335a2d2c38f11020b3c10d801f104114d6000877c871f00043208355065e198a06cc9030b2e2422041c5410cce185c2e480828093000403f87ff0b4a0e3c02489590f5611dc29a88cf0c861d94280832b01b20d645d988268a6b18ec323842f897a253a024c04910fa3a0c462844f13fe21221dec735012e0ef2024c4770ce21d9436785010b9213542fa85f707ee1164153844f06560df41c185350d662de42178049014119c674189d30ff10e3e2d2863306aa0e3c4ac87ab08ee0c8c467867119ba16e44b687918a821fba338c63b006625821c7c355071e1e4419188c50c76218a1c7c9c108ee0d54338863b0fde191c2a087d70b720e3a3ebc6331d7e33743eb46718ce20d5441b88670b7223340c8866711961724053467186aa18cc2e38a2f19ba1f5c43386430ce11f5e23b82d50c761fbc71780330a82257440f895f02ae1f5a403c84910fa13ac40e4793906e28bc40445a58f2618e447e43bd83aa066c182c50d0cbd01fe03f80b1928624f42cb86490c7224da03fc0b1061e0ef44a989591236255c2cb8e83118a1ff457f8b2b10fa0e8c0fa830510920aa41218ccf04da169422c807f07ee07aa182c2dd0c66171c1ad8cdd060a3a144a843bd861e02c418983bd0d2620f402986410aea15042cb8123119e088440383fd05ba0c9418c480788ee0b3c35f8617026625823d1c1cf1c69114619382fe877b0c4c1de84511245168631c891888a3117c18643bd877a1924326813306f10ef618780b106261e8c3fe84510caa171c1de8775106a213c59581f513d511463fe84510c8611dc18684bd100d11463fe85c90eea17d42fb8459054e114420d883515fe16844be83a307ee2de23fec8850f8b37c432444518b9217dc15385f508b2190c31982dd08a20c343fe8aff16561f141d181f504822de45778cdd00b11ff636b884e8f473a0c46687fd119619046ed87a2910b0c2c247830c90e714045d948678c663374378830c8f472bfc1d185a10eea17d42fb83f7106e11643d143138fb2074c4a4412385aa0d8c31d898304fa048c18947ff8fb219323fbc63912910c3e3fb8902816302c43ff89590b2e218c187826490c7107432347ff81621fdc2dc87ff00a627ec500854f08aa177c71e8221048220f4666885d8b2e233a41ec59712451ffe05887f70ffe064441e86ce90af0c2c324848f1be120f62ef882b84fa252a403c65b10f6140475f8bb310351ffe23b85b90ffe3a0c46584550bbe0fdc26a850116e91ffe23b853f0ffa0b546c847fd8c6e1fe632384bd11851fde484821506191e4e3e186468163254c3c989630b7211541fb8477016213523c9ce410f251fce1aa83228fdf0b5431d86168fdb0b0c15f47e98b6a17543f2c5ab0fc3188438847d9897a2522191c0010c860c8a3ebce3f0163140405847cb86c6232a3e1c4bd11f91e9e03186468f131e244a7479f8c8228523ccc009127d1e4e31b8949097a191a3c7c27d10351e2e28482230ecf188c6fd4467800217542da83dd0c02119c25647558bda212a299c0011671121e2778509099a121c299474d918621ec40d8273126d1c6e2ef89968d6f000435b41a1834216aa1b5c5df13f634341b543dd8b6a26921b7cb7712090a462ea89c884b319743108738842b23f425e88fa841f16ec32c40b3853223f2058c5df16e9017e2df8cfe8003000419a805e8113083c2e287ec80e70cc41aa8e3280c316e427b8e6880bb18ac039401d89de384a00dc3531981000602f832d00be085404480010e9a02cc02e801d00c2006c10382bb0521006e000874d0eaa017c000874d011201841ee80b30162006c00e82a7045e027c3fd82590c5218841b78cd706c61d9c147865f0f1e1424260879280c300043cc800100c2017418f81f503f208e415d871a811300043a6863b0f4e02247018798842b0ccc10a408980be00043a68333042a10d402f80010e9a18ec32480010f4e018402e859304721e7c4b780888b130d7c2c44755886a28ea2c4c0970b8e0a2a254c61d0921017e626858900021d3402f805d029e1d5431d84a90c951d5607a81171cfa08522c4c0010fb21d32254c589099212a22c4c78f097a1e2a269c5c109a5146e12a83488297013428d4115869a1b143314041866a18c41aa814b0b3e1f2c3eb8d350c56189431482e3096e1f0c3b68041022a01842c486470c7218ec3aa4589847a16243eec2c300a500860108ac3130a32ba3ebc355022e26d23e5c117029618ac6cd46ab8d56215a033c5ab0b620a8c4ec402180ce008455b47c3829618ac2e9456587461592092c5c302491b7e27e84a68c9f193c2994571899e018c63f45518b863b12037c06f00ea2b920b7c28f02dd0e7e66a84a4835f0e7c2a8411f8a7606bc299409b8136047c2b84389897a0e222aac923104e06e44b0424d8b76155412685ac86970d4412786de867b0d6c19e428f851e0d2a3e0c0cb06311efe3188da88afb0d341a140598992131c425405780ae01645c344038b6a180a0b3cc810afa) (q (ReplayFast.packedGroup 6 0xb5425480be834b074c4a740cf819e069431c894e834b033c4a181a51c1a25820d2c42f0d6905ee3218534823f212c274887e819f033c031817a819f0124067811f0092033c2cb817b097a088c3218e83118505ee18680ce823f165c74187b7118103f64ad82971291033e189893c80b323ec4818049061e016405a8901050a10e448240b58a12076c237405991f623e402c87b712021fd42d288770526205412f85ed1085016645780590fea335a02cc50916ee06444824049809216fc02c80cf016a24e447d893d108a03f449d811f1032263c49b411f9d7e03e207ec5bf09ee39a407cce6f10f102d602c8049016a018c25b846909ee35ea05ac049016a254c21b89550bb21b3c66b88c4816b012402c80cf023e02d40db80f908ee05ec07e81a508ee0b5431d86470c3a3a7207ec8031cde201207cc9c101f203f42df81af1cd1070e3128710835f11dc0d782a0834b0d845d985d50a0210dc21240fd86aa11dc37a83231d3a20243f7863b176d03e6410895b06aa1e7419188c90c760b543cd879708ee146474e861701fa03e41c683a9034906de0248059019e047c05a85bf09ee39a40db89531092207443e81f901fe0bda0dbc47700b201242df84f71cd2033c08f80b502f607540e182150fe214f429f8bc501fe06dc41185d5005e19042f383c50b19085617e880883ab16fc27b8e6908ee20140ed887308dd070e000870d0eca1b3c195877682f7016c5e240b580b202d466b8745118902d60248059016a05ea0bec28512b902d623b80b50b7e3a741d1843719ae05f43c2850116ee1d94465417d92ba1d2446340b58e1a02d20bdccd70e8a232208fc76911fe272c40a82fd10ee0d54191863c816b00042df835909fe196430c846905e6075405a850d04d1033e02c804904be070c067811f127223ec49e88191be60d8208fc04900b2033c12f82bd0b7e05ec08f895302fa254421b89550bb22ddc3ae860482fb11a4377411f823e11dc0e1821502fa11dc0e1836185421d6c5d9417d889e06da08fc17d023e0ff20e1c2bd0b7e17540e186051a2a104c3f2421588ee39fc1ab82610c660c8c143821505432ecc280843716ee232c3c88968842b1e4c3c88824836f2094402867d101105f6410876b0662108c440417b8092016447f817b023e1fd20bdc47702f6240412f881512060dbc24981b701fe3a3c198887682f7240c73f83570b7e13dc39a82151cd2241c43b85410a6a1fc445740598092016449e8119850a064449f40cf823e018a059c5210a0210dc5bb893e80b3012405980cf02f60164031811912a6246c4a883a51039046623b811902fa205c1b08bb282fb11dc21b8cd7077a0fac24e850105421afc0be8804893b2ddc212884d12d2172451a43eb8baa109428082a109aa208c1fb83ea884b2ddc32d864311950ef640f895d0e622eca08cc11912b501660bd80cf009216fc75f805912a621f442485ff12a1016602485bf1d7e02cc0bd80cf077a1bec02c8e6f07fb131c4ad43bd871e11dc74e83a3086e0ef435f8754877b16fc75f887f11061cc43c2438f88760696142896282f7033c059804902f60e3c12f81a510fa2544149881c834b018c0d2425f945e186415d85890e96079c1de825f0cb90ef651781c38c321c420d2c477038613fc0d241c388ee3a7424983a301ea06940cbc35f012e070c0cb83f70d390e3e0bd826105e20e3c48d8951100e131c1d2c1b90a42140421b8b7712a90e3e031817d8b7e3afc0be881702ae38fc1b0c50116ee10dc490417d88ee16fc75f8e9d074610dc0be845906c22ecc29c850116ee25721b0c81f10461cc428f417d8b7e3afc15781571766136c28083f716ee07ac0be895c855f0a14411428789a606be2ea85bf0ba21fa20bdc5bf12a6256c263817b11020a4c6fa882101ea13fc1af80970576065c1438155048237520bdc5bf1d7e04664108157071e38fa067c0b3009205ec24e82af0626033c08c83bc819f13dc23485bf06c206bc38984b70c9e14ec1ff80cf0016109404c411989ee11a41d284b702310e9623b84690b7e12441d182f907ee0e9426a42af893a16fc3198ebf0e260ff405084b7055e1dc433f828512a9028627b84690b7e12cc29d83ff019e02840058425802e342a157c5bf1d7e10940ab82ae893b000438684690b7e17543028ce50a1a142c256442588ee12441d1843709c6208c1fb873b16ed0ff64a9882102ae1f64157c47709220e8c26d83f709c505ee27b80490166134c0bd819b023e06be0d787710c950aae20d84231049085623485bf0baa0aaa08fc0010e1a13dc23485bf096e12cc08f853b0a160abc4868604835f11dc0d2c1a519a619342ae8490834b11dc4028bb30a0210dc5bb8882833711a42df8097093a0aec2128e57034905ee02484f709a611a405989531102066c410805b02f637d40db84b70a7502ce02485bf120623e40598843035e1fd448085ed07fa21da0d7c903009202cc421846909ee08543e185ed10ee23fc23b85bf19ae124421b88af074624142148b77035e342a10ac0490baa0854367863d99ae22ba059c8ff01661fd448085a50d7e21da2d2c5bf07fb3afc40a81b906df1484280843706dd02ce23484f709a621dc0cd881501fe02ca0cdc097039e18f4286819a877b21f47378848871f140c4a4407f8b721152024c07f0092) (ReplayFast.packedGroup 6 0x33600c82f1056a13340f6405b8d9e0cac0668382800703640018019006203dc443805b119e11840d4885080b70064001803101ee221c02d88270f56036432186cf065604540bd890906ae21440bb896d0bbe06444b540f78032000c07b80d881f70e8c07a86a281ef165c1868649096e182c2af80fb07461b3c19585c901ee0d0432b82a70942129c1c1812f0d4d03ee2cb839681ef1b3c1be85c913f90386223865c81b3000c1c780e100a6036419a8641022903860708881000600646bb80f5071e014c07e833509ea13340ed80c111be14340a6839f0d9503860018041803200c608b80408007000c48f883d0b421922001c37301c2221c02d882712ce1e943d481b906de00641d280531c8210fc42e84610c760b34428871b12da0bd400180f501ee03ec018831f1c2e15544b081f712b20dc414b847d06ca37040d343a58c923a0c31b88cf087e25aa070c0e10372165c1cb81910c9218e421f894a872f275c32440e186e6220402d81b900320e3c029843f119203f4018c5e709ea1904318866b0c4e18ac24186a10e9e27ec32f80e100610e3e3fb864886e706e46988018837306e4491891f06e624ac1864373837223e402d881706de00641c68919072e246a132c565094d07b637a813b100906e6132836f00b607b400c82d5074a165c18686490c16183431a86390abe23f44a383a30a3a06e421589450a462ecc28b85f485ab207c14b881a84cb0dbc02d81ed12ce256c16a837283db016c00c838d03da24240998827129e0e3c4ac41ed80320e3402d83a903da14542cb81910c92183431c826511fa252c5d985010e7d07b60f6868f10350ea600c838d00b6240c410894912a60e5e31c838f88f22ecc32485010e7e014a1b9c8210c9a0dcc4ad438d89ea120470b84e70a120fea1b9c1b90a7217cc1b9436f86de03f41d584aa855b0ab415c80ba86df133400c41bf89fa385c2518485037d091e32f86c30cb9046e1d186de80b7046c1a98019071e0124003824709a2016c4b3894f12c22564260863908f2140c33f84d50cde25aa02dc38f023600641a98049000e091c1b7801906a60124088830d096e0e5c36f843d0746016a1b7c95b12920e34260815519ae0dba1cbc5970751012608884fd039e13340248198871f006408d835309fa18c467d4247880e1ec208dc019023600143ce886b048e1ccc1af839682370e3c08d80fd0757165c1d2c961052e253a03fc40700fd056e1c780fc8237046c1c7801909fa12ac1d2864d0222265470b848502b60ea61d489ff0d56130442343a98db221fa1d2c38f12b6193416ac4c11291056e1af8097037d046e00c815b05c20b8c08d872d04120b521cfc6270df10e5e4ff871c871f006415ac4fd07c6044426681cf00931b7c20f853a8067143415a88bb05310066019801900920b1e1a689b8856b0b1c15a438d92b625246a28952856b03e414c866c809301240318049099e00cc00c8a1f069a0ad41b6864106750ad619a801882330b0415a40df81c205a417680de809300cc00c81db0a89006600c893d023201221b7cc6f11910006000839e822b000408a41078002041a1b6c0010cc50d86000875e86470004256413b800204ea189c0010dcd0c3e000852884df000413742fd8002125217bc00107f10b5e00086c6819b000406642d580020eaa15ec0011bdd0ad60008d8c855f00044f342ab80021ba206dc00101b50a860008396853700044e242998002236a13dc0010d81072e00081ca842b000414d4109800204220eac0010fc504d60008134836f00043ef41af80021db20d5c0011b0d066e0008b7c82cb00046a640f980020ad2067c0011a1102ee00080ba805b000401640bf8002335205ac47b02f902c62c782ae80330064031804901620c4a00cc313003202d43c782d704fa21ea05ac049006618cc1a78712816309f421b811e80330c4c024803306a6397405883530e26066c30c8711003102c600084f90a121ed40b284628093012405840b385be0ccc4a0405b83ea2d3a02cc53312e10126024805b0166018c278805900c6247c4a4895b10420db44a940b389ee012202dc4ff0091016613e830d129d0126019831300b2016c13e894f129a165c7418b2b0092230c0fa82df08a101661a7805880b716e432c863300b309f4024c94f10f6165c3fe4033819e01240198059016a075202cc033127a0124067805900b6206448b82150165016e2df825f1d7e03e442240338092033c27885bf017e39a405a805900b6018c019405b8092033c05f84f10b7e39a402c82991102016c6bb4033886e05f4019811f850a252a019c6391a420b542ad8032817f0124067829904d2085402c80630356047c21b817d017e246440d8697036d02fe21b80bf093a14041428521104606e4490411f84c213a41558541023e10dc16a881b052621ea0d5c049019e0a6410a80630b7e13c448f895b104225240d784750a7212442498cd708b20e8c07a88c90866182413d81aa8533012402c80cf0b7e097c75f821504d20a64031843705420af42a082d5108e17b443d42d588ea18e430b82cf08a50af614b894c8543074c4a3429987fa0e3a134c5d50fc21ce210ac0010a123a2427040b3927606e403180b283ab24ec14b8936836f10dc66b849c835f252402d8298823f047c4a3881f01fe34da05fc63908ea))) (q (ReplayFast.packedGroup 6 0xa14024859b000623741dc8cd68093012418d820b04e3154418d418f8c5e170c66e412384161542024c39d031e12f443d818f097a12dc18d8049073a09c400185750246230c166831f05ea07d407a86951d8a19540e78653083e3732091c6f10dee001c09187f4831f0e74001818f0cf109c60018271097a1d321cec39d00060a142cd84c90ec50e76264818f86360e7466940498636063c26484bd075601241d4c3a910f50eae26484bd00061d32138c67904e20e760fa839c875310d42a8404980060cd4024427199ae202407f853104e1063e18d8547031e1c8a1cec69507461c8a18dc0190b361664142898904fa267a174c4c3099225ca0b6c633040602cc19983bf02da0bfa09ec8c90992235a077c13d02860dfa033c9150b2a2422001c003000a03bc2a485b7013e0fc44fb86730c86019c174832d0635019e2db85490c5e019a1c8c5950b262142095c35f097503be00180ef041a0cb4321800502560eb40db831b06e104ae2e1832d0c8600142b5862906360af2077c003025603bc3218199073a0e4218dc12906350e9e1d6868a87230cb400283a1047601a415e41998b8615b2095c5bd0d9e176c1cb832d0c8600143fd83d50c5204ac05d40ef800a000c0cc85470c8618bc110832d01de0dc46a083910d150666001864304420e7c34a404b808e012c0cc43a5839606621cfc5471a820e4435043218c860c841cec21f01c10e5e2ee86ce871f0e3c2c986cc871f221c2ca88aa86df082c1b7438d890a0dc216bc20b13d5019e1b882d705ee0e54172806686e7276c4a14371841a07fc016436f800a15bc2f483658a961534085418d831a14da1b0c95d104624fc149888286bb13243844341800a0d021a2c3b11c3e27d21a0c02d057a0eb47484327800a0c5c1d881250ad6153408342f388da119405d41a78c860c12001c1a70006190c17980050eca1434191811485a70b4c4b142f189ea04440e784cd056a1b7c29d8353083e066216ac82b127d08662cc821885a70a544cd41a7834e067c16989ab0b2a0062169c19f0032069c2ca84cb03a6266a168c2c3055d0b1e26681db0c250afe341895e852f18c4240862c851b195430442458caa180a08ec5bf05a1042e08e810a83ef16fc08a80d107fd07b62df848c837f00142df846909660d8405841b9809e1c9a0d3c285000506863b284570d9d000e001819f8b3200620cbc1d31135042e085802c83230ca416083828007000c4cf829512cd000e2cd800282fb336432541778b3600620adc3250c8a0f020a6c2090b0504ee4ad859b135904be19a84f2823f0cd43ab41158b7e0a3207ec1db057d03de2838818819b1f6449e40b188d2028627b853a80eb025c0df404989e61bc2020c4ff032d00f62ea85b50e223394312862103420d1200cc00300920b1c05080490006006401e80410c861d0c22786af016201d406680f7022a39dc07e411590fa05dc4ab40f78e3a03f442440cd8ed203f447f40758006012437a80fd103900f605080490006033402087430eca0a14280844f01ee27040ab8bb30c2a136419f8075007a2ea420d896903f21caa01ec6110e32213c42682450b1e1d641d3803d0ac103de0018049089e1b3c2e487430162200c51a88248163000c36780190c6213f41ac85fb1ae9010606680a10006010405880f7050a11ec4418461109903de4328e6f106d02c600180b100910336050804900061da40668743120e0a14482858f0fe621dc2c8844f108503360508049000622bc020887708c2067c42140a192061e7402480030032010444080a112b6033441080f712a6120407e84ef0cd6232207ec6430eca0cac3a3851101f20aba07bc98f1291033600180190c6213f41ac8da6816300642e083570f7d02863ce8049000600640ed80c10a1a142c07c82be80830104024c0490142000c0c8811f02f9028607e80498162000c00c8049014203dc0c8828509ea133405a86310d0a21343d087d10c46033207bc87b0c7219242c784528143133450e813a8093006405884f5090e133402480b501410336343826e814300643ce80030c6213d43428467014102d628682d280930d4c02440b1800602c448f8191050a2482058c115019a000c05880b5032204bc07b815a816b02c408a80cd0032000c27a8191016a114c07bcd6703f20a1442640b5832221dc421890508c21f441cf88ae816304540668019000603dc05880b5032204bc0a6815b90fe0a5c43d414d9ace07d420a895d052e252a097c285120902c61ce80b10ec207d474181911012105441140f7822a033400c86310006170427a8659073a06440a6812f01ee03d46bb845281ef0064266838d0006237c239862301ed04be0978904829b208c097c5d90f790456066888102b6208407e8903059e000c00c84cd12920e3431c895302ae0a1423c8dd512c6185c120853d0a8606b44b240cd819a045448e82971231045609780cd022a006400181170322069c193814d023f0a5c08f414d9a6a195c32180190f2a05320d3c003016b064405a8d33050a1f2c48240b5816a231a0a6c2dd1c0e07d410481fd017e00042b189e4825f033416a8019000618c427e835d1b4d045606680fc81b3133409d40cd819a000c00c81170de6237c239862301b2064407b40a181421c4a07bc2850cbe2414439895481b30064266879d0275) (q (ReplayFast.packedGroup 6 0xcc4024827718fe2cac066427780e6133a138c62506d90806158822701760f0c2c3841700a906163228d72804306140104183830609da069c271152e31ec1ed8c70808f127c52183b109f6170c42f83b3008e000410080990152034c207847e872f0e9c494426f89ee069c321870d072e09ba1d3c4bd12590de608887a2868b18dc31c892e83132b7c323406980d204f61bc88f080d301a41bc8049068218e446885ef13ad01a61a284cd05a601a2091c189013211ac29d406980920de403486490c9a04f431c89d716122342034c345099a13d403481170246129a034c37900920d1426684f50c9218e4434830b01ea01a21a2c379198e0d121c8c10b0c910d862d388d680d30d84253405180d20142020cbc51d3a03d40204365877a1324261888886bb23ec261890a85d325e42618942819b0ba406641f787620072067c1f7019d0c3e1a982b4855f18e41a042ab810606f214ec29d044908d61d889ee83c721045218365093d06f6085864683770cac157412180460482018c3550061017e234805e80e3152c1d3406f80e201ba0cec4830ba5048600a830e81db1b1407640b38d8a0aaa018c32f037600c2041c08309d61b5c199835b0406273c05981210b8e18cc66e833d01ea25bc0ce40b386660cf40598203056e2bbc0de823502720e0a0cec04900320eac02481e30721023e2e3808f0339048e1d1804906b9020e091808287830ccc1aa852481070a1404143ab9d061bc20d7c62b090a120c0d783028107056c04182a106810e46323860d0c76124c46e438f826208d20f1c0490c8e18ec1c783911612235445c81e310150e7674188ea872323bc40881e3117d0e3e475880d03c622f2041c15b01050a6e19981d505350de60248e8286df12dc1a2436187460d72041c0490c92183430786390c7620ec472808311c10d76324860b0c7218ec2af88e0868b0124326434180921922020c3a300810a6e14d80270d6d09f613e8a0b05990c9e4cf858f13450c8e10481130b3d0b5616a859313e10c6e72c886e85ab20cc2c7883085a7170c1a2411f86ae0adc08f42cd931212f44cf42a18c7218ec47340e582a603940a84281859a22da10cc00311ba165c46b41fb8c7618dc47941bf87a6149a08ac63b0a59042e31b81be81ef20b44bf88eb04e62272033c8ed098e2362024c04901ee04540298089022a0a042c98391022a086402480f712da0d8c029820b0216248c0fd878300cd042e10c80f7009204540298d43021618a41df877b0f110a0610c8115009203dc029820b13de0ec416a408986b60ccc0444219822a012407b80530b36000c2ca88f7041627bc1d884af1315045607b8115000a04ea08ac115003106fe31c863b11c504ee10587fb0c520a8208ac13b000a07b408a85db064614340e3846e827716fc0df80f7000a1c54339834105c60a8207bc13b003203dc2e18326827716542cd8049000604ec47b863b0c96130c4d141bf8b2a1664024800311e60fb410c413b827616f419380f6827701242cc859505a503de02480f7027606fc1c783bf009200642e2828107720d7c31787d506c618ec1b0864a850301241398362837f04ec07b801902db1704140413b81ee01242cc859b0b2a04ec4d7898b0b8a081c26485730746262c2488475134504ee07b8049027606fc1af84f906360da40b641bf8b8216542cc835d037e0a044c3435d8b8216542cc8281114906fe2e08281099216542cc8423105d04ee07b8049027606fc18dc5950b32261c15d82070b1106fe0b681738c5e28ba0b6c4c90b2a1664024839c827703dc2e08049050204ea07bc0f702da01240b983bf097a252c2c9894e82e705cc1d580f682e7018c07bc16d009203dc21d888281ef05b402480f719ae0d8a07bc16d01ee05cc003835309f20da400c417382da0124001843b119624fc139882282db01242cd859502da12dc26484cb131606fc4c0416d8b2a012400184b1009205b42cd80030b2a335c47b416d8b2a166407b8049000605b418d84f906a60da41b7416d8b2a03dc024800302da335c46c416d99ae001c0b640f781ee0d741bc8173077b21e425e887a82e701241d5836300ce0b341df821b077204bc1de8593072225b40b98922877b25a4426817312410ee64118593104d0eae25b81be86f30d741de406780ce164c48243638006232c2c988ce86bb03dc024859b0b2a0eac25b84c9037e262a18dc04919ae1654001831a81ef0124001835d00320f043f586fb0de21fd41c580f702e61bdc4e583bf06c30de4263859312b905ce166817281ef090c37d80030de20b3407b83611ca6086c2c9854306c6250c2d183b90ded0f061ae83bd99ae0ef21dfc93f0b26250a1dec049000610ec46543b98b9213b21aec0490b2a0d741d5c5950092000c1d584b10b2a166c024800319ae236447b8cd30e4607d41d18740875716542cc839d80060dbe66b88f2863723640b6c423101d04ee2ca8599105e261c10c8293114904861ad816c80930484024869b0031048614280490b32166c09084c30d36267a090c59b050a1ad409d40df8362037a085c00506de04846a183af05c2042a0ddc20b139d04ee09d869b009104ee14285990276166c00183ed11e906160dd818515460f94558427187e62a441f08c6a80930c6c4b7831b024601241ce8003118221e421a8270873b) (ReplayFast.packedGroup 6 0x4c40a0805300e6015c0318c1117f230d45eb8b23174a32fc0f08037018605d404280e31a9500c61998030808b000436b828700d100c600086d700d2080c11b8ccb0505009e20485e30b55002e04480018002002c16b8655004e33ba015c3b3008a12d404c8429015209fa013c00b0002082c1928d1105ba190c3e081e31c0e0b5c32a8dbd000600c4026802707aa04ec04c870d03be01e439784cf17ae30446258b2317f2099c37640278002082c00583251c0e000c68882dd0c861f0408283ad009a0e8c07681e301ea0b5c32b8655006218cc01382bd00ee029416482630e3e1aa424b40278c8618b424587b70a0a07cc016400b8002082c04f806880030174142805d004e0ccc0058001060212dc08b802b0032130c26587c6800301740058301000100ae0d7815a8003002c08b819d0056009c1998e0703fa155c69a84fb00ba16fc171814d06220b7401886330c860064000862d052e01e403b80af03be12641c9808708b21c0c37e84bf0dfd002e02e85bf004e017c25b806309ee02c40e781d9029a0264005405f804e00ac00180190c8e2cd431c89a112ea2c244cd402b80ba1d0c013c05d00d216d42ea8333004e34bc08b81c3016e0c0a013c05d00d236bc199863301b2344408780830196028c00a802700560b8435b83030cae018c12e805e81470ccc02e80690146036602e80690b6a1754319860101b20d3c0bb8cf10cc103662ea85b5016f1804134846908ca02dc3f081ac816f391405b851319c9032e02e803100d216d42ea83331a22028c00a8027074e090400c81bd0b3216544898933199a23ca02fc12300bd028e68885b50baa070c1818113020a0e9c42d83dc810734442da85d50106005401382e1074e0c0c06581410475020e68885b50baa070c1818113028204141d380cb0d02095a02ec3330c66017416e80a3010603620c1c0030c91056e4de8d3481b3017419980a30622036425b800305ba053469781171a6a0c0c32a865703ea07f425384a3072a12140d78d0f042a02b425b84a30c4e01ec2d885eb1c2e188c239865b0a02056c3b9870717661f6a0adc4b704c9028e02e815b0145053e1bd82e88147017432182dd0666028c07080ed8c86087c18c40a3829e28741998d11041210b40fe80d90c66017416e8003069e190c63780a30452039c0f280ed0736060a0a7c0310666017406c814d05be084c0fe814f020a07d4321800305ba18cc1158025060e122c316853d0ac20b343dc83890f9108ae321829d00060bdc18c8183896e08ac0c18018829f07d432184b700060b743198d350caa053c138807b00fa0e9c2d885c90a7a15841cb82cd0eea1c920a7c129074208ac0a74213829a0b7401886331c0e27ac08286550c86084c29982710c5a00ac6834213800601ec03e80a5015a0e9c2d882c90b9214f417d8213060e18dc2bf43078f7612f43e642fb871e0c72138c533005a117413842df8f6e018a041c6450106153c31681171a6a06bc32a86e0800306bc00089e51a520bea14bce77052e007469482f684fb18e431b899a81b30174001864c80bb01a4183833304fa017406c81170caa01ec03e8a3711bd09f6034879f05be0334034879f05be042c324859704fa0c9a183c3070f3e01a2183c3070216192c0df8e0319b1019e31b863b00cd0c1e0348177054213ec03485b90666045c0298505035e128c25b81bc837308940dc42df8c9618dc31d88f30c6e18ec18688f6854319042ef830682ef05dc1a7803c82fb08bc1ee4177866600c416f8d1103ea0d3c1a182411a5e05dc150817c82ef05dc19181bf19ae331441f41778dee1b540bb43238daa165c1d541778d6224d40bb8646860f153c71d80cb0b090a0e2dd828285b3107c6798dcc801711a467f82d900150c0638680d885c7223c17142fb8c660bdc181425d84ba367a171c1af094909761db862104b90aae32b8655137e10ca14ec39b1a1e1eb2148ce8306c109de2a9825d84ba0612129c25303090176266811700b908fe11f829d047509c66da83bd0b55017602e8300844f00a4277840d09c9080631481d5030b10146da412d889a2eec079405580520eda018c03100a902fe3a98a43017d0156197835504e20cc402a408180fa101414d407388e202bc225802f0535018603085790af631ca030cc150aee306202ac055065e08fc191805513660d9c68d81d505c20b8c314832f1a22020415b82b110b60614096823b044a0064030807307820f3c68685810b65061621082151b3904b610a8db480ab0204148805506aa0cbc1be405584160c8c197808106aa089c13b82ab03b60714031812d05f606141b3829b078200641608055040214bc0298306830b082c0c2805306d9018603084ce8783105c01743bd8546095a1d3c5ad0b5e01f4299438b809a0eda1bfc1dd05310cc6198835504620df2040c3c101010aae198835506fd04b669a812c81030cc41aa808104e326cc68d836704e102061558073065e02044d98d1b047e08ec17082b101060892040c0810716133c105869306d904b6096814e86db0cbc63f430799462b1c1f483e7079632fa040c08106620d5415583070282012463f807300c50aae198804906aa08c43ab857081030cc41aa83a71b72012404081db00c60aaa040c3a700e60cc41aa80810c4a36e426781511cb60db21d3c20b03ea)))) (q (q (ReplayFast.packedGroup 6 0xaa4121859d009217dc13586490b96173430781a304da0cfc01b8eba80b3022402c40a38b6e375a040c20702da020425b80b08103081c04f8049040e027c11a896f0102053c0518109897a032626480388147028c34c89748147130c3cc40818092043c03440238b6e286c00883290d9e051c052808080230ca4039831500de000403c802300f6004403b80051436084419c88610e2d01ce1a682e50dca05ea00dc0a30a160632004c3590c5e048a003c007029e0692003c0070006233c31d864b003201242db8317013e0fc40278073104e1eac25b81ff0211001e0008887000e242450880190aa200244b54007803201cc41387ab06a605540c78961000e01a42a48421026a21041d1837312b1001e1a9818f18de38dc00d815f030e032412a824b000d0556039882706a600643178001110e07d418f88cf0c8638dc17281550faa16dc2e282cb1ba5055603988270002221c0fa831f119e006c4ac835318de05544b08d450071061e1da84210e0103262e182bd0e1e09ea039c073019103b60fa80cb99a21922039c0731286032c0398003030e233a039c0ed12ce0ec403980ed12ce0ec4185864d01ea12dc4f040cb829e032a0c3c14f19ad032600088868073067c01c819b129618dc1a040398072253c0cd8699129500e62ea80ed1292061c2a4803913ee03b44a4819d013d00e60768949030e00e404f81af0192206a0d7c0ed12920fc41d881ed126e018c211419f800221ea0cdc019000221ec0cd86450a8e18bc110887510e20e7c1cd869505ca07d46b388fc8337230c00083a88177179c0d389310175041e0838e1682371f1408d864c8193032427c819d06a60da40cd81cf009503260f381af0b6a03241598256819306bc124835303ce01ec27f80c905e6067c0ae873d033506be0038854833f0da41e883dc819316fc0f38dd7019106760f382571c8e21542eb84028337079c000821080ab004c02a41918a26196a08bc1a70f6e045a092c407008901c633d8071020e04920c5c5490d19051e0d08765012e34040d9821d0705048e27f8d8e81031b3c04081910111025e0d085130ec90206288876480df06840d3803d823203f2018c0950062025c037806905760d2c12f40318ab2067c037812308d201a404a803106a600f2018c06900de00c4091808108220254063864d00de048c23483aa8063188c3138030801f0edc1c5800e824701a403780b78b72375a050c4ff012609e2037c06f012a02841bc806f00d2025405080970002051c2ac81cf1c6a03d400c85990992130c05b836511a2399409141758b3227fa050c147096e01bc03485b9012a02840ba86310222278418782d882eb156405080190b3211640a3810508be053c66786a8814301bc04a81cf028e12dc05041478dd601ba016c405005901be2ac8001033e01ba03ac14b076d01be03480950c9a12dc0378097016e0eac0888074816f09841a58729045e08c405b4143828e050c71a41358b7213fc1a98443026902de54b80b71619055e2dc840108960be2082c095039a041404a413b805e38ec12a802c821b04340074135880e0942047c5b91c7616ac124808e820b0d643f340ff856e0d6419a8104806300c40d640fb8b72022450c4095800202542cc80ed8ab2006204ace8302ea27fc03480ff026a1d840fa809501da03ea04ac351049e1ca404a813b016503ee4ff80fb107104d603488010e36002440740ff835e04d40ba819b033a01a42dc80fb061603fc1e488d302ae19246ea818b0e0906be03485b9080e11541c8419d86161f1418680f5091e0e8c25b89e11015066e0cd8813043603ec46e418b8482281209ac285072101be32486d30c7218ec037883a82030d3436287130c32197c019865c81f713ec07d406f83f21af2006c34d09ee354c30c861f0b7204042be82cb0cbe19740d8818b0b5204d40ee806f085200341c04029805205a20cdc2cf050103ee32687c501f60c2a0c9c4cb0739062600c84cb0ced06160fd864682ef0ce43bc41758da619220b1c2c10562288c05d415b848a181c330852b070105362408226817f0ec405f40278aa6009a0a0c55304a504ee2a9818482731aec1d2407586be01d209bc2910c9904c626480ca823712dc08d412986b23952091c35d097a122208bc64305ca1b3c19080e102520a8c147411387ea0afa087c32d18fd04160e68384820703a404d40f183b6277a076c0ff0615038e2ea818681b307241bf40cb81fe0622061c6db0d7102960e281d7014902f61a685b70a9222540818380816f02f46cc40b18c9a02be04f80488043008400c40a9826a01bc0cd80a0814b286c04440a388961124330408f880202ea044c5e50bc602ea042c2431bb6168a033c64d00ce1922041c1571051011e0fb8046810317542da8db10b561884018407387e20122037c1351a09017e046843080bb14440b1813680631c44018405781a60062022c5b10b561794722403183261972005c16b0362197a000c0010dae080c1ad80690b76277400585df00620bfc19e802f02260752018c0010dae01a400585df049a153c32085bb13ba0d6c1018633005e2804116828b012a0c4c074802c8017000436b80690b7627741ad820304c218cc005808f19ba01141998d1105fe0cf417084eb0226045c14d8081040203c41c38ccb006209d4037823f0272) (q (ReplayFast.packedGroup 6 0x33a40088005003a287c014401d800613fc1ac8d530c3216e4674801d0022030c002806d0053016c04480fb032100960df864a803b03fc0014011825e000e0d48011003a040400e8011000601b4012850b0a1a033c05480330bba05941464025800601b400e8011004a036433040258fda007600e805300060414010c1fb0c91004600e80110fba000c082801d03120612008c003020a00740fd864900920f74029400380220094010800303420cac0dd8112800700840d08003003a00fc00b802907320f1c04c81ea807f00740d0802100060f34014c019065217c403d8c710706034c63d83d7028a0cea010c0110eca190c002802105ce019a010c6cf0022009400e8073077a01bc014861f0c5203b40d08017079a1b3c14f84170c8603842dc8db5004200fc02180d5055605ea010c057066e0082014c7650342190c014811880df1b3c14f8011004a1d94321801d000a03b40708277036e019e04b802983661c2a012c011000a02ac04b40118c860074037807d015a047400880e0803b0074014806f005200742f38025078a020a014c067003a24c400280a70bbe02141a6873f0d5a14340144085820a029c2ef804900ce172405a813d010a3a0c45a40858092090c2d1860b010902d6741817c815303e40ad4067823e007600c864100ce041432e85df00920072033c0050eca085c68b8082803b064c3264005821e00740028e770e5e193200ec0a9003a02d402480350186041403340b5866a143c28881190706075c04482588153197c3b380ca810b00d432340678cca191a00ec01d021e133c033406b806a06f2033c10f003a0004033806b0df6027c0fa8d67016a1fd2033c0850c5e019c02484f1084e0312033c10f003a051c054879f00cd03162a4809f024a02d6317834d01a202f2054c081010a18bc054834d171205e426f80c50cc207c43c340a9828e021400e80a91d8a06f2054c14703ea0172042c3350b6e012401a8c7e80bb02a4000860b0c6a18e431d80b51166021441d401d846a0174277862f069a2e242b4801d01de10aa02ec0cb046a031c1f8814d046a39dc0ff81070c5e13bc11a85691712159c1d781231cee0cd40ff837100ba0dbc3cf8023008a0a942058119047a05141c140c7890218bc0948569018d039e09381b501ce052205fc4b7017e018a030c0610186045432584cb1105034605280d08073045c07a899a806f00dc07a899b10b227fc2cc8038822f030c01840f58002225c061812d11c503262ea897b0a923a4420886688187000c0c1864d0c7218dc01a800101861e7c44b40c38006193401a89f90306000c32686370c72030c06489748187000c32680f5030609f425b80c281eb03d40c186390006193401a80010c6e27e444b40f58006193401a89f9000619340c186370c72183c30582f5096e03d42af83a3091e27844ba40c38f6607d4061402982d2173c01441038c5e040a089c3770705034633085b701e6137432c40a9809202a4323402982d605a400980288133162c25a809916f203441c040f18b7210040ab85aa81db0ca403d40cb809200d432640c38006032a060c24f068d02ee27f85b905f210cc049802c80f71dac161807b05a102ce2df8d6e805302cc0148346805b01f4016407b800a01dc03d807906720b6c38b40838652289202dc2c103a100de0008896806b00dc19a80c3006e076c44a805b098601ac06180370182076c25b8035036626ec0a882310f66006201ac0c3006e076c1c184b7018601ac01b8083025e030401a82c70892116402482a704b6046416185f902ed020e03580c3006e0d5c2e384b880b701a4061806b006e0b1c0ed80490d9e069c02d85c901e20a9c0764037818601a425b826f02260004061806b00d20abc27a84b70092020c03b807d0e6e194437187cf0fa61dbc6b3803703ea1c843d98dc90cea1f22041c0c300d601a4321865f0a02043c15780490c92183431b877109ae02ec08b890f056a020a089c069018601ac15780490f0219241a280bb8176076423589b080d70abc000806a81db17f42fb87d280d702a4061804900d203b40668365034e19245958aff061618dc0fa848f03361ebc4ba832d0bce02ec11082ad00d503b60548049133a25dc42b841a816b01240ce40a9855e170c06184f7096e012406487af021e02d420e8e8311a2190c324865f0c1a18dc280850b12ea135449883f70151030e03180ed01ea0004024830b018503b625b8049033e03b408983ef15fe0e8c4f040ed8002067c03084b7009203b20cfc4c1099600e2076c0ed0f650676065841a833722244ff8852832f283c506418d853219720bec105107d05b61af820e80e3290c03841678bc2110206fc0df0efd051e1958c7e825b18ec071c31f03ea02bc324406182da051c0b3889f0c6e06342a4889f0baa038c3a1802f199604b43fd817d00c1063634488a282db059c44f86371ad622720b3c28502ce22740b6886d0c76380c451416d93f2051a0b3c2850d92059c741886c82cf051c2ef86a4828f01240a341558bbe00ba0a3c6490c72224a09ac3d90c36023a091c62f0989043e11186430f1601a2003c5930b2a001a067c50b0a1a03e2051c10f08d222b427b892508de1c3405185bd019d043e23481c703b219a43868298814711a4051406180c2059a058c6d1032d010623b8040806f) (ReplayFast.packedGroup 5 0x57c299813b0bbe1d4402981bf099e2752011c08d0b7200b41128be502e2035c11c40218c5e1d4200fc06906a6030412783530b760084144820506960ae403c801e80430d4c03b808b0122030400fc15f02ba0162003c00b018600c4003801d8cca0092003c0070016030c03485490b6e05cc203807f008a042c05787a6800f001c0b980070036030c018801f003a192c31d8219008223a200fc00b018600c40df401d8016030c00e40078016018c061806900361934150800719ae0d8c2cd88f6803b00c409b401b818601a40028710802706040bf80508023334c058400b8186004c00d800b002213e4034816d0256271c0188143019a2752008c4f900d21e7c09580528017002c06180690f3e006c0a780108017007400f80c300d2006c324879f0015007e00e8de10186192403485930f3e00da00ec0c300d21e7c085401b800a030c0348daf0035004e0618013012a1994002806902b2006c00080cd00320eec0f7401b8baa02cc18282c50319004e05180130266053c325401380d21e7c05180010036004c43c88c10e0a038a009c0130b260ee41b182731105006e000859b002500363f48048801302540104005801a001432186410012028c0848011837a001c0e98038801b001400480a30c6a1904324800b877e001c2cd898a801318d4325864300d2001430c8001019a025427c816d0d5200640ba8364800b018c6e7400380060204006800b0006002400280c30022152c2e1801b03ea159c02e84fb0056011a00dc5c3046a006a008c0030012170c005800d0022006c31780011082011c16981ff01d2126c075401b809201ac22d805c801b002c0018009002218bc002834d0cbe05e406f865c8017000c011800b0006286c004800d0022001412380bc8017000c00580af000200243cf85491082004e324863b0c6e1c1408a880f0262232a005c00303fe09dc0018a1b00260e343cf80110216197c001820d0022152400480010b86040c00580448027000c008862f0a92000431682ef01d2384400985c3008a1e7c085801b00171a2c001800500221004064879f1436002420c800b0a1a00f2005c00b048e02fc26780870c8e001c1dc8d3f1065006e32f80118022076c00185c30c4215ac00880fd0006004400e8643031e28ac27b85c30c5e006c1188375075a0dc40b1850d01cd007600186210331004600e81d700061884008801d1436001400f8d01014a198200fc0b901f500763108003003a066411982310705007600f8001000600442db86210c460cd41f8809d13ea054c072809a802300d46e7400380060d6400881c10fcd0046065800309fe0d646a986190b72))) (q (ReplayFast.packedGroup 4 0x2c002800101861c44004809501ed0026008800905aa0a4c0cb4011812a0c6c446400f8186027c0fa8001000e032400580630216334c008868900c1001e00280070196177c0798d0d00c9001e06589f90025000e06180690b7200546ec84ff001e001c1a9801b018601a4005800302aa01d40aa81670b7213fc1a98021004a11c417e8432800700540618069000e0d4c007800b0036007c001801707be0d4c2dc802509fe1414010801d05da1a441a480230269009627f808d0c7e0652011c4ff0b7202242d4805e803b16e427f85050a6604ec2f2801c80430bac28d401d8b7213fc282853301e2008c23880ba802f005406180690036001c00785b909fe002c282809f003e0d4c001814b076e048402a8027028200bc0118225059208e411b81cb027d0056003800f06a607a4061801f000213fc39e869f0421004e00580310039003e0108017002a001c0ae815f02c2030c005801b003e0d4c03480030052061c0098043001e00ac0168249004900b600b800f009a024c27f8cf5005a059c09c402d802a06e2015c069000617942ef8cf50075004e0b0806900520d4c009810c804b009471d4029812613fc2dc815d02be058403c8353009e028402584310c7e036c0448249011e0096314816e8043002c06180310036001c034802100f2) (q (ReplayFast.packedGroup 2 0x1400180950b32046a001c00500160024001800680170a5447040098312335a001c2f10005001e31d80070c9216540024007861201a42dc8e83061201a41b58309012a014c00685d50cba0f7405b83f70c42037422281ad133606ac33085110a1a26a466489aa800b032c00c818b0003032c001800f000e) (ReplayFast.packedGroup 0 0x2030c0388001000600140888094800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22367 : (runProg 6 (evenMask 217) (s22367,get4 s22367 0) p22367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h95 h100 h102 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22367 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4922,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z6740,Z897,Z897⟩,⟨(R u102 Z1900 102),(R Z7510 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z261,(R Z5357 u100 100),Z261,Z261⟩,⟨Z1123,Z6833,Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R Z461 u12 12),(R Z5525 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1337,Z6975,Z1337,Z1337⟩,Z2401,Z4094⟩,⟨⟨Z680,Z5769,Z680,Z680⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z7200 u116 116),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2658,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4996 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z6757,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1965 102),Z7612,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z316 7),Z5399,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z6854 u95 95) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,(R Z7810 u116 116),Z2183,Z2183⟩,Z3446⟩,⟨⟨(R Z514 u12 12),(R Z5593 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1393 u95 95),(R Z7029 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4220 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5807 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z7276 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z6783 u28 28),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7668,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z337 7),(R Z5444 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z6875,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u60 Z2248 60),(R Z7846 u116 116),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3644⟩,⟨⟨(R u76 Z587 76),(R Z5668 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1481,Z7100,Z1481,Z1481⟩,(R u57 Z2512 57),Z4294⟩,⟨⟨Z787,Z6206,Z787,Z787⟩,⟨Z1791,(R Z7355 u28 28),Z1791,Z1791⟩,(R u126 Z2813 126),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5295,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z6808 u28 28),Z1076,Z1076⟩,⟨Z2048,(R Z7741 u28 28),Z2048,Z2048⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z5475 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z6922 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2334,Z3914⟩,⟨⟨Z635,(R Z5690 u100 100),Z635,Z635⟩,⟨Z1547,Z7153,Z1547,Z1547⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4356⟩,⟨⟨(R u1 Z814 1),Z6719,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z7442 u116 116),Z1828,Z1828⟩,Z2863,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4954 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z6744,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,Z7547,Z1909,Z1909⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R Z270 u38 38),(R Z5373 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1127,(R (R Z6839 u28 28) u95 95),Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R Z7778 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z473,(R Z5529 u100 100),Z473,Z473⟩,⟨Z1341,(R Z6997 u28 28),Z1341,Z1341⟩,(R u127 Z2430 127),Z4102⟩,⟨⟨Z689,Z5776,Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z7228 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2663 u116 116),Z4460⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5024 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z6761,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1971 102),Z7617,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z5405,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z6859,Z1197,Z1197⟩,⟨Z2194,Z7819,Z2194,Z2194⟩,Z3489⟩,⟨⟨(R u76 Z522 76),Z5611,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1425 84),(R Z7051 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2485,Z4236⟩,⟨⟨(R u7 Z723 7),Z5823,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),Z7295,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2761,(R Z4503 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5250 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,Z6787,Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z7680 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),(R Z5448 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,Z6880,Z1232,Z1232⟩,(R u60 Z2256 60),Z3661⟩,⟨⟨(R u76 Z593 76),(R (R Z5674 u100 100) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1498 u125 125),Z7121,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2538 121),Z4304⟩,⟨⟨Z794,Z6602,Z794,Z794⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7360 u28 28) u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2825,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5318 u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1088,Z6813,Z1088,Z1088⟩,⟨(R u102 Z2070 102),(R Z7748 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),Z5482,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6934,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2345 u125 125),Z3955⟩,⟨⟨Z647,(R Z5698 u100 100),Z647,Z647⟩,⟨Z1565,(R Z7161 u116 116),Z1565,Z1565⟩,Z2605,(R Z4376 u100 100)⟩,⟨⟨(R u65 Z845 65),Z6724,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z7454 u95 95),Z1832,Z1832⟩,(R u127 Z2869 127),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4962,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z6748,Z915,Z915⟩,⟨(R u102 Z1951 102),(R Z7562 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z2945 57)⟩,⟨⟨Z290,Z5379,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z6843 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7797,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u76 Z479 76),(R Z5556 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7004 u95 95),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u127 Z2443 127),Z4112⟩,⟨⟨Z700,(R Z5791 u107 107),Z700,Z700⟩,⟨(R u65 Z1689 65),(R Z7252 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z6769 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1975 102),Z7624,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z327 71),Z5421,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),Z6864,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,Z7827,Z2207,Z2207⟩,Z3503⟩,⟨⟨(R u76 Z574 76),(R Z5622 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1432 76),Z7064,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2498,(R Z4266 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1755 102),Z7303,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R Z2770 u125 125),Z4558⟩⟩,⟨⟨⟨Z87,(R Z5255 u100 100),Z87,Z87⟩,⟨Z1060,(R Z6791 u116 116),Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z7705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z363 71),(R Z5464 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z6894,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2295,Z3754⟩,⟨⟨(R u76 Z597 76),(R Z5680 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1535 126),(R Z7130 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2547 121),Z4330⟩,⟨⟨Z798,Z6638,Z798,Z798⟩,⟨Z1820,Z7378,Z1820,Z1820⟩,(R Z2850 u63 63),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z6819 u28 28),Z1103,Z1103⟩,⟨(R Z2081 u100 100),(R (R Z7752 u28 28) u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),Z5491,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6942,Z1288,Z1288⟩,(R u126 (R u102 Z2382 102) 126),Z4062⟩,⟨⟨Z652,(R Z5754 u107 107),Z652,Z652⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7170 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2611,Z4394⟩,⟨⟨(R u65 Z856 65),Z6728,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z7469,Z1836,Z1836⟩,Z2888,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4992 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z6752,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1957 102),(R Z7596 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2949 121)⟩,⟨⟨Z294,(R Z5386 u107 107),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z6848 u95 95),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R Z7801 u116 116),Z2164,Z2164⟩,Z3428⟩,⟨⟨Z484,(R (R Z5589 u100 100) u107 107),Z484,Z484⟩,⟨(R Z1389 u95 95),Z7016,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2461,(R Z4205 u100 100)⟩,⟨⟨Z704,(R Z5799 u107 107),Z704,Z704⟩,⟨(R u65 Z1698 65),Z7268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u60 Z2680 60),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5212,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6775,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7646 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨(R u71 Z331 71),Z5433,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),Z6869,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,(R Z7832 u116 116),Z2243,Z2243⟩,Z3550⟩,⟨⟨(R u76 Z583 76),(R Z5664 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z7076,Z1461,Z1461⟩,(R Z2505 u128 128),Z4284⟩,⟨⟨Z774,Z6014,Z774,Z774⟩,⟨Z1767,Z7325,Z1767,Z1767⟩,(R u126 (R u102 Z2806 102) 126),Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5280 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,Z6801,Z1072,Z1072⟩,⟨Z2030,(R Z7725 u116 116),Z2030,Z2030⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z368 71),Z5468,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),Z6900,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3824⟩,⟨⟨Z620,(R Z5684 u100 100),Z620,Z620⟩,⟨(R u126 Z1542 126),Z7145,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2560,Z4340⟩,⟨⟨(R u76 Z802 76),Z6714,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1824,(R Z7409 u116 116),Z1824,Z1824⟩,(R u127 Z2856 127),Z4626⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5353 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,(R Z6829 u28 28),Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R Z7759 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨Z447,(R Z5509 u100 100),Z447,Z447⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6964,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2390 126),Z4084⟩,⟨⟨Z663,(R Z5758 u107 107),Z663,Z663⟩,⟨Z1646,(R Z7179 u95 95),Z1646,Z1646⟩,Z2620,Z4412⟩,⟨⟨Z882,Z6732,Z882,Z882⟩,⟨Z1888,(R Z7484 u116 116),Z1888,Z1888⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4925 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z6741,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1902 102),(R Z7520 u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z264,(R Z5358 u100 100),Z264,Z264⟩,⟨Z1124,Z6834,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z7769 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R Z462 u12 12),(R Z5526 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1338,(R Z6980 u116 116),Z1338,Z1338⟩,Z2402,Z4096⟩,⟨⟨Z681,Z5770,Z681,Z681⟩,⟨(R (R Z1657 u95 95) u128 128),Z7208,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R Z2660 u116 116),Z4442⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4997 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z6758,Z958,Z958⟩,⟨(R u102 Z1966 102),Z7613,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),Z5400,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z6856,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,(R Z7813 u116 116),Z2185,Z2185⟩,Z3470⟩,⟨⟨(R Z515 u12 12),(R Z5595 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1421,(R Z7032 u116 116),Z1421,Z1421⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4226⟩,⟨⟨(R u7 Z719 7),(R Z5808 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z7285 u116 116),Z1712,Z1712⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5223 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z6784 u95 95),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z7669,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z5445 u100 100) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),(R Z6876 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u60 Z2250 60),(R Z7851 u116 116),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3645⟩,⟨⟨(R u76 Z588 76),(R Z5669 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z7105 u116 116),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u57 Z2518 57),Z4296⟩,⟨⟨Z788,Z6266,Z788,Z788⟩,⟨Z1803,(R Z7357 u28 28),Z1803,Z1803⟩,(R u126 (R u102 Z2815 102) 126),(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5313,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6810,Z1077,Z1077⟩,⟨(R u102 Z2058 102),(R Z7743 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u1 Z398 1),(R Z5476 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z6925,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2336,(R Z3938 u107 107)⟩,⟨⟨Z638,(R Z5693 u100 100),Z638,Z638⟩,⟨Z1554,Z7154,Z1554,Z1554⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4358⟩,⟨⟨(R u1 Z823 1),Z6720,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z7446 u28 28),Z1829,Z1829⟩,(R u127 Z2865 127),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4956,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z6745,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1911,Z7548,Z1911,Z1911⟩,(R u57 Z2939 57)⟩,⟨⟨Z287,Z5375,Z287,Z287⟩,⟨Z1128,(R Z6840 u28 28),Z1128,Z1128⟩,⟨(R Z2131 u107 107),(R (R Z7780 u95 95) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3412⟩,⟨⟨Z476,(R Z5542 u107 107),Z476,Z476⟩,⟨Z1355,(R Z6998 u28 28),Z1355,Z1355⟩,(R u127 Z2435 127),Z4104⟩,⟨⟨Z692,Z5780,Z692,Z692⟩,⟨(R u1 Z1666 1),Z7231,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2664 u116 116),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5026 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z6762 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1972 102),Z7618,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),Z5409,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R Z6861 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,(R Z7821 u116 116),Z2196,Z2196⟩,Z3498⟩,⟨⟨(R u76 Z525 76),(R Z5618 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),Z7056,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2489,Z4254⟩,⟨⟨(R u7 Z725 7),Z5838,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1743 102),(R Z7297 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2766 u125 125),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5251 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,Z6788,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z7683 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z343 7),(R Z5449 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z6881 u116 116),Z1235,Z1235⟩,(R u60 Z2259 60),Z3663⟩,⟨⟨(R u76 Z594 76),(R (R Z5675 u100 100) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z7122,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u121 Z2541 121),Z4316⟩,⟨⟨(R u76 Z795 76),Z6614,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7367 u95 95),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2828,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5319,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6814,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z2071 102),(R Z7749 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3323⟩,⟨⟨(R u65 Z422 65),Z5488,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z6936 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2346 u125 125),Z3963⟩,⟨⟨Z649,(R Z5699 u100 100),Z649,Z649⟩,⟨Z1574,Z7163,Z1574,Z1574⟩,(R Z2607 u116 116),Z4384⟩,⟨⟨(R u65 Z847 65),Z6725,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z7459 u95 95) u116 116),Z1833,Z1833⟩,Z2874,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4963,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z6749,Z917,Z917⟩,⟨(R u102 Z1952 102),Z7571,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u102 Z291 102),(R Z5383 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1145 7),(R Z6844 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7798,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨(R u76 Z480 76),Z5572,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z7007 u95 95) u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2449 u107 107),Z4192⟩,⟨⟨Z701,(R Z5793 u107 107),Z701,Z701⟩,⟨(R u65 Z1692 65),(R (R Z7255 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u60 Z2671 60),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z6772,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1976 102),(R Z7625 u116 116),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z328 71),(R Z5422 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),Z6865,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2208,(R Z7828 u116 116),Z2208,Z2208⟩,Z3505⟩,⟨⟨(R u76 Z575 76),Z5638,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7067,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2501 u128 128),(R Z4268 u100 100)⟩,⟨⟨(R u71 Z749 71),Z5962,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1756 102),(R Z7310 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2771 u125 125),Z4560⟩⟩,⟨⟨⟨Z88,(R Z5268 u107 107),Z88,Z88⟩,⟨Z1064,Z6792,Z1064,Z1064⟩,⟨(R u71 Z2021 71),(R Z7710 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z364 71),Z5465,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),Z6895,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2310,Z3756⟩,⟨⟨(R u76 Z598 76),(R Z5681 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1536 126),(R (R Z7135 u28 28) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2550 121),Z4332⟩,⟨⟨Z799,(R Z6646 u116 116),Z799,Z799⟩,⟨Z1821,Z7379,Z1821,Z1821⟩,Z2852,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5323,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z6822,Z1104,Z1104⟩,⟨Z2083,(R Z7753 u28 28),Z2083,Z2083⟩,Z3352⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6944 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2384 126),Z4064⟩,⟨⟨Z653,(R Z5755 u107 107),Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7172 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2612 u116 116),Z4400⟩,⟨⟨Z859,(R Z6729 u116 116),Z859,Z859⟩,⟨Z1837,Z7470,Z1837,Z1837⟩,Z2897,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4993 u100 100) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z6753,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1961 102),Z7605,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z305 7),(R Z5387 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z6849 u95 95),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z7802,Z2166,Z2166⟩,Z3430⟩,⟨⟨Z485,(R Z5590 u100 100),Z485,Z485⟩,⟨(R Z1390 u95 95),Z7017,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2463,(R Z4206 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5802 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z7270 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u60 Z2683 60),(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5213 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6777 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z7650 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u60 (R u57 Z3022 57) 60)⟩,⟨⟨(R u71 Z333 71),(R Z5434 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1221 84),Z6870,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2244,(R Z7835 u116 116),Z2244,Z2244⟩,Z3611⟩,⟨⟨(R u76 Z584 76),(R Z5665 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7078,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2506 u128 128),Z4286⟩,⟨⟨(R Z780 u12 12),(R Z6022 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1768,(R Z7333 u28 28),Z1768,Z1768⟩,(R u126 Z2807 126),Z4572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5281 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,Z6802,Z1073,Z1073⟩,⟨Z2035,(R Z7728 u116 116),Z2035,Z2035⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z369 71),Z5469,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),Z6910,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3854⟩,⟨⟨Z621,(R Z5687 u100 100),Z621,Z621⟩,⟨(R u126 Z1544 126),Z7148,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2563,Z4342⟩,⟨⟨(R u76 Z803 76),Z6715,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1825,Z7416,Z1825,Z1825⟩,(R u127 Z2859 127),Z4628⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5354 u100 100) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z6830 u95 95),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372⟩,⟨⟨Z457,(R Z5522 u100 100),Z457,Z457⟩,⟨Z1322,Z6966,Z1322,Z1322⟩,(R u126 (R u102 Z2391 102) 126),(R Z4086 u107 107)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5762,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z7181,Z1649,Z1649⟩,Z2623,(R Z4422 u100 100)⟩,⟨⟨(R Z887 u20 20),Z6733,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1893 u38 38),(R Z7491 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2908,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4940 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z6742,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1903 102),(R Z7525 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2928 u128 128)⟩,⟨⟨Z268,(R Z5359 u100 100),Z268,Z268⟩,⟨Z1125,Z6835,Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z7776 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u76 Z469 76),(R Z5527 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1339,(R Z6990 u116 116),Z1339,Z1339⟩,Z2423,Z4098⟩,⟨⟨Z684,Z5771,Z684,Z684⟩,⟨(R Z1658 u128 128),Z7220,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R Z2661 u116 116),Z4448⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4998 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z6759,Z969,Z969⟩,⟨(R u102 Z1968 102),Z7614,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),Z5403,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z6857,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z7815 u116 116),Z2187,Z2187⟩,Z3471⟩,⟨⟨(R Z518 u12 12),(R Z5608 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1422 84),(R Z7034 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4232⟩,⟨⟨(R u7 Z720 7),(R Z5811 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z7288 u116 116),Z1726,Z1726⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4501 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5248 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z6785,Z1041,Z1041⟩,⟨(R u71 Z2007 71),(R Z7671 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z339 7),(R Z5446 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z6878,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2253,Z3647⟩,⟨⟨(R u76 Z590 76),(R (R Z5672 u100 100) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7107,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u57 Z2522 57),Z4298⟩,⟨⟨(R u76 Z790 76),(R Z6542 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7358 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 Z2816 126),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5315 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1079,Z6811,Z1079,Z1079⟩,⟨(R u102 Z2059 102),(R Z7744 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R Z5477 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z6926,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2342 u125 125),(R Z3939 u107 107)⟩,⟨⟨Z641,(R Z5694 u100 100),Z641,Z641⟩,⟨Z1558,Z7155,Z1558,Z1558⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4360⟩,⟨⟨(R u65 Z840 65),(R Z6721 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R Z7449 u28 28),Z1830,Z1830⟩,(R u127 Z2866 127),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4960,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z6746 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1914,(R Z7550 u116 116),Z1914,Z1914⟩,(R u57 Z2940 57)⟩,⟨⟨(R u102 Z288 102),Z5376,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1135 7),(R Z6841 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R (R Z7789 u95 95) u116 116),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u76 Z477 76),Z5544,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z6999 u28 28) u116 116),Z1358,Z1358⟩,(R u127 Z2437 127),Z4108⟩,⟨⟨Z693,(R Z5789 u107 107),Z693,Z693⟩,⟨(R u1 Z1669 1),Z7241,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2665,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5036,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),Z6763,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1973 102),(R Z7621 u116 116),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z325 71),Z5412,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),Z6862,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,Z7823,Z2198,Z2198⟩,Z3500⟩,⟨⟨(R Z545 u107 107),(R Z5619 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7061,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2491,Z4260⟩,⟨⟨(R u71 Z733 71),Z5840,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1744 102),Z7300,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2767 u125 125),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5253 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z6789,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R (R Z7695 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z361 71),(R Z5450 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z6883 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u76 Z2281 76),Z3666⟩,⟨⟨(R u76 Z595 76),(R (R Z5676 u100 100) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1530 126),(R Z7126 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2542 121),(R Z4322 u100 100)⟩,⟨⟨(R u76 Z796 76),(R Z6622 u116 116),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1817 u107 107),Z7370,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2829,(R Z4604 u107 107)⟩⟩,⟨⟨⟨Z194,Z5320,Z194,Z194⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6816 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z2072 102),(R Z7750 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3325⟩,⟨⟨(R u65 Z424 65),Z5489,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6939,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2377 126),Z4056⟩,⟨⟨Z650,(R Z5702 u100 100),Z650,Z650⟩,⟨Z1614,(R Z7165 u116 116),Z1614,Z1614⟩,(R Z2608 u116 116),(R Z4386 u107 107)⟩,⟨⟨(R u65 Z849 65),Z6726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z7461,Z1834,Z1834⟩,Z2878,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4967 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z6750,Z928,Z928⟩,⟨(R u102 Z1954 102),(R Z7590 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u102 Z292 102),(R Z5384 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1146 7),(R Z6845 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7799,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u76 Z481 76),Z5578,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z7009,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2454,Z4196⟩,⟨⟨Z702,(R Z5796 u107 107),Z702,Z702⟩,⟨(R u65 Z1694 65),(R Z7262 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u60 Z2674 60),(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5196 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z6773,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R Z7628 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨(R u71 Z329 71),Z5425,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z6866,Z1217,Z1217⟩,⟨(R Z2210 u171 171),Z7829,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3519⟩,⟨⟨(R u76 Z578 76),Z5640,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7070,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2503 u128 128),Z4276⟩,⟨⟨(R Z754 u95 95),Z5998,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1757 102),Z7313,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 Z2800 126),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5277 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z6796 u28 28),Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z7714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z366 71),Z5466,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z6897,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3757⟩,⟨⟨Z599,(R Z5682 u100 100),Z599,Z599⟩,⟨(R u126 Z1539 126),(R Z7138 u95 95),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z2551 121),(R Z4334 u107 107)⟩,⟨⟨Z800,(R Z6694 u116 116),Z800,Z800⟩,⟨Z1822,(R Z7381 u116 116),Z1822,Z1822⟩,(R u127 Z2853 127),Z4622⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5324,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z6824,Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z7754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨Z440,Z5496,Z440,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6954,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2386 126),(R Z4076 u100 100)⟩,⟨⟨Z654,(R Z5756 u107 107),Z654,Z654⟩,⟨Z1643,Z7176,Z1643,Z1643⟩,Z2613,Z4402⟩,⟨⟨Z864,Z6730,Z864,Z864⟩,⟨Z1838,(R Z7472 u116 116),Z1838,Z1838⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4994 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z6754 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1962 102),Z7607,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z306 7),Z5397,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z6851 u95 95),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z7806 u116 116),Z2177,Z2177⟩,Z3441⟩,⟨⟨Z486,(R Z5591 u100 100),Z486,Z486⟩,⟨Z1391,Z7018,Z1391,Z1391⟩,Z2472,(R Z4208 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5803 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z7273,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2719,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5215,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6780,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z7660,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),Z5437,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,(R Z6872 u116 116),Z1223,Z1223⟩,⟨(R u60 Z2245 60),(R Z7838 u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3613⟩,⟨⟨(R u76 Z585 76),(R Z5666 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7080 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2507,Z4288⟩,⟨⟨Z782,Z6074,Z782,Z782⟩,⟨Z1770,Z7336,Z1770,Z1770⟩,(R u126 Z2809 126),Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5282 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,(R Z6804 u116 116),Z1074,Z1074⟩,⟨Z2036,(R (R Z7734 u28 28) u95 95),Z2036,Z2036⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z370 71),Z5470,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z6915 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2323,Z3866⟩,⟨⟨Z628,(R Z5688 u100 100),Z628,Z628⟩,⟨(R u126 Z1545 126),(R Z7150 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2576,Z4344⟩,⟨⟨Z804,Z6716,Z804,Z804⟩,⟨Z1826,(R Z7421 u116 116),Z1826,Z1826⟩,(R u127 Z2860 127),Z4632⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5355 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z6831,Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z7763 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3373⟩,⟨⟨Z458,(R (R Z5523 u100 100) u107 107),Z458,Z458⟩,⟨Z1326,(R Z6969 u116 116),Z1326,Z1326⟩,(R u126 Z2393 126),(R Z4088 u107 107)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5765,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u95 95) u128 128),Z7185,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2632,(R Z4424 u100 100)⟩,⟨⟨(R u84 Z892 84),Z6735,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u38 38),Z7494,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2914,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4952,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z6743,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1905 102),(R (R Z7529 u28 28) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R Z269 u38 38),(R Z5360 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1126,(R Z6837 u116 116),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z7777 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R u76 Z470 76),(R Z5528 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1340,(R Z6994 u28 28),Z1340,Z1340⟩,(R Z2426 u63 63),Z4100⟩,⟨⟨Z686,Z5774,Z686,Z686⟩,⟨Z1659,(R Z7225 u116 116),Z1659,Z1659⟩,(R Z2662 u116 116),Z4450⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4999 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z6760,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1969 102),(R Z7616 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),Z5404,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z6858,Z1182,Z1182⟩,⟨Z2188,(R Z7817 u116 116),Z2188,Z2188⟩,Z3472⟩,⟨⟨(R u76 Z520 76),Z5610,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1423 76),Z7046,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2482,Z4234⟩,⟨⟨(R u7 Z722 7),Z5820,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z7290 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2758,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5249 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z6786,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z7672,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),(R Z5447 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,(R Z6879 u116 116),Z1228,Z1228⟩,(R u60 Z2254 60),Z3649⟩,⟨⟨(R u76 Z591 76),(R (R Z5673 u100 100) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z7116 u116 116),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u121 Z2535 121),Z4300⟩,⟨⟨(R u76 Z791 76),(R (R Z6562 u28 28) u116 116),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1814 u100 100),(R Z7359 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5317,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1082,Z6812,Z1082,Z1082⟩,⟨Z2064,(R (R Z7746 u28 28) u116 116),Z2064,Z2064⟩,Z3319⟩,⟨⟨(R u65 Z418 65),(R Z5478 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6928,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2344 u125 125),Z3947⟩,⟨⟨Z646,(R Z5695 u100 100),Z646,Z646⟩,⟨Z1564,(R Z7156 u116 116),Z1564,Z1564⟩,Z2596,(R Z4374 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6723,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z7450 u28 28),Z1831,Z1831⟩,(R u127 Z2868 127),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4961,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z6747,Z908,Z908⟩,⟨Z1923,(R Z7559 u116 116),Z1923,Z1923⟩,(R u57 Z2941 57)⟩,⟨⟨(R u102 Z289 102),Z5377,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1137 7),(R Z6842 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R (R Z7792 u95 95) u116 116),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u76 Z478 76),(R Z5554 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1361,(R Z7002 u95 95),Z1361,Z1361⟩,(R u127 Z2441 127),Z4110⟩,⟨⟨Z699,(R Z5790 u107 107),Z699,Z699⟩,⟨(R u1 Z1672 1),(R Z7250 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u60 Z2668 60),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z6764,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1974 102),Z7622,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5419 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,Z6863,Z1212,Z1212⟩,⟨Z2206,(R Z7825 u116 116),Z2206,Z2206⟩,Z3501⟩,⟨⟨(R u76 Z573 76),(R Z5620 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1431 84),Z7062,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2495,Z4264⟩,⟨⟨(R u71 Z740 71),Z5854,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z7301,Z1746,Z1746⟩,(R Z2769 u125 125),(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5254 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,Z6790,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z7698 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z362 71),(R Z5451 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z6889,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3668⟩,⟨⟨(R u76 Z596 76),(R (R Z5677 u100 100) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1533 126),Z7127,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2544 121),(R Z4324 u100 100)⟩,⟨⟨(R u76 Z797 76),Z6634,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1819,Z7377,Z1819,Z1819⟩,Z2848,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5321,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6817,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2076,(R Z7751 u28 28),Z2076,Z2076⟩,Z3326⟩,⟨⟨(R u65 Z428 65),Z5490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,Z6940,Z1282,Z1282⟩,(R u126 Z2380 126),Z4060⟩,⟨⟨Z651,(R Z5753 u107 107),Z651,Z651⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7168 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2610 u116 116),(R Z4388 u107 107)⟩,⟨⟨(R u65 Z854 65),Z6727,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,(R Z7466 u116 116),Z1835,Z1835⟩,Z2885,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4979 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z6751,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1955 102),(R (R Z7595 u28 28) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u102 Z293 102),(R Z5385 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7800,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R u76 Z482 76),(R Z5588 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1388 u95 95),(R Z7014 u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2459,Z4200⟩,⟨⟨Z703,(R Z5798 u107 107),Z703,Z703⟩,⟨(R u65 Z1695 65),Z7265,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u60 Z2677 60),(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5210 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6774,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7641 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨(R u71 Z330 71),Z5428,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),(R Z6867 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,(R Z7830 u116 116),Z2242,Z2242⟩,Z3521⟩,⟨⟨(R u76 Z582 76),(R (R Z5663 u100 100) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1447,Z7075,Z1447,Z1447⟩,(R Z2504 u128 128),(R Z4280 u107 107)⟩,⟨⟨Z758,Z6002,Z758,Z758⟩,⟨(R Z1762 u100 100),(R Z7322 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2803 126),Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5278 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z6799,Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z7716 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z367 71),Z5467,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R Z6899 u116 116),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3823⟩,⟨⟨Z609,(R Z5683 u100 100),Z609,Z609⟩,⟨(R u126 Z1541 126),(R (R Z7143 u95 95) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2556,(R Z4336 u107 107)⟩,⟨⟨(R u76 Z801 76),Z6713,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1823,(R Z7393 u116 116),Z1823,Z1823⟩,Z2855,Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5328 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,Z6825,Z1107,Z1107⟩,⟨(R u57 Z2089 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨Z446,Z5500,Z446,Z446⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6957 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u126 (R u102 Z2388 102) 126),Z4082⟩,⟨⟨Z657,(R Z5757 u107 107),Z657,Z657⟩,⟨Z1644,(R Z7178 u28 28),Z1644,Z1644⟩,Z2619,Z4404⟩,⟨⟨Z873,Z6731,Z873,Z873⟩,⟨Z1871,(R Z7481 u116 116),Z1871,Z1871⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4995 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z6756,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1963 102),(R Z7610 u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z314 7),Z5398,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z6852 u95 95),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z7808,Z2180,Z2180⟩,Z3445⟩,⟨⟨Z491,(R Z5592 u100 100),Z491,Z491⟩,⟨(R Z1392 u95 95),(R Z7020 u116 116),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4216⟩,⟨⟨(R u7 Z714 7),(R Z5804 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z7274,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2735,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6782,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z7665 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z336 7),Z5439,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z6874,Z1224,Z1224⟩,⟨Z2247,(R Z7844 u116 116),Z2247,Z2247⟩,Z3632⟩,⟨⟨(R u76 Z586 76),(R Z5667 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7081,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2509 57),Z4292⟩,⟨⟨(R u76 Z785 76),Z6202,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1773,(R Z7343 u28 28),Z1773,Z1773⟩,(R u126 (R u102 Z2812 102) 126),Z4580⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5294,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z6807,Z1075,Z1075⟩,⟨Z2047,(R (R (R Z7739 u28 28) u95 95) u116 116),Z2047,Z2047⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5474 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z6920,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2325,Z3868⟩,⟨⟨Z631,(R Z5689 u100 100),Z631,Z631⟩,⟨(R u126 Z1546 126),Z7152,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4352⟩,⟨⟨Z808,Z6718,Z808,Z808⟩,⟨Z1827,(R Z7424 u28 28),Z1827,Z1827⟩,(R u127 Z2862 127),Z4636⟩⟩,⟨⟨⟨Z247,(R Z5356 u100 100),Z247,Z247⟩,⟨Z1119,Z6832,Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3375⟩,⟨⟨Z459,(R Z5524 u100 100),Z459,Z459⟩,⟨Z1336,(R Z6972 u28 28),Z1336,Z1336⟩,(R u126 (R u102 Z2394 102) 126),Z4092⟩,⟨⟨Z679,Z5768,Z679,Z679⟩,⟨(R (R Z1655 u95 95) u128 128),Z7195,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R Z2635 u179 179),(R Z4434 u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z6738 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1898 102),(R Z7502 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2920,Z4712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22367 ok22367)
