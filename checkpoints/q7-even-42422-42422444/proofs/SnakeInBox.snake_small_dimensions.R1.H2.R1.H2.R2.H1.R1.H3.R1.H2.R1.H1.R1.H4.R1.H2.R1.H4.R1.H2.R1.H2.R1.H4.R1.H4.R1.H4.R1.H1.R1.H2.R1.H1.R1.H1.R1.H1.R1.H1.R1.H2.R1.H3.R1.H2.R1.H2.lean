import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s21392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895981168451274506268) (lf 90117) (lf 90117)) (node (lf 783718705347707014) (lf 7231799293808627335180) (lf 783718705347707014) (lf 783718705347707014)) (lf 7449731147) (lf 3391803)) (node (node (lf 1269899) (lf 8855355982071061905448) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1044953870872805398) (lf 3154468903) (lf 3154468903)) (lf 136354476007638) (lf 3441021)) (node (node (lf 10403111059) (lf 1116991671688282164) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 130857453862974) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1974507) (lf 100064618659894)) (node (node (lf 10805829783) (lf 7674476113383164837896) (lf 10805829783) (lf 10805829783)) (lf 1017924579749298371) (lf 210014640652350) (lf 123157516910646))) (node (node (node (lf 1335431) (lf 9150395794262824747036) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 1044949472155140108) (lf 92919941079177) (lf 92919941079177)) (lf 6510223437) (lf 3195211)) (node (node (lf 647185) (lf 819749696892747820) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 1044926384021225508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1585320401457315920) (lf 12214255623)) (node (node (lf 10256632915856606773254) (lf 963870382661222454) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1044949476315889738) (lf 34638576050203) (lf 34638576050203)) (lf 131407344681134) (lf 102265050841116)) (node (node (lf 123708011454609) (lf 1044926382142177288) (lf 123708011454609) (lf 123708011454609)) (lf 5436399685) (lf 3162383) (lf 117660629778496))) (node (node (node (lf 9463472261) (lf 9150449837458353291292) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 6125057705276382412822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14497120404) (lf 3391845)) (node (node (lf 1433759) (lf 94564845912108) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 7674737338654227218470) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7181492323) (lf 835595)) (node (node (lf 10671595675) (lf 1116994970223165498) (lf 10671595675) (lf 10671595675)) (lf 4094074925) (lf 811091) (lf 123156577386536)) (node (node (lf 15235080355) (lf 1044942874816839688) (lf 15235080355) (lf 15235080355)) (lf 113813212455107) (lf 3293467) (lf 14362132566))) (node (node (node (lf 1368199) (lf 7895981175048344272936) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 972859988790198294) (lf 26941055082509) (lf 26941055082509)) (lf 122609976533143) (lf 3408241)) (node (node (lf 11879456909) (lf 9150449850652492824628) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 1071984266475061296) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16108036264) (lf 918828887084204043)) (node (node (lf 87971467575444) (lf 1117004865827815500) (lf 87971467575444) (lf 87971467575444)) (lf 4362477601) (lf 974903) (lf 136350985551916)) (node (node (lf 99517145063557) (lf 6051198665889813790732) (lf 99517145063557) (lf 99517145063557)) (lf 1495237412451287052) (lf 3195179) (lf 136355146301546)))) (node (node (node (node (lf 155659) (lf 8855211860285916020764) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7305604284502109274124) (lf 1384489) (lf 1384489)) (lf 14027448523) (lf 3309887)) (node (node (lf 42334217805837) (lf 92365822656552) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1044949473094664218) (lf 7449468967) (lf 7449468967)) (lf 1654938) (lf 3359103)) (node (node (lf 1220629) (lf 837769593094619190) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 1044946177378304068) (lf 8120623157) (lf 8120623157)) (lf 1974445) (lf 123152013983755)) (node (node (lf 14966579351) (lf 7305586267904576503816) (lf 14966579351) (lf 14966579351)) (lf 13758931139) (lf 3227907) (lf 131953610063926))) (node (node (node (lf 1597579) (lf 9150404801462079504412) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 693635710636474388) (lf 97318121808009) (lf 97318121808009)) (lf 123709085556881) (lf 3391821)) (node (node (lf 81605370723245044590002182) (lf 837764095402262572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318524526761) (lf 1071984265669754916) (lf 97318524526761) (lf 97318524526761)) (lf 123710025179297) (lf 12886007872)) (node (node (lf 118209782145171) (lf 8634085132875273601078) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584825526706189451290) (lf 1071984269159415896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 202317723713584) (lf 10469802012)) (node (node (lf 1008911880453079184) (lf 7969786148149640167432) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436399625) (lf 3293455) (lf 128655746220096))) (node (node (node (lf 10000375941) (lf 8265105201110486532124) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 1044925283570057238) (lf 102816082649251) (lf 102816082649251)) (lf 48934106488855) (lf 3539301)) (node (node (lf 1187857) (lf 1116987273641771052) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 8191327237512327004198) (lf 3959873587) (lf 3959873587)) (lf 55531981545509) (lf 16644104312)) (node (node (lf 12550627475) (lf 8855355995265201438784) (lf 12550627475) (lf 12550627475)) (lf 4362592311) (lf 1859763) (lf 131952670539816)) (node (node (lf 1351717) (lf 1044943974328483848) (lf 1351717) (lf 1351717)) (lf 15772262603) (lf 3522845) (lf 15033204832))) (node (node (node (lf 92918464454789) (lf 6862999535715749363752) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292645) (lf 7305793441184017317910) (lf 97318390292645) (lf 97318390292645)) (lf 1108007568621101206) (lf 3252619)) (node (node (lf 11879587985) (lf 9150503893848021368884) (lf 11879587985) (lf 11879587985)) (node (lf 99517749035156) (lf 936857579513495614) (lf 99517749035156) (lf 99517749035156)) (lf 1925227) (lf 1080958476085461003)) (node (node (lf 1302559) (lf 9150639026026098540640) (lf 1302559) (lf 1302559)) (lf 1581216) (lf 16712130743) (lf 112162266251316)) (node (node (lf 810740302977712260) (lf 666609714825691148) (lf 810740302977712260) (lf 810740302977712260)) (lf 13758980293) (lf 3522861) (lf 6715371533333206204444)))) (node (node (node (node (lf 548899) (lf 7084360458003596869660) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 1044925282898968588) (lf 3288670247) (lf 3288670247)) (lf 13893198023) (lf 3211591)) (node (node (lf 112711552966797) (lf 7084360466799689891884) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 7969786161343779700768) (lf 16040468655) (lf 16040468655)) (lf 15101321423) (lf 3473791)) (node (node (lf 10537312403) (lf 8265006136212335362102) (lf 10537312403) (lf 10537312403)) (node (lf 4362510377) (lf 1071984267817238596) (lf 4362510377) (lf 4362510377)) (lf 62129856929895) (lf 131948912345099)) (node (node (lf 10625612834976808796176) (lf 7305649318299359805448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 6912925767) (lf 3482023) (lf 117660227125306))) (node (node (node (lf 7158066364012550996100) (lf 9150422815860589019164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 1044926382947483668) (lf 792726454291169416) (lf 792726454291169416)) (lf 1008921229322190992) (lf 3359063)) (node (node (lf 1433745) (lf 9150422824656682041388) (lf 1433745) (lf 1433745)) (node (lf 106114751766697) (lf 891803990382592038) (lf 106114751766697) (lf 106114751766697)) (lf 123709958062240) (lf 14362402902)) (node (node (lf 963870385950048390) (lf 1080963973644075062) (lf 963870385950048390) (lf 963870385950048390)) (lf 102816283967642) (lf 132507192074417) (lf 136349911810076)) (node (node (lf 2885984291) (lf 936823494652968968) (lf 2885984291) (lf 2885984291)) (lf 5973254153) (lf 3162391) (lf 123158993305676))) (node (node (node (lf 13221666949) (lf 1053928081826021404) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 7453232285785140805654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 103367511432038389123694614) (lf 3457383)) (node (node (lf 2214731785) (lf 8264979113515059462196) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 1044949474168406058) (lf 12148170899) (lf 12148170899)) (lf 1603345245796859940) (lf 918820090991050759)) (node (node (lf 18143888236557) (lf 1008911876493148224) (lf 18143888236557) (lf 18143888236557)) (lf 96111964126363120197550110) (lf 958517) (lf 102266124582956)) (node (node (lf 55528894308389) (lf 8191291192222633558024) (lf 55528894308389) (lf 55528894308389)) (lf 8634004080183119200394) (lf 3293473) (lf 136354475212896))) (node (node (node (lf 92368171745412) (lf 8855247895680004816936) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879686285) (lf 7674737329858134196246) (lf 11879686285) (lf 11879686285)) (lf 6510288983) (lf 3449251)) (node (node (lf 1204243) (lf 1008905279289163828) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 1071965570347876414) (lf 4228309015) (lf 4228309015)) (lf 1630363545428901930) (lf 98962757812231)) (node (node (lf 6375612447) (lf 1117021358502264932) (lf 6375612447) (lf 6375612447)) (lf 5033730115) (lf 1693419988264583256) (lf 12080431156)) (node (node (lf 56628540153895) (lf 7674512144379207122956) (lf 56628540153895) (lf 56628540153895)) (lf 936861435992506508) (lf 3260721) (lf 8633832917002489233436)))) (node (node (node (node (lf 1204357) (lf 810733701544968220) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 127552744570892) (lf 26940786647049) (lf 26940786647049)) (lf 16040714439) (lf 3342663)) (node (node (lf 7527046286980976582794) (lf 810742497637990444) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 7674737335355692335136) (lf 1450033) (lf 1450033)) (lf 1008928926440472734) (lf 11275395112)) (node (node (lf 12147990677) (lf 9150449851752004452406) (lf 12147990677) (lf 12147990677)) (node (lf 1405158271735988264) (lf 8191327255104513048646) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 131957436268750) (lf 92369446043676)) (node (node (lf 123708011454623) (lf 7231871349203642138632) (lf 123708011454623) (lf 123708011454623)) (lf 113263053914246) (lf 3260681) (lf 128655343566906))) (node (node (node (lf 2483101701) (lf 864776897073512476) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915941000) (lf 8191246162823429537812) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14564237461) (lf 3440993)) (node (node (lf 1695883) (lf 8855301941074556616748) (lf 1695883) (lf 1695883)) (node (lf 132504104607913) (lf 127554489401382) (lf 132504104607913) (lf 132504104607913)) (lf 1859683) (lf 15033524320)) (node (node (lf 85231410240267290920763402) (lf 8633941019886220738618) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094124061) (lf 16174948529) (lf 102265856147496)) (node (node (lf 12013838499) (lf 7305793433487435923464) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 3293463) (lf 131955086458956))) (node (node (node (lf 319495) (lf 6641602578033813061672) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 6494019608349008805910) (lf 26941055131661) (lf 26941055131661)) (lf 135804250415303) (lf 3457387)) (node (node (lf 5436088337) (lf 7527136372163099492404) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 127555160490032) (lf 12550824083) (lf 12550824083)) (lf 13208400238163494748198) (lf 963862688294420520)) (node (node (lf 10478020865789331144716) (lf 1116998268758048832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362592289) (lf 8121147479) (lf 11543543852)) (node (node (lf 99517145063587) (lf 1071984263790706696) (lf 99517145063587) (lf 99517145063587)) (lf 42336231399437) (lf 3260711) (lf 16643981412))) (node (node (node (lf 221195) (lf 7084387486198430908456) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 7674755344256643710998) (lf 3288719403) (lf 3288719403)) (lf 15101272279) (lf 3219847)) (node (node (lf 3422740499) (lf 98962892423220) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 1071971067906097214) (lf 135801968320663) (lf 135801968320663)) (lf 131407411962059) (lf 1080962874132037643)) (node (node (lf 4228112407) (lf 9150666053121420951658) (lf 4228112407) (lf 4228112407)) (lf 15235326147) (lf 16712007896) (lf 102266795671606)) (node (node (lf 88859811120685952352403462) (lf 8781316788803793485836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6376005711) (lf 3473717) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 155653) (lf 8264916049926136627228) (lf 155653) (lf 155653)) (node (lf 819747502366670982) (lf 7453160222693544607756) (lf 819747502366670982) (lf 819747502366670982)) (lf 6375989319) (lf 3473723)) (node (node (lf 1400971) (lf 963862686079828008) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 720660606935629850) (lf 4228243499) (lf 4228243499)) (lf 14966939803) (lf 3473789)) (node (node (lf 12013723795) (lf 7084387493895012302902) (lf 12013723795) (lf 12013723795)) (node (lf 135252212498582) (lf 7674737355146901635140) (lf 135252212498582) (lf 135252212498582)) (lf 1925325) (lf 112156897542155)) (node (node (lf 14966595743) (lf 6124994647185017716744) (lf 14966595743) (lf 14966595743)) (lf 1613893) (lf 210014640521278) (lf 12214632502))) (node (node (node (lf 1597575) (lf 6863008536317934354460) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 8191327223218675843084) (lf 128104447402149) (lf 128104447402149)) (lf 7583965261) (lf 3244363)) (node (node (lf 385055) (lf 819749697026965548) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 7674737337554715590692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1585320401457315872) (lf 12214919222)) (node (node (lf 10256777031044682629126) (lf 8855401025763917086774) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584834534455804051498) (lf 1044953874765119568) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1974385) (lf 105563585773596)) (node (node (lf 864779649745649808) (lf 1044928581165465608) (lf 864779649745649808) (lf 864779649745649808)) (lf 5973270597) (lf 3211535) (lf 123158187999296))) (node (node (node (lf 10000343173) (lf 918820092602056732) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 6272631657866327261206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1761367) (lf 3424613)) (node (node (lf 1695903) (lf 1116987273641754668) (lf 1695903) (lf 1695903)) (node (lf 8855301943827363070096) (lf 8191246172719034187814) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15772442819) (lf 15704342539)) (node (node (lf 102814874558611) (lf 9150639005135377612858) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 811059) (lf 11275108392)) (node (node (lf 12013887651) (lf 7674737322161552801800) (lf 12013887651) (lf 12013887651)) (lf 13893214411) (lf 3391773) (lf 128657222615126))) (node (node (node (lf 1630343) (lf 8264916056523206393896) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508964) (lf 999881586957074454) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 135804653068439) (lf 3441009)) (node (node (lf 10805715081) (lf 8265060178308352278580) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 891820483057057854) (lf 99517816152213) (lf 99517816152213)) (lf 16644907176) (lf 1008900880973791243)) (node (node (lf 87971467575436) (lf 9150666036628746534988) (lf 87971467575436) (lf 87971467575436)) (lf 11806208975238779502624) (lf 7986798679) (lf 100067638165556)) (node (node (lf 99517413499013) (lf 6124985642184786214924) (lf 99517413499013) (lf 99517413499013)) (lf 1495239061920055308) (lf 3309867) (lf 136355548954736)))) (node (node (node (node (lf 286731) (lf 9150359765465805717532) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 720652910354235404) (lf 26940786663461) (lf 26940786663461)) (lf 14027448519) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 1053934678895804456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1071984264998666266) (lf 7449600047) (lf 7449600047)) (lf 1826911) (lf 3383707)) (node (node (lf 10182836931262867980292) (lf 9150422830154240180278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362526761) (lf 7969930296323065118788) (lf 4362526761) (lf 4362526761)) (lf 1679533) (lf 1053965465221333003)) (node (node (lf 999887088878043286) (lf 7674521149379438624776) (lf 999887088878043286) (lf 999887088878043286)) (lf 13758931077) (lf 3252619) (lf 136351656640566))) (node (node (node (lf 1335443) (lf 7084387479601361141788) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 7305604288900155785236) (lf 128104984289445) (lf 128104984289445)) (lf 132505178579089) (lf 3440973)) (node (node (lf 1187979) (lf 837764095536480300) (lf 1187979) (lf 1187979)) (node (lf 106114751783081) (lf 765703200279183398) (lf 106114751783081) (lf 106114751783081)) (lf 123710025113761) (lf 12885426187)) (node (node (lf 118209782210711) (lf 8855446061760190873654) (lf 118209782210711) (lf 118209782210711)) (lf 12550815914) (lf 202317723467824) (lf 10469818396)) (node (node (lf 1008911880453062800) (lf 1044931879700398088) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 5973270537) (lf 3326223) (lf 131954281152576))) (node (node (node (lf 11074117765) (lf 1008892085149630492) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 6272640665065582018582) (lf 129205167022243) (lf 129205167022243)) (lf 52232641372183) (lf 3359079)) (node (node (lf 1140957193) (lf 819754094939258932) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1044953871946547238) (lf 12282405043) (lf 12282405043)) (lf 1603345245797105732) (lf 16644137080)) (node (node (lf 6862900449933387776138) (lf 9150503900445091135552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4362592287) (lf 16510632114) (lf 136350717116456)) (node (node (lf 55528357404707) (lf 7674755336560062316552) (lf 55528357404707) (lf 55528357404707)) (lf 129206509461699) (lf 3178785) (lf 15033221216))) (node (node (node (lf 756683911430455428) (lf 7084360464600666636328) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879686315) (lf 7453367393773962166294) (lf 11879686315) (lf 11879686315)) (lf 1108004270018969750) (lf 3375481)) (node (node (lf 14027071633) (lf 8265105214304626065460) (lf 14027071633) (lf 14027071633)) (node (lf 12148048020) (lf 972886377069330494) (lf 12148048020) (lf 12148048020)) (lf 61030076604459) (lf 1116987273641295883)) (node (node (lf 2214846491) (lf 9150666047623862812768) (lf 2214846491) (lf 2214846491)) (lf 12953452704) (lf 16577650871) (lf 117659824472116)) (node (node (lf 810742502000967812) (lf 7231790286609372577804) (lf 810742502000967812) (lf 810742502000967812)) (lf 14027432133) (lf 3178801) (lf 7084306414808068325404)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527082315773431414812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1044926382410612748) (lf 26940786663433) (lf 26940786663433)) (lf 14966972619) (lf 3227975)) (node (node (lf 6346382602072256233604) (lf 7527082324569524437036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 8191147090228696973344) (lf 11745452199) (lf 11745452199)) (lf 15101321375) (lf 3506559)) (node (node (lf 12147925139) (lf 864791190724673590) (lf 12147925139) (lf 12147925139)) (node (lf 8120705077) (lf 7969930297422576746566) (lf 8120705077) (lf 8120705077)) (lf 7584211051) (lf 131950724382820)) (node (node (lf 10625756967207516225552) (lf 7674584199774221926408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 98531217821735768159698950) (lf 3383707) (lf 123157785346106))) (node (node (node (lf 1089541) (lf 7527136358968959959068) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957412) (lf 7453367392674450538516) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1080978823360118928) (lf 3424599)) (node (node (lf 1695889) (lf 864785693166534700) (lf 1695889) (lf 1695889)) (node (lf 97318390276241) (lf 909818389160509478) (lf 97318390276241) (lf 97318390276241)) (lf 123709957996704) (lf 15033171975)) (node (node (lf 963870386419851398) (lf 7896071256936496496698) (lf 963870386419851398) (lf 963870386419851398)) (lf 4362575931) (lf 132507191877809) (lf 94569274638376)) (node (node (lf 2886000675) (lf 972852292208803848) (lf 2886000675) (lf 2886000675)) (lf 5973352457) (lf 3211543) (lf 13691027532))) (node (node (node (lf 13221798021) (lf 1080949679992897564) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 7969741119849947774998) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122610110881991) (lf 3359083)) (node (node (lf 3288473609) (lf 837768493582991412) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 1044953872214982698) (lf 12550856883) (lf 12550856883)) (lf 61029808136231) (lf 918820090991050763)) (node (node (lf 15944730714125) (lf 8855446067257749012544) (lf 15944730714125) (lf 15944730714125)) (lf 1581121) (lf 2023543) (lf 105564659515436)) (node (node (lf 55528894341157) (lf 1044949471886704648) (lf 55528894341157) (lf 55528894341157)) (lf 1679437) (lf 3162407) (lf 835684))) (node (node (node (lf 92368641532038) (lf 7527091329569755938856) (lf 92368641532038) (lf 92368641532038)) (node (lf 11611185293) (lf 7969885235038023893014) (lf 11611185293) (lf 11611185293)) (lf 66526963769431) (lf 3473785)) (node (node (lf 1543675923) (lf 1008905279423381556) (lf 1543675923) (lf 1543675923)) (node (lf 3691307031) (lf 127556905418814) (lf 3691307031) (lf 3691307031)) (lf 1630361895557480490) (lf 98962757812235)) (node (node (lf 2080595991) (lf 1117024657037197412) (lf 2080595991) (lf 2080595991)) (lf 5033746499) (lf 136905775456473) (lf 128654940913716)) (node (node (lf 88858040197222780681601030) (lf 7969660049559096819724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1695823) (lf 3309873) (lf 8855193845887406506012)))) (node (node (node (node (lf 1335429) (lf 810733701679185948) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 7674728317161321299980) (lf 2751766537) (lf 2751766537)) (lf 16040845519) (lf 3424585)) (node (node (lf 7527046286980775231620) (lf 8855247897879028072492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 1044949473497317408) (lf 35737416605737) (lf 35737416605737)) (lf 1843297) (lf 11274616843)) (node (node (lf 12147925125) (lf 7896125297933001785398) (lf 12147925125) (lf 12147925125)) (node (lf 11511308769138041061416) (lf 1044953874094030918) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 131957436268718) (lf 94568469331996)) (node (node (lf 106113677893777) (lf 7305658325498614562824) (lf 106113677893777) (lf 106113677893777)) (lf 117661100425350) (lf 3293449) (lf 131953878499386))) (node (node (node (lf 4630585349) (lf 864776897207730204) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 7674755343157132083220) (lf 1400875) (lf 1400875)) (lf 1769668) (lf 3490145)) (node (node (lf 1302663) (lf 9150449846254446313516) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 1071947978161766438) (lf 132504104607889) (lf 132504104607889)) (lf 6913040483) (lf 1106020)) (node (node (lf 10404224882845061103626) (lf 9150449853951027707962) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 4362575925) (lf 132506789224625) (lf 105564391079976)) (node (node (lf 15235063971) (lf 7453367386077380771848) (lf 15235063971) (lf 15235063971)) (lf 12175202411205714526218) (lf 3195163) (lf 136353133035596))) (node (node (node (lf 581639) (lf 6715389554328785485864) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 891795194289569814) (lf 33538124898341) (lf 33538124898341)) (lf 119311441649815) (lf 3506539)) (node (node (lf 5436219409) (lf 7896071253637961613364) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 7969885249331675054128) (lf 1482805) (lf 1482805)) (lf 13208400242012120989734) (lf 92368037265448)) (node (node (lf 88521223397525) (lf 9150593979034708475980) (lf 88521223397525) (lf 88521223397525)) (lf 35738356162593) (lf 8121147447) (lf 11543560236)) (node (node (lf 99517413499043) (lf 5534689831825006821388) (lf 99517413499043) (lf 99517413499043)) (lf 44535388872717) (lf 3309863) (lf 15704342630))) (node (node (node (lf 352267) (lf 837761896513224744) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8191291199919214952470) (lf 3288719399) (lf 3288719399)) (lf 16711885015) (lf 3375485)) (node (node (lf 10134659219) (lf 1080962874132430900) (lf 10134659219) (lf 10134659219)) (node (lf 100617260679318) (lf 999917870841004094) (lf 100617260679318) (lf 100617260679318)) (lf 131407411962027) (lf 864791188308672519)) (node (node (lf 6375596055) (lf 5460866824533992112136) (lf 6375596055) (lf 6375596055)) (lf 13624729795) (lf 25502318652) (lf 105565330604086)) (node (node (lf 100616656707747) (lf 6051207673089068548108) (lf 100616656707747) (lf 100616656707747)) (lf 7449747535) (lf 3522869) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 286725) (lf 774704904525938716) (lf 286725) (lf 286725)) (node (lf 819750800968704134) (lf 7674521151578461880332) (lf 819750800968704134) (lf 819750800968704134)) (lf 7449731143) (lf 3162431)) (node (node (lf 1663115) (lf 1008898682353614888) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 7305631313796454940698) (lf 7449468971) (lf 7449468971)) (lf 1818826) (lf 3506557)) (node (node (lf 12013756563) (lf 7896044233139708969014) (lf 12013756563) (lf 12013756563)) (node (lf 4362526773) (lf 7969885260326791331908) (lf 4362526773) (lf 4362526773)) (lf 1925293) (lf 1053954470104891403)) (node (node (lf 10671579287) (lf 675614715057192968) (lf 10671579287) (lf 10671579287)) (lf 6778560579) (lf 210014103650366) (lf 12214648886))) (node (node (node (lf 1204363) (lf 7084369465202851627036) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 1071984264059142156) (lf 128104984289447) (lf 128104984289447)) (lf 62128917192781) (lf 3293515)) (node (node (lf 647199) (lf 7084387488397454164012) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 7969885242734605287460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1585320401054597152) (lf 12214255627)) (node (node (lf 10256777044239291965446) (lf 1008906378800791606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11584834534455804051482) (lf 8781650092559614853200) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62129856716849) (lf 117658213859356)) (node (node (lf 1008894837821505680) (lf 8781415865796572561416) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4765294601) (lf 3244303) (lf 12885721152))) (node (node (node (lf 11074084997) (lf 8633995046589074866204) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 6493992586751244533782) (lf 102815948431523) (lf 102815948431523)) (lf 52232775721031) (lf 3457381)) (node (node (lf 1695919) (lf 1053936877919060012) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8191291208715307974694) (lf 1466419) (lf 1466419)) (lf 15772442787) (lf 16107233392)) (node (node (lf 12550643867) (lf 7896125303430559924288) (lf 12550643867) (lf 12550643867)) (lf 4094009373) (lf 2023651) (lf 11275124776)) (node (node (lf 15235113123) (lf 7969885227341442498568) (lf 15235113123) (lf 15235113123)) (lf 13758980291) (lf 3473693) (lf 131955757547606))) (node (node (node (lf 1122313) (lf 774711501729923112) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 127553415659542) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1108007568621101254) (lf 3457393)) (node (node (lf 11879456905) (lf 918833286741590068) (lf 11879456905) (lf 11879456905)) (node (lf 12148162724) (lf 936856480001851454) (lf 12148162724) (lf 12148162724)) (lf 136355549880488) (lf 94564711235595)) (node (node (lf 86321998758028) (lf 117654590095446) (lf 86321998758028) (lf 86321998758028)) (lf 12953452704) (lf 7986798647) (lf 102266661453876)) (node (node (lf 810742502202319010) (lf 6272559594774731063308) (lf 810742502202319010) (lf 810742502202319010)) (lf 114912724082885) (lf 3457325) (lf 6346436651858344083484)))) (node (node (node (node (lf 548875) (lf 6715425576528734748700) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 7305631306099873546252) (lf 2751782949) (lf 2751782949)) (lf 14966989007) (lf 3473729)) (node (node (lf 112710479126669) (lf 6715425585324827770924) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1044926383752790048) (lf 11879702699) (lf 11879702699)) (lf 6510338135) (lf 3408255)) (node (node (lf 1243022085866012676) (lf 7527136373262611120182) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120705079) (lf 1044949475913236548) (lf 8120705079) (lf 8120705079)) (lf 131957100478636) (lf 9328967780)) (node (node (lf 1318945) (lf 8191029983444245594120) (lf 1318945) (lf 1318945)) (lf 112163408068740) (lf 3318163) (lf 105565599039546))) (node (node (node (lf 1597587) (lf 8264979100320919928860) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 720657308400746516) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353681) (lf 3457357)) (node (node (lf 1187975) (lf 8633913990591875072044) (lf 1187975) (lf 1187975)) (node (lf 132503030849705) (lf 8191147093527231856678) (lf 132503030849705) (lf 132503030849705)) (lf 123709622460577) (lf 12886040640)) (node (node (lf 819742003734659206) (lf 100062404050998) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550815898) (lf 16175194289) (lf 128653330300956)) (node (node (lf 1335331) (lf 882780298319216648) (lf 1335331) (lf 1335331)) (lf 5973352517) (lf 3195157) (lf 136352327729216))) (node (node (node (lf 13221601413) (lf 1008892085283848220) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 747680005676646422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103367511432038939215151174) (lf 3408231)) (node (node (lf 2214731789) (lf 7084387492795500675124) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 127554757836842) (lf 12550840499) (lf 12550840499)) (lf 1603345245797105700) (lf 774704900767711239)) (node (node (lf 1286173) (lf 8265105220901695832128) (lf 1286173) (lf 1286173)) (lf 4228341815) (lf 991349) (lf 98967589650476)) (node (node (lf 29140078370853) (lf 1044946173351772168) (lf 29140078370853) (lf 29140078370853)) (lf 15772278987) (lf 3244321) (lf 128657893703776))) (node (node (node (lf 79174032212100) (lf 7527082322370501181480) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 7674728322658879438870) (lf 97318390243469) (lf 97318390243469)) (lf 1108007568553853078) (lf 3408249)) (node (node (lf 14027202705) (lf 963869283015376948) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 999907975236206654) (lf 1499191) (lf 1499191)) (lf 1630363545429098570) (lf 918833285130780679)) (node (node (lf 2214846487) (lf 131948912361572) (lf 2214846487) (lf 2214846487)) (lf 12953452704) (lf 136356019486902) (lf 123157382692916)) (node (node (lf 810742502202318980) (lf 7305577262904345001996) (lf 810742502202318980) (lf 810742502202318980)) (lf 14027432077) (lf 3211569) (lf 7527028272577902870556)))) (node (node (node (node (lf 1106053) (lf 7896017197248293535772) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 7231889365801174908940) (lf 2751782921) (lf 2751782921)) (lf 16040714443) (lf 3260743)) (node (node (lf 7526974222789667537028) (lf 7896017206044386557996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 972865486348337184) (lf 16040452267) (lf 16040452267)) (lf 14967038159) (lf 10470088732)) (node (node (lf 99516339626117) (lf 864791190858891318) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606761) (lf 8191291226307494019142) (lf 8120606761) (lf 8120606761)) (lf 7584211047) (lf 136347495727115)) (node (node (lf 106113677910173) (lf 7969732104954111623176) (lf 106113677910173) (lf 106113677910173)) (lf 118211393151171) (lf 3178761) (lf 12483067962))) (node (node (node (lf 872488965) (lf 7896071240443822080028) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 7674728321559367811092) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1080987069898670224) (lf 3318163)) (node (node (lf 1302667) (lf 864785693300752428) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 972868784883220518) (lf 132504104607917) (lf 132504104607917)) (lf 1013431976446263456) (lf 15033491552)) (node (node (lf 7896026205551422750854) (lf 864793389747929146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124085) (lf 16175145169) (lf 98967321215016)) (node (node (lf 11208532131) (lf 127552476135432) (lf 11208532131) (lf 11208532131)) (lf 1477229061658427460) (lf 3227927) (lf 13691043916))) (node (node (node (lf 73735) (lf 1116978477548732444) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1044926383081701398) (lf 1417261) (lf 1417261)) (lf 135804653084887) (lf 3391851)) (node (node (lf 5435957257) (lf 8855274923874838855732) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1071984266072408106) (lf 12282388627) (lf 12282388627)) (lf 13208400242012121219142) (lf 1053928081825431563)) (node (node (lf 18143888187405) (lf 1116998268758032448) (lf 18143888187405) (lf 18143888187405)) (lf 4362592317) (lf 991351) (lf 117659287601196)) (node (node (lf 55528357404677) (lf 8191327221019652587528) (lf 55528357404677) (lf 55528357404677)) (lf 44535388921925) (lf 3211559) (lf 15704342628))) (node (node (node (lf 92368641532036) (lf 819747497869492264) (lf 92368641532036) (lf 92368641532036)) (node (lf 792728653582860428) (lf 8191246163922941165590) (lf 792728653582860428) (lf 792728653582860428)) (lf 8120901719) (lf 3506553)) (node (node (lf 1812111379) (lf 8634085131775761973300) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 972891874627551294) (lf 34638307581975) (lf 34638307581975)) (lf 16040943819) (lf 1053941275965161483)) (node (node (lf 4228112411) (lf 1117021358502264934) (lf 4228112411) (lf 4228112411)) (lf 13356277955) (lf 16712122600) (lf 131953475846196)) (node (node (lf 88859811084653856798556166) (lf 8191020978444014092300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436465227) (lf 3391797) (lf 9150341751067296202780)))) (node (node (node (node (lf 1597573) (lf 8633886960198017777692) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 1044942875085275148) (lf 3288670217) (lf 3288670217)) (lf 1712209) (lf 3457353)) (node (node (lf 253969) (lf 9150395803058917769260) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 8191327234213792120864) (lf 62125695672361) (lf 62125695672361)) (lf 53332689952801) (lf 11543830572)) (node (node (lf 810733704834072708) (lf 8265105215404137693238) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405189058732654632) (lf 8781623065464292442182) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 1080995317913600174) (lf 98966515908636)) (node (node (lf 123705863938193) (lf 7674593206973476683784) (lf 123705863938193) (lf 123705863938193)) (lf 117661570228358) (lf 3195149) (lf 136351925076026))) (node (node (node (lf 1409392645) (lf 8633941003393546321948) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8191327227616722354196) (lf 58827831877675) (lf 58827831877675)) (lf 1769620) (lf 3514795)) (node (node (lf 1433735) (lf 9150503889449974857772) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320616) (lf 7305793449980110340134) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7181475939) (lf 1138788)) (node (node (lf 87421711769747) (lf 8265060181606887161914) (lf 87421711769747) (lf 87421711769747)) (lf 4362575917) (lf 1085498367650955440) (lf 112161460944936)) (node (node (lf 11476983971) (lf 7674728314962298044424) (lf 11476983971) (lf 11476983971)) (lf 99740291179273090748661770) (lf 3244315) (lf 123159664394326))) (node (node (node (lf 1122439) (lf 6862963506918730334248) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 909809593067487254) (lf 24741897609229) (lf 24741897609229)) (lf 135804250415255) (lf 3285391)) (node (node (lf 9731940489) (lf 8265006135112823734324) (lf 9731940489) (lf 9731940489)) (node (lf 4094074917) (lf 7969930285327948841008) (lf 4094074917) (lf 4094074917)) (lf 136905372803241) (lf 810742494416699403)) (node (node (lf 86322065875085) (lf 112157031956556) (lf 86322065875085) (lf 86322065875085)) (lf 4362575921) (lf 974951) (lf 128654404042796)) (node (node (lf 99517413531813) (lf 5682263784414951669772) (lf 99517413531813) (lf 99517413531813)) (lf 1495239061920104516) (lf 3326247) (lf 16107044966))) (node (node (node (lf 614411) (lf 7527136365566029725736) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1044949472826228758) (lf 4228259887) (lf 4228259887)) (lf 136904298930391) (lf 3391869)) (node (node (lf 10403094675) (lf 1116991671688265780) (lf 10403094675) (lf 10403094675)) (node (lf 135252212596902) (lf 127557845057598) (lf 135252212596902) (lf 135252212596902)) (lf 131407411765419) (lf 864791188308672523)) (node (node (lf 6375858207) (lf 7231754255613330292744) (lf 6375858207) (lf 6375858207)) (lf 15235342531) (lf 7449862207) (lf 112162400469046)) (node (node (lf 100617059377319) (lf 6272568601973985820684) (lf 100617059377319) (lf 100617059377319)) (lf 5302214727) (lf 3277113) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 548869) (lf 774704904660156444) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 693631312589963276) (lf 819750800901554310) (lf 819750800901554310)) (lf 7449862223) (lf 3244351)) (node (node (lf 1155085) (lf 8855446054063609479208) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1044926383350136858) (lf 4228243495) (lf 4228243495)) (lf 1818778) (lf 3539325)) (node (node (lf 801725406134829203) (lf 837769592960401462) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3691421737) (lf 1044943978355015748) (lf 3691421737) (lf 3691421737)) (lf 1974477) (lf 117654455762955)) (node (node (lf 14966579355) (lf 7231799291609604079624) (lf 14966579355) (lf 14966579355)) (lf 6778626117) (lf 3187075) (lf 128655075131446))) (node (node (node (lf 1335435) (lf 819740900933943324) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 8191029990041315360788) (lf 128104447402121) (lf 128104447402121)) (lf 7584096337) (lf 3342667)) (node (node (lf 647215) (lf 8264979109117012951084) (lf 647215) (lf 647215)) (node (lf 91882494649641645491159056) (lf 7969930278730879074340) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 123710025179345) (lf 12483354682)) (node (node (lf 84023517546408279781031942) (lf 1008906378935009334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455803985946) (lf 1071984268622544976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 202317723713616) (lf 123155772080156)) (node (node (lf 1008911880453079196) (lf 7305703361494888349704) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5973352519) (lf 3260687) (lf 12885737536))) (node (node (node (lf 13221568645) (lf 8855355975473992138780) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 738672806421889046) (lf 129205167038635) (lf 129205167038635)) (lf 52232775720983) (lf 3506533)) (node (node (lf 7600842271574581133446) (lf 1080958476085936172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 1044949473899970598) (lf 3691421747) (lf 3691421747)) (lf 128658095751330) (lf 16643981319)) (node (node (lf 12550660251) (lf 8265060184905422045248) (lf 12550660251) (lf 12550660251)) (lf 4362592315) (lf 2023603) (lf 128654135607336)) (node (node (lf 8338730055520019054755) (lf 8191246156226359771144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 129206375243971) (lf 3490077) (lf 136353804124246))) (node (node (node (lf 9740061023700435124228) (lf 6715425583125804515368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316686594672459788) (lf 1071939182068744214) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 999917878962077846) (lf 3482023)) (node (node (lf 14026940553) (lf 8855355988668131672116) (lf 14026940553) (lf 14026940553)) (node (lf 12148162708) (lf 972885277557686334) (lf 12148162708) (lf 12148162708)) (lf 136355549880488) (lf 1053936877918584843)) (node (node (lf 87971467526284) (lf 123152148234336) (lf 87971467526284) (lf 87971467526284)) (lf 1581232) (lf 16712130775) (lf 105565196386356)) (node (node (lf 774711505958748292) (lf 6493920523659648335884) (lf 774711505958748292) (lf 774711505958748292)) (lf 14027432139) (lf 3506477) (lf 6641584557038233780252)))) (node (node (node (node (lf 286739) (lf 6862999529118679597084) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 7231862344203410636812) (lf 22542605918217) (lf 22542605918217)) (lf 16040730831) (lf 3547567)) (node (node (lf 112710479093893) (lf 6862999537914772619308) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 7305703374689027883040) (lf 11879702695) (lf 11879702695)) (lf 15101321431) (lf 3441023)) (node (node (lf 99516339626131) (lf 7896071254737473241142) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623145) (lf 1044953873959813188) (lf 8120623145) (lf 8120623145)) (lf 1957999) (lf 128649974808587)) (node (node (lf 53330676293661) (lf 7231862342004387381256) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 3416479) (lf 112162668904506))) (node (node (node (lf 1597603) (lf 8855274910680699322396) (lf 1597603) (lf 1597603)) (node (lf 128104984289417) (lf 7305631310497920057364) (lf 128104984289417) (lf 128104984289417)) (lf 1080987069898670284) (lf 3490125)) (node (node (lf 1302673) (lf 8855274919476792344620) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 1044931881713664038) (lf 132504104607919) (lf 132504104607919)) (lf 123709958062288) (lf 13691314252)) (node (node (lf 963857191810515078) (lf 1053942375477198902) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550750362) (lf 132507192074449) (lf 131951865233436)) (node (node (lf 2617548835) (lf 891787497708175368) (lf 2617548835) (lf 2617548835)) (lf 5436383241) (lf 3227925) (lf 117661435084876))) (node (node (node (lf 11074183301) (lf 85768752889884) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 7305658333195195957270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 103367511432038939215052822) (lf 3424615)) (node (node (lf 3288473613) (lf 7527109350565335220276) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1044942877098541098) (lf 12148170915) (lf 12148170915)) (lf 13134604253569890156580) (lf 774704900767711243)) (node (node (lf 18143888236565) (lf 1008911876358930496) (lf 18143888236565) (lf 18143888236565)) (lf 4228309039) (lf 958565) (lf 100067101294636)) (node (node (lf 55528357437477) (lf 7969930263337716285448) (lf 55528357437477) (lf 55528357437477)) (lf 15772246211) (lf 3277089) (lf 131956428636256))) (node (node (node (lf 756683911430455428) (lf 8264952085320225423400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879686309) (lf 1044942875756363798) (lf 11879686309) (lf 11879686309)) (lf 1777753) (lf 3424633)) (node (node (lf 7674638256168252833928) (lf 8855401024664405458996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309031) (lf 127556636950590) (lf 4228309031) (lf 4228309031)) (lf 1630363545429098538) (lf 918833285130780683)) (node (node (lf 4228128799) (lf 136347495743588) (lf 4228128799) (lf 4228128799)) (lf 4765294659) (lf 2039929) (lf 12080414772)) (node (node (lf 1368103) (lf 7453151215494289850380) (lf 1368103) (lf 1368103)) (lf 13758931085) (lf 3244337) (lf 8264898035527627112476)))) (node (node (node (node (lf 1138821) (lf 8264952078723155656732) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 7674611223571009454092) (lf 3288670245) (lf 3288670245)) (lf 14966972615) (lf 3293511)) (node (node (lf 7527046280383705464964) (lf 8264952087519248678956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 127554086748192) (lf 16040452263) (lf 16040452263)) (lf 14967038111) (lf 11274616839)) (node (node (lf 10537312389) (lf 8855301946572114755638) (lf 10537312389) (lf 10537312389)) (node (lf 8120705065) (lf 1044949476047454278) (lf 8120705065) (lf 8120705065)) (lf 7449960551) (lf 1080992560946429963)) (node (node (lf 123705863954589) (lf 1044925282630533128) (lf 123705863954589) (lf 123705863954589)) (lf 963883583311200390) (lf 3227913) (lf 12483084346))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957384) (lf 7674737328758622568468) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1080987069898653840) (lf 3408225)) (node (node (lf 1433739) (lf 8633941012189639344172) (lf 1433739) (lf 1433739)) (node (lf 106114751733905) (lf 999890383050096678) (lf 106114751733905) (lf 106114751733905)) (lf 123709555343520) (lf 15033171979)) (node (node (lf 1269787) (lf 864793389882146874) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 16175145137) (lf 100066832859176)) (node (node (lf 11476967587) (lf 1071931485487349768) (lf 11476967587) (lf 11476967587)) (lf 1477229060987322376) (lf 3277079) (lf 128656551526476))) (node (node (node (lf 188423) (lf 9150638988642703196188) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 8781397859094644441110) (lf 26941055131685) (lf 26941055131685)) (lf 122610110881943) (lf 3441003)) (node (node (lf 3288604689) (lf 9150422829054728552500) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 972874282441359408) (lf 12550824099) (lf 12550824099)) (lf 13208400242012121219110) (lf 819747500218302504)) (node (node (lf 10478020867438799962132) (lf 1053947873035337792) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4362592305) (lf 8121147495) (lf 123156845821996)) (node (node (lf 95119098552483) (lf 1044953869933281288) (lf 95119098552483) (lf 95119098552483)) (lf 44535388921869) (lf 3227943) (lf 16107044964))) (node (node (node (lf 106507) (lf 819747498003709992) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1044943975268007958) (lf 1433647) (lf 1433647)) (lf 8120967257) (lf 3187075)) (node (node (lf 1812127763) (lf 8855446060660679245876) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 127557308121150) (lf 100617327796375) (lf 100617327796375)) (lf 15772246187) (lf 1080962874132037639)) (node (node (lf 6375596059) (lf 1117024657037197414) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 16712122584) (lf 136351522422836)) (node (node (lf 88859811120685952419553286) (lf 1044916486805815308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5436465223) (lf 3424565) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204359) (lf 8855247889082935050268) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 7674737324360576057356) (lf 97318121824421) (lf 97318121824421)) (lf 62128917192783) (lf 3490121)) (node (node (lf 385041) (lf 7084369473998944649260) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 747687702258040868) (lf 62126769446957) (lf 62126769446957)) (lf 53332287299617) (lf 12080701492)) (node (node (lf 1237015) (lf 963870382527004726) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1071984267951456326) (lf 1531963) (lf 1531963)) (lf 131957436039342) (lf 100066027552796)) (node (node (lf 123708011454621) (lf 8191102041038283653128) (lf 123708011454621) (lf 123708011454621)) (lf 963883583311200390) (lf 3244301) (lf 112163071557696))) (node (node (node (lf 2483134469) (lf 8855301932278463594524) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 6493974572352735019030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1605780) (lf 3375461)) (node (node (lf 1695879) (lf 1008900881376870444) (lf 1695879) (lf 1695879)) (node (lf 8855234388183685070992) (lf 7674728331454972461094) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6778806339) (lf 1106022)) (node (node (lf 102815008792731) (lf 1116994970223149114) (lf 102815008792731) (lf 102815008792731)) (lf 4362575901) (lf 974947) (lf 117659019165736)) (node (node (lf 12013854883) (lf 7969876220142187741192) (lf 12013854883) (lf 12013854883)) (lf 12175328513094792527882) (lf 3277083) (lf 14362116182))) (node (node (node (lf 1237127) (lf 7084324435803647606824) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 936831191234363414) (lf 33538393350181) (lf 33538393350181)) (lf 135804653068487) (lf 3375473)) (node (node (lf 10805715085) (lf 8633941016587685855284) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 1044949474571059248) (lf 3557072917) (lf 3557072917)) (lf 16644964585) (lf 837764092583575563)) (node (node (lf 88521223348365) (lf 1117004865827799116) (lf 88521223348365) (lf 88521223348365)) (lf 4362575905) (lf 974935) (lf 131952938975276)) (node (node (lf 95119098552453) (lf 5903624713299868942348) (lf 95119098552453) (lf 95119098552453)) (lf 1495239061920104460) (lf 3162411) (lf 16643981414))) (node (node (node (lf 1155211) (lf 8265060171711282511912) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8191327228716233981974) (lf 7449485359) (lf 7449485359)) (lf 16711950553) (lf 3416479)) (node (node (lf 12013707411) (lf 1080962874132447284) (lf 12013707411) (lf 12013707411)) (node (lf 135252212596886) (lf 1071975465952673854) (lf 135252212596886) (lf 135252212596886)) (lf 1071985919098699946) (lf 963870384875814966)) (node (node (lf 10805829787) (lf 7453115184498247565320) (lf 10805829787) (lf 10805829787)) (lf 15235375299) (lf 210014640652382) (lf 117659958689846)) (node (node (lf 6715398561535624495238) (lf 6493929530858903093260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6375989323) (lf 3359035) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p21392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ea2c4c6830af5004e2c4801297bb034402a8bdc98430c840ba828306a119e602c8678977303dc02b8bb8982b102c60a4b9380c22e4a5c5c56717152d8e0418b629673018c59c4b4b81d62d2a04dc07f0135025e03f809683ff01840ff43d1810a0f42103c061040d080e030820284030184100420580c20812129c08304a50936041824c849f020c1274b3581062cd2128c08304a104b602f812c8267017c099413580be04d2039c05d00e5025603f8094812701fc049409980fe0262098c05f026104be02f812e829702040a5439b80c60e6a1cec06307390e5e1bd8396968f039c5a34c1f808e06aa596c0611659177e2ef824097bb2f740334bab8302017c5d54bc7898600c22f0c27d01ae0d6c15045d785de175a2e6cbc70bc106462e6819097fb01140d5412182ea016417a81208733007c016839897f312a40d3439f80c60e7a5cec21317f9181e5e086068c6b03ac21946098c6a18222ebc28700b205d45fc85d71739000e17980028baf175c334860694a30bbc1788a508c4f0bd406981790005182e3058626983b02040c38bba983703945da4229808a08a2607c1b503cd01be030806f04012ec65d882428b4f016460740a98b4e02a260cc30f127501be00d806e977703b4411c40d018d16d641183491055169629d84e080eb011c11780748b43015405480550b42169433b86690b2a16d45dd8066982f01ec5cc4c1580c20e72609c5cd0325301e1b98c06972b2e54054467985022e72308c6110c4319e43104c1181060a340634c0f85de07e2606c0e903492ef60548bbd0245302e030828f018d302617a800297472e8c05445ab8b5602a2603c4eb077d301612b82a0980716840544c0185720daa5ffc1ed03e92ff60698002920b0d244824bfb80aa083c01c806697f30c841a84ba98b2e17ba2edc0d1042609ec001400586b60a9a001c055000618d42ed81f3001e00145d4400380aa166c2dc8002972b2e540fb4bf78a760afa5d6c0a9175a064a2f1c6350bc52fd6062843497e7017c0c48457025d186630586188b47168c0544bdd97ba0642090c0f7024108fe190823e96b701845ad4bf180f608fa5f7c68d0c0319fc3004bed80aa03440b68191024217365e085cc97af01fc070826d17ad2e4e14781fe80d702bc05d806a96b70a3c5c9466f8ce219ba2d4c5a90151177e2ef8b5b05412fae0af836c9703010406e806c82bf037c0af45ff970217fa5f4c04500e12f9e20780c697cb010c0384bcf81ba2f3a5d8c0a9176217825f1c6770bbd2d760228b5c97c306cc26981f897bf19a42eb4bdd8b9a165e33485969733015c0548bbd024d2cde34585fe85472e6415145838b061a262bd8b370d11164e31f85930d12160a5edcb2f0c7d2f660dd84cc8d031a042bd4bd78096024a5eac6790bc12e565ca85d697a7067c1b64bd1870e28f25e7c07f0082024a5e6c5a50151184e33486129797176c31a861697930dcc22583928be7010c0d5458b80ae17ca2c3c05701a6087405485a10b4a161c2c585950b6a000e033800302412d1e0228b468b3b022c150859d178f19e42f6406b808601aa5e2c0850812031a5e1cbbd015117ce2f980a8978319a42da4bbf8a261d225dec5b5172b19a42d245f38b4e2d44090458d8b1a17ca0afc07f02be2e522d8c6770b612e5e03380a9172e16522dfc65d0b7d2eee10481ff05da04825dcc17302412ede1b082a08ba719dc2e94bb580ba01aa2ddc6790b752ece06f836c976319e42d14baf81ae2eba5d1cba30b512ebe0c880a9175b2e5c2e54bab81f604b22dbc5b70cba17625d4c12100ce2e9e2d886770b2916b633c85ac974b015c0904ba383e62e862c685da973f1a3432ac67f0ca907b62ed80a90b1a16a20f2c1e5003607b25cec1b303e52e6e1508b99815217ac5cbc6770b412e560248092972706d40ff407180ba01c25c8c6910ccb14a42c8c5910cc92e3e2aa858116632cc42b84b3d808e2cf25c6c4750ea910de23b8427086d2e2e23d8576971306fc0e0854a970f155c2b84b858ae215345c1c58f0cd917d633f85f49703164c33dc67b0af52dfe2138b7d8cfa12825bdc2cb05cd2de6062849896ef15a42bb4b75894619f631b858f8b1e19f42bd4b73837200c25b8c47b16d92dbe2b0858296db046421e4b6b833e12da318c68b0c612da6196832f05ae093a2fbc6710bed2d9e15d82af018d2d96015802d098d02360cd808d02c52d8e149824e96c315fc29386890d16197a21bc571094219bc3388638885f10bc059843696bf11840834b5d80ba08b40384b5b8cee17aa302c6770c092d6605980c303492d5e1d389c896ab018c1cc4b538c2a2d4632e85b6969f0b341724b4d817202fc0184a3d8a9e13440ddc57b0c8619c434041b9837206ec2a54a3988ce018c2088398872f018c2088396944f28f45138449147106ae071806d80ba01b20d3c1ab015e069a5a5c4ab1693103421a422980ba0394114806e968f0174116806e968b0a4428f4b4388ce2d062058b3f80c60dd41cc4b3d80ba039c0374b3b80ba039c0364b3988160e5a59bc68b0cf52cd60de824c966719b4320c67f0c8117962bd85e50cce1a0a598c66b165f1a2c34448b9867e0d1445c483f907e0cf44044b2d837a0a4c1034b2b88e21084595494d88ea11dc4a645718a9a15c24adc423084e256a595c3910769) (ReplayFast.packedGroup 6 0x84410a89a694f72b141798a7a9a7308bc0394c5582de315269bc35704220a9a69ac2d3065934ce22d812e9a6306bc697c28903e934b60238070969b2d345aa4d2b818602cc0d44d29816602c4290437f86fe152a07fc0ff00360b3c08e4d27815a02ac1bb80510061349614081f89a470f0c62844f9882a13e41bf83d09a43162432c84ec9a3f01841008027018d34763a780890e3d346e2b5854a9a3312f42654d17890a32042364d15870e132a689c4ab095a121c623843c9a2315542b84d0f868a3412686c16302c2012404b4d0b8976342626583dd1a0f18bc3234d058112162431683e29a0715ac2324c7f8a2612f463f84ec9a030b4408982e899ff12f431f865309d933f6026809a99f714242704cf98c8233de3308367053214a267ac4e10ae933ce31e866299e3077413a4a9f85e22a7a52bca6705de295a677c2f3157533b623f857699d702e405b80850106151466e4ce98846149a673c53706cd28166738a0507aa2802673c3d707b229b255bca6305e62ada672c42516f9338e15f836c99c31084250447d88fa31e266fcb2f0b01337627f85010a3d336e15c836699b311e421e4cd7897a133266ac07f0102058a669c03500cd33462c485910a4d180e11e832909de19643014ccd8cca1622541c5890c8a132a516c1cf1921282e32c84ee8d131a242c041c5866e0712503ca07199a28b40a98a0a940f281c5414ccf810a02042444a29817202ac21a4a07945205545034ccd829e05444f44ccb852606f41004cc9974e2e92663c21f181d331614781b5043e08022cfc04d012d113629f85410899071611e859e8387070c0e2854a998706d411182008c230ff41b983930c220efa660c4a9093132fe200837309a60e4a65ec07d07fe183a65dc28702fa2f3265cc55d0b0132de0748cb58306031a659c419073932c629d840b08652abe1468269036e09324d5ccb1135608545574cb1842208744d04caf88be3102656c3d707aa27aa655c529195316443394ca781d6037c4f84ca5816206a2651c0f301ee27725dec05717792fc602980308b9b09e415085cd17e1090613c81b104ae0902037c0c5016601ba650c525054d327e0c28101026932762298c9b882e0e72640c41119012f0e0b68bc3024917161a2808907c617140ac4c9989de0b0e11d832a84e309c40708096857b0b0c05882bc992f0b4c1954c9588362d12649cb2f0afd294e1788a52992312ec2664c8f8976145426684d7191b192c31f4c8b8c761a4a644c54705cd321e07e814a990b144c2c045c38b8618da641c47f08790c9e199832699030dec5aa4c7f899618f432b4c7d80a20e3263dc5890b2214aa63cc5670aed31de1e48c4898eb0b341984327868e0c9a639c2cd05d131c616682e68bcb179413244f38b12196427944f18a2613c2637c19f06d131b61e4848498d705142434c698b9215ea633c1dd1871319608b843e98c7194c33d4197833a065c0634c61848e0caa62fc2cd065531760db824e94bb01f403b8a5c98b701f403d8b5298b304641754ab385620d9a52ec42507bd294652e8a5105e62aca62bc40d085a031a5a9c4bd09e5171631685c48c2f016430b861317422f3400581f49047060c07588228ccf015c225866716a6049a62ac27d06b60d42629c27d06b616a4304835094bb294452e4c51892a1212627c1850202052a5fbc22b17ed31361788ba498970414166814a80eb039403a4c49891e1212623c0fd02fe056c0a54c4583ca079c16782e698870afc0628432974701e402c828702ea2e8a5e3c4c5178d057e138815e98830df42a54bb180f60a0c1908bb0987f03940214c3d88162d5261dc41916a930e616582e4986f06240964c3585e62e92619c2910a620afa618c209176930be1778678985b14ec21a4c2b864205d409c4c2981ca01b2613c443025d17fe07d81348b5f0064036459f8bfe0c8a085c375073d022e045810b0b5e167a612c417073d22e645c8678984717f42ec4c0788c20e7a601c02f07192ffe0dc81e697c3112c0934bc9805607aa5cac1b903d52d5e20c8b3e917317642fe83188bbf01ec12b81b10bbd0de61bc854a84e7012c13983ef012d20fe0338ba717711676344857e819f18ec250403f819e00fc130859c8d172e842cd80668d0f03ac21846858c5e1a0a022c04500d90c0e097856b05f90bee17d85470605168603085a08bbf09e42ef459d80ee167233fc05917fd19de02c8b948087010c036423f80f608fa002c27d000919c603e8c068cd3016c5f0466787fe2f222edc16d0bb519761d98b5680cf015403344cf8a9e133a09cc079027107ce02c81f2848301ec120413b80f204ea045c07701150ef603e83bc8727016c1c941f980b207e20fac05903e907de02c81f6824f015c093412380ae048a092c05702490eee03e83ba85c31544170424380f6090a1dfc07d077d193e45c883e89a3153c26844cb8a9e132a266c54f0999190e338864e8c6719c4319461b8ce2186a31ec6710c8518a633f86288b8719fc2e140138cd2004a2d7c6690b5d183e33b8c028bf7183c2fd45e98c1e17a22e4c60f0b9118ee31e863a8c5f18f4317461f8c7a187a2e3c63d0b8d196633386588ca3199c328462d8cce18b230ec6670c39191633386448ca71a2c329464b8d16192a2fec65d0bf9173e32e85ce8af71a1c2bd46838d0a)) (q (ReplayFast.packedGroup 6 0x10843754b75891a2dd26acc37b08220f426abc4bd17b1348625e8d209aab0f9421d44679aae119a6a9c18f0f9120f623b87c88e2f20f438b4c65871631926a8c54d0a9e23f26a7cc470961352e329865e9a7714fc2b84d378ace1192685c20d09ad330618987a8997703ac21a4cb186860cec4204ca190420cfc4704c7b8cde3442631c4bb150519f6213867c989b19842934bf78aba14542bf48ff8a26145c47f4bc398220d9a5dbc3150e8d2ec61c884d4927f0d1c49f4b8f8a262e3a2c0c6590d2216025cec515197120de1a1833b106d20b619a834310592cd64b4830912512ade02b8bc294f71e841c887a694eb063c33e4a5d903e0ce446a483d86860cec41e4a09861e1d8a382c705119a0ce440848df86120c5439b481d8a9e13ca38bc81d067e237a0abc18f02ad1c562138c7a856b0ad41b345c3831e12942e181568e2306f414982528e1f1ddc385c767061a1d8a279c4bd09e51c2619a8343067620aa383c58f0cda3442382c33f0666203a381c17517611be62ae8ab68deb09f469b4003842a000a375c3871a15180e19b86028dd3036c65046e780b232ea372c0d7176d199e0bd86668dc709ec5ce46df883a282236eca7514f505de0bb813a8d8703b465846c183063302353c0ed17ed1a160bc8c4c847f0a0c11f400581ae0012338c3fd0ce119a614286688cb7014c69d45e7830204ba1efc47b0d4d09961498b3484bf014c1c6407784ca14041ef871104be1b7403b807d00f614142f386e88c570f441bb843e89ef03f408e426587be097c36e807d00ee01ec315865b09ee0994387465b84be0f7c315855100fa01ec36084c109e518ae1a084f70dba01f403b862b1aa21b92315c6dd00fa01dc2848d510e2113de38b85090dcd0f7e12f83df0d8513c621284a087bf097c1ef850509e20cd41a0862b0dbe051424484f7065d0f7e12f85510d0a097c03e80770dba0f841c184f114ba196c1ef843a8d8713c436146d585620daa315c34306821b5428286ce87bf11bc27886dd00fa01dc23f84790d861b8c2828423070e0f7c315866f0c7a132c268853f03a615c437546e380fa01dc38a8707084615641ef85710cde18aa32dc6dd00fa01dc03d870b0a0a1b8c38485e7868209960e982651a9e179a278c4f10dba01f403b865b0c5e108c1ef46dd8dba1544381850b0a0e140c37287110e1e0d0463184f180fa01ec27846e185a60bf236ec6dd0dea141428186e08deb1b742a886f90a161bd437346f98aa21c1437acc5b097a195c32c863d0b120b7426646dd8aa201dc03d81d30682179212fcd4b1aa61b7412f86ef0a061bcc37a854f18b612f432b86531ab1097e6a986dd1aaa1be46a586f3070e01f403b842307be18ac31e862f0a9e134412f86829aa701f403b85050a16354a6acc63d099a097c33d4d579a062eaa6aac07d00ee35526a5c07d00ee352c37c8d558a02141c6a9c6f50dde1bcc6a8cc5b0cb6353e317838707c1352e6a786f51a96353c37a86550cc2144c2944d4f8a061bbc379838700ee140c37786f300fa0f84315863d099612ec3604d4d870e13426a5cc5b0de535260da82028d170bcc6a2409f85e608540798037013e2e94051809d0d1607da04fc037042a16e45a88ba10b3207dc04f806696b7087c5ad4d4784ae17826a2c1af041a07ca692c1b31a49350e19a83330ecd2b0e1898764941b0d0c1a2889c94130ea4561465d8322274c32e89d68323283450440f789a233cc29440cd81ee054406681909a7f06bc14381f29a7708ac1348d39836e079a697c187190d2cc62aa8b310afd2d8e0de8b62985b0a1c1778676832305b41ac81911899146e0da82068a331464062851a96df15141128b89051e0802592c04d01252c6e023806c962b039469c4b0789a634ba33ec67d09492b160b680d717792b0e58383af162d262e1d0898a8bb70bd42ed4ab78a2a1352556c515069232e2542c54708d929ee58383b1163529d61d283ab161d28361d583a91645008e05f80ad07d6008c21949cb93920e8c4e0498193960f644c04a09962e0ecc58d46158c2a184c5a88bcd0012048a4eac6210ba927461438c08829f053c54281531419053e0aa814f1411271e2d88ba4933f15542bf4023804600544c6c50707191c060e984d08d5f0c2c34c40cf8d5e033a36dc4bb09951abe35a86d70842141c35746d98ace15d236bc6b5084e1b12353c56700c6017c235469380c6017c02e89d5131a11244e340cf819e018c030805f00ba2744233869313aa26344cf89c705e611245bb86fe8d27033c2bb80cf13a2017c0318467017e02b42b4857914f61a4c26e843514ea1a9c38046938db21b5c36d83910d2529ee05f80ad00c2085410e8ac5185a2ab24e8c0bf017631e424c49a783f216dc09340cf88f61afc06780bf0176018c030805d093229d426e89a7158a267c561853b155a087469d49a7819e1afc05d80bf093229d426e89d10a7634fc4d3869893a3018c02e89d1162a085469d4a75817e02f4056806300c210d428f8ac5162a134c59246a780c2017c53d469380c6018402f8a7505e62b0a067c0bf0176350435180cf0aea151c2b38499017602b4030805f156e0d34353832d06d205140d240cf8d461ad423786a906922dbc06786929a8315a42ba4d3f87221ac269ec06100be0b2c1804d3b87221b624d3c06300ba) (q (ReplayFast.packedGroup 6 0x32ae09f8daf195636bc660813e99570c4c65587529b5f36bc09f8dab0ee6344433686411a3237a61c1843a9bcf365c3854daf811a11e46d7813f1bc715bc6d5870e827f36ac09f8d710a8e0b4c6f14de5828a12220a1cde11ae104fe6f282d30286023423c813e9bcb023423f8dab133d378e2bb899e9bc3151c2bb4ddf86ea0e6a6eec237008a08ca655c1d30aaa187a626cb9f05c92ec62898cab1a212cd629a84b691eb14445d8472d8c823132276cc6f011904fe196832b027e2d8c6d6408d811a35c427682d3059a19663c183090edd13b6396808d811a35c416682d30cb213b459a88f489db13b432c8d71059a1db2276c4ed0cb235c4169884e8cb335c432c8ddd1bbe0b4c6b74ddf8cb202343f04ddd9ae2196416687728cb313b40a28489077211dc688866d0caa19645a944ed811a1d84046854f1ae20b1416684bd09da1dda6d7cc9716c6050c6d74ddb861e1e026c0c389087d3566029838d005e079a5e1c1091785047e08f82fa99bf09f406d8b9a933f267c3bb4bc3870611025cfc1d903c200c2599c5131b7e2e7c277472d811a1f6230fc5711666335a24accdf0cbd03de28a80f6865f187c323408f88f610f2046c08f0e5a36040a28c6b0916125424b8489065a033c16c812d1ab202345e1832e9ab3159c6ac847b08d537660db832a9baf144c2bf8bdb19ad37562a78dd6994b144c5b445818b022da2649cc93060a0c4439b4b69897a13ba047c145011e1cb4635849509120f441bb8826811f05146ea8ccf18d6125c2458489019e0f141968c99011e2da465281628e5b051463584890e5a36ca6ebc1bb1a3137560a2848918d60f0c39684989ba7073c39a4a0b8b1212f45054dd1860a1dfa6e7c3790719355e2a78d569b9b02cc24c460d8b2218326e5c0c30861372618b88729b8f0c3c3bd4dc586b2160a6e1c48d17ed37066dd804d02c936fe28985610afd36f620983d0995320046548b869b7705840b280df012d368e6d188e1067a22726dcc2d706552d0e5d58b429b6f0c4c18a873a9b6b0c443a5470f933e1c3a396c0b50e5936ce20984989b6332641954627850e189a6d7cd35027e36b609782fa9b570b346d4c11905cd369e238876a90d721ac19e88589aef120421d4d65865a0cbc0418c989ab70204041832e99ab02ac05a81a919a9355664c80310287050c1964d3788ea1ef264cc2d705b200c203fc08100fe0592649c77b060e1cea4cfc99f06a6365c182878a933f365c3d6495d82c2059406f81a891e71e0418287a291d70ddc1e848958a26267a427c3090f0121362608517193121260cd836a904f11ec21d48018a2a149a3dbc419073d1cb60608b688cb308ec197465783a60d0451e45f783a628f22e4c3910df113ce33d855d0a2a123464943e1825a11b212dc487026e31ac12d83b90a0e14243b9872d0686154434185c70c5e1edc413875c84b7096c1f0847f095e10246aa83d106ee10ea276c34103a6195a1f0c25b0a0e356469b85090772121c09b8c6b09da13cc1f085c91026356c40d45c98ee2153c28b8d651a4212341a2889487c323cc1f088ea89e731ac2fb84f30e56153c28b8d651a4212341a0880089e7153c1a185c909e60b1416145f78a9e17dc1a18d771a42145c45f45f790920f8442644ed9b4e15446cd84ec8b9312f42a886811a4217dc28b81d30eb513b62c4857b0c5a19642e484ed12ba213a6d3c8f111f2369c4764d3788f634da6d3c48d1ac936961a0880a9b470cec1a088ba9b3b03840494d9b86860d044024d9786260c243bd4d6b966615c212dc3b918d6121c09b85090a0e096c6b58d51104223a444e8a0d1b3935ae12d8d6b1b0b14243b04d6b84b61f6440ec5511aed195e34085f78bee18f41708d99099d0f862af84bd0a2e13b41c886570c86135212dc5070a1231ac40e83e10fee096c40c43e1903a121c2838509026e0ee41f084bd1ad6224c6d0846f1abd35ae1dc8487026e142428383e104b715341dc8da108de096a413c3451b350f862a688991b2e23941a283e0903b142463583b91b4635ac413881d100d209e2a685171b0a0b74690481d8682074c40e8d850476325c18488269ad715341dc8805068235aa6d1c487026e0ee4184854d0686162432c84ed0af6172431685070a12257440e823b192e35dc451495d92ba366c46043e18b1215ec31685c907c136166c284ec8e0f15343834da1887610f46cfc37718f9367634180890b8e18bc1f04d9b81120f861f081591b330e0c084843e9b2f239404488989b2b042421e4d9380a6013c21f4d918a2e13b45cf8cb89b1f0b4c2b4854a84b7096c3834d5f870e357a6b2c4ed173e362a408cd650fee0cf44084d8d86760d0c1a087fc9b17145c2ae857e84b712f4688866d0c821954266825b16a535de1a08d769b13093c1954d8781be024a6c2c6570c7a32426c1c5890d0219142fb854385c2150c2664d8185a6325c2b48b6305f935fe246857e9afb15a417e4d7b828a34d26bcc4c10a2e2ec26bbc1d31aad35d623b87069ae703040d14d6b8b1219646b546e18dc2325a6b8c145065935be18487869adb15a46b346e196c61b82025c04b013535ae276884e9ad3151c2ba4d6789ba15d2276c4c10a2e13b26b2c345067e22422f2c0890bc9358e04486830c5e0f826b0c4bd1a29357e2658b331a2135760e88c909ab7) (ReplayFast.packedGroup 6 0x2784730c9e3197e27a272fc3a1163627aa720c3610325350e58a89e697ab307c21f45ed87520e844bd8c1f13d50d2e1d4897a854b13ac13c807b0482095c5ea85ed0b460d2c1524c09874227aa5dccbb913b92e260b4817102da27d44ed840d094e115c24c420b8416084c4fb89e112f62c2c5a389f0961727dc1d48b5d12f523ae1f288ea948b0f944f549ff82fa05d44fa848313b91b8e37189da93f730244ed436f89a60dbc2028392939f11844dfc57d13e925564aa89bf07522c2a4aac3a1074a273a466ccad066e0cf4466493f927e2552483c90712260d3449a490786920d1c483451b9c820d241a3890888bf11642a5425d88be2e22102c51b0409096612c825d04ae27fa12cc9fb04b2291228dc51b047132b619d8341066a229251dcd430f1a0cec3b2479f8f761da4189879e946b32b451a43d99cbe28ec1ec89f09cbf0f6c1ea89ee9a43101c3074d05808e2ed253ac33f14e92a86550821b13413306660877a99bb0e1c6824105820a052a54dc3a907422702066ca8915ee29f454d80cd144101fe08c807e9913109425240db81b617320a8c54f1a41053e0a7815098eb32242ba4083817202dc042808319b911ae23c846a8103020c0408c749cbb15646b54e5b805a38a62448e29090935ae6b58d1887870f0c24884849cb30d142c74e578f4a0c4c3b74d0787c6341c2684e55862a1d0a729c3470f3939460cf84b0848f091c64b4e4f8eee074c3ec4e4d82fe3032725c1cf19ad34be229839698071224697848484c70cdc1314aa393260eac551409b8036300a024c0490135392616782e49c8f213c3b64ba980aa015c02d8988812f38dc10c8ba88083010404b4e4599b211e4721c05108752d8628a855d16c1390649b834d122938fe14a8252945f102c1ce4a2b89ba15e20a8c9ed145e054451548cb93d60e8c4f648a19c7e232c0e688a09c7f07440e7888c9c6f00e471b4e3d8056047271dc029071938e60e1824c97532ea41504e378432019a719c3eb1c6538d62e781929c6714e407684329c6302bc061843291d710244754e2f87721212716c14b182700646094e2b86121dd2714c187029517360d882570b99389e4f389e10bbe2792609c02d07192e6e0b68c1317492aee03d827904ae2e6a520c2ef14812aae55584eb15752ac61798ab081f706f414981fe80d703ec035812c92bb25740c081609bfb04046fe45af826604c405785ae9c4b0794607867f8596013c173400d801a004433f4e2386ee36f2710c40707f6128270fc0fb0261387602981ea9ad335a41724e1b859a152a70bc54f170a14fc5ec4e1382322dea708c5130e5a335a6b2c51519f23242679c423070e308e2938cf309950c6e611831a99bf35ac2684be1991e0bbc5494bdd87f205f466f4b3183de0bf2564c6510d212a761e78484869f05f41a78a8e95272e745ed8c90951f036c1fc8b9a864b2cdc1924a7f80a637e2505c54f141528fe02f8d65020200c2513c17f029516b65c48202821b16cc2d6810c9447020c14980c68d2705ec5f040cf95262a3c2258a3e813f033c04f856f0901033e34986b4813f02fc05d84990d6a033c04f86939c261b2204fc6b100be018c03084731c221a4c58c8ac914fe289c598809e819f02fc05d84991c2e1ac434f80cf0d6a1b24349801f002a11cc70d848700be29fc00f8015023a056c0ae8a9d144605b401a8313062a2f7270dc14d0239386618686a29c2f384435a4b3189a62cc2558c2f11561385635a8e139c22033a533c3a516192936031806100be299c52684d314b5384624686b09a7b15ac69e4d8d991a1362658c29906cd07a65bd81e882af0cfc0ab4ca199623282647c55d191d1ba613f86e88dc70bcc37148119b1a20426a8c5511aa1179e07d85e698a705bc629461580ae185265fc2ef1a7d2f2e2698cbf179607da707c54f0b1d38360ee82e49c170b441734be781d62f9a6fac1c909a10d8e19e829f06c536de19c858e95af07745a744a3831e128a234c6dd13ad0376094846b1be611a204bc0dd012d2a560d5816695232a4456b836115291ae623b86b899830d1c3bc4c51890a12246288187018d32ae6558cc096fb12345be4cab9bea36dc6554e099b8e1cea193c23d064d098e11e82629c0f0ccc4474e05891e121a701cd290a7937e60428df89c03103424c4dff851a0932301c4c10a2e180a6e5c0af1b9537f60c2812e9bf70614080812c9bf30ddc01848a786820cd44534df7818a0932091c0f3024537d66db87669b6736cc2444df3882e2d5209ec13d02c206040834df186421ce2181c30305f537be6de848892330504243490b921624626f6c3751bd534de23b8d36821f043c0184deb859e0b44018416380c2058a48cc93b069a24624a0c9430a2e25026f1c56b05aa152a6dac031022210f26d7c4750efd365e23a876a920b0d1c4824a9186ae0d645484cc18eee36d43d64cab862e1cd261bc7ad17df1e2c185874a94db0c3418b873692170d241a3890a94d30ccc1a3832317de16124cfc56905aa0bf2381c18309310fb60d9870282c7017c17d41438a262d8209fc13f02860234237819f096e05141f68162828735ec0a144ed88ea23ba0a1cde31b56267c09f846f028504fe276813e930f29b44c383a914d11c2e3c583070e9511962358c3708c904fe65582d3027e36ac6cb82d30e15)))) (q (q (ReplayFast.packedGroup 6 0x1a9c4f48129005a1edc1cf89f9082e26fa345c68b04ee00ac100868513ce1b9e13e89e88d4f00ac10342a393ea27bc1d482a28d17278c24dc28713d10a8e731897a83830a8c0df81c108be27cc017801b16aa02cc1d9897b044e2ed2151c02f07350a2e0bc859700ae036414189e50b2a0024307828704fa278c4f386851995083e01c81ad998a27820c9c059036601ec06c821505de2e8c33c89dd17be1b9c14189f502f2276c0808bf302d70ecc4f940d7830a27b45ea89df081a039c0d689f302d6129c21a89f7168e14ec4f089e7042e2f544ef853b13ce035c29789f904fe10145a389e10a46039c02d805d000a064c4f18a2313ca01ec12b82a2832714ec4f3852f13f209fc5a389e101ce064a0d6c9f7030a27b410789e700ea06b2107cb4713c2039c206818513da2f544ef80d71cca0a2c59e8209044e278c1b0819313f214bc4f4843502de32fc24d8e350bb1064e5ea89df06c206bc06b8b070bb22f7c2e785ef054e083c24d89e902de064a145c185119506b61d189ea830b37cc00e8b3b06ea27ac4f88c9d075a27ca090cba11a4903465ea89df13b605b43454005800a25ec06889ed018602bc036801d16a9001600289f101a227b40618e82801f003c4f440d981aa03645f140d1800a27c41a5800513e202bc72f400593ee00144bd8bd513be06b44f1812113ce09ec06b80d0824302bc060822f0a760afc2858e3081a306b44f1812113ea14cc1458079001227740c289db13d2034417a86a6824304840c489da8243061c4ee89e9035a278c17a81210d4f16dc0d689e3000a25ec5a38e76851700144bd8b4713c206b44f1805902d216a45d081ad13c627a41778d4481a739f44f440d1835a278c0b48c34800b27a44fb81ad13c605a406180af050e034c4ed8185031206044ee89f513be01e4068800513ce14ec1ac828b0b96064c24d8434851706b44f1805902d20a2a002c0d313b606044ef80d1030a277403c818913ea27dc0d689e302d2030c057821306b61a9c0c9849b086a06b44f1828700b205a4291852f000a27e469085ea8d4f034c4ed818113be03440c289dd00f206244fa81ad13c60a1c02c81690b960a2e299860e81a706b44f182f5050e05a4069828b13be034400140d3835a278c2dc8ba1042a06b44f182f513ee05a406089d11a7e19e406989e113ca279c13486a6907f070c129453388060ffc73989ec835b06b4299883e9993030c05784348a6714cc602c0d701a62f8e4ef8bd512f514ce299835713d114ce0d685330bde165c5f18e7f12f514ce29981ad1be22ee44f08b2d13ca09e46024c339cf227d25f1c1ad13ee089411189e713c2034c71b4533835a14cc5dcc22313ed14ce0d689e10a6620fe4f38685844a27da2cdc9eb168227b2145c18102fe0a2a299c53312f600e41768df102d2034c03385950c0a025c4f4428b9772276a04bc0d306ae09f404b835104aa095c14545339cfe06b2145c9e5063e09920d6c1ad1d0e25ea0d6c685051606044ef80d100aa06244fa818513ba27a46f88169015e030403385950b32166c2cb8be30b9e163441f81ff01f606b40da89e513c2351c141823f13ce101c1fc8255057e27e429989f0907f0a2c0c089df031227d44f48df102d204ac39f8359091a064a342c0c10072278428ec1b504010a2e4ed8e870a62276c6f88169018225ec28e80d1051620fc0928b510b32019c01c89f71986278228ecd2f13be27a40bf89dd1be206fc0de8c3313c90a2e4bd8df101a20a2c4fc8d2f036a06f44f089e50072019c2cd858d13d2351c28e428b92f61a1414580391d222782145cdf10a6203440b4828b00ce0024664428b80aa37c40b480d105162e5a41fc97b1be203044f9844713ea061c0c189dd13be27dc0688cc30a6220fc01c89e09be337c41048e87815e01ca6f8c0c112f627dc6618e869a5f03041004c33866237c228ec9f70a3a279a342c405080e10044f689f51a5e27ba2d8c5950b621a12298c2f113d1147606180af018214c461985050a392ade55b807b19962792748c9f70182330a746ce8d13c2025c12b8b2d13c93a3e4df89e89d1b06344f48b5b13ce0d941ad82f10ef50a2e14589e89d17042c4f54e89976a25ea743c21b13c13a161d489ec9d072cfc740c3af13d539fe11389f69cfb0bc40d7820d050e07cc2ec8bdf16a22f340048ba49cf70bc44ed44ab8956126273cc57d13f139de6a289e09ceb17b44f84e73990227ba4d3c3210275003e0bc805705ea002c5e68b9917be003c0fc400b8012002c4d3420f8a46149421a89f083eb05bc4f441b183620a0410781f49ce30ea44f8425d87ea0fdc1fc89ef13da27d412e83969cdf04b44ed4e6d93be17b46534e6b8006278a345c443051239ac4fb8b470d162782735c5d916a20bcc092406f80de2d52734c05d01ca031a733c3a9075627c425389f2850701ec1418bcc97e30de45f8403380c238dc03389e1006606d401d803106f227aa730c05b07ea01f406c83a1074e398c4f589f313ea01d44f38e6502d62f345ef8e6082d705a40b6816b13b6277422b8101025d398664e89ed16ba27847308c099a5a3022730c209044e3982731c07d13ee0e844f5807513ce39942f689df01b20fdc02d81710b522e847314e6584ee09e413d89e513c606f411382009cc70e844f589f7008e01c45ae8209044e) (q (ReplayFast.packedGroup 6 0x1a2c5cc828313ca0a4c09c8e78801710ac08389e7047e27b40b989f909a605d400889db02f6112c34580f10a42002c5cc4175847e27b400889db01e20a344f289e905ea05d43494173820e279c1488173027302a44ee802b00f601f44f2813913dd05ce08389e70522232c00889db02f608fc4f6844b0d1603c45de41078022276c0bd823f13da112c34580f1180a041c4bd8bd513be0a8c4fc8bbd005601ec03e89e513de05cc27e8e3e8547301400889db02f608fc4f6844b0d16094e269820b001905ce11f89ed0022276c078831f13d20bd4349860718a9041e6028106827313f40a48252820f00444ed868b020305ec001400d8c2e00341c940a993d202a44f3810713c600444ed82f5020102a605489f9020e278c00889db02e61a2c01280050522232c09c8e69000625ea09cc0a913f208fc4f684150836103c15141018202301405489f9020e278c00889db02e601e411f89ed00ae1a2c01583510b4613e409c862113ca0c7c12984e909fa27bc1b983be86a308fc4f6801113b6007c012800507e60fdc06389f101ce329c4bd85db13bd040605489f9020e278c00889db02e61a2c078829513d227941908101027502a608389e30022276c05489e7180a0d42054c5a7047e27b408389e30022276c0b980f1051a27944f4832105ea02a433445a7847e27b408389e309a600444ed85a705e614822d3c01113b6041c4f1835185e608fc4f6840506a1148611f89ed0022276c078801f004a001406480d9018e27c4206840913ea199c4f741078056041c16acc0513ce0a3c3428200820f04dc16a801113b6041c149828f13ca27a44f382f109f1041e00881370056041a16ac23f13da0044015840513f20a5c083c20705aa041a1a8c01113b605cc03c868b01e2162a09cc23f13da00444ed807902e603c43458b99089227cc22589f500ae16a430485a30b76314c1a8813913be0d4c0a68bf889f308fc4f6801113b601e40b980f10d162e6422489f3089627d402b85a90c12168c2dd8c2b064230840a68c5306a62fe44ef423f847e04a44f44463881627c2215c01105e6276a1f6c21513c50e6600889db004a001407689e918160bd44f1429b85e6278a11fc399082e27d400889db07e605ec20589f101b203c4345841113de01f42c541f393ea114c0b541758b6e3492094c0111cf504062e086090bc616f45ef81b305ea08fc0f9829b18410046094801113f20a444f3829713c608444f4829513ca30bc094801113f204044ee89e9052a2794190817501e202a605485d480230fb42ea81290022279c14789e313d20a344f2842b13da0bbc33443ed82022774094801113ce27a414689e5064205d407880a98b7604ea008c011085627b2008c0f102022774094801113c627a414989e5064205d460280790d160fb44bd8055080a02a42df813a87db04044ee81290022278c4f4829313ca0c8408183310162006461889e917aa277c1ad8c05053217344f0822106ca21e2008c1290162006400880598412084c7444011980a0fb44fa840702ea016408089dd00f21a2c5e686130b522e84002842b13da134c583867700220bb41c98443026510ae09480c507310fb6016842b07f610144f883ed13d910ae60289e902ea04044ee8079025203140168c0713da134c6164175820227740ba89e887db118459c42a3854627c2094c12913d105de1d589f2825304a44f180590202277403c81030d1603c401581750b4e232c2f885bf07da0fcc20c841b082a16ac4f689f513de182c0bb837306421a9c1df43ed804a007c00280c70be216fc2d388cb020227740ba812913c6040c078802d005610ac23189ef07da13ec4d389e488c700b42d38463137e27b4465810113ba01e434581750252278c02c8103004a007c00280c7085616ac30583730a4213a41df44638202121a1f6c05909d213f41f689e48857121c00289bf13da0fdc4f8842b07fa27ba215c51f085610b427c854b08c612624dfc4610f6d17c62d388cb020227740ba812913c6016403c868b005a02a44df89f50be20fdc1fa89ed13de11841cb45f1805a169c08089dd02ea01e4345812913c6016446580a9004a007c00283f3018e26fc4fa85f113e2329c5dd80e713be279c4bd835b04260a9c291851e937f100c61d89ec9197007c012800501920364063840f13e1169e00f8025000a27e42d380c901b22cf406346a789d213ec4f245a793f204044ee81750252278c02c80790d161a9c2d48bcd1742184c4658443139e27b426983930022169a465c9bf0252278c02c810113ba01e434581750d4e16a45d0802d184a27b426982ef185a3514105821513c2279c372c22912f51a9e0818101080e101420089f513da27bc5af839689f70cb4129412993d2007c01280050252032406c80c713e2103c2068c32825300ac10088cb13da016c08089dd0d4e27a40ba810305f2152c17680790d161b944fc812913e20fdc2d4860909f60d64511c5ed13bd13ee0ba868b005630841a889e5063e13ec71f41298202277435382ed13d2232c4f6802b04021b944fc8129003e00940028be7081e277c063835901da0d9453d46e58412016c0ba80790d16007c012802b000a10142d486090b1a288c4f88b3d018e329c07689df13ce1b941ac8c5504aa308418f824d13c92cf64f8840d137d288e73f834a9197) (ReplayFast.packedGroup 6 0x1bc0d989e907ce0fac4f789eb080213ac1b883bd0c4618945ef85e31a4a0d3412140fb93ee27b407d81210a7610cc02b897b07d605b20b9c225051e347a0b6c3a513d5052e1f284328277277c02b897b075610d425689f2824301cc4f840fb93da015c4bd8e71018a02fc05c800500222eec74789f880df015c4bd806f13c603ec4f6810189a627e40088e7081f727dc07d89f10a76102c517843508fa137a07dc05712f601bc4f180d901ae105c20c89f513f20a241d789eb06ea0e6c1d989f308b604044ed40d780ae3a0c4bd40d39a66276a050c063018e00a45aa406f93ee089403785a513e101be4fb8225000a0a3c68f806f00e727b4038c057069501be147812908c5015e02b89f680b704840a5405797aa277c02d89db00ae05b403789f101b201c4104822f044e08b44f389e313c239941b082f31a8a17645ef8ba116a2173c2f78ba502ea0a9c004841f0b5101c603989f9014227b461d801d00e102860378c0913e101ce03989e7014227b403789f102e6278c105813a814301bc4f883fb00e6279c73280d917aa277c02d89db02da015c1b0818513ea12740ba85d10b96163430786e900f6002410889e51736278c17680fa80e70394039406f9a8600444fc805b13b62f544ef80d713ea101c5a389e102da015c60281ad00de089c06989e280df00444fc805b01ce2ed400e8b3900de02820d6ce65180a00444fc805b13b62f544ef80d713ea101c0b689ed1676112c00d80470c2a27ac1b789e3044e2adc176820280b7016c4f8801113f2035c7474175980a390202dcbd513be07d402d8d4281e3002c002812e80b703c47328bd513be016c4f6836113be036420e800b000a04bc22d846113ea12d41fc86b70d662eb202dcbd513be39844f7800b074227ac02e80471bf20fdc02d80d9000a0d841d389f316ba34b409789e10412117455d81c313c903c65ea89df0016127424f80f0827727b45ea89df02e6278c58584d313c234c45ef85ef027505ce73f8c0882770d84374413982fa27a2094c9f7044a07041004127993a05aa092c21b0359048618f8c54820f33144f0803901d2277c07689f100aa032405881f5043627dc03382250b2e0804665825d13ca0a0c4f440f193e62fcc4fa40d193b605e44fd40a987560ec42cd40a181a2278a008c01113ee0284207852f0162147a050c9e70a5e103c05089f30a3e301413b8295052e27a44f289e305de0d5c108867917be17bc150825713c22d1c4bd83b1075627ac5ab89ec814314bc207805908690276371897a80b311fc26f401193ee103c2978b44801f15f44f4400392f6028405280a7001e0044002800305222eea008c00b004e005c014808513de0ff45a689ec801f0184735400393be25ec4f3800f07e6001400189e313d201640088c570a3d004617689df06b625ec00780a507e6001424c8011088615ac65189dd024a16cc2dc85bb0c12163409d8c21063e279471c8255043a178202cc9e906b625ec05080a71d1900461f980050932120c4f783fd13da114c21e4003814202940538002801f0a5c4f185db13d1002e11f89ed01522774005840307fa04a44fa400b8152277400889db0d1603c400f8025000a002c4fa8059001e02744fc81390836031c08389f1194e30744ef8ac513cd041e007800b13ea02744fc8139020e016400889db0d1603c409389df02da2ef204ec00b13ea003c05489dd047e27b400c801f013a279c60e89f1024208241d48c1b12f5049e11f85ed13d90486007800b13ea007c05489dd013a279c60e89f1047e27b40ba89e309a6041c02c801113b61a2c006816d1445027611f89ed02ea278c269800b13ea003c08380590022276c345801f004a082c006816d035e277a007c05902ea278c11f89ed0022276c345809d02e6003c4fc409d818a01640ba89e3047e27b400889db01e2027406c8c0513e2279c1cc8291051a049c4fc89e50b72134c090417380b205d44f1801113b61a2c078829513d227940bc82f5182d003e269800e80b305d44f1800b13ea08fc4f6805901b2301408389f113ce03141cc8291051a27e44f284d31a4a275412f4059847e27b400889db089227cc221800b13ea007c012805902da277c0b981af904639d20b9c0c50d81016600889db02ea278c179801113b61a2c078805902e627e409c858a82e701640ba89e3001627d405489dd047e27b400889db00ae1a2c00f84d302e62f3433b8bdf041607e44f381af183a27844f883a90dc905ce00589f5015205cc4ee4059801627d405489dd02e607b44f380b102ea278c00889db00ae1a2c00c8bcd17be0a8c4fc829513ca016433c42a3847e27b434584d3041607da0f6c17513c608fc4f6801113b6015c3458291051a27e44f284d300f607b46924175801627d40ba829313ca0a5c4fc807b0d160a3c4f38c050022276c02b89e902f216ac305825f8152277411f89ed090619c44f7417582ea25ec0158e7f040105d611f89ed0752002c4fa81070152277411f89ed0022276c02b868b01e200b400f8025005600144f88823081a277c063816d01ce25ec24189ef00fa0dcc2d185a10c4200ec01c83bb13d627841e9825e82e701f4094c48313dd041e00f8025000a032406c80c7081a27c2005c00b13c600ac16a89e9047e27b4078801113b604a43498bc10016278c0bd844b00ae))) (q (ReplayFast.packedGroup 6 0xe2c21f40a78cfe30e2052c54d1999028e1658c3916f60d9c17e804f198d028614f83630c1a14a204ec02d003a047204bc085082632d203ec3150ee901ee5ac849880f30e4426d407382fa2a3a038c955075e2712037c5691a8235f41b38b6f0a95016e112836680af39341b340558976308a01cc555087a10fc2378033870635aa008c3451ac5003e1a285e4801b08f4164834d066e0c8a005c3831be90026240843c800f0cdc468400583c6046c174400399820d241a6878c800300344ed85310002000c4f3400193d2001c07689f10012278c002800d13b6015c4bd8001014e028c064820f00ce165414589c68013126c000400580ae25ec1f6800100ae25ec4f4827d024a279a001c6e70003001c00080030012329a001c00100ae002c00380ef000627bc0028070800700344ed805708020ffc001400b8002001c07689f1001300144f6805712f60fe40504005801a276c003805707ee101420189f1194e000e4fc800313e9000600380b300ae25ec00089e701da00444f84001800a015c4bd80010432084c01989e1036a278a000c0070192015c4bd800d13b627a40bc800113a2278a000c00500ae25ec000803913c206d400380b1177207fa000c00d13b627a40bc805712f6015400380c9172e00144f4800d13b601ec000800913ca002c4f081b7006616c40074033800e02c402b897b0412084c0ff89e2801f001c064805700ce25ea005c9e900ae25ec004800d13b605e400380c905e2016a002c9e9001e278c037800513d6002c03d89e5037a01f44f78007015a29fc4f0800905da00344ed81790192015c4bd803313ce016e5d28ba71c6d0016003805712f600144f380ed075e27c2002c06f00f2277400482ed001a276c0bc800700ae25ec005800500e6329c4ef835b174a2fb42dc814d0c12016a039c057075e25ea037c00d13b605e402b897b05da00cc2c389e68067001c02b810712f500461d789eb07522cfc4f6400f801a07bc17d400d800e003407689f101e2015c4bd83b313e6116c742400d81e200344f6845b13e6015c4bd83b3015227c2006c05712f6279c00789e301e2110c00689f508ae05da006c27b00ae25ec1098007080600340b88e6c801b001c064805712f60404006400f93ce03c400380c90156015c4bd800b000a04b42b582f7043a003c2ca8032801f003c4f689e713ee1814002800b025a27a400380b11986278402b897b05da001c04b81f51cd9003e002800b025a0bdc078856b000e02cc6208b54800f002c002800713da003c008841713ea05ec4ed806f025d0046037801113e2001c4f6805712f60ebc745406f801e00444f8800713da015c4bd806f13b605ec0f9406f802227c400389ed00ae25ec22d816a801f00444f8805712f63a0400389ed06ea001c4f68b5513d201bc00789e304f6301402b897b00aa001c4f6841113de105c4fa8cbd0bd600444f8841913f2149437a4011800e27b404e806f001e278c13d8c0500e627bc03e805712f60154008800713da084c5a089eb00762e5a04ec9e9081600140bc817d02de276c4fa89df08c212aa039c00700e332044f6401180de003c4f1827b180a015c4bd8213002203444f44011800e27b40058005025e118429989f4800f002c0028007014a01ca003c00b000a001c1768e6f000e003c14d4007801e278c03889f10022015c4bd806f042609ec0fb85d30b2a177430c809d180a0eac4f9800b000a019c0038b890726277c221812f13b605ec4fa840d0d810276005800500e701cc613809c8023134c008409d81a60ff420189ef013a27d2069c07113e201bc00789e304f630141298011802227e204ec07113e2103402b897b074a399c522843080e701bc00789e300ae0272007c05712f601cc4f88e8500e627c400780c501ad028609389f480e727dc007829313ca01ec4f4829713f209dc037805712f601cc4f68c15187a32041be89ef080213ac05082231a920bb468d82f713b605e42c340a193ca301402b897b13c208641ab85de80e7003c14989e500f627a414b89f904ee01bc602805712f6015420280a100e627bc475837707ca13a41c689ff00a616a44f085e3048101ce00789e90526279414b89f900de301414c84eb00e6082411183571c4d01ce007829313ca0a5c4fc84eb014210144f480c500de301414c805712f6015403980d313c2389c152835b0a4604ea069c1b500a607a46a440a180ae05b44bd407380ae08744bd400f80e6003c4f6407380e627c403080050816031c0148c3c801f01cc4f8800f13ea0284206805712f6399c21a40a18a6a27da007c07313e2004400789f880e727dc039806f00ae25ec0058005024e27d41fc80a113f2070413f820707660bb409c89f3190227bc03e858701a502860028419014101be4f380fb024227c403789e3051e04a2037c05712f6085409089f113ce03ec031805712f6001403789e101b227940ba817313de0214063829113f227a41fd819282e701bc4f080d913ca04844f8805712f60fd40b94175824227c402b897b07e605ce0c989e881b304844f889e713ee015c4bd865b1d0101be09089f113ce03ec031806f00ae25ec00280d90b2a174c0d88d3113ca27e420c8c1081b3015c4bd80d917f504864f3800513ee03ec205817313c627dc07d840b002227e400280631822279414286c307a6) (q (ReplayFast.packedGroup 6 0x1dba2c0c4750e7d148608d85208ab3047421e4543867e0492299ce450a5d14c6721843c8a5f0e3421d4525891e340a290c113006113f66c98b948343068415b836c89f3144c06444db884a343a269c479087505be66c847902dd12ae19b8e0e893f31dc0b9449d847a3292152c2a51b79070e0e182508937153c54144958706337a235c2b70556031a233c63f0ca62da2159c2a90566031a231c18102650f6e05980c303450f5605e84fe803f007c4c083d507b625fa230c3c105e911766d08484846708d4614823288af02bc2cf44539bf6257210cc0e10131005600a821883af00540eb4185802a061204bc015012d112e00a8bc4889300545f84445802a29fa21bc0151b6110ae00a8d54883f00546284419802a37e220ac0151b69104600a8dea87eb00545cf43df802a3262197c015196d065e00a819685b300545b340c7802a031a018c015006109ce2858503027d098e66b82630c9106d600a8a9d0061043e05e854a820f0b64166811c817b00545e340bb802a3132056c015173e130c2a5409f9bf6345a02fc17f02b6068a011c3890875008600a8115021d007e083897c802b008c010805f002a11fc0b5401580be008c641805f017a007c00a8c6f0239017e05e83690046017c010816b05d602ec0568439017e069202fc02307be027a010c02100460f7c35840218886008c010847f1c29008601181c900be28ac010419f84560d9a031c3a5157d018626088f480bf02f435f86bb1aca1b1202ec32f1482291a011c0bd004602b402e819f036a046405f827305d5017635a86c9083e02f420882b905321b1436b84770a5631ec33140238d92104405e8061083e0ac434e8695068a018c02e805f039208ac35d83f50d6a11e421d80230cb90fd623b8e1680bf104405e81b500c234f4351855b083e0ae4362806300be0b942a3841508d6122c21b86b4836b1064364406180c2017c17d86c90d2a10ac1fa866f083e02f420882b10d3a15340da441188221a62218c383147910ae23a86b0883f0d9c05e44198832018402f82fb0d451066184869e88231b24030805f05f61042010c015004214240f343f587ea15c220ac06300be2a12208c30f0d45100e28b858086e7123c68b416386e6298a05fc119087d02f6030805f05f602f43548e190d9102f60b186a908061a8c05e84dd0d5d02f605e86a3017e147c36286a906921afc030851519de2932203c4bb0722132c64686f8880715d42b386bf0806101c351440380c6100c57783910dfd101e030805f080b0bc41778a548807018402f82f785ee2ae21ffcab114b60bbc52743fd86e629821fdc54f18c50fe66cd8899068a20621fbc8090686226a1fac5590ab61bfa1f9c3871a0d0f361e689d314ce2c5a1f6c05318890f5e0c98b00879b1b7c54d89c8877f0e4458f43bd96022bcc2758acc8733038c1b642638bd2098a110c22117d10e4e1788aee86e70dcc225844715d50dce576844915f50dc619f83391206306443c408b81160dc4412830f10810dc618583171051022e3f487f5061a1faa01ec03d01150406502810114060f6c53c4183896e060c257436f8a0a20421b1c36306760d0c419436391b20cfc409435b86720cd441043518f560c4c3ba414f8722053a1a5c4811b410d1e0ee82ea84e709cc0b3425b84b61212197c2f3153d0c8e5888acf09d62c2217bc2f314c9054e19a87fa81eb130c1e784fe811703d40a9808a85eb03b421a415798d2055a174c46f02ea10741d384b505ab122c0bd42a7888a111c52d42a5813a18aa151c4bb1a290a8600b8e3a853f109c53a429b804a047214acac30f39077e14a85b483af075c0ef8030852b0d1c1a688248527032c669425f88f2097c66c428385061e92142cc49091e0a12146c2250e2209d2145c7cf0f56063c3974285890e313c51c42838e860c443b7427d88ae09ee627848684ef395c3ec426181ce08c212fce05091e353a12ec547107d096652e8335068620ba12bc82d102e20b419c88d084a715546b541f98a0607e2121c55f1afd09061e28e5a847f0954466422f867e170a10ec2891795086e5368bee8433013c5b942139c8604720a5c409029501c6038895507560e9c1d189bc80e301c410983b1075a270a109cb03076626e2038c0711609083e2a68681170a18f429f8d14841711dc67086370c7219043378d3b1a2908061978b2a83ff0e3c68141f98a1602320fbc2b7109107d6246834d0b0507ce2ab8b8483db14540bb407b830601ea0f4c5ff0879078e1ab8664838f02741c6416f82de10ea0e0c54f097606ec68a41b5868a1a020d9c4bb09a901c60388b128363364c5ff41af965a0caa0d6c1d31921064e0c989770a2e25e20c9c5130a2a25d20c2cc51079a031c0bec497123105ee25d8bf715921be20bcc5130e5a34620bbc4950a4d05d628a8054810f021c12c89fc82e7336423c848f189223ac25a8c8108cd05be2578b43096105b612581c680df0b4c037416b9bc20b9209dc47f0af104e62458bf68253190c37c412783a619042fa8542824b04943fe83330ff5049619e8337105504860318dec820f26f41eb89ba820328145354087810e0964521826114b103ee0588d7281e336fc5ed8d1881df2c8c58783af13ad03661c384bd1a11035e482890e81a72a8410a820d132d0346015801903cd032621285268153) (ReplayFast.packedGroup 6 0x2d3c17582b5051a0b3c101859909c235a4069858106ce09ac309843906a609ac28c8369144e12b41e683970e8e0c8c1de86bb075e2b1c54485d715a1166617282cf05d6046c66784970dc605ac27285fd1bbe0e242cc46e38dc6120236ec397079916062c0874a8d5310bc1e645fd8af20c722ccc42f0cb90c7610e86dc852709bc1b342898842109c3dc421d9a6e1aa2033c2f3043900ee18e85fd0b320a2403382930075178e17985e287ab0e5c3db84fe817310cc207844b01720f5237accb309fd1ba6281842e807700ec1798a008dcf17cc1754319932a2a9c1d48aa48513085445c83190bfa16641498a15075e285a140c28105122692372c6e5133a0e9c4cd46e587560ecc56044eb95560bc452b84eb1495018e03182f305de2982031ca53156900d601a80628dc70b942a38cf48dbf0e6c1e646dd961e275c23483af145e2c8a085c3eb0215069605880c10349184e5408acb05e6184a205c40b05e91b5e35a86c9895a0db2362c99113260e844c7406380c6267206accff19ad018e4cc83a1133500de10a8035806a0ebc1d48abc806b018c5604001806e00d40004067863a17f42cc80670526035450f83a514351b0e1d783a514e11afe028805305d51aee4e689a309d6276235bc6dd1395042e257865d082e042a35ac0ed18851ace2868d9d07e11ac6022806d02360baa0bbc51302ed1abe25683688d5b10e40f9c38903e51aa63e884710f8d1a9e2178a290d4710ec21e838902261a7e30a80ba8d3b2f945f482ea8d33067c2704695818a02cc5ac8ce281ff2d6c5c982e501fe0baa349c54907011a2e21089628d0b0bd465d836c8cd32d6465d460f8ad2028a174c2e9075a2d82278c4750f7d05ce0b984d2806700cc1bb848888530d5c294427f885212da09ec13d0cd105c66488956819310940648c8909e214ac710827f02e22eba08acc4b0229127e24f84d28bcb0c3c43e45c3906e23720f9c61505cd00ce6f78486801b00343c3860f001b00343bd803308de1e0c0f9871f067e37a46ea41f396da379a083c33b067a1d32006c30d03e600cc23787a50b861a2c2698e4519b20e0c68c863f06122cdc3298767001a2db4083884d0f4d170e2e1803283e70c343428de7006611bc356868b09a639140f98e0d0a8e04842f2468b8c4a00ca342c033061a170e23b87a28ab711d43d743ed88ea1c9210dc33f0676205a005c00b18b100ce019821b14da1dea10dc0330ade086c0f9425398b204641f680be83e70c3c39d403380661e1c019855b04a607ca2adc0330a12156c6f341f38a9a07cc2e1813d170507ce33481f31229170e5c387848ab7082412a85551a2219cc3358591165e156c56b877906662e122adc6fb0dfa0aa448b42538066379c05f838304a61e0a154c51317622e3c44a8bdd0a4d00ce3078de7061a0aa42ad85cd006619c45c24033806602fa154c56f03ba38341a382cf02361a141198b2d040e0aa42e146858a12137a147c28f040d13ee27d8330827b0cfc19e87f8820704c40998103027919fe3948d530f49049e1a081268b9f0cdc2e746798a9e1a0233bc54d1ae9158e23a8e5c897f356c51f44379ab610da030c56300c10e161c284bf09950a3670f8e0b026109761a3811b15ae0ac4285825d051a1c442e146718e460d143a94669904a0d1444f46678cce22dc19b89388ccf0cf419988ac8ccb189432dc33d067e1c6a2cdc4750f850a36158834703ba316408d825d051a2ecc04a425d9c1a07741188b8100da33c4058825c87a3300c1e880c3190e166a31cc40f0cb9165e06185968b8707742e18cf0800b00146e7462588ea1e82310c4770f01002e00580be8c3301fc0108389017d0fbe1f781668c2f14841fa82ea8c2b0b3c29080a90821184e56988b91595183e18687a88c1b144c67b460b866e0d0446a460990d60d0419d885e8c0f0ac411c4605866a1d422ffc7ab06761dd22fac5f5105e0cdc40445f586720d144574141815e05022f8ce1f0879177e099818106d1172e2ef87f7066e203a2dec7090e09051e0a38488840b081411b45a98b520cf419988aa8b57172c2d545b18b6216f441c45ef8bde201c19e883a8bdf0cfc1a288b48bd717ac2f6c34306821f922f5c7e7068a216208acc8705cd0036006877a804304540f081d9004117961688464822b0b94175811508210086208802105cd08fe656823f1c0e22422f1cd1d0ef900363d48753001a1e322f0c2cd169e317419545df868a0ce4447416f891e05ba2eecc030879176e66c809d0a65176671587888bab1cec18687368ba71cdc1848734892f104429082e6820b1214244854b092e04122dec34511650fde1fb85bd068a207a2e8c345067e217a2e7c3450682203a2e6c30d0f49172e199833d1151170e5c082388b830fd463944b587b612d22dfc0b305810a4614882368b7b0b6c1a083f68b7702cc04945b986820cd41a188ab011a201a2dbc48b1c5d16d618b871881bb15ac06e45b38e56063c3e544a3891a128a2d8c33d067e20122d5c8b3066e24d22d4c8b5066e24da2d3cb651bc5150e1898770824b04942a18339068a22922d2c02f003a079a2d1cdfd05f5168614b8ddc8b37121c2098c02828306540a08d0c8b17162c1a0833510b9165e21f8e2d090d165661c8e2505f916360ca83688b1721a419b88588b0f02bc6e645839caa))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3200fc01f09be00045bd801f085e03fa000c001171600da000c0f300b2333c01b80b903b2078424b837506fa0004166845f087500061b380590556333c15b80f3006e02e40ec81e1092e0e54063816906fa0dd400f822b19020ac404c8299085e110c16d828d01de117c22d82e3020200043dd40b986ce0164155801f09be02e2080c54d0aaa344433686730b2204042fa8b84820314ac21384230e4e36dc49e40f3803e10bc26f80f305ce03fe1e684390cb903ce02c83670556007c26f80b903b2333c0f08497005a00dc158842f0a8e15241668e39079a111407984ff0a1903ce5a28c9501860f8205cc2e5046a0b3c1034059806e016463882e70a8e152405c8c81020902e602c80f305d5016600f84e506ce03fc21780370216151c16782e3199e1484069810106ea06440778ac713a62c3422d80b905e60162085c01f06ce046c08984e5085e00dc17280f30216076c5a68c4106ea1164077410b82460c02079c01f06ce09bc07941018226119421c829281e73564149401f821605fa000c2a10202007c00080f282431afc090417f86ce0abc15d8ccf018e0da40bf832f090d0c062d28b54857f2eac705812c8247031405982be821b1adc234403b821a00ec1d283af15d1043657289ad07522b8a079c0f3021a048a150c3d9146a28ca149c4e30d5103be077828d851a0ec41d689d2851b27041d98b0c851306444e98af715be29f43138ac683230644140c421084e22020c8c887084621fa0afcbfd0dcd00de01b815f017e064462c819f18b20a4c129415f82be00dc637848083e701fc08c81f284bb0a3c11c425193522b741d48ada82bf2db401b40b994fa0ebc537405990ea0e1c439403b935e0e844d84037806e1ac434e82b7073100de02c8cdb00b200ec01b825d02be1afc1288d0105ca2d3c1758239199e0b3c09084111bfe10e415582b7071202e432e425180b2057c0ec827104a20d9a138c6bf010a0ddc24b425180b207640af86bf04a209c46678497005a0a04166856d08910a0602c815f199e076435f8e5b092d02e671880b884e30164155821f02be1afc01b803b16f609c408984391bbe2abc28182a1017a13fc31c851e82bf016401b815f187206c61728239046a0b3c155820682bf0d9c02c81d903c200dc01d82b702be02141cb849707960f1c21983cc82bf016410f81d903c200dc12e825100760a04667849709860e040af81b11bfd0a065bd8271155e0a042f3836885030b2c18085450106057c1c0849684e3168c69a425d83ba181a128c03700b200ec6b4813b0aea140c0c881e103b210bc2a28ceb092e1b741c0839d02172d641b4403789be00dc08582eb087205aa0f3c2890f9e108c3d8403789be0164104803b06a60b6c2b78503021630e41728b4f05d605ac1468ccf0a920b3c08d847f085e125c1b38505044a09c46ff803702bf0e5c37a40378702034401a84f5006e0bcc362828106363512085c19f00b300ec280805905d6046c172803b09c2042c21c8505199e0484281865d0d6a0d9a085c43b00b2042c5a7803b09c235a417282cf0a92120428186d7079a0e5c659839d1bee13fa02cc03b0a0200ec02c810b02bd06462ba85790a8e10e4173405980b200ec0c88505199e169421f85210ada06e20c8c4e1007604ec2ba8503085e151c2a282e70236141469c85a507aa0f3202cc03b00b214140afc5031ab1016601d805909ce042c2d2839b03ce140c21d86d70799042e282803a80b31414307403b84ba042c17282eb199e0b3c08d849700760e242868cdb02162d3c61c82eb04ba0b9401d843902d60b3c128828d06a60b6c29784e301a61604309403b8076042c0af8191046208d429b80590875057e1b381910076042c172843b04ba0b3c5a7825118720a34357815f0a5a14dc06983cd072e1d1c39b83bd14a20bbc275415f84ba00ec085843b0d5e0bac1b4815f0d3200ec21d847f09cd064608582eb023630e412e81910a5e0d9c15c82250bad14be07f8366832300ec357843a81a3261c36180d08217042c12e81910a0e336c6ac41918876042c66d803b08fe042c12e85a509c60e6c1e685390d91042e12e8ccf00760644297810b0d461432085c52f1ab21384085452f999e1ab42864191887614bc21f825d032217f434cc3cd072e1a1e1f8850c8bfb1abc01d452f807611fc0cf84e683232f5c5f5403b80760b9417582cf199e046c24b852f0a0e17f421c837519ce064432e45fd807614bc21d848119ce35a2297c03b05ca0b3c175811b04ba2d3c6678323092d0c763598bea81a3262c4c4403b81a2336c01d41b18ada386a01dc0d10a0e09746ac81b10076079e24085fc8363138c01dc0d119b6034412e803b0aee151c2d2850705ce046c297403b81a2097401d85750a8e141c17384390b4a1b7c0c8c53906da2d64343403b84ba15cc0d84037806a00dc01d40d183ce1a6410e80d10d4e137c18e89d71bbe0642068c1e70d3209741a982db09ca17f40298ddf09ca08740688d39181e275c565865d042a332409786128d33079c34c857883cf097424081e703c207641b3822b0aea151c2a28ccf05ce125c28684390b32175e36e86b28b3328bc1f383808647090428641e78902097434a868509c20c8c2ba854705ce046c0f3802f0dbd0c8e0298439188909761a982db04ba0a4c6808c3905ca) (q (ReplayFast.packedGroup 6 0x1eec5e887d8806b0284638843900ce11e401a84ad02d200ea01ac0a118e210e40338479006a129c64d803a81331eec3f18423013100ee26f83cc806b02845a78c710872019c23c8113059a06e40f081d91c1a02040008169006a06d424283e70a1900d61e6803b01a2088c11582f1006a1dec3bf80b906b2033a0b5c1af046d05a66388081169e076429082cd0ada3102050cccf014103360c082be8143028470681dd068e1424167811b019a05ac0bf40cd8142019c000850908fe0d1c70682cf0a42141400687e10fb21f8c25e851319e609043dd40a1814210f4050811308760334051415795ea26cc1d48aea822b26d457783ab15f903361c4869e8143028417582e7087e07640f082d104dd028603381130142289c2548486814310e4033847f014200040338501001a1cc43b081250a0e033420e87d90f76153c66e40cd8002066464e84b28143044c05083f50646044c05082e300ce11fc23c811b017a15b42a540a180ce11fc0ca4067999e019c70681dd059a151c12e8509068e046c05085770321028e6d08c028143019c1a38e0d059e14840ee82cd0a8e0974000843902d21424285842e80cf0004033800d0142028c1668c71065a042409b80cd145605bc39887d10f5a1f642a78156819b000463882cd0bc202c435882ad065a04dc084800d08de06bc11b84dd0a0e1eec39887d10f5a108411740a3800202840518a2b00ce003406640a38002028403380a305ce0b142a38d67001a000c3b0879d0fb21f842a781c481470284033800101460a242838dcb022a029a144c00d1716033600187610f3a1f643f087df047a0332051c0a303b2078424b80a100ce0a243588229045a380a144c439000205a60cc837b1805028e0508067014503362ae840281470b942a38d670002049400685070f761f640e087de8143019c0508b4f18e217840ec81e10a4202c40628093086a028c011850c814710e434383c50a1902860338001014607240ec81e1092e00b405086b1170208b407380af025a04540b48023024a069c2bc80cc82d3028435880af022a028c0ec81e1092e00b4096806701ce08b45c081c9000204940d382891b0231d4066c00d019a256c0b44289815e0b8c0c780a708aa121a050c0a303b2078424b80a1087a00b40ec81e10876106460140a1814607640f08497005a028421f826f883238a2050c001014607640f0849700ce10e41448545014211ec2868599033209bc2dd839c8513028c17181d903c2125c0c7c37f1805028e000806705ca151c05185770143000c00687e10ec21cc43f187d10f5a144c0c780a081470b94175811b01461ac40578c4b059e02bc05882070466137c23d80a681470b941678d010c2e000417582e508720b3c08d80a3046205fc103847b0162031421a839d0331028e0008439059e152408d80a3033205fc23d839d018a16fa051c42f0816028c17a40678a0a019a137c3f11902066212ec6b117020394058801e83db153c5ec416f8cb619c20a3c83d0fb104163ec85cd0f05019e280806681730bbc1ab877a80cf05bc0ec81e1092e00b4000806701720b3463881050d62161c0da4105805a04c426181a7079e051c0da85870932380420b80c50702140c1608439035e03fc0f386e5020a0bbc1798a5e820b1dfc238878081ff2a44031877a817300b40904067800205bc0ec81e1092e130c016820908860414166854b035e159c26f81b901fe1ac407380b10166147c28183cf017210ec1ba81e700cd03fe000816f03b2078408282cd18e2125c261854b0ace137c01686e9017210ec1ba80fe837337ec1964105892e06e4173854709860f3c08241b9892e130c0e482e30a96159c26f81a700062a5c145867f152616cc3d341b193660e945754199800600ea0b7c2e505d62d3c167816f0a41065608d82e503230b3c0bfc4df04ba08ca0b7c3cf180505a64bc8d5712e5048e1208ccf006104861e78e28818f0d9c1b482ab0332031a085c5f5147a1c4a080c55d03d903ce26184fe817307840ec80ad08aa06d2053cdb3090d028e1e08380803f09d4282883e8003007c000822902be0db204cca7d158e178c510401f80020bac2f9836d000230fc1754001803e384c000405989c2350200fc00118de007a01bc2b509c1007e00f82b5006e016400f86d91566138202cc01f156601641b68001032a0afc00f850b09ce10bc08c82e70a8e16b44d5828880cf2c9c53e8ac71642019c58b4059803e00041378c58803f0d9c6678001006e02fc12986bf03e60e341bb82ab056e107a002c47909a60de42994001806e007c2b582cb0002028c269850b0009007e000816f006d000601b8b8b003e142c000401f803e00dc2b580a2803f0004283801f00b2333c6408099014e0b9c090843e814f141c08d8113014e2d545a681db0d29029e28585a48133333c01b82eb05ca046c0908615072a1a141f8850b0a060c7202cc01f0002141c01b8ccf0d461ab422c843f0226016400a82e31881016626f81b0803f333c0008507003e139402c866906ca0bd4285812280b3197435683cc803f00042838037199e1a8c356843f0226007c1fa84df06ce0aac15b83cd19922d24096844b08da15141c0401f999e1a8c35682e50a92185426f838106ce11841e64001806e2e2c01b8001014e2dec61c801f059615ac62081130372) (ReplayFast.packedGroup 6 0x19ec2e38b370042056401d8e53019903f6667800b024230e2007c00f182638a205dc18f07a100a60148c67001500a6014800b059602ec63880d1865a03f406b40bb80160b2c0008e13024a03fc2b5825f0e0e2dec08986b9187202ec1bc80d081ff03fc005846f000200a470984f1024a10ec1c18dd50b3502e62d1832c8053140401440ab96f6002a050c30305f6062413d40298016028423782cb017215ac5bd8c3903b202ac0188029098e346a068c1c9059615bc2698d1b097207b40a340ab8016028423780b9187207640e48b7b0226046c0008e130596153468d84c3017a0344055843b024a0e0c35c810b00fe107451e8cd10a2a1c3205cc10503920284000800b1c26199405c8383147a13c2018c113023600c41bc843a829f2cc4647412182420fd206bc2cb169e076406b85e103fa0c0a096c4df0465041661c800a8143002c16580a11ae203fe000800b05960b940e480ff0b562e142ab87d281ff03fc29f85570b5207b207fc571170a19b432085ab192216a2050c00101fe2d3c0e480a10aae17bc38340ff8002049438340f58976135a050c5710cda19045c285b1192217ba00fc01f014222ea072cc81090a37cc6578c9a8143007c05040d781823622062c0c5040d034604085210b8103363f08d910fbd02e6237843a810706040f4407f8306068c25b404180fe01040d8407f95c626b41d58ae680c738c40518c87094e121a020c3b1074626ba010c85710622104193880a803b077c056814f0a35003e71185970c55002e0078dab003a141c005800f003a140406681dd03c2000401084dd02750086006811905ce36ec16281370f3a1f843b086030fbd007600e82cd1ae2003a00ec00f003a01fc010401d803a002c007804108fa018c041834705ce14342a383c50aee121434984a907dd02163ea85130fad020e08c800e80c702140724041803a1464000800d1216018a00ec00f1b52002c06682e31906003c2a480830042007406681dd0a060b8c26f80b901ea01045578265046d033662c800e817f14543ef40b9800202e2005c00f0016020401082cd1c1a02340a283cf091102e607b86b101ad002e007800100163354010400b819a1424000800f019a034405c80ff0a0200344858029017e0e0c08c843d0d5a0b9c6e082c5026e002c580404180822a5207fc0cd0a0e003c0668509000202e4280800d01fe137405f838306ea046462c853505ce370411682c5026e04b4005c00b12de145c4b8400b9282002c082863f064a145c333412d95e22be41d489b6820b16a46ea897481ff000426e890b0a020032079c4bb09aa323426640cd819a003c0f980fe81cb326c24240cd819a003c08c83470a19033600e802d005200bc05c800f079e03cc282824d018203140da849916e202e41e7850501e60994017824d016237fc26f8ddc817302e461d800f01720dd405f4085810a0dec01040b98172141c05c85030a3102e600780cd017203466b385471b5102e600780d1019a03dc05c800f000203fc5b6859f02322dc4072816681ff02fc00740f7816202cc28f40e59a561b0424240cd801e2db4000800f19aa008406680d183ba3162066c0d1003a00b400780010902046405f82e7019a14046dd854708da34a40c3859f0352059a066c0cd025a115c0b340d781ae0a5c14840d78a3e16fc10240d1801e0004240811909be0b9c229854708da106c64a851f0162168205cc00f010a00841bb80be815b035c1a689051265028619f880a81330f3c1c040698c9e28f44b9406795ee0ea4577406389be0f5a01dc8bb0112252a01ac239051e08d200fc345067a2102008c4bb0fbd003e033800f02be1ac407384b708de003c35880e700022e0403480b101560194033847908fe16bc00882cd169e31c41958e0d0392076411682210a42044c21c824f0a06130c28080ad079e06d42a9838109160e3c00f8ab914ca178c50c401f813215c433686730cd6190430e8631076e04142668387089a246c1a489448023003c3588b81016203940088e0d03ba151c00f4011801e1ac4033847f01ce000405580e502be004417282e703b208b42908113006a1404259853d001a122c28787e10f3a1d843c587ad059208f4534401180ce11fc00082d10076141c280800d1c520ee43ec87610e621eec2a78387002100ee00786b1015601a420882d1006b0904090850c801f019c00080a1059a2d3c70681d9006a03442bc8a2b04560b340d78c71037204245a781c90102148421d8023070609c41ba850d0aee151403183db01f618d428f84ff0476003c37280b900760bcc4c283ab14b502e60b480b90f121e1407b8782801f003c0ab40638aee154c25884b709161074196813701fe018c0b584d102d2164a0b5c7290eb217143d9416985de0bc452783ab1305018e3c4878505d21e0a007c06304a20d5c44f8913104a24342a7800e81a3019c23f803480771e243c28a930f0500d601a80a1059a38340338001007614042f080fb055a2cd40b5403b814231c40898081169e07641668067006a10ec224852106ea09c4011810903923834000803b07b618d426f865c819f108c2e2403b8aa60e0c25b841d065a04dc624845d092238cc01d87610f761714398403b8076337c54887a480772e342ad85c507d900d60508b4f03920b34706800102de00d42838501001a))) (q (ReplayFast.packedGroup 6 0x16f42b582d3000906b60da80490ade06b43cf41b98b6a1c8a0d6c1ad036b30e405d41ad809207040d140bb809202ec067414790020e8437c40bb809202962b7805780161c3a024c0f3009202ec61c8582809303cc05280bb1872012402b83150ed1015e43683430fd9012602b80bb187202940798049035a0c5408581b9028e325c123823b0ee606d403e4147817601240528057035a30e418a810b0372096421281c50672051c46941c5814a02ec61c81ad062a012402b810b03720964212881b028f15544008515028d06e618a8c3904ae23dc64b824704761dcc65285130caa033433082170a5106b602b80bb187202940798049035a17ac0dc834305ba1fcc28284251c221fc20dccc390bd606b43f38871067221a464b850504761dcc0dacca51a9613e202bc0bb1872029402482b502a634d402b8368835b21bc1a187ee828f063c33140a581e601240a380bb18720ad412a83530cee02920c7c4bb0c7a190c6858c90814b15342c786610d1a029418a876c814b221c34d8697014a1d120a3c0f30a9a02ec61c86810c7a088418a8733035a1d1205dc0f30176077a091c1c5024504160e981ec81ff002c3b640f381e6002c07f8147020a23941a18842828f012400580f308ee212c1a188f0820b03cc00580ff07f20954104804906a63444339866b0b222cbc08281470de623ec37881b8828f0d0c28281b4820b03cc00580ff056a0fe207fc049031e03ce55980f2814b14544008b9d17ee2f7405240f381e6002c024810501e611dc02487b10a9a1a0431e8049028e03fc3ab414799b60124079800b020a11dc00580490a9a1a0c31788e30e4e225c47b808911c60e1c0a340ff870e1c02079c707041201241a98d110ce619ac2c88b2f01e60d0c1a0872719b607f407f88470da61b441548505108907f668886750c7619cc2c8800b07ee1b3436780c90ffd03fe68886750c7619cc30e866d0c5219040d740f39a2219ac59786730b221c1c005820906a607f407f80f30dda1bbc473825503730aa4282877281ff344433687070016012407f8505037103fe68886750c7619cc30e866d0c52190400581af01fd07f615a87070016042a0f4c1d31c2d063e41e8706809307a461c820f009207f42a6818f062a1c643a483430b1e18342828bb6831f07a461c8049041e07f42c1854d0eea14143b9860d0caa163c0c7812283fb160c0fe83150bda1ccc111873c83fb160c2a6877502161d3439a87690e3a15ec14e81cf011217a41334049956607a461c810b03fa08bc0f48c39045a042c02481fd041e1c1c2b783ed0ab62e3404481d309be2842116c1e91872042c0f48c3903fa08b2119c4bb0b9107f60f48c3903f9083e0f482b51872336c0fe820f02a614040c3420f83fa160c2b78233062a1cf42c0820e84671c1c2ad81c10ee108be2788706845b365c38342218e6a1dc4516874c832b3124640819483fb11e42ed41e983d207d600081de83d307a400581f483d3002c32c81e90406088411685050a9a0c240fe8786845b0c243be874f0447074c5e8422180161c1c23785db1b2d080e00585d883fb163c30641f59566042a0f9c3090ef907a605d81e199b6077e46f8a090ba5071e21e8531038e10ea003c8a7000d02ae25d80aa82db13140b641dd80161a720ecc413054905ae2af81f481af035c5ca41238e3a0ce43b2400f8246003c0b541c586860cd439041b98c8235843b9418f8a0a1dcc64b823b04d62d4c1b583b9031e12a424241b59096214c27c8850835f0a8c0d7404999fa012421f41b18a2a33a20d7c47719c210841c38d61091a0f7430883b483530c4c3b641a38a861e9a0ccc4750c4a0c4c3b541958ad60dcc13e852483232edc3b9418f9a6a062e21e853109ed062616986e1030e151468d418785a6325c5b180b88307060417d417f8b160c543a6416b824610fa0a9c5cb0b9e0d0c0a941699c4610ea06ec43d0a6203720b3ccd91c8a11e406ec09d01ba04720afc189090d01f603e874882b311dc3b64007800e225a0a3c42307c504961a183410ff1048e04e83d081e703cc409412188ee24aa08dc47711ed042e085834306821c6a085c74d068a1c72082c47701ff03fc4018341102d03fe1a28343112d03f66b7877281e70d141a18892815b02b41c8851a8177000405d40e58e860c5c3d240d780162ffa014c0290ec1034661b80cf94da3822066c46719ad02fe3c1830f0e8502f60058252817702ec18b8dc68177002c2ea40ab8aca07c46c68a2c8147073c0f64099847a282a040c4bd09822222034c00b0406352472440639bb61d02014c4770ead00863a084730e7d007e23f8b768017007c0058b7b18ce0b3401080d0803f007c30c801f020a07640f080ab0226048a010c503003f007c709800a803f007c01082cd1c1a0cb40a480d70015007e2808021169e07640f08c710226020424b83cf09120004031813700520b34706801f017a04240e480e501320e0c0348a3d12be215406788c2814302fc3f140638102044c05e8d8f0015008600580210ad2018a010c021001615ac031c2cb0156044c07e80ba80770e4407940218002002c63382cb0052039405581131806028c1a5843901fa02ec08280a103fa0be41108223079a028c60183b90212344c031842d0896129c0c581370042153c4b8896f127e3642010c1250d06) (q (ReplayFast.packedGroup 6 0x190c3488663011504a6246817a824f157428a858903c61a22092c54f0243145466841118c9608ca045c5150115043e23880da81f32f6c36d40db8abe12346e28b748173256419d8900811710a45ce4025884e12345b040218a3210bc26f8193164e256c345896a8027375451e8c630ee6074c46240078026001c2a785890c8a004c6488021070e22f2009c54f0026318c464402183a6132468a88e88027153c32b8c631201001e1c38960800b333c01080010042001c012808b18de079400280130216021c6ab85030321022e0108007004a022c23780b598de059c05a843b087a17742988213005607ac1f48004816b0b4c0c480b906ce140c10f80048117001c01080250e0e31bc085408783a6374a003c0210002001a014c1d30cae2f0c06340138e9a0c543994007800e00942b78029000e11bc21d83830cae0562003c025000e079400980870009004e0038d110cda00946bd801302fe1c1a009c12709561d92003c025000e004c043c1fd0a060622009c007004200946bd808b0ad6140c05d84fd0386141c009875d024a1d7a009c5071a2219b41e981270ee6049432a8c5b024e182c46a86f7047a12f432086010caa133468c838509de2d4c0ea81cb07060ee4200843b087e121424483bb02222fcc09b815d0c46021c19480f90025022e0108007004a022c688866b165e1d5c3aa8cdb0ebe370c3ad408b9a2219b4320855518ca15bc2408d7701b60e0c0fd84d1016a0724280812c800f00940038005039213f46c9855303d600ac08e8495087d001e0128d7b1a2219b433986750c8218a430e863b0e0e001c0458605035e224a045cd110cea18ec339861d0cda18a43208341066e022a078c1d3018f153c6c14021821e031c00580f1004200943a9873b02de073c090843109a5048601287a102de11d4383410f818e03c40108025062e196c090856b0596002c7228cd909a6044c1c1810f1baa1d1a090c31700161cfc23a80250cb61c1a05bc7530e7628b43d34021804215ac06382cb001600942ca4021818e002c012854f0042344433686750c7603c40dc80b71cb21d4a05bc54f1cb202da078ce13018f03c401281210ea6031c26983830cae1d9a078c121033203c2093c641024e36643804121804a041c063854f0242134c1c18c6303450486012810703321c1a078c0250ea604843b340c781e2031c01288110ced04861a081e8818f009407886771af608fa05bc31710c2218c25187e4816b15c433686411ad61c043b9407d8252198a018c8ff0ee5009603e8031016e30e400580b50596009428e8302806301f461c8b7b03b60b2c0008e13001606e40e48505018e11bc21d8031070615ac51e833f0c49031e2aa8d110c3e385c336833f0c8205c203ec0c702420ac40a384bb056a01f414c85150a52198433186410cde132c0d68d10828f1d1418a877082430d9c063411f89b2113c0f7811e818f04840a381a30a120d442ab84d30706145406386db02ea18fc1d3864b036504862b781a301e211dc0904147834612ec0cc81470ade141c6af879e828f06640d184bb06a22e1c33686730c8219442c881470db504865c3866d0c8212ec68a850b0f3d046e1228db88043008418b894c80e70a1c03940f183521e8a064c0010191036e0118414819300e463781df19b603c41a980db0bb2391c01c814d1a2219b433986750c8218a430e85910c7603240d7876881930c240f986a50d420322078c03903c231bc28180f081fb06dc11840f18bb203f409280db88ee391a063cd110ce61644328866d0c82155425d86db100214541d084d4817705f4691846a814b02ec215408b91a206bc467403980720294067403983ea022c2818ccf0a0e002c063812106121dcc01c846f0876046c1c18c7f0b6e03c201cc00b011600e4281812106121dcc2838353063e036c2ec41218116333c06386210241031e0d083c3018d04f61088c8e81b7344433985910cda19542aa861f0a262ec46528527042e036a090c08b0a9e142c090412599622ec2090c00b0aaa34445c2866d024a203472c888c8073022c01c8503001900e60fa808b0a16002c0458153036a048418481c50ee600e4601870708de0fa421d4121801604f40e281fd08de177421d812107720e0c23b8c7f12510716281808a836b002c0a9813d0116071418481b50ee6127c01c8c0307721c1c23784ed08760e0c63f41fd82a61c1a0e2c00b02a6022c383846f1b5e090414241b58016054c04583c90e0e11bc2ee41ad88de37a209ec507011502ee1258436811702ec005808b000206d2045c56f0176002c00281c9035a00340458bd1027a0dc41668c60836b06d418685e4836b3724486413d8ade022c09e830f0ba106b600080bb835a02ec0f941ad81761da20b6c04f1792047206cc09b1c3902ee6f380bb000a07240b680d90ee600140e48cd71aae190430681df02160ad4101416d86862f4206cc0d90a0a042a06cc00503922f4205dc71d06121c7a024c2d702d900160da80491cae012405d81ad000a30e41b14005817630e40d680d906760cfc00281fd1029001602481ad01b20dbc38b80051ac2086c323842108ee18ec1af84a481b301240d680d9038a07f602481ad10220e1c2b185050e2d071646d83431069036602481ad102200142e185050e2e108410585b701b1001602481ad0176) (ReplayFast.packedGroup 6 0x58a01bc9af074e26c2009cc9b073a28bc25a40099c9e1d82003c54f0025001600380050d79001e0038009000a002c0008b8b007d002600380090016001401b803f81ca1f6201bc2cb001615a45bd8113016e30e2004c001000f002400282830012001c002803f006e350201fc5830fb1002601f800504ee2e2c004405983ae09d2004c059000a395c00482b5000d016602c80098012001401f801f04ed002600280870f921f5c3d98425000a1f243df84710fae123400487d2810f142c003405b884e002201fcab3000f00fc0028e57000a00fc2c1800718de016c01f80f31b2604b202dc00718de001c02d8c770312065202dc005007e1efc00380b50a0611bc68886730ca215543ea8d790fa501666b6808680972f3c10c804b047100fe0038005003e1f62003c00700b6001c02c8cdb007e00143eb40998abe05fc6c54007800e021e00287d8807f00fc00287c880b700142c14059800a395a01fc427000e001401f88fd08ee32a447c403f800e3544002803f08ee1f6201fc427007e0d0433b812112dd00fe4608ca91185004624680098942322c5fb4007800a001c00487d70ede15443d280990fa500260028d6d0505001e0438059000e0d9c6a0822500b60aac15b8369181a061405d40079a820d9c112803f06d100160038c3901b600240028e1300221eb419f87308023072400840db8002001a05cc54f0cf5001e0038009000a1dda003c007001232ac05c82b5000e0024002874b03a21d841a08011802207b2066c34101e102e60048005019a1f8c004800501721f7a066c009000e00143a540098ad233b400440b98aba14540c786630a52085c09e40998676049a004c0990a12002205bc2fd0a3a0bfc060812e813302642b48b8b0596045c17f4099813215a42bb8b8b019a11bc00380b90a9e02dc188810701b61daa05bc46f000e1e8405b87a70abe123431f84bb072218c4325811e819b001c30480b90e762e2c2b4857708de001c2a780db0e7d02e63a087a306221db204cc009010f339c6a0406f8e821cfc3a2815d0e79016e09582fa807f060c0b84031810e1ccc0e8874c801335042708007999e001400580070012336c6b68ca11b46016c0b782470fc20b4c05c80310a2e362c346865516d208ec0a283308063122c6354009800e002c00280090062368c02d816f05a6091c3f0805b02de1f8c05c8511007e0b7404c88e080b70ccc19a88e08063001c004800b006217fa01fc51705860332018c007001200fc02d806f006102661aa835d013100c600580310ece0d541ae877101332e4465c406f800e0b4c2b4833b05ba053c3d3403f807e091c004800700b7002c51d403f8012001c005823f05a615a419682ff171637f2004c00700160014004803f1566016a01fc005000e002401f800b08fa057c6378ab302a500fe005803f00b60ac41238bd3028d016e5068c6f1b4a208201fc00b18de01bc282815280132acc0038009001600145068137007e35ec410403f800a0d046bd880a800f00fc04c8ab3000e00142a780dd0312016a06ec007000a05ea003c01f000d016e33d86530fc21e743f1849d0ec100fe66d8098800f001c04c8009971600246a0836916b2043c0c0814c801316346a0805b02e1001e04c8005000e002464b8cdb0476064c505896912f204944ba40098132336c0038099000a00fc004819309be14642d3854f0b1e1a3400580dd0ad62acc13e8e290386345c1dc848315aa122c0a88a8b0b0a0c844a14009800a064c0048c03077205443f0403f800a001c04c803f000e001401040078a06002c0028505000d05c64cf8dac81772acc1b380bb0a19057e5598186829b016c17d403f8a0e057c28580bb0ad6141c6bd814d06a6002c10481c309fa14640c984df15c208e45548ad504f22e0401f8a2482bf120410e85190326137c594412d83d60364015811d087d043e23583668077074c01d409981322e2c04c856919da043a08bcdfd02be029a087c0991ada045c08781710a9e05cc04586db070610ec237812d0e2a0d8433e41718f521e8c0b887a082e71f6c3e587c102e31234213855f0285043e2a787ab0f8a043c3e7411781322e2c04c856919da045a096c12d0f79059e2388b7e822f02646b6850302ce070408b8947129205c44a241678a9e1f2c3da85890b1e18b431b8421070e0f741dc84850916128423887c0822f1ee409687ae8133045c04c81730a02045c04c84d3070611e400287e30fbe12ec36d863f165e192c5fb86f9091607fa04cc099000a1f1c3ef816702fa1f8428b855f0016096c245857f02ff1a3c3218d7882fb14240bdc5030016001a0b3c0050f8e05fc00287e302fa1f7a04cc0050f8e1f7c0bd800b0fc2059c28b816f013236120bdc7c7001614043ef854f0fc605ec09084230f3d059e2af854f0fc6144c0b3417f800a1f8428c800500161f8c3ef85170f8e045c0bf879f0786137c1ce83be82ff145c25d8cf282fb002c28a84bb02f633cc3cf417b98da122c1c8817a82e3153c279416f852a24ea0b3c59d0b6e054208bc117001600143ef81c10a0e1e7a0aec38704020a8a08bc0050fc61f442a7842702421f7a011c023082a0e2c08b844082b30e1c6ea408b8c7e190459786610115051e1ad88d7068620c209bc137113a0cdc46b413786820cd44584125884e0492096c2330ca2)))) (q (q (ReplayFast.packedGroup 6 0x2ddc04080cd125a0c1c444408180a201bc2a88c7916ee029c442888310ee020419a816a8103029c2bb8051110a219463c8883056a1d242468b7710ee151c43d8c61111602041618b32814f01440378d950aee154c2a38c7916ee029c490892d124e228c24681d1018e2424630892f1bae0ad449840c7866a031a053c30700dd018e028806f18f20d0c1a083350b72201c4558503014d014603782db18de014402ac50b038d0146641843b00a231bc03782db18f204740158e1d1bbe071c1b4806301b61f4c02a81d301b9036e637806f05b6071c054c3eb087501d603a80db06d9012e054812b0095035e3a4878906161eaa029c05301ad033e2388b7c817f0c1402340298f2e00a43c780bf0a0e1e6a01cc4bb020900a63cb803908de00a43c984210f2a1bac15183b90c8e04e424240bf807200a43c98125017e123423d8790817f00e4237802900b61e4a01cc795028e0044014879308760e0c32b87510a1614143c780bf0f3100a601c878d0052033c51d4039824a11fc000812516ee1de42b080290022048c1a08b6b1ca21d44282841d09161e640a180390f35033e0058145006100a60a380110296049423f87950052033c092414b8f1e1e541c3814b028e004432b85050ea1052e3c7879902b21e520a3c00b000200c43c68145800a0c2c3bc413b99ae392c018800b03a6004209cc63b09163382092c79d000a04943bc40bf817e1e7409c879b0a2613e4330865f0c822cbc12187910f2a12f42658383104d04e60088795103a14243a840bf809613a40058005001a02fa092c309061e0446008800b0061033e285805580aa11f43aa405580721d7c23f875b022218fc6f486da8073142401c84dd00620014183874e806304e43a1854f019e1cf4340863d006202f400882df024900c606780bd0022001439b82c7026e1cf409c87430e8a0a8c32485fb00aa0b843a48509006104966a68742819f02f409c87430a9e142c01886810c7a32443a240bd80021cec06780bd027204ec3a487431c1e1a340a28737069204920a2ce13019d04ee28387450e861cf409c81c0819f0004067874b00021cec38c81450e861d242a78b8b0e7e051c3a084e10275051e238829e828b000439d8743028a1d12054c005015104e609c80010e760ccc39c833f1b561c6209cc01106860d0419a87190e661ce43a182730e7a14143a385090e861d2425e8bbf19e501be000801080ab148c0a383d30886015423f806e80ab1d2425d814b0a2a10ec1c184cb00aa18fc20e8b2f027212ba0a5c3d30e921d04140843b070605d20a3cb8b0e7d051638c833f0a0e070439e4141800a23ca054c56f0151033e00280ce80af001402b4127800a324a081c509017903fe4da82151571036636d86410cc218fc5978515173a05d45fb8aad069e14a2068c48907d200ca064c2e1000a0b1c3c540a9819202ea00fc56f026d00463b880a91716007c3ba80d10eda109c3b58da700210346054801f0eea11fc3b7877101a2159c21d876b0706101a068cced0151007e283876901a21db43b7804b0ee21ddc2ae84bb054611fc5c5863f0ed6192c1c8801f145613643b181f10e6903461e9876f0ed2012c3bb877102ba0342025c56f009503465c5876a81531ddc025c04b0175026605d8001026d0226450886710b6074c43a40318062049a036c0050f15018e0d585f30151018670f8102807700e401d80050fa2018c42780fe8077011c01c80050aea151c01d834d0f260cac1968b2d1bf603e201dc039000a01b447987cb011215d42b387bd0aa602643e680610f9e0ad43ab803b0f9101865ce8ac900c10266023806d0072001447987cb060e1d0466d87cf173a1a442c881b10a061ec2044c5150a2e1f3c28087cc80db01b401c876c80db011c01c800b0e820c2c00087a2809700140648658808f011c05d80050f1603243c14047800a00e43c086d90efe12340238789084e2d843c24047800a011c2808786808f001436c877f00721e0424680990f09011600280bb01921e2a01cc0050072011409d878a808b00e4068804502761cc2022c13b0176000405d8137156600e402287bb0eee1d843ec881d0a061f82022c045027600e405d82b50fc6108c3ec83870a0a05e43f040458072011409d8760808b0f4c01c80d10282012c09d80bb028a1f8c0a387d9057202241e9838701b206840368045008e283a06cc00b0472036450e4147801600e400441458282002c01c813b0012022401c842307e61f620a0c03902820c1c09d8039017600043bb414182761d2a01cc56f0176000406880050072045a09ec3050f0904de00281df0e161dda097c40d08121212068c13b18de02ee06880ba8227044c3c440a7828a0504053412d86a602ea095c00b017d049e3ac876f039a1d0a092c561190a14143a3411f83a632c413140bf800a02fa087c0050efe1cfc087830b00021e8207ac3e5029610bc04d8c131a4e320a01bc15701ea00da068c00b01a1021e04383fc822f001432c41138eea0c143d5410f8e7e0c1c3b5409f813e121a086c1bf0655041e00d8e3c81f3101417b40f587660eac57440f381ca18fc36d40e58a2a1584597864b173a0bbc07a40dd86322a8c1d983a71321036e0718d0481a30014068400d8192003205dc0050e1d02de0778c3d021902d607c8bf680af015c61b4087854e) (q (ReplayFast.packedGroup 6 0xed200bc005002e141c00a800f0002042c008838300420024019800f002a0e0c00080110216154403485f70f921efc27987d2804315443eb81bb0e01005e0048051001e00540198069002e2d640d28c1f0d8200842b980530136081c01482308043002400a8c1f001e00cc0d280290409005e0048051000200442a8800f021601a400a8ddf08720e0c019846f1802079c00b8021006a0e443e287bd09b61eba01ac0850fba1f2c67287b4804328dc50f81551531005e39587250e5e13cc3934015806a008421f800900a201a401a8001001e027400b81070ae600cc1b481a500f6007c0028487040e39346238149002a08c201ac05d06da007c15b8035008610fa01ac43f0012007c6a08ab3001e0004083816d00690176004800f006601a403d8367005339342434021962a0d9a007c009001e00cc21f806b06d1003e0048069001e350403080330aea151c6ef801f03ee2c6c66d80b900422cb4023802901020bc40334029808e0cac014834d136900964c482f1135d0086004800f1a8201a403080f9008d003e00480510ae6008400480691bbe0e0c000803309c208240fb80051636177c5d48011033e0d9c158822500ba022c00787c90fae1f4c01287be801f074c3af800f0eb5022e3a781d30f05017602e87830f1235943c240858f9612343e0408194ee0ea453e40778f421e8c3d581290f4901ce2bb800880df000c08a4055801211fc037800908fe0152037c009001633ec2bc406d8c3619e2035c06902b6066c243848900d6025a032c065087901ae0608b7880d32e2c004406598fa10ea02dc907010a2bc457c83a715fd015e0de810c80970014089404581161b6a01fc4dd001100f63c183050f4900e605f80108063159c010cd67003d0036005800d017900260258008803f0034018400f80420362006c005001a01a400f400d801a00e410484e0801b003c01e82f3041a00341048005007e034c524806b05d6004201fc00f007a0bbc10880ff04522b6201ec00f001a00140228065154226ac07c8057151a2eac518803f04aa09b450980cb007a37ec543403f808a01941048aa103ca000401f4057831a0da401fc04500ca2a844d5820900720af400680ff007e0042022c00d002201144d08209000a015c0358c7100062ae202bc0f9001d0116000801e807f09a40028c5f000500e600f8001001e0c3c004800f06161e945c587a714f602ac2848752801b0c54006401f84120112007c01f0072003c104800501ae001408185090f061e1438f80770e9d007e00f856f007d00e600f856f001a01ba00fc20900da007c1048038803f000400f4045803e00fe00680108073011401f400f8a4608242708046801b003401c8005060e1e0c007878517161dfc0ae85070ef900e60078005060e1e2401c8051008e15cc23782090f0a016c012848b013e043a01cc209024d003e1048127060e00140198780801b0c1c036400980ae004401c8009001e01cc1a08343066a1d843988125001a31ac6f2848102d101ce04780390fc2064c03983b902a21f62039c039011e015c00885510326121424580730b39003e01c87e100ae00443ec881d0a161d82004c0990fc6015c048800901021eb401c86cb001e096c0ec848f0922124c24482d903161b041b6409980121eec01c87e10a261f6425e8cf2801302043d680390fc2015c00880090a161d843ec813f0131002628580390fc21f64051805700221cc41a1876100120282051c0390fc2042402b87d9097a33643e3850b0a0e0024266863f165e064c2af80d50b6e15fa050c0c90bf2191409d4099823e00a201cc7d900ae004401c83410a0a1d8201cc08f007101ce2b0806c807300843f1805700221544340863d1c1e1a34330864d01021b1c3ef80a1173a12ec2ae8d5d0242135c5fb803900e614a2048c08118de1eb2047c0810f5a336c02b81368103015c0964077868a020202bc00100ad008601080050d4a1aac182830b022100ce23f80508043000403b4017802e0a6a006c08f001a10fc0b280910a0a00ca006c505011e0034068843a801b1424282850b171611e401081190019023e5c5808f02b6028c05d408f8162023c04c83670163023c05d400d800a003408b409985620262051c6d50131022608d808c810312ec0514039868200e203cc0b117e901d632e8ddf01dd01460008011087615e403a805116ee13743c183070e8501d602880790fad014603c805116ee1e2415a836716ee31e42bc805109ba01d46ef82db03ca022429d80dc80a315e4183805109ba00c2028c307058e014425d838300f236543a48081099e19242fd82e115660d0403c875e8103014425d838305ba126a03cc05108760e0c05a80f318f21efc21d80790a46122c24687c9095e03d4242407980f231e43df407980a22fdc34786430c6602d428a85770aa601e41c880810df102d621d838300a2031406380b502ea122c20e84ae818f2ddc3c140c588760e0c0288c7916ee14540628cf90db5031648f8025124902e61f5842e814f2f8416e80e501710206179854108a1018e1cd839d005e0312028cc791b2a01bc02880811456029c0318ab3118d018e63c806f00a202045158d95014e031c2a88063084e033c3e040639566018a063cab3117d029e1a080a701e2259a053c3410aa203344b2896d091a059a040c06f1b2a) (ReplayFast.packedGroup 5 0x140038703073a118c0134007805e020400980311ab60054003802303cd00c60478016800f001c6dc8249032d004e0178081001a0144042801700fe004c0c585470002140c27d402f810202a431a4027801a004400180871ba2017200dc30511dd001e0178027003600c2000c00101ce005400384b703ba002e0258011084e01da000c00b000200fc00f4001805e006c013800107be3764000800b09c2010402b82308083002c29b800b09c203b400384b70166002c00080af004e08ac11282b300920234006802b00361562005c02f016e001c05980af013601a403a827f07ca0162000c00b016600bc5aa80050001002e002802f00ca001c13f80af003e00fc034802b026a002c059802f16aa126402d8041002a012c0088003084e0222020c01f007e0024020405b815e02cc034805989321212020c0b3005e2d540018040800f00bc059800700d60e7a003c0e301d6001c0348074800f03ac0718071000e00bc00d898d09c1001e07580e3005e02cc034839f00e2006c1c680e901be00ac013806d0122016402d800b00d2038c0758075007e03dc038838300e6151c281832b000d0226043805d060a2472003c10b00da001a02dc0df01d200ac013802f016601a41cf80e301d601d4038801b071a00fc036809100b203dc1c1800b033a07e40448503000f001c02d409181c603a459680fc811f151c6b8406f886a0bd41304001800201ba02dc00100b50076000801c81170004056404b8002012a004c0f5001101fe000807e8113000411f405f8002017a042c00101f50206515800880070004001407b800234aa03bc001028101b65bb800880d731e400440678af20022030c00112a1017600087a080a700044a740518002069a026c0010f49010e0008722807b00043d3403b8002244201ac00112a500ce23f800880630294044401580020024006801f0022154401884dd0a1228ac00a803b00721d4c23787a106822df2018c001001a0044002804b00620c143c280690efe0e44019800100120034002801100620c143c2804b005201a43bf839108fe04a40a04031800200343d3804b000a01a43d08391006200ce01085f1162629c42238b608063000400487a700d21e841c8847f00ed00a60008005007900860348ddf0875004e000800900d211fc00984b700fe062c0718071087a367c244401799da002200ac0310011003e2ae855f0f810006000800f002a005c592804d1b0e03841b240018002005e559801e8003002400a80010066007c66d80b88003007c00b800119b61d7a000c017001200541c1800f00a20004019806908de1d6c3ac87550eae042c1c8842700da))) (q (ReplayFast.packedGroup 4 0x1c01c804700ba0e44001806301f1000e1c98a76800300340008069003e004c005804b002a332403c8e01001e000c00b8487090a04bc0a48009087e041c08e8207009e01ba00bc00d00220004009800b009600a400a80691992380400782730005003e034800f020205dc63687da802710bc0f38014800300cc00f800500d6005c02e8013000200f402683910976145403e8526802f0004009800d00220cec2a881210279004e00680810095001e01c803c80030034040841d000212dc0054001810200340348021002600140118001087a10ec2f98383002e001c04580371696021a000c07b0001005e000843d002e151c059805f0659004e0348081001a006c017841d075a00940028007004e004a012c067003600bc1d9802105da008c1ff8227004900be000812f0029006e010800101022bac00d80151696103c58c857d1639006e01080050002008c00d800d0102107403d8027800a12bc025878305aa1e12011c0690105006e53982f115d5004e23880110026006c01d8061014e014a00dc33b060a24941fd8926802724ac1828034800f01743e08007008a017448f830511d9001e02e801b12450006035802f010200340038051010a01b403f800101d2038c21e8055040e05b41184007800e067421e843b00be12241f48d9e800f) (q (ReplayFast.packedGroup 1 0x4cc061839f0006006401584bf08c6387c64f800d003a281c008871f060a010a001c001026204cc00c80af0126142c04a4001801a01a400f8001007e) (ReplayFast.packedGroup 0 0x500d200042318e1f193e05840008131005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21392 : (runProg 6 (evenMask 217) (s21392,get4 s21392 0) p21392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h106 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s21392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4928,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u115 115),Z6909,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u7 Z1993 7),Z3591⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5145,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z7288 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2293 u76 76) u100 100),Z3876⟩,⟨⟨(R u65 Z424 65),(R Z5410 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u92 92),(R (R Z7796 u52 52) u95 95),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 (R u118 Z2800 118) 126),(R Z4350 u115 115)⟩,⟨⟨(R u71 Z736 71),Z6726,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1706 u105 105),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4950,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z7029 u52 52),Z999,Z999⟩,(R u36 Z2041 36),Z3663⟩,⟨⟨(R u7 Z306 7),(R Z5216 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,(R Z7499 u52 52),Z1203,Z1203⟩,(R (R Z2475 u46 46) u64 64),(R (R Z3989 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R Z5476 u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z7835 u52 52),Z1461,Z1461⟩,(R (R Z2877 u115 115) u127 127),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z804,(R Z6816 u52 52),Z804,Z804⟩,(R u36 Z1819 36),Z3382,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4989,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z7202,Z1046,Z1046⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3776⟩,⟨⟨(R u71 Z330 71),(R (R Z5298 u114 114) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,Z7613,Z1232,Z1232⟩,(R u57 Z2518 57),(R (R (R Z4031 u12 12) u76 76) u115 115)⟩,⟨⟨(R u109 Z629 109),(R Z5579 u115 115),(R u109 Z629 109),(R u109 Z629 109)⟩,(R u62 Z1518 62),(R u57 Z2945 57),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6861 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1898,Z3447,(R (R (R Z4871 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5064,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z7261 u95 95),Z1088,Z1088⟩,Z2233,Z3827⟩,⟨⟨(R u71 Z363 71),Z5350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1313,(R Z7732 u52 52),Z1313,Z1313⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),Z4211⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5745 u115 115),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u28 Z1623 28),(R u63 (R u57 Z3031 57) 63),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z904,Z6887,Z904,Z904⟩,(R (R Z1949 u46 46) u54 54),Z3519,(R (R Z4899 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4934,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z6925,Z970,Z970⟩,(R u71 Z2007 71),Z3611⟩,⟨⟨Z267,(R (R Z5178 u114 114) u115 115),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z7390 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3880⟩,⟨⟨Z440,(R Z5426 u115 115),Z440,Z440⟩,⟨(R u28 Z1398 28),(R Z7806 u52 52),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 (R u118 Z2813 118) 126),(R Z4651 u114 114)⟩,⟨⟨(R u71 Z749 71),Z6757,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u106 Z1743 106),Z3321,(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4964,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1008,(R Z7059 u95 95),Z1008,Z1008⟩,Z2071,Z3672⟩,⟨⟨(R u7 Z317 7),(R Z5229 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1209,(R Z7566 u52 52),Z1209,Z1209⟩,Z2487,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z535,Z5490,Z535,Z535⟩,⟨(R Z1472 u61 61),(R Z7851 u52 52),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z809 u76 76),Z6835,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u36 Z1825 36),Z3388,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z7213 u52 52),Z1060,Z1060⟩,Z2198,Z3783⟩,⟨⟨Z334,(R Z5305 u115 115),Z334,Z334⟩,⟨(R u57 Z1248 57),Z7627,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2570,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u109 Z644 109),Z5605,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u63 Z1560 63),(R u121 Z2962 121),(R (R Z4765 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6867 u52 52),Z864,Z864⟩,(R u109 Z1905 109),Z3458,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z179,Z5074,Z179,Z179⟩,⟨Z1103,Z7265,Z1103,Z1103⟩,(R Z2238 u105 105),Z3854⟩,⟨⟨(R u71 Z368 71),Z5371,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7777 u95 95),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2719,Z4243⟩,⟨⟨Z705,Z5848,Z705,Z705⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u121 Z3048 121),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),(R Z6892 u95 95),(R Z914 u114 114),(R Z914 u114 114)⟩,(R u118 Z1956 118),Z3534,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4939,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z975 28),(R Z6957 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2016 71),Z3644⟩,⟨⟨Z293,Z5195,Z293,Z293⟩,⟨(R u71 Z1165 71),Z7440,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2429 109),Z3884⟩,⟨⟨(R u106 Z473 106),Z5436,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u28 Z1405 28),(R Z7817 u52 52),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2826,(R Z4683 u114 114)⟩,⟨⟨(R Z779 u12 12),Z6799,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u36 Z1773 36),Z3335,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4977,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1017 u92 92),(R Z7105 u52 52),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2078 u100 100),Z3716⟩,⟨⟨(R u71 Z321 71),Z5233,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1219,(R Z7598 u95 95),Z1219,Z1219⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z543 u76 76),(R Z5500 u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,(R (R Z1498 u94 94) u125 125),Z2911,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6851 u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1833 36),Z3422,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5043 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,Z7221,Z1074,Z1074⟩,Z2215,Z3789⟩,⟨⟨(R u7 Z339 7),Z5333,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z7680 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2586 u52 52) u54 54),Z4077⟩,⟨⟨Z654,(R Z5633 u115 115),Z654,Z654⟩,Z1574,(R u62 (R u57 Z2972 57) 62),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z879,Z6875,Z879,Z879⟩,Z1920,Z3473,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5085,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u118 Z1118 118),Z7273,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u36 Z2247 36),Z3861⟩,⟨⟨Z387,(R Z5397 u114 114),Z387,Z387⟩,⟨(R u28 Z1347 28),(R Z7781 u95 95),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2743 u54 54) u61 61),(R Z4289 u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z5858 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u1 Z1666 1),(R (R Z3092 u52 52) u64 64),(R (R (R Z4794 u12 12) u76 76) u115 115)⟩,⟨⟨Z926,Z6896,Z926,Z926⟩,(R Z1972 u110 110),Z3548,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4946 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R (R Z7007 u52 52) u95 95),Z982,Z982⟩,(R u71 Z2022 71),Z3651⟩,⟨⟨Z297,(R Z5202 u114 114),Z297,Z297⟩,⟨Z1182,Z7469,Z1182,Z1182⟩,(R Z2452 u127 127),(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R u106 Z485 106),Z5441,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z7827,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R (R Z2872 u115 115) u127 127),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z794,Z6810,Z794,Z794⟩,(R (R Z1814 u100 100) u115 115),Z3355,(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4985 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1022 u92 92),Z7155,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u106 Z2177 106),Z3760⟩,⟨⟨(R u71 Z326 71),Z5244,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1226,(R (R Z7603 u52 52) u95 95),Z1226,Z1226⟩,Z2507,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z620,Z5517,Z620,Z620⟩,(R u62 Z1510 62),(R u118 Z2920 118),(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6856,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,Z3428,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z7227,Z1079,Z1079⟩,Z2223,Z3806⟩,⟨⟨(R u7 Z343 7),Z5341,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z7703 u52 52) u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2637 u52 52),Z4154⟩,⟨⟨(R Z677 u46 46),(R Z5645 u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u28 Z1612 28),(R u57 Z3021 57),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨Z892,(R Z6883 u52 52),Z892,Z892⟩,Z1931,Z3503,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5102,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z7278,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u106 Z2269 106),Z3868⟩,⟨⟨(R u1 Z401 1),(R (R Z5403 u114 114) u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,(R Z7790 u95 95),Z1387,Z1387⟩,Z2757,Z4303⟩,⟨⟨(R u7 Z722 7),Z5869,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1695 65),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z943,Z6900,Z943,Z943⟩,(R u7 Z1986 7),Z3568,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4930,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u115 115),Z6911,(R Z967 u115 115),(R Z967 u115 115)⟩,(R u7 Z1995 7),Z3594⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5160 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z7298 u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u109 Z2336 109),Z3877⟩,⟨⟨(R u65 Z427 65),Z5418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z7798,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u126 (R u118 Z2806 118) 126),(R Z4531 u114 114)⟩,⟨⟨(R u71 Z740 71),Z6751,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1712,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4952,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z7031,Z1000,Z1000⟩,(R u36 Z2042 36),Z3665⟩,⟨⟨(R u7 Z314 7),(R Z5217 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,Z7547,Z1205,Z1205⟩,(R (R Z2477 u46 46) u64 64),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),Z5478,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u61 61),(R Z7844 u52 52),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2878,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z6827 u52 52),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u36 Z1820 36),Z3384,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5006 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z7203,Z1049,Z1049⟩,Z2189,Z3778⟩,⟨⟨(R u71 Z331 71),(R Z5301 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1234,Z7615,Z1234,Z1234⟩,(R u121 Z2550 121),(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z631,Z5582,Z631,Z631⟩,(R u62 Z1519 62),(R u57 Z2946 57),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z854 65),Z6864,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u109 Z1899 109),Z3452,(R (R Z4872 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u54 54),(R Z7262 u95 95),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2234,Z3828⟩,⟨⟨(R u71 Z365 71),Z5366,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1322,(R Z7769 u95 95),Z1322,Z1322⟩,(R (R (R Z2716 u100 100) u114 114) u115 115),Z4227⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5750,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z1630 u64 64),(R u57 Z3032 57),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z907,Z6888,Z907,Z907⟩,(R (R Z1950 u46 46) u54 54),Z3524,(R (R Z4901 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4935,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z6937 u95 95),Z971,Z971⟩,(R u71 Z2010 71),Z3613⟩,⟨⟨Z268,(R Z5183 u115 115),Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z7397 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2401,Z3881⟩,⟨⟨(R Z461 u12 12),Z5429,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1399 28),Z7808,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u126 (R u118 Z2818 118) 126),Z4659⟩,⟨⟨(R Z754 u95 95),Z6759,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u106 Z1756 106),Z3322,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4966,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z7061,Z1009,Z1009⟩,Z2072,Z3674⟩,⟨⟨(R u71 Z318 71),(R Z5230 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1213,(R Z7569 u95 95),Z1213,Z1213⟩,Z2489,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z538,Z5491,Z538,Z538⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4746 u12 12) u76 76) u115 115)⟩,⟨⟨(R Z810 u76 76),(R Z6837 u52 52),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u36 Z1827 36),Z3390,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5036 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,Z7215,Z1067,Z1067⟩,Z2207,Z3784⟩,⟨⟨(R u7 Z335 7),(R Z5321 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z7628 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z646,Z5606,Z646,Z646⟩,(R u63 Z1563 63),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z871,Z6869,Z871,Z871⟩,Z1909,Z3469,(R (R (R Z4884 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5075,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u118 Z1106 118),Z7266,(R u118 Z1106 118),(R u118 Z1106 118)⟩,(R Z2239 u105 105),Z3858⟩,⟨⟨(R u71 Z369 71),Z5383,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z7778 u95 95),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2735,Z4247⟩,⟨⟨(R u7 Z707 7),Z5850,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u121 Z3060 121),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R Z915 u114 114),Z6893,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u118 Z1962 118),Z3545,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4941,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z6969 u52 52),Z976,Z976⟩,(R u71 Z2018 71),Z3645⟩,⟨⟨Z294,Z5197,Z294,Z294⟩,⟨(R u71 Z1167 71),Z7441,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2431 109),Z3885⟩,⟨⟨(R u106 Z476 106),(R Z5437 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u28 Z1407 28),Z7823,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u63 Z2827 63),(R Z4684 u114 114)⟩,⟨⟨(R Z783 u12 12),Z6801,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1791,Z3341,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4980,Z35,Z35⟩,⟨(R Z1018 u92 92),Z7146,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2079 u100 100),Z3719⟩,⟨⟨(R u71 Z322 71),(R Z5241 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1220,(R Z7599 u95 95),Z1220,Z1220⟩,(R (R Z2504 u110 110) u128 128),(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R Z544 u76 76),Z5512,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u62 Z1504 62),Z2914,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6852 u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1836 36),Z3424,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5044 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z7223,Z1075,Z1075⟩,Z2220,Z3801⟩,⟨⟨(R u7 Z340 7),(R Z5335 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z7683 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2632,Z4079⟩,⟨⟨Z657,Z5635,Z657,Z657⟩,Z1606,Z3018,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z882,(R Z6876 u52 52),Z882,Z882⟩,Z1924,Z3498,(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5091,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u118 Z1121 118),Z7274,(R u118 Z1121 118),(R u118 Z1121 118)⟩,Z2248,Z3862⟩,⟨⟨(R u1 Z389 1),(R Z5398 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1349 28),(R (R Z7785 u52 52) u95 95),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2744 u54 54) u61 61),(R Z4291 u114 114)⟩,⟨⟨(R u7 Z716 7),(R Z5860 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1672 1),Z3105,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z938,Z6897,Z938,Z938⟩,Z1977,Z3550,Z4918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4947 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z984 28),Z7011,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2023 71),Z3654⟩,⟨⟨Z298,Z5205,Z298,Z298⟩,⟨Z1193,(R Z7481 u52 52),Z1193,Z1193⟩,Z2454,(R (R Z3979 u12 12) u76 76)⟩,⟨⟨(R u106 Z486 106),Z5455,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u28 Z1416 28),(R Z7828 u52 52),(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R (R Z2873 u115 115) u127 127),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z798,Z6811,Z798,Z798⟩,(R (R Z1815 u100 100) u115 115),Z3357,(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4986 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z7158,Z1023,Z1023⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3762⟩,⟨⟨(R u71 Z327 71),Z5245,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R Z7604 u95 95),Z1228,Z1228⟩,(R u57 Z2509 57),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z625 u45 45),Z5519,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u62 Z1513 62),Z2923,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z6857,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1893 u45 45),Z3443,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1081,(R Z7258 u95 95),Z1081,Z1081⟩,Z2224,Z3808⟩,⟨⟨(R u7 Z344 7),Z5343,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z7714,Z1288,Z1288⟩,(R Z2638 u52 52),(R Z4170 u115 115)⟩,⟨⟨Z679,Z5736,Z679,Z679⟩,Z1614,(R u57 Z3022 57),(R (R (R Z4779 u12 12) u76 76) u115 115)⟩,⟨⟨Z895,Z6884,Z895,Z895⟩,Z1937,Z3505,(R (R (R Z4894 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5110 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z7284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u106 Z2271 106),Z3873⟩,⟨⟨(R u65 Z415 65),(R Z5405 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z7791 u95 95),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,Z2758,Z4317⟩,⟨⟨(R u7 Z723 7),Z6713,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1698 65),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z945,Z6903,Z945,Z945⟩,(R u7 Z1987 7),Z3570,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4931 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u115 115),Z6912,(R Z968 u115 115),(R Z968 u115 115)⟩,(R u7 Z1996 7),Z3606⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5173 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z7300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3878⟩,⟨⟨(R u65 Z430 65),Z5422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1395 28),Z7799,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 (R u118 Z2807 118) 126),Z4539⟩,⟨⟨(R u71 Z742 71),(R Z6755 u95 95),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u36 Z1715 36),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z4808 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4953,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z7036 u52 52),Z1003,Z1003⟩,Z2044,Z3668⟩,⟨⟨(R u7 Z315 7),Z5222,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,Z7548,Z1206,Z1206⟩,(R (R Z2480 u46 46) u64 64),(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R Z518 u12 12),(R Z5488 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1470 u61 61),Z7847,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2888,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6828,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u36 Z1822 36),Z3385,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z7204,Z1054,Z1054⟩,Z2194,Z3780⟩,⟨⟨(R u71 Z332 71),(R Z5303 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z7624,Z1235,Z1235⟩,(R u121 Z2551 121),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u109 Z635 109),Z5599,(R u109 Z635 109),(R u109 Z635 109)⟩,(R u62 Z1520 62),(R u121 Z2955 121),(R (R (R Z4763 u12 12) u76 76) u115 115)⟩,⟨⟨(R u65 Z856 65),Z6865,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u109 Z1902 109),Z3455,(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5068 u115 115),Z141,Z141⟩,⟨(R Z1101 u54 54),(R (R Z7263 u52 52) u95 95),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R Z2236 u105 105),Z3829⟩,⟨⟨(R u71 Z366 71),(R Z5367 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7771 u95 95),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2717 u100 100) u115 115),(R Z4231 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5802 u114 114) u115 115),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R (R Z1653 u92 92) u94 94) u95 95),(R u57 Z3033 57),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),Z6889,(R Z912 u114 114),(R Z912 u114 114)⟩,Z1951,Z3531,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4937,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z972 28),Z6939,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2012 71),Z3617⟩,⟨⟨Z288,Z5193,Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z7421 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2407 63),Z3882⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z5432,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u28 Z1401 28),(R Z7810 u52 52),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u118 (R Z2821 u114 114) 118),(R (R Z4676 u114 114) u115 115)⟩,⟨⟨Z758,Z6761,Z758,Z758⟩,(R (R Z1761 u100 100) u114 114),Z3326,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4972,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1012,(R Z7073 u95 95),Z1012,Z1012⟩,Z2076,Z3675⟩,⟨⟨(R u71 Z319 71),Z5231,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1215,Z7585,Z1215,Z1215⟩,Z2498,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R Z5494 u114 114) u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u118 Z2908 118),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z811,(R Z6848 u95 95),Z811,Z811⟩,(R u36 Z1829 36),Z3413,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5037 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z7218 u95 95),Z1070,Z1070⟩,Z2210,Z3786⟩,⟨⟨(R u7 Z336 7),Z5327,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R (R Z7658 u52 52) u95 95),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2582 u52 52) u54 54),Z4053⟩,⟨⟨Z652,Z5618,Z652,Z652⟩,(R u63 Z1566 63),(R u62 (R u57 Z2966 57) 62),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z875,(R Z6872 u52 52),Z875,Z875⟩,(R u109 Z1911 109),Z3471,(R (R Z4885 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5077,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,Z7267,Z1114,Z1114⟩,(R Z2241 u105 105),Z3859⟩,⟨⟨(R u71 Z370 71),(R Z5384 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z7779 u95 95),Z1341,Z1341⟩,(R (R Z2740 u54 54) u61 61),Z4269⟩,⟨⟨(R u7 Z710 7),(R (R Z5854 u114 114) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z3069 u115 115) u127 127),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),Z6894,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u118 Z1966 118),Z3546,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4943,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),Z6974,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2019 71),Z3647⟩,⟨⟨Z295,Z5199,Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z7457 u95 95),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u109 Z2438 109),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z483,(R Z5438 u115 115),Z483,Z483⟩,⟨(R u28 Z1409 28),Z7824,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u63 Z2830 63),(R Z4687 u114 114)⟩,⟨⟨Z787,Z6802,Z787,Z787⟩,Z1802,Z3351,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1020 u92 92),Z7147,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2081 u100 100),Z3756⟩,⟨⟨(R u71 Z324 71),(R Z5242 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R Z7601 u95 95),Z1223,Z1223⟩,(R Z2505 u128 128),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z545,(R Z5515 u114 114),Z545,Z545⟩,(R u62 Z1507 62),(R u118 Z2916 118),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z6854 u52 52) u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u36 Z1839 36) u52 52),Z3425,(R (R (R Z4854 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5045 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z7225 u52 52),Z1076,Z1076⟩,Z2221,Z3803⟩,⟨⟨(R u7 Z341 7),Z5337,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z7687 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2634 u52 52),Z4107⟩,⟨⟨Z663,(R Z5641 u114 114),Z663,Z663⟩,(R u28 Z1607 28),(R u63 (R u57 Z3019 57) 63),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z883,Z6878,Z883,Z883⟩,Z1925,Z3500,(R (R (R Z4890 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5096 u114 114),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1123 u94 94),Z7275,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u36 Z2250 36),Z3863⟩,⟨⟨(R u1 Z392 1),Z5399,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z7787 u95 95),Z1358,Z1358⟩,(R u118 Z2748 118),Z4299⟩,⟨⟨(R u7 Z719 7),(R Z5864 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1689 65),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z940,Z6898,Z940,Z940⟩,(R u7 Z1981 7),Z3564,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4948,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z987 28),(R Z7014 u52 52),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2030,Z3656⟩,⟨⟨(R u7 Z304 7),Z5206,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,Z7483,Z1195,Z1195⟩,Z2463,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5474,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z7829,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R Z2874 u115 115),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z799,Z6813,Z799,Z799⟩,(R (R Z1816 u100 100) u115 115),Z3373,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4987,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z7167,Z1032,Z1032⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3763⟩,⟨⟨(R u71 Z328 71),Z5266,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1230,Z7605,Z1230,Z1230⟩,(R u57 Z2512 57),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨Z626,Z5535,Z626,Z626⟩,(R u62 Z1515 62),(R Z2929 u128 128),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6858,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1894,Z3445,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z7259 u95 95),Z1082,Z1082⟩,Z2225,Z3823⟩,⟨⟨(R u71 Z361 71),Z5345,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1299 28),Z7723,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2710,Z4191⟩,⟨⟨Z683,(R (R Z5738 u114 114) u115 115),Z683,Z683⟩,(R u28 Z1617 28),(R u63 (R u57 Z3029 57) 63),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z901,Z6885,Z901,Z901⟩,(R (R Z1945 u46 46) u54 54),Z3506,(R (R (R Z4895 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5116,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z7285 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2274,Z3874⟩,⟨⟨(R u65 Z418 65),(R Z5406 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z7792 u52 52) u95 95),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,Z2761,Z4319⟩,⟨⟨(R u7 Z725 7),Z6723,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1701 65),(R u63 Z3231 63),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z948,Z6905,Z948,Z948⟩,(R u7 Z1990 7),Z3585,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4932 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u115 115),(R Z6923 u95 95),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u7 Z1997 7),Z3609⟩,⟨⟨Z247,Z5175,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z7330 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3879⟩,⟨⟨(R Z436 u105 105),(R Z5425 u114 114),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u28 Z1396 28),(R Z7801 u52 52),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4599 u114 114)⟩,⟨⟨(R u71 Z746 71),Z6756,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u36 Z1724 36),Z3318,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4961 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,Z7050,Z1006,Z1006⟩,(R u36 Z2047 36),Z3670⟩,⟨⟨(R u7 Z316 7),Z5228,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1207,Z7557,Z1207,Z1207⟩,Z2485,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨Z519,(R Z5489 u115 115),Z519,Z519⟩,⟨(R Z1471 u61 61),(R Z7848 u52 52),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6832,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u36 Z1823 36),Z3386,(R (R (R Z4833 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5009,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R Z7206 u95 95),Z1058,Z1058⟩,Z2196,Z3782⟩,⟨⟨(R u71 Z333 71),(R Z5304 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z7625 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2556 u114 114) u115 115),(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u109 Z641 109),Z5601,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u63 Z1557 63),(R u121 Z2957 121),(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z859,Z6866,Z859,Z859⟩,Z1903,Z3456,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5073,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1102 u54 54),(R Z7264 u95 95),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2237 u105 105),Z3830⟩,⟨⟨(R u71 Z367 71),Z5370,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7772 u95 95),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2718 u100 100) u114 114),Z4239⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5838 u114 114) u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u121 Z3047 121),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z6890,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u118 Z1953 118),Z3533,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4938,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z6951,Z973,Z973⟩,(R u71 Z2013 71),Z3620⟩,⟨⟨Z291,Z5194,Z291,Z291⟩,⟨(R u71 Z1161 71),Z7437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u109 Z2428 109),Z3883⟩,⟨⟨Z472,Z5434,Z472,Z472⟩,⟨(R u28 Z1403 28),(R Z7813 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2825,(R Z4679 u114 114)⟩,⟨⟨Z774,Z6798,Z774,Z774⟩,Z1765,Z3331,(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4976,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,Z7075,Z1015,Z1015⟩,(R Z2077 u100 100),Z3677⟩,⟨⟨(R u71 Z320 71),Z5232,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z7586 u52 52),Z1217,Z1217⟩,(R (R Z2501 u110 110) u128 128),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R Z541 u76 76),(R Z5499 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2910,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6849 u95 95),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1831 36),Z3415,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5042 u114 114) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z7220,Z1072,Z1072⟩,Z2214,Z3787⟩,⟨⟨(R u7 Z337 7),Z5329,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z7665 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2585 u54 54),Z4055⟩,⟨⟨Z653,(R Z5632 u114 114),Z653,Z653⟩,(R u63 Z1571 63),(R u62 (R u57 Z2970 57) 62),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z877,Z6874,Z877,Z877⟩,(R u109 Z1914 109),Z3472,(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5081,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u118 Z1115 118),(R Z7270 u52 52),(R u118 Z1115 118),(R u118 Z1115 118)⟩,Z2242,Z3860⟩,⟨⟨Z386,Z5387,Z386,Z386⟩,⟨(R u28 Z1346 28),(R (R Z7780 u52 52) u95 95),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2741 u54 54) u61 61),Z4271⟩,⟨⟨(R u7 Z713 7),(R (R Z5855 u114 114) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u1 Z1663 1),Z3071,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨Z917,Z6895,Z917,Z917⟩,(R u118 Z1969 118),Z3547,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4945,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z981 28),Z6977,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2021 71),Z3649⟩,⟨⟨Z296,Z5201,Z296,Z296⟩,⟨(R u71 Z1174 71),(R (R Z7459 u52 52) u95 95),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u109 Z2440 109),(R (R Z3977 u12 12) u76 76)⟩,⟨⟨(R u106 Z484 106),Z5440,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u28 Z1412 28),(R Z7825 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u63 Z2836 63),Z4711⟩,⟨⟨Z788,(R Z6804 u52 52),Z788,Z788⟩,(R Z1813 u100 100),Z3353,(R (R (R Z4821 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1021 u92 92),Z7153,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2082 u100 100),Z3759⟩,⟨⟨(R u71 Z325 71),Z5243,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1225,(R Z7602 u95 95),Z1225,Z1225⟩,(R (R Z2506 u110 110) u128 128),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z599,(R Z5516 u115 115),Z599,Z599⟩,(R u62 Z1509 62),(R u118 Z2917 118),(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z6855 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u36 Z1842 36) u52 52),Z3427,(R (R Z4855 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z7226,Z1077,Z1077⟩,Z2222,Z3805⟩,⟨⟨(R u7 Z342 7),Z5338,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z7701 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2635 u52 52),Z4130⟩,⟨⟨(R Z675 u46 46),(R Z5643 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,(R u28 Z1611 28),(R u57 Z3020 57),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z891,(R Z6879 u52 52),Z891,Z891⟩,Z1928,Z3501,(R (R (R Z4891 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5097 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z7276 u52 52),Z1129,Z1129⟩,(R u36 Z2259 36),Z3866⟩,⟨⟨(R u1 Z398 1),Z5400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z7789 u52 52) u95 95),Z1381,Z1381⟩,(R u118 Z2755 118),Z4301⟩,⟨⟨(R u7 Z720 7),(R Z5866 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1692 65),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z942,(R Z6899 u52 52),Z942,Z942⟩,(R u7 Z1984 7),Z3566,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4949,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z7017,Z997,Z997⟩,Z2038,Z3658⟩,⟨⟨(R u7 Z305 7),Z5209,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z7492 u95 95),Z1197,Z1197⟩,Z2472,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z493,(R Z5475 u114 114),Z493,Z493⟩,⟨Z1447,(R Z7832 u52 52),Z1447,Z1447⟩,(R (R Z2876 u115 115) u127 127),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z800,Z6815,Z800,Z800⟩,(R Z1817 u115 115),Z3375,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4988,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z7191,Z1044,Z1044⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3775⟩,⟨⟨(R u71 Z329 71),(R Z5293 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1231,Z7607,Z1231,Z1231⟩,(R u57 Z2515 57),(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨Z628,(R Z5575 u114 114),Z628,Z628⟩,(R u62 Z1516 62),(R u57 Z2939 57),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z6859,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1897 u45 45),Z3446,(R (R (R Z4870 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5060,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1087,(R Z7260 u95 95),Z1087,Z1087⟩,Z2232,Z3826⟩,⟨⟨(R u71 Z362 71),Z5348,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1302 28),(R Z7725 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2713 u100 100) u114 114) u115 115),Z4199⟩,⟨⟨Z689,(R Z5741 u114 114),Z689,Z689⟩,(R u28 Z1618 28),(R u63 (R u57 Z3030 57) 63),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z902,Z6886,Z902,Z902⟩,(R (R Z1948 u46 46) u54 54),Z3517,(R (R (R Z4896 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5141,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z7287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u106 Z2280 106),Z3875⟩,⟨⟨(R u65 Z421 65),(R Z5409 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z7793 u95 95),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R Z2771 u125 125),Z4334⟩,⟨⟨(R u71 Z733 71),Z6725,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u65 Z1704 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z964,Z6906,Z964,Z964⟩,(R u7 Z1992 7),Z3589,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21392 ok21392)
