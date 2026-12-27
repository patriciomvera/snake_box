import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102266124582956) (lf 90117) (lf 90117)) (node (lf 58826892337187) (lf 7231844329804901122060) (lf 58826892337187) (lf 58826892337187)) (lf 14698569875) (lf 3227927)) (node (node (lf 5435957261) (lf 8412670162993851039802) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 7010483406417541988374) (lf 12550824083) (lf 12550824083)) (lf 12913153249393756520526) (lf 3424599)) (node (node (lf 1677910025) (lf 139654083887216) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 999917875270238240) (lf 4765294659) (lf 4765294659)) (lf 128108608643271) (lf 3539327)) (node (node (lf 15100813469) (lf 792708304429416456) (lf 15100813469) (lf 15100813469)) (node (lf 119860459299010) (lf 1044939578966261808) (lf 119860459299010) (lf 119860459299010)) (lf 132506789224625) (lf 126454038577176))) (node (node (node (lf 2483101701) (lf 8264979113515059462196) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 972881982512414732) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3211559)) (node (node (lf 14161240211) (lf 117661435084876) (lf 14161240211) (lf 14161240211)) (node (lf 104465887019158) (lf 1071975468637208598) (lf 104465887019158) (lf 104465887019158)) (lf 193520556818512) (lf 3514795)) (node (node (lf 972865490711117960) (lf 936836691275677728) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6778560579) (lf 936853181466918948) (lf 6778560579) (lf 6778560579)) (lf 132506789388457) (lf 6198808653873847435288)) (node (node (lf 55528894275619) (lf 7674701293364533772296) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 7674728344649111994430) (lf 112713566560397) (lf 112713566560397)) (lf 13651122103079349665842) (lf 8412526031313100505116))) (node (node (node (lf 581639) (lf 8412724202890844700724) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 7010456383720266088468) (lf 7449468971) (lf 7449468971)) (lf 123709622509781) (lf 3309881)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371814563866) (lf 8191210137324945391642) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 6778806339) (lf 3506539)) (node (node (lf 18143888236565) (lf 936857581996605510) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 1044931881713664038) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857656139946) (lf 9371720692151699734552)) (node (node (lf 88859811120685952419553286) (lf 1071975467697684488) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965263) (lf 1071984267414585406) (lf 7583965263) (lf 7583965263)) (lf 69826438225983) (lf 126454307012636))) (node (node (node (lf 81000833945388945089052676) (lf 8486457137089800208438) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107577512) (lf 8191210134026410508308) (lf 16107577512) (lf 16107577512)) (lf 122610245066955) (lf 3457353)) (node (node (lf 84023517546404981246148614) (lf 139652607492186) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 7231979448788838760480) (lf 1564735) (lf 1564735)) (lf 1603345245797105700) (lf 3449251)) (node (node (lf 1826977) (lf 7674476113383164837896) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 7305793452179133595690) (lf 4765294601) (lf 4765294601)) (lf 140203907735787) (lf 8265096191712208519192)) (node (node (lf 26940786663433) (lf 8781316788803793485836) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 999917878088810570) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 8412670153098246389800)))) (node (node (node (node (lf 286731) (lf 116559775957036) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 118756651335692) (lf 102815948431523) (lf 102815948431523)) (lf 1531287650685304852) (lf 3195163)) (node (node (lf 3288604689) (lf 119859250413626) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 972868789043773462) (lf 3557187605) (lf 3557187605)) (lf 140202833862875) (lf 3391835)) (node (node (lf 84122774184073) (lf 792710508083281932) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 792724797103849508) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 12080021511)) (node (node (lf 1335331) (lf 6494001586253917896712) (lf 1335331) (lf 1335331)) (node (lf 128657491845314) (lf 972885283463266352) (lf 128657491845314) (lf 128657491845314)) (lf 132507124760752) (lf 6862945485923151052828))) (node (node (node (lf 2483200005) (lf 8855355988668131672116) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 1044942875085275148) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12618104419007622332438) (lf 3195179)) (node (node (lf 29139004497941) (lf 125358016593996) (lf 29139004497941) (lf 29139004497941)) (node (lf 450613) (lf 7231844337501482516506) (lf 450613) (lf 450613)) (lf 123710025179345) (lf 3424613)) (node (node (lf 50031738707987) (lf 855777395541000234) (lf 50031738707987) (lf 50031738707987)) (node (lf 6778691653) (lf 118760543928356) (lf 6778691653) (lf 6778691653)) (lf 131957033582760) (lf 8264843990133075312664)) (node (node (lf 29140078338053) (lf 7453367386077380771848) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713499443340) (lf 7674737351848366751806) (lf 112713499443340) (lf 112713499443340)) (lf 15168323762) (lf 102265050841116))) (node (node (node (lf 92369178402948) (lf 126455917625396) (lf 92369178402948) (lf 92369178402948)) (node (lf 1450033) (lf 720657306655916052) (lf 1450033) (lf 1450033)) (lf 123159866687700) (lf 3473723)) (node (node (lf 117108525670533) (lf 125358687682646) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824107) (lf 1044942876024799258) (lf 12550824107) (lf 12550824107)) (lf 15772459235) (lf 3408241)) (node (node (lf 1279039888305635348) (lf 999913474338046032) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670172895966150788) (lf 8781505954281794551846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 98966247473176)) (node (node (lf 127005875314855) (lf 666609713080860684) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 972891881875308612) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884026638398) (lf 139648446742556))) (node (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 1044943975133790228) (lf 3959857203) (lf 3959857203)) (lf 122060489244826) (lf 3391821)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341879) (lf 1044939577892519968) (lf 8523341879) (lf 8523341879)) (lf 127558718603460) (lf 3391869)) (node (node (lf 1564823) (lf 972858892499451912) (lf 1564823) (lf 1564823)) (node (lf 180324605132808) (lf 972886382572257322) (lf 180324605132808) (lf 180324605132808)) (lf 131957436268774) (lf 8043744270026546003992)) (node (node (lf 2751766537) (lf 7231799293808627335180) (lf 2751766537) (lf 2751766537)) (node (lf 6107619411) (lf 127557846040656) (lf 6107619411) (lf 6107619411)) (lf 3293449) (lf 119858042454056)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 7305676342096147333132) (lf 102266125508770) (lf 102266125508770)) (lf 119311307530389) (lf 3473693)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 7231979443291280621590) (lf 12148162708) (lf 12148162708)) (lf 17114603743) (lf 3539291)) (node (node (lf 119307817394325) (lf 909809595953266710) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624729795) (lf 891806189405683748) (lf 13624729795) (lf 13624729795)) (lf 1071984270166999238) (lf 14227767303)) (node (node (lf 6644129827) (lf 6494019600652427411464) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 8191264192615101841456) (lf 42336231399437) (lf 42336231399437)) (lf 958547) (lf 6641602571436743295004))) (node (node (node (lf 13221568645) (lf 8412670159695316156468) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 999917873928060940) (lf 11611234445) (lf 11611234445)) (lf 122610110881943) (lf 3178801)) (node (node (lf 46732801122309) (lf 139651667968076) (lf 46732801122309) (lf 46732801122309)) (node (lf 434217) (lf 855768595756777498) (lf 434217) (lf 434217)) (lf 123709958062288) (lf 3359079)) (node (node (lf 120407060603027) (lf 855780694075883568) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 1071971067906097188) (lf 55531042021381) (lf 55531042021381)) (lf 61030076604459) (lf 9371648634557661675544)) (node (node (lf 88255274378863047984037892) (lf 972886380290555912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 8781541996272953114686) (lf 5302214727) (lf 5302214727)) (lf 8523800679) (lf 8634031075386093895708))) (node (node (node (lf 106507) (lf 7822257256844736544822) (lf 106507) (lf 106507)) (node (lf 3288702993) (lf 7305631310497920057364) (lf 3288702993) (lf 3288702993)) (lf 123159866671256) (lf 3375425)) (node (node (lf 7822230220957885309074) (lf 9372026971011221946454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855786745484361882) (lf 1071975468905644058) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007363) (lf 3506545)) (node (node (lf 10537361549) (lf 5460866824533992112136) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768159698950) (lf 7305703380186586021930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929839) (lf 100065759117336)) (node (node (lf 1035927981128999074) (lf 7010429357724455305228) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62128917192721) (lf 8781650085962545086532) (lf 62128917192721) (lf 62128917192721)) (lf 140203706269886) (lf 100066832859176))) (node (node (node (lf 112161730035853) (lf 125356540198966) (lf 112161730035853) (lf 112161730035853)) (node (lf 12282405043) (lf 1044949472692011028) (lf 12282405043) (lf 12282405043)) (lf 1826911) (lf 3375445)) (node (node (lf 118209782161559) (lf 128658162139236) (lf 118209782161559) (lf 118209782161559)) (node (lf 140200551866551) (lf 972885282389524512) (lf 140200551866551) (lf 140200551866551)) (lf 15571132612) (lf 3506557)) (node (node (lf 2214830105) (lf 720650709586149384) (lf 2214830105) (lf 2214830105)) (node (lf 58829979623499) (lf 8781587021274110623786) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 8265123213309972791320)) (node (node (lf 128104447402121) (lf 6125012663782550487052) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 130857454731374) (lf 14430150867) (lf 14430150867)) (lf 3162383) (lf 128654135607336)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (node (lf 128655344099490) (lf 972874285930905612) (lf 128655344099490) (lf 128655344099490)) (lf 118761551708308) (lf 3178789)) (node (node (lf 14161191059) (lf 9372026955618059157562) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 972885281718435862) (lf 3691307031) (lf 3691307031)) (lf 17114587351) (lf 3375457)) (node (node (lf 7969714099905612644488) (lf 891797396467007514) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 891809487940616228) (lf 15235375299) (lf 15235375299)) (lf 1071983720075411622) (lf 15301640199)) (node (node (lf 12013887651) (lf 972874285662470152) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 1044957171152568368) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974899) (lf 94568469331996))) (node (node (node (lf 882786900221427845) (lf 117659824472116) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288719399) (lf 7010438369321756573716) (lf 3288719399) (lf 3288719399)) (lf 999917878962176150) (lf 3424565)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 8191147086930162090010) (lf 1531963) (lf 1531963)) (lf 123709555343520) (lf 3359083)) (node (node (lf 14698373275) (lf 936853183950094398) (lf 14698373275) (lf 14698373275)) (node (lf 125908377247941) (lf 1044928583178731558) (lf 125908377247941) (lf 125908377247941)) (lf 1630361895557480490) (lf 7822194189957278826520)) (node (node (lf 56628540153895) (lf 972891877848776712) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 8781587032269226901566) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 8412724189696705167388))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 972870987932844052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1558297154224275530) (lf 3547567)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (node (lf 1482925) (lf 7305703374689027883040) (lf 1482925) (lf 1482925)) (lf 8634112179769926238370) (lf 3473779)) (node (node (lf 720662262378037388) (lf 6272523563778688778248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200121538) (lf 7231979454286396899370) (lf 126458200121538) (lf 126458200121538)) (lf 69826572574767) (lf 9371783742546483036184)) (node (node (lf 26940786663461) (lf 7674512144379207122956) (lf 26940786663461) (lf 26940786663461)) (node (lf 16107839692) (lf 1044949476047454278) (lf 16107839692) (lf 16107839692)) (lf 3260675) (lf 9371783751342576058408))) (node (node (node (lf 9961593105863934033926) (lf 128655075131446) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550856883) (lf 1044957169273520148) (lf 12550856883) (lf 12550856883)) (lf 69825498701911) (lf 3490133)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 972886381901168672) (lf 516145) (lf 516145)) (lf 13208364209366475784230) (lf 3408255)) (node (node (lf 6509830169) (lf 7674566185375712411656) (lf 6509830169) (lf 6509830169)) (node (lf 120410282221763) (lf 7231979457584931782704) (lf 120410282221763) (lf 120410282221763)) (lf 202317723467824) (lf 8855446045267516456984)) (node (node (lf 127554691580040) (lf 972862191302819852) (lf 127554691580040) (lf 127554691580040)) (lf 14698602707) (lf 3293455) (lf 98967589650476))))) (node (node (node (node (node (lf 155653) (lf 9371783753541599313964) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 7305631306099873546252) (lf 58827831877675) (lf 58827831877675)) (lf 8043744303020015894674) (lf 3277079)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 972865490508840982) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12913288357932669026390) (lf 3473751)) (node (node (lf 2214797333) (lf 936823497136144392) (lf 2214797333) (lf 2214797333)) (node (lf 5033730115) (lf 127557845647392) (lf 5033730115) (lf 5033730115)) (lf 128108608643239) (lf 10469212167)) (node (node (lf 15100813465) (lf 882780298319003656) (lf 15100813465) (lf 15100813465)) (node (lf 128656552321218) (lf 8781505959779352690736) (lf 128656552321218) (lf 128656552321218)) (lf 132507124957392) (lf 128653061865496))) (node (node (node (lf 1409392645) (lf 102266661453876) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8191210129628363997196) (lf 26941055082509) (lf 26941055082509)) (lf 52232641372183) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 119860458373196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617260679318) (lf 720660605190799386) (lf 100617260679318) (lf 100617260679318)) (lf 193520556818464) (lf 3539297)) (node (node (lf 1269787) (lf 118757994176544) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 118760006991908) (lf 55531042021443) (lf 55531042021443)) (lf 131957033582820) (lf 6641530511643681980440)) (node (node (lf 29140078370853) (lf 972881982243979272) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 972885284402790462) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 7231817312605183361044) (lf 4228243495) (lf 4228243495)) (lf 119311441764505) (lf 3359035)) (node (node (lf 99516071190661) (lf 139652204838996) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414162721943142426) (lf 8781505947684724785178) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6778806307) (lf 3285391)) (node (node (lf 18143888236557) (lf 999907976779907142) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 8781442903887011250214) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857655943338) (lf 8264952076524132401176)) (node (node (lf 88859811120685952352403462) (lf 5534689831825006821388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192783) (lf 972886384317087812) (lf 62128917192783) (lf 62128917192783)) (lf 1720444884563640414) (lf 128653330300956))) (node (node (node (lf 81000834017446539126980612) (lf 8634031089679745056822) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275011240) (lf 8781505944386189901844) (lf 131953275011240) (lf 131953275011240)) (lf 122610245001371) (lf 3490121)) (node (node (lf 10256777044238889312262) (lf 125359358771296) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341815) (lf 7674701306558673305632) (lf 4228341815) (lf 4228341815)) (lf 13134604253569890156580) (lf 3187075)) (node (node (lf 1269911) (lf 5682263782215928414216) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 7674728333653995716650) (lf 5436399625) (lf 5436399625)) (lf 140203907735783) (lf 8412670144302153367576)) (node (node (lf 2751782921) (lf 675616912335618060) (lf 2751782921) (lf 2751782921)) (node (lf 6107603027) (lf 1071975472126869578) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 116559507521576)))) (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 127552744357900) (lf 129204227498147) (lf 129204227498147)) (lf 12544308434414017740820) (lf 3244315)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 6494019608349008805910) (lf 3557072917) (lf 3557072917)) (lf 15101321435) (lf 3440987)) (node (node (lf 119307280507029) (lf 891789699885613068) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 891803990382395428) (lf 13624713411) (lf 13624713411)) (lf 131407143526567) (lf 12080021515)) (node (node (lf 2617548835) (lf 7305658325498614562824) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 7674737344151785357360) (lf 1679437) (lf 1679437)) (lf 132506722107568) (lf 8264898035527627112476))) (node (node (node (lf 4630814725) (lf 112162266251316) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510409228) (lf 972886380558991372) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 103367511432038389123694614) (lf 3391789)) (node (node (lf 46731190542357) (lf 126457528238156) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421737) (lf 7305631313796454940698) (lf 3691421737) (lf 3691421737)) (lf 123710025179297) (lf 3457381)) (node (node (lf 10404369013426299748362) (lf 118758665265194) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5704818693) (lf 1071965570347876388) (lf 5704818693) (lf 5704818693)) (lf 131957033566376) (lf 8412417942723020161048)) (node (node (lf 55528894341157) (lf 7674728314962298044424) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362968211596) (lf 972886383914434622) (lf 114362968211596) (lf 114362968211596)) (lf 958565) (lf 112160655638556))) (node (node (node (lf 10201669764) (lf 128654940913716) (lf 10201669764) (lf 10201669764)) (node (lf 7583703087) (lf 6125039689778361270292) (lf 7583703087) (lf 7583703087)) (lf 1008925627905638552) (lf 3506491)) (node (node (lf 117110136283269) (lf 126458199326806) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550758555) (lf 972891879056736282) (lf 12550758555) (lf 12550758555)) (lf 15369789635) (lf 3441009)) (node (node (lf 1279039888305635340) (lf 130856380178542) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026937276964839556) (lf 7674728331454972461094) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129856929895) (lf 9371756720948718764056)) (node (node (lf 127005875298467) (lf 6124985642184786214924) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096337) (lf 1044949475913236548) (lf 7584096337) (lf 7584096337)) (lf 17114710238) (lf 94569274638376))) (node (node (node (lf 94568470126724) (lf 119858981978166) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187619) (lf 972888580119150612) (lf 3557187619) (lf 3557187619)) (lf 122060489179290) (lf 3457357)) (node (node (lf 118207768879251) (lf 9372026976508780085344) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 8781505950983259668512) (lf 8523341871) (lf 8523341871)) (lf 15571132642) (lf 3416479)) (node (node (lf 1826967) (lf 7010438362724686807048) (lf 1826967) (lf 1826967)) (node (lf 180325276237832) (lf 1044943976610185258) (lf 180325276237832) (lf 180325276237832)) (lf 139654084813034) (lf 8265105198911463276568)) (node (node (lf 3288670217) (lf 7453160222693544607756) (lf 3288670217) (lf 3288670217)) (node (lf 5839151171) (lf 1044957173300052048) (lf 5839151171) (lf 5839151171)) (lf 3178765) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 8855473077860397006892) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 972870987395973132) (lf 128654404575394) (lf 128654404575394)) (lf 117112149942421) (lf 3490077)) (node (node (lf 10134659219) (lf 9371981919621785370682) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 972881983183503382) (lf 1499191) (lf 1499191)) (lf 140202699612375) (lf 3211615)) (node (node (lf 119307280490633) (lf 936831193717538838) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161600707) (lf 118758664650788) (lf 14161600707) (lf 14161600707)) (lf 1071984270166999206) (lf 14227767307)) (node (node (lf 11476983971) (lf 7231916385199915925512) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1044949474571059248) (lf 44535388872717) (lf 44535388872717)) (lf 958515) (lf 7527046286976412385308))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 1071975467966119948) (lf 11879686285) (lf 11879686285)) (lf 119311441649815) (lf 3211569)) (node (node (lf 83417800140907063963435012) (lf 117661971955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434201) (lf 6494001596149522546714) (lf 434201) (lf 434201)) (lf 123709958062240) (lf 3408231)) (node (node (lf 120409073885339) (lf 936845487368699952) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 130856380121124) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098570) (lf 6862945483724127797272)) (node (node (lf 88255274414891845003001860) (lf 1044943974328483848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6375989323) (lf 972888582937722942) (lf 6375989323) (lf 6375989323)) (lf 8523800663) (lf 116558702215196))) (node (node (node (lf 221195) (lf 8264979114614571089974) (lf 221195) (lf 221195)) (node (lf 7583703085) (lf 972865490374623252) (lf 7583703085) (lf 7583703085)) (lf 1794139) (lf 3408193)) (node (node (lf 7822230218758660702340) (lf 139652339056726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532085) (lf 792721498568949792) (lf 1532085) (lf 1532085)) (lf 15504007331) (lf 3359091)) (node (node (lf 88521223348365) (lf 5682227753418909384712) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023044291) (lf 972874287944171562) (lf 127008023044291) (lf 127008023044291)) (lf 69826572574823) (lf 9371765728147973521432)) (node (node (lf 126456052383911) (lf 7231790286609372577804) (lf 126456052383911) (lf 126456052383911)) (node (lf 132506252353741) (lf 1071984267817238596) (lf 132506252353741) (lf 132506252353741)) (lf 140203706269886) (lf 9371765736944066543656))) (node (node (node (lf 918828892453707908) (lf 9371972910223507357750) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550840499) (lf 999917874464931860) (lf 12550840499) (lf 12550840499)) (lf 53332690034775) (lf 3391829)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325179) (lf 1044942876427452448) (lf 17114325179) (lf 17114325179)) (lf 1892455) (lf 3539325)) (node (node (lf 53328528777241) (lf 7010483398720960593928) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 999917875941326890) (lf 58829979639883) (lf 58829979639883)) (lf 202317723713616) (lf 119856968712216)) (node (node (lf 128104984289417) (lf 7010456379322219577356) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698586323) (lf 1071984269562069086) (lf 14698586323) (lf 14698586323)) (lf 3211535) (lf 131952670539816)))) (node (node (node (node (lf 106663500726404) (lf 139649520484396) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 1044931879968833548) (lf 1417261) (lf 1417261)) (lf 972894631594852500) (lf 3195173)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7674755344256643710998) (lf 34638307581975) (lf 34638307581975)) (lf 1144037465621479638) (lf 3408225)) (node (node (lf 972865490711134356) (lf 936833392740794394) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8338874188302428700867) (lf 118759067353124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132506789404901) (lf 15301640203)) (node (node (lf 15235113123) (lf 1044931879700398088) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 1071984266475061296) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 811091) (lf 7527082315773431414812))) (node (node (node (lf 73735) (lf 8412697181293080428596) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 972859992816402452) (lf 7449485359) (lf 7449485359)) (lf 972895731106496662) (lf 3522869)) (node (node (lf 117108525670547) (lf 8634112170965712289876) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1044931880908357658) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 3391851)) (node (node (lf 120409073868947) (lf 118760007442494) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 7010555472807673069606) (lf 117111747289221) (lf 117111747289221)) (lf 131407411962059) (lf 7895981166252251250712)) (node (node (lf 88858040197222780681601030) (lf 1044949471886704648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 999917877283504190) (lf 7449862223) (lf 7449862223)) (lf 7986667575) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 112162400469046) (lf 24740957921293) (lf 24740957921293)) (node (lf 132503030833321) (lf 7231979442191768993812) (lf 132503030833321) (lf 132503030833321)) (lf 1558297154224275482) (lf 3260743)) (node (node (lf 47832447000599) (lf 128657491050586) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482909) (lf 972874287273082912) (lf 1482909) (lf 1482909)) (lf 1876069) (lf 3506547)) (node (node (lf 1319067) (lf 6493884492663606050824) (lf 1319067) (lf 1319067)) (node (lf 15436792007) (lf 7674701312056231444522) (lf 15436792007) (lf 15436792007)) (lf 69826438324327) (lf 8265060162915189489688)) (node (node (lf 2751782949) (lf 972858892767887372) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430988) (lf 999917877820375110) (lf 131956429430988) (lf 131956429430988)) (lf 3318163) (lf 7822338313941447966760))) (node (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1071984264596013076) (lf 12282388643) (lf 12282388643)) (lf 69825498701903) (lf 3539285)) (node (node (lf 1677910037) (lf 139653412798566) (lf 1677910037) (lf 1677910037)) (node (lf 516129) (lf 8781541979780278698016) (lf 516129) (lf 516129)) (lf 13208400238163494748198) (lf 3441023)) (node (node (lf 6509830161) (lf 972865489569316872) (lf 6509830161) (lf 6509830161)) (node (lf 129206375243971) (lf 7674701315354766327856) (lf 129206375243971) (lf 129206375243971)) (lf 132507192074449) (lf 123155503644696)) (node (node (lf 1044931881915957384) (lf 720652908609404940) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430134467) (lf 3227925) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 286725) (lf 112161729380396) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 972865489837752332) (lf 58827831894059) (lf 58827831894059)) (lf 46734814781461) (lf 3293463)) (node (node (lf 3288473609) (lf 9371900854828492554298) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 765694402843934742) (lf 1482805) (lf 1482805)) (lf 12913288357382577635406) (lf 3490135)) (node (node (lf 1677893641) (lf 666609718516678668) (lf 1677893641) (lf 1677893641)) (node (lf 5570601027) (lf 1071975469308297248) (lf 5570601027) (lf 5570601027)) (lf 131407277777095) (lf 10469212171)) (node (node (lf 123705863938201) (lf 891787497707962376) (lf 123705863938201) (lf 123705863938201)) (node (lf 128657491853515) (lf 7305793455477668479024) (lf 128657491853515) (lf 128657491853515)) (lf 132507124957360) (lf 131951596797976))) (node (node (node (lf 2483134469) (lf 9371783757939645825076) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 8781505939988143390732) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 12618104422856248672326) (lf 3260711)) (node (node (lf 1220629) (lf 8412724216084984234060) (lf 1220629) (lf 1220629)) (node (lf 104465886920854) (lf 6125039693076896153626) (lf 104465886920854) (lf 104465886920854)) (lf 1585320401457250336) (lf 3375461)) (node (node (lf 32437539397651) (lf 127554087198752) (lf 32437539397651) (lf 32437539397651)) (node (lf 5704884293) (lf 1071961172301299748) (lf 5704884293) (lf 5704884293)) (lf 1080992019110461608) (lf 7822122132363240767512)) (node (node (lf 55528357437477) (lf 1044939576281907208) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260804) (lf 1044942878440718398) (lf 114362968260804) (lf 114362968260804)) (lf 1859763) (lf 7822239228152575868956))) (node (node (node (lf 79790579942186610048679940) (lf 125356405981236) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 7305604288900155785236) (lf 7449468967) (lf 7449468967)) (lf 123709622509721) (lf 3391803)) (node (node (lf 117108257235077) (lf 119861129461846) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325107) (lf 7674728324857902694426) (lf 12819325107) (lf 12819325107)) (lf 7181492323) (lf 3309935)) (node (node (lf 15944730714125) (lf 936859781019861066) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 7231979452087373643814) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207784521898) (lf 8412526029114077249560)) (node (node (lf 100616656707747) (lf 5682263784414951669772) (lf 100616656707747) (lf 100616656707747)) (node (lf 6510223437) (lf 1044943978355015748) (lf 6510223437) (lf 6510223437)) (lf 1720444884563640382) (lf 131951865233436))) (node (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1044942875622146068) (lf 1466419) (lf 1466419)) (lf 120410684874907) (lf 3195211)) (node (node (lf 10256777044238822162438) (lf 126458870415456) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228341807) (lf 972881983854592032) (lf 4228341807) (lf 4228341807)) (lf 1603345245796859940) (lf 3219847)) (node (node (lf 1564827) (lf 5903624711100845686792) (lf 1564827) (lf 1564827)) (node (lf 5436383241) (lf 972885283060613162) (lf 5436383241) (lf 5436383241)) (lf 140203773485287) (lf 8634031073187070640152)) (node (node (lf 3288670245) (lf 6272568601973985820684) (lf 3288670245) (lf 3288670245)) (node (lf 5704933443) (lf 8781650089261079969866) (lf 5704933443) (lf 5704933443)) (lf 3227913) (lf 8486466136592473571368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858310889516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 7305658327697637818380) (lf 129205167038635) (lf 129205167038635)) (lf 1531287650685190164) (lf 3375389)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1044928582104989718) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 140202833862871) (lf 3473755)) (node (node (lf 119307280507017) (lf 936825696159399948) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 127554489204772) (lf 14161584323) (lf 14161584323)) (lf 127008828350631) (lf 12214255623)) (node (node (lf 2885984291) (lf 972868788104249352) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 972886382974910512) (lf 44535388921925) (lf 44535388921925)) (lf 974965) (lf 8412471988117571960860))) (node (node (node (lf 9463472261) (lf 8043735278220454035508) (lf 9463472261) (lf 9463472261)) (node (lf 11879686315) (lf 8191246158425383026700) (lf 11879686315) (lf 11879686315)) (lf 119311441748167) (lf 3457325)) (node (node (lf 46732801155093) (lf 128656551526476) (lf 46732801155093) (lf 46732801155093)) (node (lf 450601) (lf 972865490777276442) (lf 450601) (lf 450601)) (lf 123710025113761) (lf 3506533)) (node (node (lf 10537361555) (lf 999892583617118250) (lf 10537361555) (lf 10537361555)) (node (lf 6778560517) (lf 118761215098916) (lf 6778560517) (lf 6778560517)) (lf 1925227) (lf 8633778871607937433624)) (node (node (lf 55528894275589) (lf 972885280778911752) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 8191246185913173721150) (lf 6376005711) (lf 6376005711)) (lf 958549) (lf 8043735265026314502172))) (node (node (node (lf 11275411588) (lf 131953475846196) (lf 11275411588) (lf 11275411588)) (node (lf 3288703017) (lf 7010483405318030360596) (lf 3288703017) (lf 3288703017)) (lf 119311374647448) (lf 3522875)) (node (node (lf 6641530511650192507012) (lf 128657222615126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015911276715) (lf 8191291202118238208026) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3457393)) (node (node (lf 1279038238836817932) (lf 127558247948382) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 972885282792177702) (lf 1630279) (lf 1630279)) (lf 69826572574827) (lf 6863008534118911098904)) (node (node (lf 100066833784994) (lf 6272559594774731063308) (lf 100066833784994) (lf 100066833784994)) (node (lf 6510223377) (lf 8781587035567761784900) (lf 6510223377) (lf 6510223377)) (lf 17114710206) (lf 98967321215016))) (node (node (node (lf 112160656171140) (lf 123157516910646) (lf 112160656171140) (lf 112160656171140)) (node (lf 3557187603) (lf 972891878654083092) (lf 3557187603) (lf 3557187603)) (lf 120410617757850) (lf 3490125)) (node (node (lf 12282175639) (lf 139653010145376) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 7305793446681575456800) (lf 69823216705591) (lf 69823216705591)) (lf 127558718603460) (lf 3441021)) (node (node (lf 1827007) (lf 972859992011096072) (lf 1827007) (lf 1827007)) (node (lf 1663051) (lf 8781541985277836836906) (lf 1663051) (lf 1663051)) (lf 139654084813030) (lf 117657945423896)) (node (node (lf 97318121824393) (lf 7674521151578461880332) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839151123) (lf 127558248759390) (lf 5839151123) (lf 5839151123)) (lf 3195149) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 128655344107691) (lf 1044928581433901068) (lf 128655344107691) (lf 128655344107691)) (lf 119311307415701) (lf 3522845)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 7453367393773962166294) (lf 4228309031) (lf 4228309031)) (lf 14967070935) (lf 3318163)) (node (node (lf 119307817394313) (lf 720660610626617370) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235342531) (lf 127554757672996) (lf 15235342531) (lf 15235342531)) (lf 1044962122311188646) (lf 14630469639)) (node (node (lf 12013854883) (lf 7305703361494888349704) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 8781587024572645507120) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974947) (lf 7822194192156302082076))) (node (node (node (lf 13221601413) (lf 9371900851529957670964) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 1071984264059142156) (lf 96768634470540) (lf 96768634470540)) (lf 122609976631495) (lf 3244337)) (node (node (lf 86321931657363) (lf 119860995244116) (lf 86321931657363) (lf 86321931657363)) (node (lf 335897) (lf 7010510430214329516058) (lf 335897) (lf 335897)) (lf 123709957996704) (lf 3424615)) (node (node (lf 12550627475) (lf 118759067918384) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 127558247759908) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545429098538) (lf 8264898033328603856920)) (node (node (lf 88255274414894044227608580) (lf 8781541966586139164680) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449731147) (lf 972891881472655422) (lf 7449731147) (lf 7449731147)) (lf 8523800631) (lf 117658213859356))) (node (node (node (lf 352267) (lf 8412553067204515938358) (lf 352267) (lf 352267)) (node (lf 7583703081) (lf 972868788909555732) (lf 7583703081) (lf 7583703081)) (lf 52232909905947) (lf 3473729)) (node (node (lf 7822230220957683957892) (lf 123159932829786) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532077) (lf 118757993512992) (lf 1532077) (lf 1532077)) (lf 15772442819) (lf 3391859)) (node (node (lf 10805813389) (lf 5903588682303826657288) (lf 10805813389) (lf 10805813389)) (node (lf 14362927298) (lf 8191147095726255112234) (lf 14362927298) (lf 14362927298)) (lf 62129856897071) (lf 7822257240352062128152)) (node (node (lf 126456052375714) (lf 7305577262904345001996) (lf 126456052375714) (lf 126456052375714)) (node (lf 131956429430988) (lf 1044946177512521798) (lf 131956429430988) (lf 131956429430988)) (lf 3162371) (lf 8264979106917989695528))) (node (node (node (lf 139275) (lf 126456051843126) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 127557845549076) (lf 12148170915) (lf 12148170915)) (lf 53332690034767) (lf 3424597)) (node (node (lf 14429905047) (lf 139653278580836) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 8781532972581023940640) (lf 17114325175) (lf 17114325175)) (lf 13208400242012121219142) (lf 3359103)) (node (node (lf 53328528777233) (lf 7231844327605877866504) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979607107) (lf 1071975469979385898) (lf 58829979607107) (lf 58829979607107)) (lf 202317723713584) (lf 9371927857734559154200)) (node (node (lf 96768366002312) (lf 7231817308207136849932) (lf 96768366002312) (lf 96768366002312)) (lf 14295916739) (lf 3244303) (lf 139649252048936)))) (node (node (node (node (lf 872488965) (lf 100067638165556) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 7231979437793722482700) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 3227941)) (node (node (lf 14161207443) (lf 8634031101774372962380) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 999917874599149590) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3440993)) (node (node (lf 972861642219094152) (lf 792721503199559712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 127555160375332) (lf 1613893) (lf 1613893)) (lf 128108608659625) (lf 15435874311)) (node (node (lf 1017911383730471075) (lf 7231979435594699227144) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 114912724082885) (lf 7305793463174249873470) (lf 114912724082885) (lf 114912724082885)) (lf 811059) (lf 8043591149838238384156))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 693635708891643924) (lf 3154468903) (lf 3154468903)) (lf 999917878962077846) (lf 3211577)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 7231979445490303877146) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6913040483) (lf 3441003)) (node (node (lf 981886983818403986) (lf 999903578733396030) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311429) (lf 7305703377987562766374) (lf 125907840311429) (lf 125907840311429)) (lf 131407411765419) (lf 8264916047727113371672)) (node (node (lf 88859811084653856798556166) (lf 999917873659625480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 127557845893182) (lf 1712209) (lf 1712209)) (lf 3113076) (lf 9371954881531346681884))) (node (node (node (lf 42334217805837) (lf 7896161326730020814902) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879678120) (lf 7674701299961603538964) (lf 11879678120) (lf 11879678120)) (lf 1558295504352788506) (lf 3408201)) (node (node (lf 10256632912558071889926) (lf 131956025983066) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1417373) (lf 8191147090228696973344) (lf 1417373) (lf 1417373)) (lf 55531981545509) (lf 3539315)) (node (node (lf 1319063) (lf 7231754255613330292744) (lf 1319063) (lf 1319063)) (node (lf 126458200121538) (lf 972881984525680682) (lf 126458200121538) (lf 126458200121538)) (lf 110621361578709332299202606) (lf 8855355973274968883224)) (node (node (lf 22542605918217) (lf 8191020978444014092300) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107962577) (lf 127557845958726) (lf 16107962577) (lf 16107962577)) (lf 3482023) (lf 8412634124301227360296))) (node (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 6493947550754970746902) (lf 12282388627) (lf 12282388627)) (lf 69825364451415) (lf 3359063)) (node (node (lf 18143619768329) (lf 131957099724906) (lf 18143619768329) (lf 18143619768329)) (node (lf 401441) (lf 972888580924456992) (lf 401441) (lf 401441)) (lf 13208400242012120989734) (lf 3473791)) (node (node (lf 10625756950164750401552) (lf 747672307484622856) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129207314784459) (lf 972881984928333872) (lf 129207314784459) (lf 129207314784459)) (lf 132507192074417) (lf 9371954879332323426328)) (node (node (lf 127555161366664) (lf 6125039685380314759180) (lf 127555161366664) (lf 127555161366664)) (lf 14430134419) (lf 3162391) (lf 100067101294636))))) (node (node (node (node (node (lf 155659) (lf 8412670155297269645356) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 792710503452672012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531287650685304900) (lf 3326231)) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (node (lf 3557187621) (lf 792716001010810902) (lf 3557187621) (lf 3557187621)) (lf 123710025195735) (lf 3359067)) (node (node (lf 2214797321) (lf 720652914045222924) (lf 2214797321) (lf 2214797321)) (node (lf 5033746499) (lf 1071984265401319456) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 11274616843)) (node (node (lf 123156108116120) (lf 127552475922440) (lf 123156108116120) (lf 123156108116120)) (node (lf 1053962173263995074) (lf 7674728336952530599984) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1085498367650955440) (lf 139648178307096))) (node (node (node (lf 4630618117) (lf 8412634130898297126964) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 972885281047347212) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12618104422856248672278) (lf 3309863)) (node (node (lf 46732801122323) (lf 123158993305676) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 7010483408616565243930) (lf 855784546461073558) (lf 855784546461073558)) (lf 193520556703776) (lf 3391845)) (node (node (lf 50031738724379) (lf 114357061681188) (lf 50031738724379) (lf 50031738724379)) (node (lf 6778626117) (lf 127556502716452) (lf 6778626117) (lf 6778626117)) (lf 128108541542568) (lf 7895909108658213191704)) (node (node (lf 55528894308389) (lf 8781505937789120135176) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 8781532989073698357310) (lf 114362968260748) (lf 114362968260748)) (lf 1728691) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 9371972909123995729972) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449600047) (lf 972862191839690772) (lf 7449600047) (lf 7449600047)) (lf 123709622493337) (lf 3440955)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325083) (lf 972885281986871322) (lf 12819325083) (lf 12819325083)) (lf 15504023779) (lf 3375473)) (node (node (lf 18143888187405) (lf 118761215402064) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 972881984257245222) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071985919098699946) (lf 8633886957998994522136)) (node (node (lf 127004935774371) (lf 5903624713299868942348) (lf 127004935774371) (lf 127004935774371)) (node (lf 7583965261) (lf 8781541999571487998020) (lf 7583965261) (lf 7583965261)) (lf 1720444884563509310) (lf 9372026939125384740892))) (node (node (node (lf 112711552835717) (lf 9371900852629469298742) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 972886381095862292) (lf 3691421747) (lf 3691421747)) (lf 122060489244874) (lf 3375437)) (node (node (lf 10268893331) (lf 128657893703776) (lf 10268893331) (lf 10268893331)) (node (lf 8523341883) (lf 8191210140623480274976) (lf 8523341883) (lf 8523341883)) (lf 128108474425541) (lf 3375485)) (node (node (lf 1826971) (lf 7010429355525432049672) (lf 1826971) (lf 1826971)) (node (lf 180325276237892) (lf 7453376411968333201450) (lf 180325276237892) (lf 180325276237892)) (lf 1144046262788374758) (lf 116558433779736)) (node (node (lf 26940786647049) (lf 6493929530858903093260) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 999917878491463760) (lf 5704933395) (lf 5704933395)) (lf 3260681) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 7453232280287582666764) (lf 129205167022243) (lf 129205167022243)) (lf 119311307530437) (lf 3440925)) (node (node (lf 1812111379) (lf 9371972912422530613306) (lf 1812111379) (lf 1812111379)) (node (lf 12148170901) (lf 972874286601994262) (lf 12148170901) (lf 12148170901)) (lf 15101321431) (lf 3490139)) (node (node (lf 88520954912905) (lf 765694407877148694) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 882798990016725028) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 12214255627)) (node (node (lf 2886000675) (lf 1044926382142177288) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 8781541988576371720240) (lf 44535388921869) (lf 44535388921869)) (lf 958563) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 8265096207105371308084) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 972891878117212172) (lf 97318390292621) (lf 97318390292621)) (lf 122610110881991) (lf 3522861)) (node (node (lf 46732801187861) (lf 131955086458956) (lf 46732801187861) (lf 46732801187861)) (node (lf 450585) (lf 792718200034066458) (lf 450585) (lf 450585)) (lf 123709622460577) (lf 3539301)) (node (node (lf 14698127515) (lf 1071950177655177258) (lf 14698127515) (lf 14698127515)) (node (lf 55531042086981) (lf 999913472794427428) (lf 55531042086981) (lf 55531042086981)) (lf 61030076801099) (lf 85772107743256)) (node (node (lf 88253503491431971867082756) (lf 1044942874816839688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449747535) (lf 1044943977952362558) (lf 7449747535) (lf 7449747535)) (lf 958517) (lf 8412670146501176623132))) (node (node (node (lf 11275534473) (lf 139650057355316) (lf 11275534473) (lf 11275534473)) (node (lf 62125695672361) (lf 7231844334202947633172) (lf 62125695672361) (lf 62125695672361)) (lf 123159866687640) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 131955757547606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 999917874867585050) (lf 102816351084699) (lf 102816351084699)) (lf 15772475619) (lf 3482023)) (node (node (lf 1279039888305586188) (lf 1071978764957499486) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6912925767) (lf 8781541983078813581350) (lf 6912925767) (lf 6912925767)) (lf 62129856929871) (lf 7822239225953552613400)) (node (node (lf 126455112851618) (lf 6493920523659648335884) (lf 126455112851618) (lf 126455112851618)) (node (lf 7583965201) (lf 127557845942340) (lf 7583965201) (lf 7583965201)) (lf 17114579134) (lf 6863008542915004121128))) (node (node (node (lf 112161729912964) (lf 8634103147273783115830) (lf 112161729912964) (lf 112161729912964)) (node (lf 3959873587) (lf 8191291198819703324692) (lf 3959873587) (lf 3959873587)) (lf 999919527894007962) (lf 3227987)) (node (node (lf 14429659287) (lf 126459138850916) (lf 14429659287) (lf 14429659287)) (node (lf 12819325111) (lf 7674728328156437577760) (lf 12819325111) (lf 12819325111)) (lf 15369781444) (lf 3473789)) (node (node (lf 1318945) (lf 5903651732698609958920) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 972891880130478122) (lf 58829174317131) (lf 58829174317131)) (lf 139654017663206) (lf 9371909843336049639448)) (node (node (lf 128104984289447) (lf 693631310845132812) (lf 128104984289447) (lf 128104984289447)) (node (lf 102157552558725185994768402) (lf 1071978771601277022) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3244301) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 128654404042796) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 7305703363693911605260) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118761551708356) (lf 3211553)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (node (lf 4228309015) (lf 7674728322658879438870) (lf 4228309015) (lf 4228309015)) (lf 17114587355) (lf 3342687)) (node (node (lf 720660063086346376) (lf 855768599447978010) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 882802288551657508) (lf 14161633475) (lf 14161633475)) (lf 1071984270166769830) (lf 14630469643)) (node (node (lf 15235080355) (lf 7674638242969750470664) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 127557845778480) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974931) (lf 8412490002516081475612))) (node (node (node (lf 13221666949) (lf 8412679166894570913844) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 5903633724897170210836) (lf 3288719403) (lf 3288719403)) (lf 999917878962176198) (lf 3391797)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405152774043533336) (lf 6494019610548032061466) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1013431976446263456) (lf 3457383)) (node (node (lf 14698111123) (lf 127555160940592) (lf 14698111123) (lf 14698111123)) (node (lf 125908377182403) (lf 130857453862948) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545428901930) (lf 92369177608216)) (node (node (lf 1368103) (lf 7674755336560062316552) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1044949475510583358) (lf 6375989319) (lf 6375989319)) (lf 7986798679) (lf 119857237147676))) (node (node (node (lf 614411) (lf 8486340043499488362550) (lf 614411) (lf 614411)) (node (lf 7583703057) (lf 7305676346494193844244) (lf 7583703057) (lf 7583703057)) (lf 52232909840411) (lf 3522881)) (node (node (lf 7822230220957885309060) (lf 125358956118106) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532061) (lf 972870988738150432) (lf 1532061) (lf 1532061)) (lf 15772442787) (lf 3424627)) (node (node (lf 10537312397) (lf 630578717038575624) (lf 10537312397) (lf 10537312397)) (node (lf 15436669122) (lf 1044931881982099498) (lf 15436669122) (lf 15436669122)) (lf 69826572574799) (lf 102264782405656)) (node (node (lf 1384489) (lf 7453151215494289850380) (lf 1384489) (lf 1384489)) (node (lf 15034097868) (lf 972891882009526342) (lf 15034097868) (lf 15034097868)) (lf 3195139) (lf 102265856147496))) (node (node (node (lf 385035) (lf 9371981917422762115126) (lf 385035) (lf 385035)) (node (lf 12148170899) (lf 1071975468502990868) (lf 12148170899) (lf 12148170899)) (lf 69825498701915) (lf 3473749)) (node (node (lf 963870386017198226) (lf 128658296356966) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 139650796044470) (lf 7674737335355692335136) (lf 139650796044470) (lf 139650796044470)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 6509830173) (lf 7305631303900850290696) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 1071984266072408106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657386792661942320) (lf 8412724187497681911832)) (node (node (lf 127555161366694) (lf 7305604284502109274124) (lf 127555161366694) (lf 127555161366694)) (lf 14295916691) (lf 3260687) (lf 8412526040109193527340)))) (node (node (node (node (lf 1409359877) (lf 7822257255745224917044) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7674701295563557027852) (lf 26941055131661) (lf 26941055131661)) (lf 118761551593620) (lf 3162407)) (node (node (lf 12013756563) (lf 116561923440716) (lf 12013756563) (lf 12013756563)) (node (lf 104465887019174) (lf 127557845565462) (lf 104465887019174) (lf 104465887019174)) (lf 53332689952801) (lf 3490145)) (node (node (lf 972865490711134344) (lf 855771897982861344) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5704818755) (lf 882809985133166628) (lf 5704818755) (lf 5704818755)) (lf 132506789404841) (lf 15435874315)) (node (node (lf 55528088969251) (lf 7305766411889671651336) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912724082829) (lf 7453367415764194721854) (lf 114912724082829) (lf 114912724082829)) (lf 679987) (lf 8264952078723155656732))) (node (node (node (lf 319495) (lf 9371927873127721943092) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 6125012668180596998164) (lf 4228243499) (lf 4228243499)) (lf 999917328870719638) (lf 3277113)) (node (node (lf 86321931657349) (lf 128657088397396) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414164371814629402) (lf 972881983451938842) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7181475939) (lf 3457387)) (node (node (lf 1286173) (lf 1071961172771455038) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 972874287675736102) (lf 125908377182341) (lf 125908377182341)) (lf 130857656139978) (lf 94568200896536)) (node (node (lf 88859811120682653817520134) (lf 127557845450760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223439) (lf 1071975471321563198) (lf 6510223439) (lf 6510223439)) (lf 2089087) (lf 125354795368476))) (node (node (node (lf 80999653353768227677749252) (lf 8043735279319965663286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16107577516) (lf 972881983049285652) (lf 16107577516) (lf 16107577516)) (lf 12765570287405265141786) (lf 3424585)) (node (node (lf 10256777027746147745798) (lf 9372026973210245202010) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 102266662387868) (lf 1044931881311010848) (lf 102266662387868) (lf 102266662387868)) (lf 1603345245797105732) (lf 3252619)) (node (node (lf 1564833) (lf 7453115184498247565320) (lf 1564833) (lf 1564833)) (node (lf 5436399685) (lf 8781505956480817807402) (lf 5436399685) (lf 5436399685)) (lf 132507192090855) (lf 112160387203096)) (node (node (lf 3288670247) (lf 1044916486805815308) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 1071984267951456326) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 112161460944936))) (node (node (node (lf 3288473613) (lf 112162668904506) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 972862191973908502) (lf 12550824099) (lf 12550824099)) (lf 69825364418639) (lf 3408215)) (node (node (lf 2214797335) (lf 139653681234026) (lf 2214797335) (lf 2214797335)) (node (lf 175926021586976) (lf 972891879459389472) (lf 175926021586976) (lf 175926021586976)) (lf 131407277777123) (lf 3506559)) (node (node (lf 10805813401) (lf 765686706262540296) (lf 10805813401) (lf 10805813401)) (node (lf 129207314768067) (lf 8191210149419573297200) (lf 129207314768067) (lf 129207314768067)) (lf 132507191877809) (lf 125354526933016)) (node (node (lf 1400875) (lf 7010483400919983849484) (lf 1400875) (lf 1400875)) (lf 14698569923) (lf 3211543) (lf 9371765739143089799212))))))
set_option maxRecDepth 524288 in
private def p36854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18265fc4d7197d33ce18a83130b5133c616d80ce99df1bc41a14ced87e2105a675c1f3009933a666782be99cf12342e74ce585320372671c4c909d133862b0854299bf12f42714cdd848217d266dc17d00c2185e2f6861699b31bc41a34cd7999e0af22fdc4c90a8902ce02f80b30bf617ba0e0c299198a180c0e04ccb8066332a66ac2991989334e13482bc99a30e4c0304ccf99261b72666c0190689332e0ab806a84b3195c2de4207846e09641034cc982aa01aa663cc2d09c531de63b86031989325e34286d298f30c241a247cf874601ba37bc309068d1bce08280448de30c3c18685a88ddf01146408cc48ddb12342e546eb8dea170a373c6e90dcb1a7c25046e38cda1ba222ac45518311b8607e8cc4800b0eec00245f180a217c20dec03f03791b7e01f8c788daf00bc02546cf86221402362c0510f9d1b0e11e8c96808b00ec02244e38b56138a0ddc03f0375018e0288062840f0154103412b80a604aa02fc05100bd0dde02b837686a301041a841bf807e06fa0e1c03f0385070601f81c081cb00f407240df807a037a070c03d01c1038e01e80e280c3014403046bf87920e52146c5af051910362d6840c881716b420544098b5a1022203c5ad080d13962d584e489bf16ac26f44e18b56138235ac6e10dad1aa637086b48d031b84340465f8dc2197a350c6e10d5119a637586e68cb31bac334462b8dd618aa1f7c6df07dd187636f861c8bf71b7c2fd45d58dc6175232bc6590cad193632c864c8c77196431d462f8cb218ba30ac6590c291a7e350869e8d1f1a8434746858d421a1233cc6a10cf119b6350866c8cc71a8433146138d42184a35cc6cf0d7d1ade36786b68cd71b3c33546618d9e1982355c6cf0d55176637b85d88d631bdc35c46978dee1ac2327c64f0d2d1a5634a86c48c831a54320463f8d8618fa2ebc6e50bad186e372861a8b7b1bcc2de46e98de216f2373c6e90b791b7637385bc8db71bbc2de46d98dda16f22d0c6dd0b411b4e36d85a08cdf1b642d045d98da616821f7c66f07dd00362ec800c8baf175c00645d58baa003263bc03f18ed331604880dd807a0372661c31106a930960188c24998300b40254cbf89aa006a316c6cf0c5932ce01f829b196532f61fc846c997715842e840038532000a65cc017001e0d1a65bc0e9014517de018804a80f317dc03c4c8b888a012a641c3e9183d17c62f8806298f3322c03c4c77847a31da332c6e50cc91f3e00e8062837b31e40de46d58dd61b542d0462785ce1f3a2f4c58104c1157601d81dd00420112002c5c10aba15c413040038076000c34a86270376002c0028c82800700ec2f486050005322e64581c0990b003403c8c850bad32d60b4829e8be317c403c45f38be601e22f2c5e50bdd32ce04880dc99630fa4239845a8f63059415347658df2191637586448e5b1cb405480ad0f611cb63b280af0e5932be2a48518995b1be4344c6eb0d1117e62fc80788ce71bac339465183920a7a321c6510c8532ae1e98588995316cc23c85c6994f09bc17682be994b0f8c60c4ca3901a11f44054629840e01e464286288c471b7c31145e58dbe1792646c03d00f232340724c938dee190a12cc629192609622f6c6e50bd918c63188258983316842de8c190da532862e386f58b7a306437a45df8d4a177c37a85c6993f30243524c7f8b4231fc3524c9780aa00fc0c78c97040e188437286289917322c3114c9d807e325a2f8c5f10dc617aa64dc07f0446096264cc02d00d5204e2a688128beb17d403c4c97831e06f2619c02f186532560488c888007011400180dc99271b943194c91805e0122647cc8d00f1322664480788c031b7c3004c8d8c02322e36f85f4991317dc61880dc82a7054c63945fd8dc617f2643c03d0042020c07e8c75808a01e463a85e08c3f1b8c30f46098dca1822642c6e50be5180e30186c30c49320e06e8045190317f437185e098ff1bdc3694c7d851600a40d745db8bb6189a63dc6f90d771bac35d4c798c4e01e42ed85f898ef063c0dd463180f218c463ac6e30be131ce019806a98e31bf4366c5750bbb17743664c6f88e212d2636c031009931ae1de83a498d3158c2e64c67832a065c2d44c6581e20a8a631c127029118de375863698c316dc62fc34f084931562de84a518aa1ba2328c5df0ca1317625185ad07c21a7433a840898b716d42e34c598942315e3398c558dd61a6a629c3f10886314606084188daf1b5c2d04c4f8c1e19d63708674989b1a3c350864a989719c4343c6f70d0d312621286710cfb1bdc33e46398dc218e2623c015002e1362622c19b0425310e19c83a498830df41d24c3f8b8615cc37a86f70d8d30f62d683e1080d30ee0078017068530e61888380986f0c441c44c3581260332619c10f0095196e32d8c318d86180a280c3570a0216a2617c5ab09ca30b62de86a90dc21bb2615c81905aa225a614c0990805309e2d18438984b04540254c2186163082611c30906ad30861ce8380983f0dc460ec459183716f43438c198dee1b9a60bc193042130561b885368d4f1bac3534c13844a30462de862d0d9e1bba607c5a7181b07241514c0b86e21172604c6f70de9301e1fa83f7003530161298578980709bc17182bc9803064c0ea4bff88e62ff61f4845897f70f145fa4bf984a608925fbc3c70796229a5fac34f06cd) (ReplayFast.packedGroup 6 0x78658581e11d013a7e083808300893a7626a837b0a7d3a6e00f808500893956009830b1c9209c472a4d83897a361c2a98d829d33168c0f78e9798ce073a74ac03500d53a4e4b4810114753a4600983549d1f099c60c45ef8bde18740d84e8d87c6101a745c6730d36129a66dc02319b506f60c581bc9b3318840dd465b9b32129a1a8c65b06a13a2620185a893f3051c0a089f89d0f108c06f4e85978a0d945ec4e83848a08f45b64e8183ba2c6266dc14719b539fe27489798b4610724bbc3f1083925d64ba897906be25da73ec22300c539ee32786069cf3062c0dd4e778406300a73ac55309e939ce2a982e91b4d39c61b18a6c993b0d845e74aef86c62fa24dbc23d193918ce30d8632837b07640de4961936e0e444b04aed95da0d8c5774e6f898e13aa736c5a3087539ae29585291cd3131c2774aab897a137a4fbc9f71556051450149f7828e05044fb496f8b3e1664212496586fa14fa4b1c11708a1255617282bc92a7254c4b289510286258a4a9c95312aa05144b74953828e05044a94e6783561392732c3e118c12c2e58581e71679398e0bb8af8946f041c0828101146d03960e1860301c936266c486989cc3171c372c6e50dfd397e2638514992f16dc64b8c609cbb07cc0274e5b802207320dec2390379000e08080029cb3168c2d3819c9caf086416a82129cab105c0694e538742394618583809c9f319c0e64e4d88ae04aa725c09101c939261fd8e47863216a2722c0370689390e15a82b30f99390619f84ee9c7f01a41d34e3d86320e0a700c4411b8605747004e3b87f216642ca846908ce048c1b682bf1bbe14ca71cc12306da11aa71bc6db0d7214ca3d7c64b0d1e116a346c6b90d191d8e67f83a68e8b1d143b1872b015a1eba3b1c0a9015e1d8a3a2c7450f4202ac4184e358ac6172a719c3f10b5138c61948e2f897e137a716c0f11c570fe42338e299aee10fa713c32709bd35a61948d68880b166c20284e29c4b0df41d44e238cda1ab2710c05d1c3f1b6c335839a9c3b15341a5c4bf069614ca70dc47708b11b8e37186be9c33152c26285329c2f041c2534e15829e313c2054e13888e35b2708c03500e5383e35086ca9c1b16e42628c189c170c741d44e098b5a09bc1768cd69c0f0f1c2b949ed897a16ac60c49e99c0e27b41c689e89c0f0e3c1c88a969c0b0f243734e039b32128a700c3f1091a10e26ffcc090b891b4e3698dfd8cf2101a6fdc4090cf21b4a6fcc5490b8937de2af85849beb152417085cc9be711046ab4df19492050c4e44d319a6216f26f7c4bf09c137b61b884589bd70f8c2044de9897e080c1b885389bcf0fc422184189bcb00740224de388e2173a27fc4ff0b51378636d85dd0ae5377e35c86489bbb1b3436d4ddb8db6376635584de9baf1ae429a4dd5898e16a26e9c2031b83345c29a49ff8dea17122bbc6db0bba15da4f9c9ff13e52a9e52f8145144127fe6e08a4d028a27fa4f9c9f3154d374632682be9b9f049c6744dcd88ee116a6e5cabf15ca050c5104dc98bba1b6a6e3c3e31a9137166a384069b8712342594a418ac216224f9ca41028e27ca6e0c141028627426dfc145140936f60c981ce9903320406e47e1806a01ba3edc7e1064e1f6a6ddc5950b3610926dcc0f107e2105c6dbcc23087536d62ad86690df2369a66bc20319ad36ce0cc819b0b5136c65ff84731b5f1a2434d84a29b5b01bc16e806c9b57090c2fa4da983ba062c0d74da78b6217126d2c33b01ae0e024cdc0171b2a301c067498f931e266c0f18b40931f077c0f5898e9b470ca46174da1897e138a6cfc6750d793676656845a9b37143c0ea4d998d3e1ba26cbc08d012227126cac4d10b51364e0e78c8f80220132308cc8f01c50536308814c9b231a3c37f868d0d7215342998d8f8b2a170a6c6c2030a9a2d7a6c5c3d90969362660485c295130a5c5444d87897a13826c2c3e10811360e27b86970d4935f61f08d7c9b03128c6bfc69f0dfd35f665484090cea1bea06bc3f908d1034606b800f01a135ee2a685c49af30fcc20b4d7786220d5a1a5c4df0d421af21a0c34100260d2a6bac6db0bba15e26b9c03507420c2c1a14d718b4a13ba6b7c477094535b61f984189ad70df467b4d698ce61a9c26f859b080d117e23e845e9acf0fcc20e4d658cb21a6a6b1c6dd0d6214da6b0c0f1087d357e1388d4c88370fc420d4d5d982208a26adc6db0d7214e26acc5a309d5355e1f884189aab09c41484d5386fa11b26a8c33909dd353e1e984b89a9b03c41504d4b88e211a26a4c4091a8f19e43744d458a9a14da6a1c6750c8d3506264853e9a7f0df42334d3d8c261ba269dc69b094134e618e84169a6f03c422184389a6b04cc2344d33899a006a698c615029934be2ca84de9a5b0c7426f4d2b81921072694c4cd0996006a693c3bd094134961f984669a47060425a4d2182de12d268fc253044d3476057814c9a370c741d24d1982ca173a68bc6b90db534561e383969a27324c306420d841a1502688c5211a1f13242754d0d8dba09a464982c29a170f241cb4d0982ee052a683c3e308b9184633586109a0b13dc681c6b70cdd340601a806c99ff0e141c4830b075533f6267853e99f700b40364cf9852e037230bc25d04be15f40fc417d80be185c0be4ceb806233aa67bc3f9090e119a103c21d031a081a67ac01d0286)) (q (ReplayFast.packedGroup 6 0xef432d482785aa1e4c41388328b0f15242c34827904e22fa76dc5af1f811e4e3c98edb07a612c425a8fd91fab060c2264fd38a42162a7e2c1790cb53c2634f86850cf216cc7844fb188f2328276dcfd30f263b6c16b8fc50f9216b47c3837906da1f0c37486db0cf21ae47de87c1098e146c274831d067a0aa461e801b0f4e1ed413f8fb09e130f8423c8f089f8b1e4c7ea83d3096a05bc7e28fd29fb304e406b4fd784f20a8a7eacfd31db616b47eb8fd506da239c36d86b91f7a3e244724fd791da3f560bb8fc5815e16b42de86e90c2a19e47e281489fa73b6c427884b0b5a0db436d86b91f7a3e244244fb19f620fe421b8dd51aed3ec6228844907f237547164dc58b5a371276dcfb11db63f4616b87c29f9701641154edb9f620b547e582d70f461e640d585ad0db61aac76d4fcb85ae1efa7d8c7931f963ec47e883d3096223c415985ad0f06111436c88cd0cea3bda7e8c0af0b5a239c0bb86d90b7a19d430a8d8502923e2c4664f259e4a0a327d8c7931f9616b47d78fb11de13f361e984b49f633ec47e64fcf8652102a7e6c0af0b5a0db436c85bd0db619d430a86b9056223d47de87ed11de3f340e483d31d76057c25a4fcd91c6361476b8f8b11913f2e7da884a9f930f4c2584fc78b4e0b427e1c3d30b053ed67d888448e8705dc0b887429d0b213c2ad88488f271e4c45f8fbf0f260b547424fad877a15242c44e859066209e2d788091f8222e22c3c2490b0d1e5e7d686d88f270b5c41387c31f7e0b5416b88270f260db43d583990f7d1e4e2d687970f263eea3cdc79b0f420e6619785ad0dd21b64742866d0d420e641108dbe904f0b5441385ad06da205c7da88ac9c8f0c5c72348279f7e209a7d9c6db0d723ef2413c82705aa3ecc2d686e90cf202bc7e1805d1a623f16091846907be10227e1c5ad11523f060d58f609f6720147d98810904f209c7dfcfa107053ef6262855b0a653eee25f8dda904f0b544134fb980ba0e62413c827097e16b436c86a110563ede19784de904f16b41b687f7904e1fdc7dac05d0dd219b419283989f670cbc25f85ad1bb53ec62d68faf8db21a847184fad8d42389a7d5c6a11b7d3ea62de805d0c2a053a7d3c32f1f4b01743748fa38cda0e627d0c3191f3f0c2c2774f9d868613ba7bbcf7710653e6e7b987a29f330aa44364f979ece1e8a7cac67908193e4e18c84d89f230ef42584f8f8552216a7c6c2b10fbd3e2e09180d69f13131c28d84ea9f0f100409d84689f0b0bc42e74c5d88f231727c1cd4708193e061978c3c9eff09e46ca4f7d88f2380a7bdc31107053de65da8bab06be2e8a7bbc2a910c93dd615887ea9ee70aa43d34f71855221aa7b7c7cd055a20727b6c3e918313dae2d888ee9ed316cc6504f6785621e3a7b2c7a3107a3d8e0bb84771c053d8625f8f5f985a138271bc4bf1c6d3d7618b83889eb70e7420b83f507e60e227acc8950f86049c46d477782ee05c43bb4f578b12096c2934f558a4607da7a9c47d08b13d462398e029e9f1a846d04f4d8b6611f46504f4b82e6196a762c01b019a3b127a4c2b30efd3d1e05c8cb69a570cec6954f458d7a1a847174f438b5621127a0c15b0965313662682c29a771a2469d4f3f85621fca79ec2b30f0d3cee1e585729e730acc3c14f3787f6006a79ac40d080e0a2c2024f338b6a0ba42e24f31877a12d2797c1db09ed3b0e33c86ac9ab7356c2c785910a721a3422e4d5b8dba356c3438ec29e5b0c6418584e89e57066c2754f29843200641c44f27888a10da792c59f08113c8e18e84ee9e4339241c44f1f897a3a3a78ec177029d3c6e69e814e9e3312f46ed4f179a8e102a78ac3cb0cb5306e60d8f0a9e271b242b94f118b62154c2e14f0f85de0a82786c24300053c2e1f18e1a9e13101c212835f09413c1e1fe85a898970f8c6838c4b080d3c1647088fb11a60d3c2398bda90c70aa44314f0385621fc2780c25905fd3bfe1a784f49dfb13142db85d89df71ad435e85389df30b9c4464ef7865230f277ac31d077a0eaa745c0af02ee3a2c6c24ef381b2109a778c2a910e13bbe15488789ddb1ae437e85c49dd70cf42774ee98f8a02bc4604ee78b5a20ca772c5531b4d3b8e19e83aa8c2300f43084ee182ee196a76fcc930d313b7612a8d749db70ca46d04ed98b563a1276bc17702913b561e58d748e4705e43914ed383260862768c0af02ee294a742c4bf1ab534c62d680af1a6105f603e817c99b701f466d4e758b6239d2001c1e3000536ae01f8daa9b73110c6dc4c458b4a3112379c3bd1d09007e00f86f29cfb009473e4c9d993a2f726d4c0211b5133460408cd088bf0fa422f4ecf822a013a766c2e918b51b1603d86c49d33140c74c4ecb805a0132764c51f06ad3b1e1c2838307e63b16185841c9d87166c22e4ec18792128275fc5af0db508a60d582289d7b30441134ebb84f20a7a75cc5b30b853ade0d28d86988b0b4416a8c449d6b024c00780171aae0d1a759c5a50a293ac62d382a29d5f062c0ed81ba9d5b124c06b4dbf865e3682553caa7157d27e64fc8dbf155928de51b896d01f625a2755c5b70b6623ea742c3631d092bbe4df8aef17b93aa60578d7c9d4f062c12181ba8f2b00bc0498109019d1e4e3c98797065e1e52752c3f308d117c604083af0be13a8e2d486f11d43134c00d4e818a0a0d5a585c1930425) (q (ReplayFast.packedGroup 6 0x1b747b086c90d6215d410e90a69e8b3d148534fab8b563eaa85fc2af0ecd36fe7618dbea17b1aac6d04dff9bfe1b1a85dc36d077a0e9a85cc5b307d211f46ce85c6a16f16b465050b584ce16ec35a50b388e23282858c6630d5936066c085c69b1f363c29a50af86e20e62856c3c90cb542ae17085c89b13362425148d191be32c446850a98b6a32823b4c47708f21da2776ceed214f12fc29a48138ab6204a852d0a11bdd428e2d98fb0a14318bc357509f87963f1284ec3291fd1426e6b48f129baf1b6c25f8dd69a6b11c469a5099898a16e42a59097837213da84acd0721271a3429950918032100a847cd65072942361b883949f573eac36c508b8cfa1b72844ccf306b9421e2d58f60a10b0f1c1ca44278b76109a32ac5dd0ca9420e1a78bdca0e341c42504c6b86da31aa840c2530aed34ee69d8458a0ff0fec2d44d1b86da346a83ec2fb194141ee1298ddca0f31a1c22d5077864a0f1462c8e8ca0eb1a2c839c6751d1941c634f86d0a0df11c421f506d864a3712835c54d1e6541a61b88e18a0cf094c2ba5065863a3712831c6970d8d418633486f90b91417e1928c3ca0bb0ef423884a0a0b70bec70144ed898e13b282cc4710b95415e1f18371064a0f14203839520ab19ac33b5053864a3fa2828c3711895413e0088019068537361f18dcca09b13342774ee380ca3b8a825c5b50b8941261e59047849e35d2822c8d507c622da818c2a92061410e1588736a083094c6ba503f87c2371281ec4c50a9614d281dc749055e2072747c4171d1e107281cc44f082d40de13f8281003540d6266819ca0670aa41598750a0630ac43e8502f87120ea2816c30b070540ae13f84cd0b5140a62398d3b17fd325601e8c94a04f1dcc62988c4a04b0dc467f4eb988fa3ae2811c3df082d40861aa85149ea70fa47a9501d8a9a14cc2ca85c49feb0f2402e83969ec7399c7078c049e3f0d3c73a4863878a38823cdc4250d021a2a163cff50f360b1c425901d058e3fd42d78f631c6a3e1443188cd11b623c447b887907d216ec78f4f63858e3fd416b88ff0b5e236c3e18f6311cd407e0bb84a2a03b3fd4430501b835630ba781cf03109540160d59004a03305c450150138ade160a163cff50f363fd416383849ecb1314477479185661dca163cff506da0b1c3c888611e8621147fe8e368f230b1c4218ff505ae213c4308f431ec90b1e7fa82c710c20db47c28ef10b5e38dc2a48790858f0b5c1634e8f8182113a696c4d30b510b1e1638ff520260b5469683f5071134b62d786dd0d0e1b6435086690d3612fc7478d2d06da105c20e8f711f322ffc80b83bd0712005c00980cd0886128423b88d29d1f16bc36c86a1097e34b413c841d1d1e405e63983aa9d1f1b7434386db0d720db41de8389063236547198e8f1dc21edc5ff87b4a02b11f423b88c6a02716bc7fa886111ae23d44718f630f7d40461748ca0a01f05dc701500d8a4213a2805c3c5094140260608e7ea00f09e4719479b85aa1e6a431c3890b9e0b14724479b90c61e6a802c6d90c721a841468fdb09c53f761f98fdca007017468450019a7a3b5a7ffc52109e13ff62a485ca9ff713342754ff9898e146c2744ff7851608aa7fac2c707e604e42344ff385521ff27f8c05d0dd2184c6844fdd882e35b41858e449fb70c74052841c9d1f23b47de88e48e8b1af435484f6858f1d1416388be98f7156c7de8c7b1b4d0b1e16388611fb63a3c2d787450db60b543558fdd10113f6e3a288b89d1f1d144194cff9f7a31ec7f54745858e218416387451c6a3e1467f884b0b5a23c447b887911b612f42dc83e31d1d3f461f18fc187c223127dac16f05fd33fe67f82c710c133fe7da87451f0a16b41b687910a923f6a3c8c2f30ba11d163c887451fa120ee25d84e8906f0cbc6e247f78652101a3c8c2c710c20b1c41b88630e8a0b543c884b50b5a1fdc1f18cff030a3fc47e0883b015a1dfa7f8c8111fdf0ca46e24cff8f323f043df47f7901a3f0446b479185aa20dc163879107a61e6e25a83890fee33fa3c8c2d50e8a0db416b879b0f2120de1638861106d3fae2ad85b10b853fa61f18dc49837072475d483785aa1d14163836d1fd2306c7f588369fdb0a2460c4feb8b5a1b743438f0b05ae1eea41bc36d0b5a20347e08836983720f460d82d70f3d3fa616b87c8983716b460d4fe385621fa27efc6d90c721a847cac28d0b3a1382431c3d307091d163a282c7109602bc2d68dc711b5211e02e814e8e8b0b1c4308745015e16b41638faf107716b46e388d6906f16b44718c1b11ad1fde0098cc88e8b16b47d785ad058e0db43fb86d90dba19d43438861027e20ec42383e31e161164420847d07a620dc25884450e8a1022430cfa107111fde2d6836d070e0b547d087f690bb3e54356479388f2170a163c7931f0a172c2a48fdf1fc60b1c4318e351f0a0aa41b6886110ba13142db834f0a663f9e35e86a909e93f9617985ce9fc720cc7efc7931fc63f7c4254fe39fc60b5c7c28f730b9615241b680af0b5a1b6436d86750d7214cc2cd84089fc738d42e5854906da16b436d86b90a6613144244fe18d6e13d2163cead058e173a7efcf851ddd3f760d58dee9fb738dc7784827898a156c77f4793904e1e4c1b68fdb0b5e230c45f86db0d723ef47c488bc9a6713c4275833d1a653f6e3c988329fb3) (ReplayFast.packedGroup 6 0x2fc77381551626390c7df818522323c0c7058ef519ee111489784b906e20ef469d4b1385ae3b9c8c58e4322322c4c2228e0b1deb1ba433c8ef50562417c41c4ef5a0be1f9a705cf8d105534ee77386e90cda0c941ca4c6f877a31ba05fcee71ede44cc0aa8f751c86446405f8d3b05ae3c0c705912f0dd21a7c8c3917321761282705cf03223211dc8b9836d1c163fa269dd1a106da0df489783e308ee41d477a8d3aa25f3f8c41e5075a0ea3c2a05fcf751c8644cc7738f6f017e0b5c78186e90cd21a7c37c9171225e461e23884791c5a221c1739186a25f3fac25083c5115502fe7218f6f02aa13248cd918d05ae464c7d0918b017e11248c88211141102fe71691a302ce02fc89751b784e23652589c18505ae2c4c8db9192844b080c11251b9890e035a8dbc4b308c605628dac57b0a8146868d08d0ea367132427751b186e231ea8d7c0c11c2546b61a788d2a3570cdc1fa841ca353157c2a051a78b32171a8a1cca910713e7e60b851296a70ab43fe4b1b901220341f1914296271324509919294330f1432d4a1389de00dc7cf8f9c941328245a98a1904422c6a504ca09043a088c5094a099412087c58947fb85d20b9c3fd51a585ce0afa8d1d13d233946866a0857b074d467e278839d0b0544260989108a33b0fe42d4519b89920b5c8c984eb1f4215f47ce8541002208428ccc2030579462e8c591929bef146c6fb4cd1804e3342749ce93020a03ec4b651978616006a8cacfa1070d464e26491412323004400c8f9ca3173e841c05127a29a1fe288ec3170701055616d8154a04f10743e7c5a309dd05560aa87cf09de168c7e0c41d0182390a641d015204e11e446a415585ae05520abc5c718b644720aac2db1dce1f3c7fc8ecb22663dbc0aa84ef0b46169426584cd0992390c0a881572312045c074801b00ca3c0c87a8c8322ea0db4236912699074464773847108d23f0464182b11b8a0c943ef4dbba2761be437d86812316464c15891910fce1fbc1a78dbaa32720e47328848a3230ac413487e707c21b528c7c7ef056221228c6c7cb05621fe2893d12719413b9e2d78ee6a1eb3aac87a5127a2b20b9c7e091271b89462e4438e65112146260e78c64a30f221c4059163107146162d68d48a3070d3c5b4514ba296206a8c0c89b05c621f28bfc2710b512e2e1bc83a4970f0dfc6a04997932e2e1c1b08b8aa2fb1004098917b870611b27e0cf611f8145e61c18466a2ef3d847e088b4a2e345c47ba412f825e11a2782c49b1e0945d68998f0322e745d41589172a2eb33fc3f7517399fe21228b8d1191e0645c4158882b20ae20f28b8c7e920ae1f7a3e7c2d70f9d45b61eb858a8fc31fac1e287de8f9f1f8428d82dd0f9e45b28b7d13d0b5145b612e858aa2d7222c23c8886a2d316b48a847d982d6045c22647d38fa60b8c3ec462785d2189a8b3c16b022d4596173916384d2335a8b0c65f0df5457e41c915d85621f9a8a7d14f1185456e6da88e6a2b30b9c4415157854602742d4515581e2454e89e82a2a2a30b9c6da514fa07e234a7c1c5ad1f05453641182031095452e47f820311351f8616e825d05ba1f3c3f0858a9e5713242a28f2b228308442a247e185ba45041d087e0a28f09d413b801aa283450416e9146a29315bc2c451478ade1f3c2c4514582da0a8289ec27b22791f3e01a87cea287205c40a88010ff2202426285b104d216bc369514189ce0b742a28dbd0422066416d8cb51edd44fe24784b4a27b09f400d513b8b8617242d882e7112132d665a82a2a2730f142535137912a156c4484f759eea210a89ac479118944ce42782b10fe944c609680b5225f05fc0ac512d87fa09f42d4512b87d211f46305129980e006c05d84189e0b3c14476512791060c9443f512585522162891c0f1054910de21b91218b4e0a7a686c5af1a19447e6018882a23b16c443a51159112300c43550f39e6644542e25043907a11f441c4ae785f20bec56d477185ce0af23b5c2e30eb11da63b4877108fa1daa3b7c77508e61dba56ecadd05f20bf45734add96fe0bec56e40d3806e0d0c06982710de1390e8798e432085446e88d82ad055e1cda88dc751056a1f4285fd0bf10c944663f182b11065445e174911585ce2162889c12f08d9444617382bd0eca1722887c097013216a2886c2e71dc9442e1e38d74a2070f148814933926635d2884c40108d1441e247910581ea10fa881c32517913dbe8188f6ea203213412a87cca1ff0ffc1c150fd87c6439287dc43b02d610da87cc4bf1c4d43de0e28e58a1eb16c44654c83907220f4427847d107220f4641882aa1e7390c3a44f3d9e7a213a878c1ab034e1f2a877c30906b143b625f8532a1d7123471a4eff8a963bfa874c81903562132789c6a71e25439e1598832a1cb41e436e50a1a14208aa871c5b30b6a21a26cec5b308fa0fa46ce85c2a1c30ba437a8ee4a1bf31fc6c34f6187c60fa44594c0b8a963d82346c68d181543761bc801aa00b16ac80250db8b460fd481050d985661dea86bc5a91d43134475050d59a5a006a869c333083943462cf845aa19f0294867503b85c23532819d0332075433e18e841e8f231e4441e50cd86da1162865c84f21930aa443e50c787f63652656c4771b9a32b462d50a5a14a2fe2862cf9910853bbe777884aa1873e3c41550c19ee220f27b0c5ab0cd2)))) (q (q (ReplayFast.packedGroup 6 0x2d068f987868deb2d0435c8533203a163c37a4b418dfa1b6c2c685c4961b2c340ed81e516812c3658e81df16192aa60e481f6940316b433449f593ea05140a08a0093eb27d40a38aa8948b29144ea4a3f947e272a913c9db148e050c5294a4b9486050c5274a4594a2050c5224a3f947e050c52552258fda1f340d587caa447068c0d288448bdf009411185ef1cf9079e01081e692db03fc083896c951f266407e8a8ea44300540664a718122037a534ca7106c629a290fcdb30421079e0f38044a43b0db42335219801e486290dc26f057d486600b8344a387006400b91c2845f08bc0ce52178326073261ac02f18691ef690b87bd02e21df290bc17902ee1cc290ac3bb075e12828fbc4c723ed484e2448468a423024c07b520f81e2047a906c473094545568aa920b89a20d4c28a52099ff613c42758291061e00dc05b801a9c7b168c71e846ca40f169c21c4e0f878e0c9c2b98e0f09bd340e68184f483030f840c052058b4e11a2901c4cf0a2548061ee83aaa3ff07fc66951fd836e0a7a8fdc6b70df947e626491f78a3a13aa8fac37f08cd47ce7728c9f1b0d47c633486b2a3df09bc68482e30c1a47b664982be9baf16ac6eb430390ea0aa4424400d860600ac00651eb98ce07420cdc2150422066c29f51e9873e01b40098380a3cf13242a051e58ac216128f1c3c918a9478612d81f4a3bf15842a0509b8796426a8eec6730cb9378e1708de2841b133c106401d80f6007437751db85c6467a8ecc36d0a7d475e0938cb0a33f09a415f517386c22f2a8b0c645057d4516057840ca27f1694151513184d21762884c6731879360e2d88d8280d301a41d44f298a7a3ca273ec07f1cf93d0e2d78f42933700644cd4e55862e3952002c2470009322601e8c889b4b0c2c6d250bb8b5619a2821c48d0969402601b8c3b019d3f060b8892c9e5738d40b68c689e0b031c64e4e85806e0d0a729c38d15fd32b624884b4993b111c20c4c4f84a60bfa496c3e3015610246278c629077122425a41818db219d42048dc505120c7441d8c1881d711dc62d40bf8a82305c28c409b85b60b7449680bf0a42026c0c0833901d506061e985831ff213a4264856e81d702fc290892d01360f4c0c0860b1ff60cd400d8c9d01d6113264ec5210b060b5c0c284b52262122c7298f2b1f1215ba0c0c181097103ae1e98181227d026e05f892d0c1614847fd809b0672471c27485a3083a02ec00d409b813602fc496860b0a423fec07584e90b4a132c64e801b221205ac8a29032993b24b40758ff9017e148427484cb06ae132404d8451205e33044dfcc9d137d03ae04d80bf125a182c2908ffb066a006c8b085a30992131c075813108da15bc8cf40eb8b46006c2288cad093603ac79e4cad825a2c6e0798357087504b60ea919a81d744d45f640e7a27a3c1a04dc92d017e148404d83392011026e05f892d0c1614847fd809b09d2168c2d284cb01ce02fc290809b09d2132c2d285a31ff20b5c7fd892d0c16006c05a812d014603a4075844906b23c1424d844905ee410a04dc0bf125a182c2908ffb066a45842d185a50136039e00d80b50262039c051409ba2c216942d1892d066a0c7416b80bf0a423fec8b982171a6602d404d80a301d203ac22490ba8137169404d91d10246131c17b90cb1636445c656856f23ad32b67e08e8511ce21e465688daa3af2d7c5318b2523ab0a2c8a651d381d20a8a8e8c1650541473e2d382a0a2c302fc8a7c52109d542ee24d82f7229e410e89a911717753a162ad8e85055221d26ddc33909d1182e19e8ffe8c03182c3008e4a925b0b7405f85211ff636ec8e091c7125a410c00d848b2211410e05f892d0a423fec6dd91c1238e45848198f3d2176410c8e6c4c72391410e16b85211a1e4734821883d1092212c812882aa39b16bc15987570f0245443c14b6784062d9a8b0c447225142ee49680bf0a423fec6dd91c1238e1104894492d817e14846dd91c723823fec8b99161017e14846dd91731ff647048e390bb098e24b481991c9239744f4719492d85ae085c62991c90936432c871892ca3930724810492da26a445c65085af224e24b28e3c4cb066e13a26ddcf891b752b9e57391c596fa0bf45725175a2ea13c26ddc0bf0a4213c405f8dbb0a4245d28e1c2830de145ce68880be9b7702fc2908d591ff63ffc01a8031006e07e40ea90bb22e636ec2268c23220d42ee05f852109d6132485d51c1867e3ffa8dfc165054946f627591bb8b4a0a828d0c1c50339466e02581f8a32730940fc519187c6102a8c3c11303f536ee0c08dbaa2eb0d0c26584eaa2e70614018803701da045a3a6c2e70e9902fe16e80bea2e3301c8b75135a02a44d446a5161a2fa006a85dc3d720253f0645e855b117d320e266919082ab09e463240bf9f120b6c05f81551ede320c19c83a91f423f0419c83ab0b46169c1f984e9205e15ec2a08dbd1969320e05f81551c863bd405f91331c86314c87a80c101f23dd470582d721760c7420e83f3225e46cc6418f0306e245d285dd0bb0b5e0ac437487ef0fce198c5fd50bb909220e4411847917f60b9c8b085c6a0eb0f147c6c4790dcd3bd60608185088e36ee259816702b102fe7c482db017d2c4e66b88cc817f3b9c89980bf05ae2c4c1e98e432232061425c84b5088a11c487a8dbb1a77152412e85889627) (ReplayFast.packedGroup 6 0x271c07e89c2800b36cc10c4001800200144e380e502ba08ec4a84005800a002c0838001810a17f400089d1184a057494f8074808b271c0728950800302142fe8045000a05a40b2817f1386365c4ea800101be27841ae8d9a82ff05a40b2816d1386365c74389dc810b00142f0808525322542042c00513be07bc4e789c9010a079a022c00513920114541407582ba056c4e18cc51389011603a895100420a4c2fa8085008a17842fe926502be05a40b289c70dc2270a03ad299000b00140ae89c7007705a494e4005800a01d44ef8e5b007627844e18ecf06a2275201dc03b085d01d64e180e501fe271a01dc011009a00164e18951000a270c01d89da800b04044e3815f13a205844ee815b138a01d40e781cd085e13cc14989e1198a0eec123860519121a54042800480eb271c0af89d102b627142fa8905032a064c4e682d105761ccc0bf8f1b0f1100ee4a885f5010603f401d89e1085e272401080450bc217f494e816506ba365c06f403b92a201d464780fd0bea0904041803b008a001c640403b876a00ec2fa808304821bbc63a89c5048e05944e84c879d2201322fac1d7190e270c2fa8d93039a00448c080489b2717d464392a7138533e672e89de990f33e464385f499f3075c0e68011009a17d2643cc8703ae277c283850913c227541a880f9009d0d461dc829306a24a8c4e84c8783ae364a2fad2a512a110be95081ce876b041c4e3815d047704044e1407587720eec1da89d513ba10bc4eb4005800a273a000c1d70002057c11d89c6801717d44a8400193a2002c4e881d712a2321c0298001000e01d44e2815b138e03f402285e10bfa33e2643c951020225444e8929d138e321c647c0211391321e0b089dd0776091c0eb803d18ea0214541423b82ca271402985f512a208ec64389c8847708ec54142418526073490b81d3139a272402a82412552321c6478950a5530a5c4e846e18dc22712644c09100a60a5c6444c8782be05b44e38c8713b9323e0e38c8e86bb4a84210801906ba2754211816d13b94a9e07289c7053a4a72952c1e913912a0e4ef81ef139d274e0f985e88beb07b4541435198da01340b689d30022277418081cf084613cc1a880e281bb0a5c0c581db048606ec3128623186217d400380dca5470394612529f852e270a005c1ed0015039607289de9d9f4a7c009804c81cb057c4e889db01ca3b3a646ceaf1391070e679835681cb07cc005c2f9139d002601e829b001217d464686230016070a004c007001203920c7c18f0536070c3018e4aa543141c4ef529f8a120d5a94ec2fb13a14a6e16a8218984b0bec4e34a87984a271c1af8a86a53307c44ef4e5d9cba273a612c36306be25444ed8c2513a5396e72d804ca52f03b41505291873a40b2932c2f913a1460608689da950f274c4ef8ceb15070bf44e749ad950626b41b18bc895070d7c1b089b890e721cc2878d7706ae006418a81d50a8a0bd42b748938ebe0acc415488f87e2499243bc26f19ad21ce2878d772521215e44982e310ed215643982e3111d200e17482e710a91ffe17482e710ad10b621685a88ff71fec3ff82e310051dae3b5874c8ea707f40e9474d8e9a1d4a4bdc97b02022a0a4f3d1172301278e4f18221043a279a4f1c9e3043e2a1a94ad13d05414a4e07a8438a5234a44287835aa523143c921856f0a8a16940cb81d5251f03d4150528d806e0352643c3bb190d4a2e1858346a407157c9014885830612da3c5d11d070249dc2d44735830612ca390c72102f205c43c547218e6a05dc390486790ce0b8c442417d804a050c0be528987d210926cec1271b3926be1b1835f135d4a1e1a3830b074d4a160bb8c62a50705dc89c528184de0b8c66b527f8792129a93ec05d015e053a93dc6e90c260522913c3e3015610224fcc9f9244d424e1b8909308b149e684584249c6f0b9c7b44df18b5638da524c20324661d947994a45839207ea51ec05d073527f66498c0293f737c451e49f793f62a8c0a28a4893230494642495b828a27f24acc9f71489255e4ac899112ae08744ad4991843e08844c0497f882a0d1a4acc95912fe088c4c852778032005c14150dd9af20fcc227841d018a493405c90dca4eb072412d851f03ed25e619c89791aa149ce1ff924ca4e313346a8526f8926172a74ccdbd1d321502362c519198614fa2f2c5e50d89038604680e0a4db0e7c1ec4d0187463402935c1d503e949a60c19267891e12ca3bec7b3015a1e8a3b7c0af10911da63b4876f0ef949961ab843ea4c709a410182c2a4c314ac289525f8b6a0bb44ff525d9af6327c6f7525b899e150284bc5b9212d496626792578aca1502852c203214910be2178cc288c30c5c2308388a4ab443c00d52538b563eea928c2f11835493e1f9924d88da492e0b38466999b00446665249806601ca923c3c70af1491619c841681cf039c00d52438932173a920c5210b0548fe2b285129d4744f4751523d87f244725a1c36723ba3a3211ec241047a08dc5a14f4787e609e409d8f46a4770fc491cc0f1087501be223841e805b00b40374b998a4a2e6269bc3f11a6d48de6f98441246b00dc20b4c49987a0f84624523385da09bc15e4ded87d237b2918c0f1023948be2a68534a353133c8d4522d812a02642344c3f8aa616c461f522b87a60e92914c55f19f927c60a3814113e1)) (q (ReplayFast.packedGroup 6 0x3d724d6c0cd01a200dc6bc43b5935a0ed45e1524b8b4a422290ac0c901763a82904c0c71bcd11662508c6b08b142c607481169f6f092c2aa85748ba70b842a485d29f0342c45fd4ec3897a3e047618fb6886f0d340db843692930f544a451cf88f239820a8c46d02a20e9a8dbcd7f203d46061e584a6a27302e4694508f88f2423a87ec4771cc143562a989e29de70f7c77991cea1a3072c0ce50a1869e312284dc5ad1b8d423e1768ca098a3111c6284f95853e0a840b180069e6f049c8724f1b898e3542366c2f90d99142e2d6850a9b9f09bc6e747978b5612f43cb4f13806a3322787cec309bd3b3e1fa84fd21a53a9e6a3905e9d230ce47fc4e87897a13d21dac3b517ad39761ec84b098e3094c2a98c711e21396e057814891bf0d041a38035074d1f1e46f81270f8d38964268df9855221ea6d7cdaf11f2156c47e4daf8a9a154c47b4dab91f624042a588fe9b2f125c2358d9382ca174a608c05d182208aa6c4c56519f935a617a829e9abb4a6c11a4d4986fa493420080cf006e00cc7124d2f897a3c448fd8e7499f315347898e2e93cb15b429f49e39bfe15ca314c0550c5125fe01b897e93ab27544f189e499e70fcc220848719ee4a4421c815d096d339618e87ab067238bc3df4cd5841e0672662c269051932ce74b82a2993f049c0b882e318c6344c90d4c8f86e21a342994a158aa62852646c127243532262b091d8990f09e46a6460785c2181a36ac26f0da932062498e2c98eb124c612c3f91a7d2c5636d8ca10d5634ba31bc1ab0d4e18dc7ca4a9586523cd2545c4bb0b2a37e42a04a8782fe168c6a94a8586523e0a541c2e71951286e65f8544942b31c42e44a0b89fa136462380110199168625e85b70b41278623986e693bf0fcc4eec37d2499276e77591a293b3141c0e949d78df22736322868921a20afa4d5d24b027926a64d5838f13511f764f48a948fb727343ed87dc93ab01644f18a8504462a2a4e9ccf306a927460088015019d1f6e19287da939f00dc66c49cd86521f6a4e5c03519b1272664f8e2e938f153485349c5840640f24e1c0991e6d26c6063841912f7169c14843e78a6a377c15e43e58b5e0f2c1948d69213630bc6e2865b1aea1a6c90a81a1035a0f941f3817b049632124b6c271236e43524a8d24b1979241e69e8c62920b00cc036482d8392319489180f10b4e05b421c47ad808e07d23ced11710f91e2623b8d888e9b11dc6d7845a8c870b8c601864305fd1d1e89a88ec8e8b0f1484791388e670064108472d86fa3382377c4d702fd1b8608986d68dbf4284270431986320e1a34ac5610b9919561f883f52391193e07682791e1d08362af820c8c470cec20e461184e2030c148460783fe0af2301c44524d117f626883530a2117d61388c648bcf08d416a8f29074d178618583888bb7094c62786550ae915761e38de08a1702ac6a444fd802e004c06640ad815a1eb4054882c815b02ac056879c8903206440783c9100910be2848d76843b1cb43a3407980f2286c505821d14290eee1a784fc876f3ef42628744876b26b41b289b08767133c2648522875b241c78d405180a208dc10f863086bb25b44bd435182460aec236836d18f50a6e290920884870fc4922424180ba357211dc54b0ae5079e2a491e6839b113c20c41bd8d4e12fc6f782870da9065600d84d7041e05fe1be854481fb006c60390d281cb01ac1d440df8b5a43f206ed1350b85022e2d2829e81131d34174876a80f301e45ab8221163901e6111821f162901de2bf825e80eb0e741ec40578a0a308c7408523062a13ba022c53d043100fe2348388807714342d4400b8a1e0d5a004c50b0b51001e16a8b0b05a10006005895101ca271c00089dd02da4a72000c00b12a2001c4ec8045007e275400089cb075a002407c804b1392004c1ab84f300ea06f467c40098016254407289c7001200ec4e14009800e27641d6800b12a2011401f89d50002272c03b816513a2090c14d800909e60d6c6bb842113ae015c30840778002272c00589511392062c4e2800713b203944e3849f075a00fc4ea829919aa076c30286070bb6193c0df84f306b635dc21089d708ae1202004c0011396001c4ec804500ea090c01f89d50536002436f842103ae321a03ac00713b2011401f89d50002272c02b805300ee275c4e2831102c605944e189d1001210841aa4045810e022c022403f800e27641b18a8712a1001e4ef800b12a203944e380011396274c4e782390112002c4a889c901ca271c00089cb000e03fc4e1816902c605ac07e89d1138a2774311805301ba36aa003c0011396037c4ee80dd007e014c00389c502c605944e189d100ea0a6c03c40df81be05ac4e140df82ce27140b689d10002272c14d8cb300f3180c03c40dd876e037c4ea4079800232344e5403f939200044e5803f00f217e461885db01fa03744e140fd8002272c0b489d1052a3aba06ec9c90002272c01f80751b2e059406e89d080eb000467289ca801700044e5807513a205a40b2800b1386271407e8c3119a903f603a89d10016057c4e38083000203f44e540df87760ecc4f080df13ad03f62f3855d139101d603a89c302ba309206fc3111d0101d61da800113960a6c12180df00ea271c041800281bf00044e586050bb6078c00089cb05363a9c4e440858afe0f72005c15f02d2) (q (ReplayFast.packedGroup 6 0x120c3c6877d00da108416a8f41096212cc0ae815f015a04ac029800b15262a9c01e809114e247a41188d0118622ecc5ae8b2317460634006400b85aa1df42418f4109620b74259815d02be0b64036878d015a04ac6139207087a03442df808905260a9c83f800b011a2fbc5398145146247a41188be10a7e2dcc298821c811b01b421082dd0b8229dc5508145011a038451985ff23d208c43048be316ea0aec726412b984e481c21e85bf159e2afc2e0808915a20a9c83f800a815b12cc0ae80d1015a29fc07d8a46815b12cc0ae843d02be0344210812b024e02b41738a5e825708fc52f8a3b031e024409582e90c0108fe05480ab103d063e5398a3b0b82115c53b8a6b1e5230e461b837b14b20d5c11f84f30a1e063c52a44838f1a1df424e806d08420b7416c82d50e96123c7a084b302ba057c92192070eb202a421c80d1148e297c51d8a7311360b8c0938e4b1cf6120a3acc7750eb2049c55f82a10ed51d2e247878d0efa01b416c82d5096605bc0ae815f2486481c613883f0e9620944968e33106910e61f884388efb0b7416c92cf0efa0b64220806d05ba0b543d082b30eca1d9c3b987571bd609a40938671192646923bec44100da0b6416a878d0f421f6c0578841091a173c17082b30ee61df43ab48418f0e226c7e088e08fb70acc3b347a19066208c41e8fc10e911e3616e82d9259d1df66f58269024e47b433846cf84d2049c15f845b1bc63cf2036c06d2372058c24382d90d9e11148198e431c5607248df47658eca1df405580a910651d963b3872f015e1d22367d2af00d915de24383f9087101b6036850187f21254234449f90460acc3ab442fa1b2210a036c2dd00da11c495b82d9085e1f244768261109d10be16a82dd00da11c409182d9085e0b9c24f858d0b26171c3b291a4893f0b9c36e8ca1192616648d2442f91161ea4411826182ee4b4a04bd1a7234901b61fc806d05ba0b540b18e2b08ce10fc188843906da0b6424f8d3f085e3ad42d2913d254e276c0b280671e860a9428781c91e063dd404b8261077a14046f8865b02ee1e32280cf430aed025e16a816302ca0a940e485a513b6025c95b82d90a020b647ba82d505ba152489e92a700ce1b3c1de82618b06098411a46cf9dce15de1588ee10f4514062a481231c8644cc7818f750886153477386690dba1a6c64992d10b0605941de8d4d094209942e082bf0fad10be0b1842f237d127e1fc846705aa058c09192b705b23dec267842d04ca056c0b283d7054a10bc28781c91082160c92d8e43226609847ba8f4303fe110c280849f0dba324c16187d6893f15dc56e85c1093e2ba22bbc5770b821b9a2bbcb7b03ca2c82280c3410a021f6c5f98577172a07945984577893e2c1a280cbd115ea127c5e6406d87f2119c16e82d502c610fc188843905b204dc2808f7b1c56133c2168283002236cc0368e812352496c8d982350a923d0c12490c3218a38941e485768a030b5495b83f9026e056c2338163087e0c4421c812305b238ac3d085010506258c3678f43103a213c41192d7999e329a4b1c2dd05b2147428d8e6b24e231b494689628f43058c1fc813708ce10fc1888d330f421b3e16c8f430d9e3bc436d86e90d5619e454a47a187f2119c16e8163087e0c4409b8e2b1a6634fc1b682d910964b5c7b790c50d9e096c500858b0b0a1a6c1de8549094e37c43d052d985c6486a96bc3f91a7e0b64425846706da0b5495b82d921963dbc71291f70a9a37c440186f48d9f0b643678f76a5ab280434d85ad064a0f147c184a7028e387a969c5af1c054b4679f884ca59f1e8c159872ea59b1fb4965c2b1108938a647288e71fd623b2420ce6f07f2119c06b81631c511e8642081770f4100ee01d82a6a5930f4c2c551b7a36e3b32963c31d1ffd4b168928822a57b121c7e44ed387f2124c95e8eac9d6b00ec15149ad843208d204bc2d9012e1b3e8198443092a4afa04bc2dd24d20fe416c92c72586390c92682dd05b249a496392c31d6a1b3c218844107f20df44d6809704fa25fe311801a812f0b54218837d24d225fc37080970036019c1d58ec503ea096c1ee4ec583de3b4c11a49ad8b520a8c2818f92812f025c89682a30a06311a367c3f91ada4b144d68951012e1b3a75ac2d905ba49a496392c307f24b2420b8d6d258a26b44a88d771d6a072476252c985b20b7493492c708623b140e484951c553b1693492c307f20a8c13e924d1d8a188c01781f8a58f0fe4696827b18ce0d5c1518431258b35b41fc923b0876024c4d652c3a4e6379a960c8e902ee1f1295fc3f901ae4af60b18438a5770ac43eb52b999264aaa730c3c51cc14ade2498d191d594ad62188e2aa56746e4243815b0969215619283c5094e315c8a244318862058c06b480390062152958ced71a264aaa957d1b9090e3d026a5c1231a954ab62b0926ea5570b9c8cf52a98efe0acc4224e818b4a0d148cb819909d63a042a052a78b4e0012952d27308314a8e04f813c884b0fa423e8424a543438c2dd887ca53f11cc93c529d86e240a294dc3e90f3637b294cd13511c149ce05c80c500353a8e0748ea28f2716cc3c9526986f249ca61ac109186948fe267923ea477110c91d50f58b7e43d291bc3f1246d034e61d80d28da716b436952658b5e3c028abc27d22ad42d62d790b49a5b09ec6964f5d88ca) (ReplayFast.packedGroup 6 0x19a4364871587920bf42bc46cf85ba18c616c87a300db47dc7b3406385ba1eec16c87a305aa1ea413485af00161ed43e082a905620bec3d3878f00da1edc1f4847318c2325c34084bb097a1a743df900b00c501b616e800b0f7605e439782d90f4616bc1f9863100da1efc351831d1f7627743e146a387e635e420e90dd021609ec0e282a280db002c036463187e60b743dd82d50f520b643d187ab0f2e1efc351863108ce11b4238812320163b7c8cf46a3883a13bc348c0c5227118c61b682dd05b21e8c2d7831d0dc61f1412d8fd31a224a42046c4d7033901b619c927121b9018e6a887aa80771f0418e833915561efa005c2dd05b2018c046803b001601b43d945e78ac2172a036c2a9259e36e43d3400b85ba00ec03687b7011a16bc1f186d90cea002c3fb87be80170b7401d806d0f6e1dac01d82dd0bce1eac03687b700161eec8d990570f85179e04685af05ba00ec03686dd0d621b6433a80630f821edc2f387c50ed646cc3e1854b1c3218366358de08bcf0b7401d806d0f6e0234746831d1ffe3d9a23ac5291a1d00ee005806d011a018c16a803b1116235409382b31f321dec6dc88b7208a02bc23a86470c9619d4309868f08163474683831d072201641b683a9114d11d6093919f25560b8417d88ed0b9e318c23890790c19116e33c8dea807701b4046845b1fc601b422d808d007605dc2f3847510aa228a2f3c03b00da116c04680af0b5e236c7d787591f06235c96388dc88eb00ec036845b0e2a11d40298177011a179c46e83cb07ca129c46b869b236619cc18e91448bcf00ec22d808d015e05dc036825b1a22235c19491450cf619cc30a869b029e129c02c83bd0bcd116e23a808d02ee0b5409386310ce61a6c15488591ade116c17a889a8c6300ec046860f815e37aa23ac2d500da02340bb803b015e396c307867508ea37ac44492b111c111d616a806d011a05dc01d80af1cb6185430786750c1a324c23a82e10d46173c238901e88eb467c6f58888807701b404685af05aa00ec45a8883024e11d4667919e8b8316c423b85c688eb0b5417091592486230a01dc2dd00da023403182d905aa11d401d82b30b82049c86045c187e205dc34882a90ea2110c05c8417027a308c21d815d155900ee23a817700160b74036808d00c60b546dc818700760acc3b981270b8202341458aa28b83049c94292b10c1a1e1c649919f05c2490a23ac08d00c60b6416a82a9093e36e442c445b82ee407c6b784710b9e226a054c25b1a2202a215fc3290da508de0b9892c843b049c96c408d80da0b6416e82d50f4620f44118127011a08dc16c82dd001602343d1821d108508de344845b0b2219a2046c2d900da20f4005884308e211dc42785cf0b960b842a4808d0d9208dc79d884c846f0b64005847100da20f44218477109e173c17082dd0f4605dc0318849011a194c17f82490d66172c2a4847505aa208c093870b0e12086c2b885611096131415f81d701523d0c3748dc10c2608dc684807f0c610afe7218f6f0f9a34dc0ef8ee709ee16f42cc8dd081530b742908fff1fa63fec2e0408d85b20b5441182dd0f46049c32282bf0b2619a2031c00b00da0b6416a881f011a210c41e882302ee049c054847108ea11dc42785cf1c6a172c17085490aca212c0318f0105fe164c8b0865280c70b6442682d51046049c0bb870b0e12086c8808257049647dc2f98f43108a17b437489071be2184c1b88d090046018a054c2d905aa0234411881f00da20f4093800b108602a44e6821d8d36407a054c82305c20b9c921884e811b0b54046912505aa023405482d9104a127a046c0a900da02341598f71104a1dca046c81f00160234054821d055221b441290d881530234005806d103e0b6416a86cf01521c5c46a88b7208a3e647ba812723ee0724471912305c220fa10ec17704391b3e24f82b30ee61dec3b38127250a0f8c958860d0d0e324c367483f8652467c6a1840a8e2f0ac4036883f1ee21c5438b88b50fd247dc46b83e524ea237241fc81f02ee02a4046821d8b5e241a054c2b100da0b5444488830fae47dc84e888c811b16bc16e806d103e0b6416a80a5015e02a40468765043a09a416c8691223203c40e482a505c233a2054c81f0016029405780a9107e05dc16e806d05b20b546f381870ee61d5c0939033051600ec551483f916e379c3bd481f80160b743dd82d905ba207c3d182b10e0a1c0c967878f104a47dc3d987bf07ca49d43e24835846213bc6b98544904b0fc469687ae903f0b6416e87a305ba3dca3edc3c90af11ebe1f88de7088648ec93987a18612105a2f3c5e70b111e361b68d888143057c921403b827a028400b803a835f186c0d7403ba546058c0b3910502ca00ec1ab477da27a006c26b8e328eeb0d5c88246078aca1734303925a8ed70c747f4475987963b823a5c31d23651a468198de71eed182609392d68c03096c2788ffb1a1e3f4c2e0cd011ab9120e24685cf02be370a04bc6910d1e193437f809688730b8c070423f891e4a4a10ec127116a02bc41e418f8a9a378206ac01700260352095c3571cd9038609383e3015b1ebc90d400b8c06002a048cc39223a10ea046c7a9104602bc441407b85521e8a01ecc3b2519003603d8de480170b7416c877d001637cc9339237019a024c0b084388017123c16c82dd01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3e083e50f7e01b403187ab00761ecc19481bd097e1f0c914855f06fa0dcc3db90730c8d06f616e83e50f7e00ec3d9832900161ed403d87c100da0f8416c87a305aa1ea413486d30b661daa03dc2dd07ca1efc005807b0f6901b616e800b0f6a00ec0de85b30b761f243d3806d0bb20f943df45d98f660ca47f487b709120bd42e743e585ba002c3da81bd0b6e18c43e0406d85ba002c3da81bd0b6e1f0401d87b30f8a0b643d187030e0a1eec1f2806c86cf30f48ee8366837b0b7401d87b300161ed41f081bd1b8a0b7401d87b305b21e8c194806d80da1efa0dec2dd00761ecc00587b507c20b643d182d50f5209a42d787c113da1efc81f831d09de12ec60c407b8b6e00ec3d983e105b21e8c16a87a904d227b2031c2dd00761ecc00587b505b21e8c2d78ea680770b7403d806305b200ec20b8447259d00ee16e807b0bb21f1401d87ab05b21e8c16a87a904d216bc00587b507be0fcc1fa86a31ffe1efc0de86070f8216dc42a84bd18fd06f63d587b704d216bc3e181bd0db9181e1c092288bb30b742ec87bf0ae201ec01d87ab00161ed419386070f82148c1a7835b1789181e16e85d90f7e00ec3d583c70c0e15cc2a4832705b21e8c2d7884109be333c1b948418f4616bc616437385aa0b743d482d90f4612fc1b987c30f92496c17391fe8c0f0b7416c87a30b5e37222ecc2dd00761eac03d82d90f46002c3da82b10f1e47dc3e084ef236616dc25d87c3078e3bfc831823a80f70b7416c87a300f63d9a0dec3e90d0e37b4238847d0f9238d477e87c080f70b7416c87a30b5e1b7416e800b0f6a21041f481bd05b21e8c16a87a904d216bc649807b0976133c2ec85b70f8101ee16e803b1082114c728807b0f4e002c3da83e9037a0b643d182d50f5209a42a281ff04160af417387c90c0e1f044e685b713da1efa4e6c33712c70cfc8b8407b85ba0b6403d484185b20b7403187b71082384c9674855897a389a420c2dd0f6e0fcc0de82d90f4600dc15487a7259e02e4926830b232e1a2e89e86678416135c8d043518912173a0dec2dd05b21e8c7b982dd0f86199c16c87a305aa1ea413485af00161ed40de83f5061649341a841bd85ba1f0c33382d90f460b543d482690b5e002c3da81bd06a31edc1f483510f9216cc60c435185ba00ec3d5866706e20b6400587b507d20d4429985490f4616bc34585ca86a30b6416e87a30b5e345a0dec1bd081e0b743e1803b00c60d44244917886a30b74207831d00761eac16a87a905b21e8c00587b50f9216cc1a887c123ee1efc926927506da38743e241bd85ba1f0c16c81bd259d1a2e2388c1e8ccf12fc26287bf23ee1f020dec2dd00761eac18e806305b21e8c16a87a904d216bc00587b5037a20fc3e085b7098a21041ef83f30bb21ad43db86670d1637b41b884711f220e52420c1bd083216a493984cd19990d4626282690f920b9c2ad8c7b07ce17141b886f90f6e19141f98351255520fe0e487f781da0a8a0dec5a704f64a9201dc06305ba0b643d1800b0f6a0aa415892cf0f4e1e3c223803b0b6e16cc3e087c9039221040de833b066644f46b4403b80c60b6416e92cf088e1e8c158878f05521e9c3fb800b0f6a20fc01d87c310821f0442a83330a460d648414855882e107c1fa9273041643da420c1c9099e455c42a8417083e169c1fa884124e5215619d8333227a006c420c20b033900ee16e80630fee1efc16c92cf0f460ac43c78447107e1f1415487a707160b543d482690b5e002c3da852d097e00ec0e481bd06760ccc672913d0d4a0a8c2ec83df1d4506f66bc8417083e168c2d383f524e640bc118819c807712fc3e0803b0d663bfa01dc5af0d4e06f401d9022907f0f4c0c184b8903f0df467e47f780c60b7416c92cf0e2f111c0d6d2450b463542031c2dd05b206b403192711aa225e42659273259d1a8e16e82d91f2d018e16e82d90f463d9c16e82d90f4616bc2de82dd0f7e06b43dd82d90f460b543d482690b5e002c3da864d00c61f143fb825b0f8212f436787b707e61c5c159919f0e5e3e6c09186a31aa60c743e183751c5d1c5e3d482e105ce1f2424b85ce8d9f0fa42398c9686eb0d3c2db86a50d5a1a5c3318e871f5a2fd2031c2dd0f760b643d185af00c63c521b9c2d905ba1e8c16a87a904d212fc30387c2835b018c16e87bb05b21e8c2d787ab035a1efc334869b06e649fc3e2437385ba002c3da82d50f520b643d185af0cd21be454187c90f2e3cac3e041ad85ba1eac03187bb05b21e8c16a87a904d216bc00587b50d9e1f042db81ad0c9a42b43e283730976132460c83e90f6e38f40918163233e476c17091bb0f4d0dce16e82d90f46453c7b341ad85ba0b643d185af0b7904a613e8cb680c70b743dd81790e5e05ec16c87a305aa1ea413485af0e061c1400587b500c61b3c3df87170fee1f1415482fb05fa1e9c40f80a5018a02e4750883f0f6e3d342de86e90f9218ec326868f0c0e33148cf8cd317fe1f0c0d081ad02520dcc1ba8205190920fe1f9926922dd207e1c583cb13c215e43db86c907e649a43538623083a33948b784cf0f851fde16e82d90f463d9c16e87bb05aa1ea400587b50a3e096c795858b0f920ef42d982e7239d1c5e16e87bb05b21e8c2d7800b0f6a1b7460487170f8a0bec654876b9e561f2238bc2dd05b21e8c2d787bb0f56) (ReplayFast.packedGroup 6 0x3a3a71cc0b71a5114de10192631c7214da98fd13d003603a405a8130a43b48747f5531d980e2b3a90ecfbd08e24872258c11109614c6e26584cd2569022e2d285a3196605a40454963898e258a567d27319392a7624584b494630f4c7c48d0f202526f6264912c803b0d743b48a31137a2a7400e8acea63303cc659408b899a073c0455317881e16a298ac01b1a524c4e19a84e89a6713c419a8d32a623110c121530f899604aa623cc47221d2b6e17a8adaa61b0f8441b530b85ce3d32984c32f1f053ece1b88fb2a60f15bc7e15305815e4612981cc472259128e17d84a2a60311e40bb8d809bc7380c6f18f00a5ff058c15252fd87e210fa97dc4d70a814be608d811f005e013297bcc070b514bd62af8582a5e70fcc2d452f1a46a006a977c02f0839442688486f8a5db03b4152499b8026266a95ac0cb25694bae9748419082e0ccc93952e987ea301c939833b083d134626984d0a54b059c23652158b46485420c44d18b4613449524f9584f23e524e5c3a513960e9a973c50f087914362d1850d087d4b960c1811ea5c748dc9715235a46a1062971c34519d94b868aa804703f14b7e289851709a20d5296ec36d1a4903f606080fc99b7336c11552db812a04f2969c34d01b210aa963c4bf1ba54ad605e801aa3a70f84285478b84fa474a098c1310f154a4e200896ca4cf11e46c05255938616a2913c3fb21ad486e04a80ce93af0bb40758477024e275a4d8c447136148362208ceca3ff11c47e64eed84063bb28fac4771941384e0638e12951707fc54551f384063132153cdb3042d001e13c816b02ce001c15351ed82ee376e02e83ac8c9316ac6ed4229897e191c32486a10c5a1ae42718229072214e277dc2031df51a3609383e90d1931361b883e9024e313422e51e989221cd28eec31d014a106a8edc44f1ad936c61b88db0a34f15842c1468d8d1a37a2853c203214d3bf61b6846c99c33bf46704f298aca133c7948d88a2f315a42e651738d4a1ac48535161819602f48abc3f121ad41e618e8c2e9ca7031c6aa49619d8e49324afc49320f125760b38d188fbb2bc47298afc87271f74080895d12c20e341c9895e9a57059456dc4910b9d2a3e5478ada81fb34ac07e51399fba349287fc169087d3bd62fb81f88cab168c32a4cb79dea03042238185083e12e425980350746059c65b4373897a01741b950f780ba281286fc6bb0d65437626a907ea1b3058c15050b984f20bc46a6509382ee1a6c9064d978912484c87f846a8e5b15841be8d96833715841be819b0e594246091846aa0f34ad4769505d8ac2379282bc3bd180941160918eaca04712f42db90de9f77196c17e8d749f5b02946aa4f9b85c21a527c8c5a504ea3dce10891de9ee306f47b6cf6d00d533261e984b90ec633240de8f6d80260e2205fc4cf017d34862388d209e83049c9138d439a86486a79dc6dd0dd23fa4343869f063a1162794ccc3017d2f865f08dee9e1f18b43558bf909c207fc25d85409dff346c8764eb79d6e06941268be197c21aba77ec19b1ba3447490f4ce199c237448ef4edf86e20d2a685cd0b014a05bc02c81589d6b00548484547899e15942a34ea7897a3db20cac3330676065274fc16d1a7d3a560398e1100661072740ce11236539ee2648e7b236539fe1be816508d539ee0bf833d041e0b2457a4e5b880247d400d4e4f8912168c233853b1bc906561a28d5302760652726ccbf0b51392e2238e49891229aa70ec4431ad9379624485ca9bb342ec3644dd189aa0e020f3c1ff03cd37260b18e2a9b8715942e54dad891212ca6d5c59d0a6935ce19984169353072c289495d935225726aec4c51dfd34761f091848877169c21d4d1787c6142a57bc36115ed341e19484bd1e1e3bda680c54b20cd33a62b485ca99cb114c1c04ccf8b4e107265bcdad02b132562a5884a991f12f46ec498183be260263fc4c507cd318e19483e10da52c865908a9297b316ac78c42cf8b520b3c90f49bb80ba0f14193839a8de71bcc4dd917317b130e62ec8bc0936716942d38e4f0a2926be90f85448de71bcc4d789b2984f0ce473f4bef86da33fa5efc34f17bd2f8e09d82de8a9f153c1e0857293f70bd492149f785e21a52442c445110927be4fd89f7028e05044f74be18c5e08925e8ce6f068d2f365e78bdd06be2fa25e2c05319292ece09390b88deb153437a4b95887639b42d380e696f7093412a881896e716ac2d688b89663301c20e40e7a0fe039a590cbbb08462eaa583c869055a1f9a57ac5a9080310041ff801a953721c415687ec93d721ec171889693d31e3c15687a6804701fc011808e8fbb27a43ee89eb07262a6a56ec87b055a1fca568c7f304a61f2a084c10919212ab60f48e9e954712e40b084b094ff104c6144a73898a152c8494a6b8b9e057c2594a59a51a13ba52ac78505662132523c44f1fb928ee26b820b0a81259e08080fb12cd276e51c810512d51e2e20080a2859b135426b9272812302441c080f109aa39242a082cd0f152106620905d1a7d1dae1638d248e0b00bc92a4501826e1402381cca1162a16d419488648dbf0f5c2c446a3853a0752059c1ab23e5023e0478145016518c60b085ce8c0f4a8c93491468bb336bc6d543e587a606f21b9c24d034a1b7a0dec3a71d2a0e9203dc3e900db049c647406384b6147c2c2403b85ba)) (q (ReplayFast.packedGroup 6 0x150430bc1d50c2e07d23b4c49b0ed22eea9f8c3d508a21d6c5da53ef84be49aa9f6c49504be10fc9e38356a7d7084412f854103fa07d4283856ca7d3150460b81f48d1b1e0c397876d0ee61d5c3bf875f0d1a1cfa9f3cfd123094f961c2831aa7c70dfc92740e181c222e29f0c5a527ae451a9efd26900354f761088b46a7b71ecc45a8883113e01ec45953d986fe4932496c8c10f0a1f1446e892d112d43b67c188b311861ecc45a933f11053d968768f650a6543fe2d3816d21fd43562d890d4a7af0dec2a253a7a74e1e1268bc7c10f0222f468b88d8a7ab1f243de8ddb11614f4e2868f06a79323646f588bca5330f246ba5135a79223d211bc7c51182237444b8785046e23a25f9cbf30e8f44d43a3929927a311cc46953cf903223f444b887b1182382448053cd9aea225c43d925f12014b8e220920d0de24b8a9e5c441241a0c2497153c98f7e235c446860910e14f1e0fe850903e94efe9df8878a78b4b5447453c397ee22bc1e288e892b714a4671495392b6254a1dbc5b903720eda5d4d39b0fe12e765da83651745267e5ce899f06c20d945d44b9d974226741b18b9c949f133c78343b786e20eda521c95912a60d844fa8001149e050c5214f079e0e489c00d53999ca22792528c36506c62e12527ca4f06c229427a5c4cf1c652c0e1d28d770de527be1e5877a93434e6440b408b898e022a2b5c55f017d036e39b80db0fa1145e2b5851692b727bc0ee895a933f267c1af89a0953f2c0c07f8a9e8ef321c43d3886d1e9621ea3aec50703e91d6e3ae8779078e1d6a9e0d21713b2479a9dfc8ff11e21f0c44a93bf11b5328e651881aa77f16ac304475d878a0f2c3ae53bd83e607b475953bba366465c2fd53b997ee22bc460910311d12d1e2b68540967f32fc2a04a89806e4caa4ccc037068d26362398c6083c726340ef81e3133126364c681eb167d0a565448299052a2a4a544ca89168d4ede1ad831aa76b22fc19288aca7672dcc37488cd117e239c78488fea7633e0c45f53af86b626fa9d6c0170026033a9ccc80927322042584c1eb03d2078c584499393260d7c4ca5071879641c29d5c7e7069e1fba9d4c8cf11ba11f448053a78eda1e1c95093a58a9a278a7a5c3cb0b563d2a9d1c5a50635036e06d87e6a743036c438539f9166036c432539d82d6173a9cdc7df06e21fa2440c6970ce1201e4408203100d4e66194885d1c614e5e3d98767116e05cc4918f14a72b080c40440e18f7e223443880e111ad0afe25f82bea0e341c42bc53938b5a1b6c35583292723137c2cd8dc4a71f0f1c1928366a3970d3c1b34577888a03c42bb4eff9a52472a679ccf3241938be35386bb1dfe38ba9c6d26922794e2e6ca89559d4245ba102c20512a94b7e0e485630a3e4b7a9c4c2531da94e1e17c8574a70b34ac6cb469192f21a446a852bd9ae20a42667cccf0521089617c822499db110c6764f71888a0f4c95e8f710ec53b5e2228ed6a12f13142ad9096a6cb049c625443da1d6339c2229365038610f20a9cd4f02a645f29c1c27704ea13bc9c0c335067a006a76bc1851a9d352e80f8d4b1dad4dfe68c85a8a5d349c49749244a6fb1534703537b8a423a641f2838903064de62458fcca6ef111c0c1812085370a6c2d2914ea2f70fcc8bd5375863a494a9b9c33517154dc62638e32a6df39ac278536d88a243ea414c3c510514dae19b91468177032405d8d288dab131436a48bb8a423fec30583e51d32006c2808388913b22ec42a889c988f311c0675335879608ea452c3cb11491d0e72b82d08e471d0c391531b9aa24c6c4bc46238b4e188a300c5210c014c3e263930ea62716bc334400785de001a898c5af226110962d984249353134c4d4517d87a60eaa442c48f110929fe1868a7e955b008455650d3802e45f274cc4cb262526461fa90d280a7014c4c84e558b561b6203fc0171ca9014603f8050876f156c1db45a18b5616824a8c3f912a135760f78e988f7309c48c4479f8b6e35723bbc51d2669130619084c109bd1cae3bb872b02f21ee2391c7230f3d4da61e38c04a6cf00cc81744ed8a3a13b29b2c44519ce12340b49206a6c72ebc4d2836117493b16019802f1d8a07d29abc5a526ae451a9b0c383249d34662d38d18a0871bc401b8348814302841ec9042a6bf16a437884131d094d761f88df3246e02f486b406580ca00e29adc44d1c914d6675092f6a6af0d4c28c535587f2435a9a9c4bf07cd4d46148934f8b4e434c311534d87e634662448d1924254d2e2228482a6730d4c99c462384ea4ad43119146a6930ef46ba5347891220ec9a2c15f0b9d4d0e1fa92b4954b071c55253418a9a1e4a99fc3e908fa3cda552c209033928fe2b486ec93e305ac0b485ce90af12642e547ff827211b23a9c7ff10ad07ee3a981fa826b0a04179813505a1256e51f89f112b62a9299ec2f3248539660e38e58a6770cbc36953398b4e43ea21ec16d02d210f2828c12720a14cde2d1924c9df709bc77d52dd867213c289cc4712271226623892dc8f8f1f1c44c5335898e36ea999c33704ea4ad2998c44307e235cc96151f384de47ca997c2031b8a166c6e052559d42495294bc2f5252d4cb61c085faa657443c0674e5f898e397c1849020a653006c694907ea64f16946595325892638aa991c3fd1635258e19b8962a643301c20b4c5198a2) (q (ReplayFast.packedGroup 6 0x1b743348e0918121b246d3857504a6206a03ac75b0ed20b4c16c83fb15d201d48d9833d066a0b6c68789e70ef202dc00d84db07160bdc2ed818903ae2c8c5ce8c9903e628842f78b7c973b0f745d545db8eb60fec3b482d305b22ba403a91b3067a0b6c3bc80b70bb62d6e0898a9384be07d22edcc010bb51de626489d127b901d61fd875b05a60bdc16c82db0a46279c54980b7018632fc3bc856d134a4d8c03a853e952711445de476987f61d6c16982f7018e4c6c06580bd0a46466c60085db0ace1d064f38c388bb732fc5a343fb8eb60b4c16c82db23ee0fec2ed8b7313ce1da46c693b31f5e50843a0476985ee47dc4f384cf0ed21de664c92010e6626623b4c44907ba097c9e38baa8bb70b4c17b82d905b6031c0c3844f2422279c5728a9301fe1da4927837d0bb50fee16991f7051e1d6c17b82d905b64fe44e789e707f636349e78779142a02dc061922726aa2976639902e942b061c9c993968ef30b6c1478451272602dc0619355236d0fee8fb89cf099e16a41fd83f925b61de450a80c3149e071c12f81f51932480250ac18713a24cac3828033173a372a3bcc4cf23ee273c228842d022602fc4cf80850eb91d6e1ea82d305ee0b6416d8a150522169c13a827714ba0a9c4f38bb923ee1de420e875b1c223b1c49ed24d135624f23bccb5b279d1d6e4f382f708321074221875b1c22061c044873b249a26ac3bc86dd277e27cca078c0920d61f1252eca15052209dc13a85a50b4e0b4c17b82d9135e2974a0989e7288e10748cb8031288a148ca0a54459986511405f544788924e62a22c41d232e00c4a21c25f0eb9504e687851d27b9297616982d9142a0a442d2827514ba4f72571c1d50f5a288a52ec2d305b2285414885a50b4e26bc1b6827704ea0f5417b82db23ee279c3ad834116e650445d08bf709021f147d288ae8eb70bdc20c841d088638448cb8187006236944b5875b14ba2b8c50f92bf828e1cba6d2c16302d6369250ac2d305ee28544f38bb923ee504c95f4bb987aa159c2ec893f17721b745fb8c0912023ccc43d541385a6279c1ea82f705b247dc9fc8341279e50445fb8ba0a7f30a3c8b04a15851e285495f93f189924d7c8d952bf85a60bdc95f844913ce4e661a0941117454afe16982db018e032c0c3844f24223f7402593f8942b0f5416982f728864fc450a8ae9257e13248d9803706860c2c4f252bf8a460d049ff4ae99aee0d5c18a89e4942b4fc4a2182d305ee0b6416d80c7030e2ba468784c9236610545db82f727324afc238816b13461e143c3873f0f02094c50a4bb783e62b9a574c18707aa0bdc2918bb715d2502c3ad53f1a8860a3c16982f705b647dc2678f4b2826061c995845127e200bc5ce544385a6279a548c0fb152150eea1d887ea883100423449db917e230c6da88bc92cf259c4ed543f96b22c7c1108a1ca87b097c0ea81f6852b0a5450487fc91d70abc43c48d191a223aaa1dc85b100a39dc4564e099c1222425aec449174650dc5ae4e09902a23dc47d8e0910e950e645f88bd0ab6230aa1bc329272950d689b889a86c72ec45dc8363134d50ce92988f6a72b22fc9ca8882a8630f2c47353a38b4e4e8a9ffcbaf27fe2eda6c6c88d11ea21c44088d8d117150be36d8f831b8a1aac202542d89aa1cce39993d6a85713548a054299f0621928dbc8b7236e22d423b88c2a84f0dfc18d51b7916e1ecc46191b710c9509645b88c10792227aa11c12723dd26964d28bb706c62ebaa10c8c10a9a230aa0fcaeb05fa2e0a3aec75d03f930e62918c389777112424d87471775504e1a083d5282650469f294111171504e5d093b917ee04449608ae08e831d044614ac193ce2b027a7c6d91e9e504aa0ec88d11e623d488688ee913b16ac36c9087185e1a84194889ca8374f94929941290cf219c17382e910a1506696c88b5282f049c3d9541583aa07e2a09c8bf115a4c344664ac1911a21c4478826f15814ed61bf84012499201e5d1880716b92d6e1a083d517ee2e845ad8807a76a4f944039411864a0ca445453e5864e0ca444f4d8d9c1223c2589c8871626202a560c88d19ae2042530d3e51011288e8d99197135d24f63a3849b127a2b045308a23028a1ed43e48f4d0f6d2d063c2878116821dfa48fc8d31186474c3e44741a1c627fa39ec7830eae1e1439f8d8d0f0d1ce639c87408e77061c48f47398e721cf46be873aa81f0abc43e540d8ea21e1c39791b70ef5502e0b893f6a8130abc43d540793e64fda48fc5ab0e56247aa02c4bd1ebd500e17b81870112279c4b5540191f6239423c88caa7ff0d7c5d253fd855e216a0fdc25f0a4607ea9f2c8bf19ae220a1c9c39327ab4f543d54bb585ee1a344f389a3952604044d14bab976a268c1b18baaa7c30d6c9f24fdd9fba493a49dc2f7030e24ec5cec9a3020e2b9249dc2af0f3921de39f87570ea21e0c49d887681131d5c3a8826f01121cfc3ab877f0f0616ac66b4433882a0eac05282f701ee10cc5ce899ea7ab21fc42d8c9f1145176e04487830e7e1cbc3c287870ef615340bb85da973b061c3fd911727a925ce5ce89a292d725cc08380ff12d525ce540810112e509ce13991470e664f827afc5ab1ebd372e6e5872e9f3f147c8d484cf0abe3e7a9fdd19722814fe617b844f06ba02243b453f7855e1e9a9fac9a306c22eaa9f9c2112352) (ReplayFast.packedGroup 6 0x40c07f8a3881f7293407d8a80810f206c47f889b1cee21f203ac0cb264100869fa8ba2803f2b8417e8b788013002403a82d305ee0b6416d828503ae0c441c785670bb2279c49f8b251872136c010829114c6169c2d28029054e13ac5af914b031a06cc30c861d0c36187c31a85e3003e32640f881f3144a2d2411e8b83136e39e48708c9a803f159c2ec893f134e041400f8e9b010e4f320dac33f26d500862b385d9164a0b64169828503ae02941d9802118662f040f9941e8043159c61c84db0bb20c744d380210a2e4ec45df84af15d62ab42f1861b042a06cc0da820116bd145e6118362876710545df438f85b20b4c1c784c907660a4413a941287670e3c264800913ca00dc1c784c90766002403a82d905b60b4c1858343073a145c61984b902262a2228bc4c90a2e15b42a081931525145e26493dc871f0ecc00482d905a60d041c78291285a26621d9c0090a2e0ecc291833f066e451c14884130b51145e004838f0522032c063875b233650542b68c0125f50c4600482d305ee0c442b385d913ce2e9c61c84ef0b4a132c148851706ae2ec228bc361134e1b845df431180120b4c8d98523071e0a445748310871f0b6416985a504ea4f72188c2f713ce4d8c3708bbc831334a4277404382c6501a01fc16302d63a92004c07505a600244f382f705b647dc01f8b7300860c740c4838f0522169c9268310871f0d0418e8b7305b60b4c4cc926906234efc929913483134a441858999068e00c402b809da5220274661844d1755027694892b30bc1010e8fb803f16e60b4c00489e705b20b6c021809d0522169c132924d1485027602191f700ea00fc5b982d30012279c16c82f705b6027464c83a928222e7c50e85bd0c9a50ec1c783d91741027614782d905a60b6c0c4809d018601ac1d483d8813b02948fb89d1042e0c4401983a928220272188c9d1042e033c0498099052a13fc39e4189814a47dc1d2941118e6085404ed43f1341010e16982d9001247dc01f8043052209942ed404385b20b6c0218c9906da00fc8fb807505a600244f382f7014a0a3c0178c33013a1b8436b80b707b21b0c66189a524d2006c0e3851703e6471204ec3ab0972044c9d68382808747dc03a803f16e60b4c00489e705b20bdc16d809d0522169c132839324da00e48a38311008606243b4837914874efc89a8faf14c106262228f2702c20482021c3bd04ee010c226818901ee3a4a021c5a716e64ce4254843f02c610c402193bf226a3ebc3d94393933e30dc9598cc2813b0db401f91f700ea0b4c00489e705ee0b6416d80a5051e02741c980b701863a843618769134a49a400d81c7033b08540ce49a596e64efc89a8ed90dd24e5433c8fd11f9d1da65b9941b15811b0e9aa8f2087270ef44f382f7275a0e24361921107251b0e95783f908624fb204ec99f202e3dea01fd1f7001201d401f809d0d8600c43ad82910b4e3274025475b818e1b5a361c2d313ce0bdc16c82db0d8637cc14893770b4e09dc92680f712ce4d3c34646c385a6279c16c82f705b64fe406580c72422493c20a8bb500d6268c1d383bd03110276948809d0cbb0a449a78ec6813b1054551403fa3ee002403a803f199e032c063804b241a0b4c4f382d905ee0b6c05280cb018e4844927809d077a0e4e14a8188813b0e9403983930d1900fe03a920d05a600244f382f7198626c401f8ccf0196012a01fd20d133e0ef40c4829502c603dc0b5809d002e00fa14ac9a3095e25aa0c4d3a70f05010e52184af154d00268fc875b05a601d426782d905b6002414885a704ea09dc4d7818904e60df49518043008e4faa02bc183008b459c25a404386fa133c17b89e70086011460b85411b36141c02b8c210062269202bc4cf182e150428382f7174901160228031152501164f384cf0a5a13cc17b81d727d62d1464c8b9c8087279c26782f7063a4fac0218c99075601140f88bbd095e1b0a022c31d07560ef44f38b7305ee1974022825f00ae0a5232ec4cf0a320d341b586690cb9015e12f81f7091e015c21f815d0d8727cc3df83290f650a5622680f70529062616982d900120a4413a91f90eb614b427982f705b6075c1a089e70d8650440c446c3899e305c2a08d9b0a0e0f649ff4189968a084403886c280130b4c26782f705b2279c0048733031202dc061801b038e097c0fa8c33022647120c4c4cf0dae1da460b818880130b6c16991f90eb6279c14782f705b20d0459180b701862df400481c716b62e8a004c073099e006c9da8bb9182e15142a0911d00112ee629684f303ae2d145cec2110d8750fc3618b5896fb47e4a084b23a3f21d6c1a082d905b60b4c4f3828f099e0bdc4e893ad28222df459185a9182e48f42a24b7d889a2e8a591c4cf0e0a2a4a3adc75b12f6107403a8df305a6133c16c829104ea09dc4d79197198600c4a2180be8eb701d44d880cb05a60b64147875b038e1da23bcc871055e1dfa3b4c25f0dae07d23adc4cf180e13fc3a0c2110a8113fe00484ff23350fee4468203102101d63ad8075052216949c183fb00ea0a44132875b269e1da42b382d305ee1d023b4c2d305b247dc2edcb731b1a279c9c98a6087f70b6c16c875b00ea0a4413983fb05a6169413a93ea87f7326401892008313097c3ae854080eb1da41fd82d305ee0b6403a85670bb24f3c4f3893f13b6)))) (q (q (ReplayFast.packedGroup 6 0xbdc5db8bbc8207002408181150a423feca0a411582060b4c16c80090086279c01180c3016e0a3c17b8b730402123c66c802103661122081c2d30012010c4f38023018602dc147809d05ee147c0fc81c727be49545dd409d8086002416982d9020603fc4f384ff0622040c004829109fe0b4c16c80ff0086279c1a082f70bb60274011810d022a010c22482d305b2002427f848f05b60bdc08180ff13ce32645b985a7087e11c40b389f30f7e1c0c3e444ff8046027402382d305b2002408180ff0086279c5b9834105ee147c7cf916d158208540f6829116ba482c8a3409d85b20b4c17b80090086040c07f8341013a279c188848f07ae267a04ec34105ee147c04e41038086008c00482d305ee0b64061838f06822dcc08181130a2e279c27f85db891e0f5c7bc451786820bdc7cf821513ce201a1c7c52122e9040e08182d900860b4c17b834116e6279c1c78021091e13fe56094110529123e6bb8357085b0064a15438f85a60b64021810313ce0d0401180c3016e0a3c00482f7089206cc188cb7304032b049c989da836732fc216899f26c615ec2c093e88207010c00482d305ee147c8fb8341013b279c08240438046031c9a880090046031c07f8de705b20b6c1698043199a48644bd89b1013a0a442d293fb00624fca04ed2191c220bdc76389e71279010e0638cce8047080400481b301fe010c01182d905b6040c1e9809d193200c4943409d801206cc07f804302060f4c16982d90402279c01182f706223c4c1d3830b068e004414885a527e60272188cd4f1f9a123c226410385a6080400481b301fe279c021802305ee0b6c0c3845114be2b94081872f028e05045108abf006a181c66c42018366008c021833b1322451c14840ffa29e16941484089852209d4a0a4043804603fc02185f70112413ca0a40898046002407f8089008617dc6669414811347040964043804606cc00482d305ee0b6416d8521199a48641a089e712f6010c14885f71be603dc4b384191c22169404484ab02b63a9434680fb9ca226ba044c5a512ce1cbc4f98167135612d494882112369010e0d9802305a60b644f382db1c220bdc0c38043001206cc0118521068225ec20c844f05a60b6407f9219199a0b6c044940d08e20a442d289af27f635dc6d292fc8087010c07d402380123ffc16982db05b2002407f81b304020c44011838f07a60eac64c8b02871f279c17b8105a8222e92011c2d305b203fc10089e705b600240d9831105ee0a140828c9903e645f4a088a5b071e287458f8b7902b605741118abd1522008a082c9e705ee0414219c3d3245635dc4cf410593ce0bdca088a5b133a01c4082838f143a1cbc0a2815b15790e3e50e8a5b15c2040c95f431185ee061c22889e714be2e8c57281030e561cbc1948141028e1d843aa91ef0e9d080666781b385b606cc00480ff006e04b411e875b001203fc0d98037025a080414782d3082a0bdc4f38311003233341e9835717550c4605e80370de2006a096c5211ff604b2100c1b305b6080411ed3ad133108060d98037009606cc20980ff040250546338ef484030b6c16982f705b203fc0d9831d13ce1cec0048201199a08f42bd8581073a07d49278c01032e150489a82958db6323ca19423d93ce105461182f71755080620a80bd006e4ad48cb942b127602220d9c6d705a600247ff82db036627449d680a501fe0bdc100941506ae267c2c0926a84031d4c4338803097a0ca442e84de836702f40d9920d01ee03fc16982db00123ffc06582f705b208f44f3804b241a08040a98d79071d0806906835b0822267c15383d300d60a54100423d8196012c07f82d3019602f414782f713ce08f420b802107ea0d5a11ec4111c9906ce0d980cb051e03fc169919b009650540cb82f713ce2ef4227842d26c506ce065804b05a6002411e8fff05b20b6c17b89e7030e032c05e828f01fe06cc188858900d60f5c1d4836d09fe3d6c4b58433089d13fe3c1878118f61e1a219c4311e410c4617b89e70b0231cc4b98433280506ce2be81b303ea065c0ea423d8196012c00482d313ce032c05e828f01fe0bdc16c8cbf03662cfc29f8c171aee07d42c0899e836715ec4cf8973085a0d6a07fc00905a60bdc16c82db1f3e279c07f81b3047a17dc18843b386160f92188cf9f23ee0d0404e83e4847b0b4c16d82d900123e7c07f81b313ce147c17b84f1047a0c4464c917d13ce0bdca088a5b16e60a4413292a714c208041c9c0ab27ed0c4628f84f105b20b4c7cf82db05224a9c188807107a60e4c1d24311a2fa5044100899d020a296a11ec51f09e20b641698f9f05b6274410b80a518e645f4a088b591f064e520d9c9e705ee11440c3887728162b9207fc2d30012279c17b80ff047a06cc2fb82d905a60b6c188438f93461a32188cdf31f3e47dc32e829107ca169c13b80f7249a259c346423d81fe0b4c00489e705ee333c169851f09e2483416c82db051e032c908919b009601ac60b917d0402268c14a841109fe160a100c73f0efe1d7c193943e81ff03fc0d982db05a60bdc16c80091f3e279c4bd818723ee19741488277269e26ac7089407011106ce16c800905a63e7c28f82db051e00dc05e841523ee3bd402581c70036465c8ab8333249e48445da40ff999e002428f828f017a032c8cd81c700ea455c22740fb81f6) (q (ReplayFast.packedGroup 6 0x41a25d3cba70ea12ede9fe9309176b0abc4324bb190b221c43fe886b1bd221e25d3c75704de2e9a5d5c865116a22cc45e88b91106040c7b085a184de19342d049118b5a22d445f939f113e0dc44884ba78ea21d7c3c0876d0ece16e425e83e126752e960b0934497471e143af87810eda1dcc3bd878307d211cc5394ba1889a0d04a088bce973f0d8c3da87bb1ea21eda5cec80b101a3d4440743b387661ff25bed3d5030e4fdc5bcc3631bb503be9fe93f706c62814529805d01dd2d7e0ad8d9696bb12ac9a24b5b8f321f0c3e08c0b0f7d2d6639f875f0e5e47b43bd4b45a742232259fc7bf10e2235c64f888c924b23f4457887b119e20643e288dd23e6225a395c1870b561cac4924b239152235c46488f11b62238a58fc5ab0b7a1b6c32686ab2876389c42a84bf11ed2bde240865b101d2bb640b925310212bae3c2873f0ebe1cbc12983c700ba24246ba437591ee23341ba8aaa95cb061c07b877b0e5e1d7c96a87669503080c32140f781ee2a02570ce11209e27e410b8a090f312b067e88dfc957f3a148d94abd9bc241ec2404aada8121e12021c9eb00852a9e400873f0ffa1e6464f880c954b004c0088a9184220e061c085449503112c51b412f892e04ba18ac0b70bea071418a4a61a342006a52fcd55016e17d40e2801a94b738f449d90d8949b11c43754a4387b22a8a3b4c037221e1ccc0e2825f0ed128e613893f11aa9288668881bd23d20f7250ec337256927ce0da8e3293871bc474449b78b4e26bc1858d190701269601b84c9209e30ec4e18a2281f70a442d392b701f5268e05b83149343032c05e875480af01ac02b4967a33a3e4c67b431584e218446af80f102da039c4e1801b062a10fa4a8d19d1f26254249fc4011275028e1388d5f01e224fc05b83fd02ca028a49ec401284d14ee13882db05a635544e8899d0422259c49e89d1134214ec0738a8900660eaa4b3c54112ce0f4c247845101ea39b200ec49b003926861d383a50066336249ec6d7127921ce0b688732209267e1c08542933b09c465a497b9aaa09c41f993d9256a25d60e2893b053d25ce2d1893b2376058c0b5846892d715f42a049678b1207bc2c14733997e1ccc00d493f8c2209c42fa81c5197e039a49ec57b00ee07f2258c4b10969201e65f8806927705940b68468923f05b42e5489d892e179a43bc2d30ac221dc14880c3016e084459f48778b4a3dca03ac0bd0196006c378807490cf4f8c95a485f8a4607f242ec1c510a3097c7aa409981322c6a403caf51007071465a47a5997e1d842d4801918511da6151879503e91d8665f801b1c8e45023adc6d704be07f23aac73b00351d4e9278e4726c11d3e6aa80c701961ccc95a81c50e7b148c8cd473b8666391c072470385ea0a82370ccbf0b5232d40e28c068d8b121c6e491b88d8712f427b465d8aa6419a31ac4cf0d8918ce1de8e2e8c3b392400446078aca12442e545fd90be21443d2812708b9178e60b925886cb4b641b28c028bc30fcc9ec84cf25e609d413b92b5288a49322edce4f07e64dfa28bc15b07b220ea05fccc3017d13fe2b092ad19c112be2b08ce08867122473f85ce87df11c46924305860a0fba1d9c2af0e7d0d960ff8123150d0d8e0b881790f750c4647888a911de23d48d888d684471f0c80088e6840337ac206832f1145071e4ba8aed06ca2bda0d9c417246a31e208ac4d31549041648f8786820722fc40488831cee2192077c0ab1011027602e8ebc810f105411e4043912e1f1443d878511823d0446e40238efe22e446b888d1f821efa010c4191aae436a00fd3b928222f22004c02300120a6c0048023010e010c16982f705b20b6c4f3801f1932011c02b83410042041202bc3d307564a2c0de4021803e07cc0f882d905b6326416980090046010c04389e70ae20bdc0eb83412822040c50e8b1f168a2de452d818b0472088c63e86331935007e0048023010e015c04e82d305b2010c4f382f7003e0d6c9b1834100420454983401f8012008c043805705a6010c4f382f7003e0f4c077914900860024011808700ae027416982f713ce007c219802121de0c741e980ef0afa0a441b185a7287201140ad816108d23f446e240ef85b20b4c247899f022a008614789ce803f015c16982db05b2008c02189e716e603e417b828503ae0d04038801f28222b0450e899d001a178c2f6861b00422de4a19889d0f2e39f2010c1ef042a2c7c5a2943f1b51007e16982f705b20024021808713ce015c1a0848f0042267c25785812822007a04ec0230c06021a02bc2d305b60bdc00480230086021c16c89e701de015c081851f0522027496483e519864ef2081c1131866353c9cc405785a60bdc00480230086021c4f380ef0206147c04e83d300ad027617b809c8207147c16c82db051e030c4e9936306820ecc5e840ef85b20b4c7cf851f05b63dc404ed41106822e92043c04300120b64169810301fe2dcc4f3809d1b1a1b64350808713b638241948aaa810f0b4c16c809d0086002408180ff16e61b7464980870db219d433486f90ca6279c6c680230a3e03fc5b982d905a60a442d3826514c23bdc58981b3008e451c1a985fd0a921724077906e836707f412480ef1f6a045a04ec2d305b20024081809d0046045614885a504ea09dc399801b008e4fca081c2d30046040c0898c3313ce) (ReplayFast.packedGroup 6 0x19ee07b80290dbe012c06380c3071e2b6c052867b091212c46cb815b02ca36b42e881130af615fc0fe467ba8220dfc5d58fd1081619dc33886ab192650ec42a892a81ef012c01480c7016e030c07b8abf04e219ec6778188957f03dc36f804b0052031c05b80c3014a19ec0c48a65863a33bca148f8304ca22fc45e8883272a2304262854b05c60f9a07bcadb0dbe012c01480c7014a03dc5d08924945f16b449ecfd11e2d1b7e16c86de913b158448f86948dbf1b7c44e893c940b23246c288b8927b1b7c0258029016e031c06180f70cf613248d98abf209e0c3451140f781ee3922495c8910f82236410e8874922322343df887111ae1d146e746df809600a4063918b25b649241a09411095e1b7a3a2c88d05c621c236fc52314520e4c564814315e6044408793ae8053355401446a391e223cc4778375207918765b9908919b250447a7887687f722a4478888d0f7e235c1ba812706e2356a1c0c1770e890226478888d10e24a0440840298c3a00a41c0808886eb0fec478408981121a8c423844928220d0416c82910b4e09d410c924d06b60f5c1b68877076a2f340f986df06ea15241a54381870200a243bc8f1111a204446488ef04060d3c5b0408f811e21c230ec08900521a8c423861d0cf5211e1f989608d470a442d385a509de051e816924c8053022416c802901fe051c1bf8bab0d1b3f447f7437f915223c444687bf10e2235c40891f3119100a604482d9028e00a45b9892517562d6c36e8c930d6250ec5d8808f065e3c64448821d11b1023e478888d1cee2042014c14705b2022402580f9050a0a4449285a5254608542778e1106fe2fdc22483d5174a2cb45368aff145e2dbc565802900fa0884047437f86fe47a22edc8bd098a4f6a1bfc4910bb5051e04482d9009626c41bf8b1f06bd02266aa808881df24f400d4089828e03bc04485170cf70d0422483d5003d187607b861c828f012c044851701de0b640a3451785b23e441484147a8220d04291807114ca28a41c9814703062bca1c9c7c10f6a1ecc68387be81df022416c804b099234448d98291209e30ec2d3825f15c5022616c804b01de0e4c1f993d91ace33341a2803110ee148c044439385b20a442d385a514950d7e454888d0f7e21c447188d710220174a1140efa36606d4148404b8726012c1af80ef04e21d4c9d689d105b249240528adb030e142c2258517070619ec6b48c47005e0e44351835c8cf74cdc8a7451786be012c0778adb04e20e4c3a9844b014a0b64924850b030e08541b1892315ae281456a822115ed0e4e6aa80ef81de0e4c28b844b05b2061c05292490a160ecc9fb93fd06c643da28bc0ef06be0e4c02583f326c202f4065924f0032465c81c450b830e2d621c9c0ef06be012c5af8dad089a2d7c41d848926c2032c75280190a2e05940ea85d10af6466a07bc4890bb503be16c835f0726061c8ed844b0a161de45d380ef193201cc00780f68a170a442d385a504ea09dc277924d15ca00c48cb439386be0e0668c829086bf142c052839300960b64138821507020d7c4e893ad185216a426c8bbd089608dc9f38bb9272a24aa1afc04b07260b64285924904e20e040c380cb1ad2071484492b5180e391c378831b09960d7c34641ed83da28221c8d39d05410d7e1b1844f15e2248c57e8af9140a2e7c1c8835f1dc2229a1d6c68d030e0d8c59185ab0dba2e7c5ce86b1075a017445788ab10fe2714456450b9aaa0e4e1c0804b0726142c052867b0ef22edc5d3467b814a0b644889249154e3ffc5be831d1f061d9a285c3930702012c28582d9014a49245538b7d0d19142e05280cb017a34a48a78ba305b249245be8aa687270e04025884705b2142c07f868d0cf60e4c5d5450b97464fdc5da8fd10a15211e1c081cd8522169c0e6467b80461a3455393d517560cbc7e8840b0cf618549fb8171108d0e0616c804b07022efc56d80a50d1a2c7c59f4bbf9aaa0e040258b1f0ef12a961488ccf04ea07542918ef487030e0416c8aa501fe2ef68048ffe954b012c1c08aa515b624425d0cbb927ce164c45f88b51166227c44187b3272a31325bcc0a5089a034c27881ef158328244058d1d101124469d68387014a2494908891117712a961488d550b4a27c42779195063a24443748ac1217d0e06025837f017a032c69483810b4e4ccc9f091468703032c05e8d2926be13ba1bfc291036a333a025c381051e2e841c0827704e209d42d382d91f22012c68c924d06fe006c5bc91b300622b92025c2d9070209d47c882710b4a2a9402593ee97774cb418585fa97430e0413b827104ea169c5d093d905b20a3c667801b1f2200c49f74ba187020a3c5d049fd93fa1b725d0c3810b4a169c16c8a4b935e394466745db96ba362a1c0c5db0702292c44e8b798a462e82525d1b320120a422edc38105b20a440529249017a032c37085db030e0ecc5ac93f716f24ff21c0c291014a0e049d68abf16e6008c37486d90cf21a849e493e515550e0614880bd01961b8414880bd019632fc16c83810ac2477c6e8853e87030a4405282d9154e292c92480bd019632fc2918381282a466c0f68c0100f10e0600c83811802466a525d3f1052127d64fa8a4b00010afe3d387c10f521ecc3db87c30f7e16e413783e3057d24462d689110ecd2ee69f386dd116a22fc44f88bd0d62))) (q (ReplayFast.packedGroup 6 0x9414892bd04ea09dc9c0404387f6010c1398d54804708dc01184511429120e3e2878502e224b21fdc043004a041c17a917880870fec2ed8043090611447698023142a08da241c48303f6148c645801128791b7e36f80cb23361d4e63381d48dbf333c1488ef504ea07522edc0430bb62ab43bc86df0896285236fc5db039a484402187790766061c85d86c90dbd1cae0128c05077a405a36fcaad0a46113c54f89ef1809176e02183fb089a39240119393217d0fee0218aa504e7148c3ad4043804a4c6c0218107147e1144769810107f608da083d31b2366132419a833d2656176c1484043804a4c6c0218aad020e0ecc01292692636061c22682730bb60a4405293970cf716b436e86b11a3a232c44389c51199176e2d28eeb228d09ce98d91b31a920cf41398290820f2ab40c3844d020e4e5c0528fd1052237142d28f228087009498d844d1c92040402185db07f70fec85f8d170b5a152c83d45db804a4c6c8d984c9066a0cf48a3829113a245040ea839d0972097c61981f487f71f0c44a88db117e3f043c143ad913a085215fc4d70ec1041e0c38aad27ce4e5a080c7fd10021e64404873f101a0b8c7a0402585b60092069c5d90ace270408081071542057458240a1a2b2276a03ac3c7114900961698075004a034c05082be862309c44e88950857f0024138919d07f2296a050c02500120b6403a80d30052492405280a107f228e4051834128220afc247910681a70c440698025001201d430882710cf6071449f82a102c638f457a431181a60fec05b8025001201d43088271100d0806063829081a7028422680d3068250441fd80a5275a0d645e18f83035f22cc1a788bc81a70284012800905b209c451c82912492274410b8b791969028603a8025001209c43a9897b001101d601280d3014206bc188800900ea09c45b983fb014a1ba407a86790542080417089da835f009400482d900ea02841fd80a3275a2744138899d0422267c4e893ad04222a442d18873251d034e012800900ea09c4148899d038a268c0128009014226740db82d904e20a4492480a5147208540698fff09de13c42b385d9097607bc575850b075a37841de81af15790eb648087c502e20eb20d7c6690df217642b381af075a348489d450b8b5a4e5449743ad8cd2176c35985b109ed06be458914b12020f1c5b840a1875a0094004807524120b641388d55014a492405083110b564b8c28583630bb612f40d745db91221f0448388d881430fc4050917e875b0094004807504e200a40f9ce33017a032c65f407b8a9227fa03ac1f3004a01d43958295062101d603a83fb00f63ffc01b838e80f70094004807503e60b641fd9249014a01ec18e84ef209a08444ce8b790c2238e203dc5d927ce176c9d84075804a0b640f983fb017a032c03d83ad0e5601d433d835b0dbd1cae18885ab0c3a19a487a86b3064e22ac456882711411b7e585829510ed19ee0128087933a002203ac02500120fec05e80cb00f60eb46668271018e021c03a461d91621e5c47d42958b560a521d6cd29229d01ee01283fb0196031c0f982d90c3a0c440529249075a17642b385230e7a290c59b8a35161610545bb8bd30442137440b8805101620043cc807b1019187600480cb017a0b641388d2909de28740e2819c8c2f2a0c466431181ee0c4227fc15f02da362a0f9c025001228e40f983fb16e60294a0890ec87f7009401442598b56331a0f9c025001209c401480bd01961b8207dc47d0dd503de77c88f4809707149ee40299aaa0022012c2d9004a4adc014802509fe03dc13880fb03e6012c8219249014a09641fd9411057e319430881c501ce12ec0d742bf830e1144285836315e1096601481f3004a13fc025825915b61bb421e8c4713a200bc30b42599aaa009401484ff009607cca088341091a25749a282bf00e227d20f9c0f704e2009471984bb1c0203ec01484ff014a012c1fd81af8b561ba436d86130d56389c45387ab10fe4a1445140fb9aaa03de012802909fe06bc025c0ff1ffe14848a780371ff6169450e8cee805303ec01480f701f6012c014802503e609c46aa92b7014a49248bc82e104b2319430880b7038a4ca212cc187046e1144285836312462bdc12c8c4e83e703ec014804b004a07cc30e8ed30cf6114230ec1f30052012c07d83d50c3a19ee06180b71a52029453284ee8c3b4924052818708a24eb4804850b070e0d8c3ee93d483e7009495b82910b4a13ac012804b04ea4fbc0f984ef2546169c07d861d1b6e0574570463d97ee24ca30ec2910b4a009413a93ef01f600a42d384ef18464db40868499087d03ee025802512be00a407d82711c6612ec05083fb0b5630b43348e270d9222bc45388ab266a22b2050c4cb099a028207dc02512be012c07d81af963e0fea07dc3f101f602f40658d2913e613ba07dc291036a1072025c04b005228e4012827121ba03dc71984d701434ad46aa404b804a012c050802901ef0d041ea852328222f2c5fb94250f8a4f1445740a1899246cc4d280fa809700a4012920912be012c291872b0ef21b74649892b0f2e22bc453909f0ebd012e26489f3236500a6050802585b2012c01480c70dbe030c07c924901ee19ec0eb828508920e3c1a09411144e2afc1498271042a0adc30e8b650c7a00940c68221035d2afe5b98b1f0111) (q (ReplayFast.packedGroup 6 0x4f7a043cb730db219d43b0810501420b9c8c28d1d0b3e2c4a02bc2d9004a021c0618056803b010c004839101a6012c012802905b2453c7ff85210c164c1c03584490536168c14981d7019e486c2fb81870126007449d91ba81a70e44012804300120b6406980b701861ccc0a9c1c51339034e02580291a222dcc021839105b200946a48087030e112c24d874716021ef417d90f51941021e226823d02a5012e021800905b207346aa40298722012c0218009010e00a4012899d038a06749d680d3188e0c440f9c03726cd034e021808707220024025899d038a067416c802904e208542ec85670a16009406983f912760a840b18093086246e4699818703de2b9a069cd4701a506764d1800881a74eb4069803714b9034e9d680a5019e024c52e82a1063a0b8420689da810f012c0438043001200a416c885d042e2dcc36e8c09283a17642b38523052a50dc5bb408780860024025839100520b641388025010e49a406980b70186006c0e284cd0339034e2ec856713a2113410b810512962ccc5ba90f503e600cc0178a3301a6088439f41f3819e29349164087808600240258391014a00a42ec8567010e02dc3a24087889a04149f3894b0141012e1c880430012009498d80cb017a031c13882d90e7a07143aa40298086002416c8025090600a405181f3010e012c2d1810704e2145c017825f10bd145e0678093054205b4574910483e709c40f94483804a010c00482d90722145c33d8483016e030c65f804b10a1120e5b980a51a92120c36c86dd020a19d460493c91e22154c83d8ca28cf7010c1c88517004a002413882d9236613243b44517804a002416c80bd019632fc98d874e872300a4021c2d900860afe13882f5072107361388025196a07144d0412d85ea1a52021c043039a0afc95b889d025a0a6c28b412d8086073495b889d057e04b428bcb7301121cbc194892286bb4b1c0fd42bf80860734012920912be0fc436b80bd01960a3c36f873b0b523b2415f8a5d082a43ea0e6c1cd06ba029402180250a2e066c346829b16e61cbc542808886bb0d7434680250a2e49a40e684490cf51cbe5b9888310ca4e544fe467b8522451c0238ba50241145e28b81cd014a0d74346804305362dcc33d45178d1a0d7402180ff0a2e2eac070cfd11fde038236bd35100491a363ad81cc86bb0734012804307a60d742448d1909620a421aec3d306ba1244258435d8a2e0d749158f6d22f90d7614d89b107a60d7418583a719323c4c022435d8712237a0e6c02506ba010c0cd81cd025a1de485f832905290d760e68043025a1de434690be839b010c09688730ef2009422781cd033635e418e8294839b073490888730086113c09687790b56061c0fd85bd0c9a1b5c1ae872f0ea208743b949238b561b6c2de86ab0c9a2aac49541cd839a21ce021802510e6113448a487390e6010a48bc15b1d4921ce01293510196245420a8872922b0f4c551487380d645f2403cb3f0efd04b6012860b0259010e16c80428fbb224442c8883111212f42dc8ca48e5722343df88d711c6201c68992848cf71b6449186e881c3235c46480e108e6238a11bd11513fa049c3d341fb90b20abc3ab4043804a010c0fd823704e217d430881c51aaa02dc33d80e700361ccc7c9830f01c919ee308827114be132c83f423783f64adc11b828f008607ec90482370cf62dcc06186db0bba16f4326887719b21cac4049393102119ee96d80b701860294904934b051e34a427785a9063a0f7c33d87dd0b5a21943d988b5116e0b8c0938177122e057c48a47dd8db216f433a864d08165064432467b9f06220a11bc2370fb90e4e36d85bd0d56193443941fb808607ec012867b24d22b6c1c980a5018e24fc5b986d90cea24bc502493f818e02dc3088271004a34a42778769042a298233dc0430726031c0fd80b70e8a2dcc374868f0db219d4052861104e219ec56d892d0f4b4f9c45247458c2209c469489c309dd19ee05288011106225c3d2867a872735540fd42738f5205dc44541fb80861d1405280250bb60e4c13981fb16e61b6c36c85bd0bba19d432b864d125a1d8449f897b1b0a233a4bdc97b02ee3614405886905c6313a4bdc8e5101e21b4680836511cd24fe4328365020524be291844906b24e4c0d78bdc83f7010c724811303f5248e33a868f0ec2248c496c7b31b0a1ed2491c8a51b8e24666c288c4914b22cc45a91d7116d1d864418d85110d168647c88cf112e2304479887b10ee0f842d043938ec209cc5b985bd0c9a24ac1c9880717b20ca44418865043a22d243bc7c5112e27ac43d8c8d11b921ce49588731b0e1efa3a2c2730fb903863a280e090e724ac6c38807911a21c410e88d68fbb148c148827528791d86021875b804a176e063935084e7010c012931b046e029406180b704e6176c69484ef063a3e0ca148883117a230445f939505c609bc2a58c7e8bb710cc1be8449144109ce0218025263608dc06180b703124b6c052831d21de17f413986d90b7a19d4326810307f73f442054273863a09cc1fd90ef25b617f405285da8bfb16b444188bd116622d41a794171231176e36c86e90b7a41ec33a868f0c9a15246a091e706da07fc88a8f610816447c2fe42738f8a233c44b89eb118221ec13988dc87f71ff440087991012202c40682e304e730f40938d42846f) (ReplayFast.packedGroup 6 0xa3c3b18b5d1932011488d4025862a09dc68c813d028e00a413a82170012169c8f582630a4a009403b85ab01c2036c5d585a116b6094c08381271575036e00483151a3200a40a3852504c609d410b80f50b4e47ac9a780a5018e2c3490880db01fd051e18a827501ea16948a0837d285a188c1b6800900523e4429282630b4e47ac58681530fda0ca43f140f580520c5400480f5028e0674044c0d316e602220cec5a70012493476380c72235051e07a802900120dfc0e689e90b56038412682ad034a304442d40f5828e00a400483150b4e47ac7c882630a4a03d4926836d033a2c34157419d80121494131827510ce2c346b3831d052903d60a383151f2200a4004852504c609d42d285a704220d7c07085ab01ea0e4c0d28a4b0339051e0148315001234640a3837f039a03840e3824d034a2f841b94147862a09dc68c813d005209d42d282650b4e00247c8821104c6149407080f514962dcc2d0891104a60e4c3ee8abb034a27a409387e881eb492403c4029862a00a42d29382805300a418a85a50b4e002407a81b509de051c14d41b58b4a06d427740f580123e4423a4029862a09dc68c813d0b4a00241d981cd16a60d6c27781b501ea17f401443b38b4a26dc8d94381901601744504315862a0e041484057916e220c432939500ad08de0cd823687230ab443d88750ffa0d7443c4381801202945838381055a347443243819a3a1f8a18ac291018e007214dc29b039907ce0f9831486e722443d4837310fd036e06d87cb0fae080c546435d849e152c2ba86c90d961aec35489c521322162044c089055a1ff443a88591d6e21e218ac29b01a50c463eb82ad10b10abe3f187df0fde1fb476187e6853727a45838099055a2804436909310d50a5600487eb0fbe0e043c741cd839a1f2a11bc561046e479a11ec2ad10d9034e06987ca846f320c10842018fd21fac3f6878f0fce16ac0fdc1771ea107ce293825d23c906763f487eb0fce11cc0ce41cd8fd21fc43c787e70fa21f5c8f987de838f0ab443c419d8fd21f8c3c787d108721f5a0a9c7e90fc61e3c9b287d681eb320c8ca81d101e900a63db87ab0f6a1ea43e087a70f863d841b885b7005103d6070809901ea0ab442d886b10f20c9482840f591222164444887f112a06e41b8805d00e2283a070cb530f95034e3f887e30fa21f5c10185ad13f9028e1ea8bf704aa2e4a04cc865055a1f8a03bc7e910d62364444880d11b606e41018b388053131477d4023918e23541f4886d11ca222c47185b904de27b200ed11b00130b4c0048271003a072415180f5005100260048029256e0b6c16c80d30046026407080c7014a028c03b872a81c302dc06180090052007426785650bc614649ab90d7086a172a069c02300124d2c0144099801200a400e82d90146054c069809901c201dc08240e185b2002400e84cf24ae0a4413a82108133008c6f380288047002401492b705b20b6c0ce802301320a3c070419d813202940048029003a1bb470086070a92028c16d8aa7100e2dcc1ae80fe81330b6c04c81530047028c00e80290012034c011415385b20024014801d21d61bb4673825f052243fc282850f03ed026605182d9001200a400e8e0101a6054c16d81050132494c18e897682a700a41f882d9003a133c7a5934f1495040667381652371038601491610039034e24c8e3480530074069810105b200a40ce80a316e6022403bd3930e5d00a60148077018e0b640709351108d04163df88f310220dd4471888d10e205dc129864280ef0b64014807723b600a41f980e1054e028c03b80bd0196493c082914724d2291a070c029003a3cac2f04029803a00a4070800904e220fa070c077003a0b6c8fb815316e6038436c86dd014a19d4343892d0f4a1d82070cd5501c1054e0148e5301c30b6c16c815300ee067405180e10e5d054e16d802900ee031c0a980a305b2007479581c7269e24941bf8bf70b5635d412982fd15ed071e1008028833b3ca400e4029803a00a4069c0d3001100a600e802904e207246b4402985b601dc0a980a305b202643bc85ab0dba1a1c2de864d076607ec10180291cee08dc4368cb110d1054e00e82d91e5101de03b8101803a034e13881c9196901de16d801d00120b6479491f701a62dcc08081531c9234649a38de500ee0a44089875c82a72dcc79485bd0c9a1b6435080890206041c71888790f86087446d41078dd219e477b888682034d6c2de864d0202040c08381fb005209bc3a88fc10f4d034e4d880d281ff225443c87830f86327c46d40d3803a00244f891f705b23ca49a6821501fe16ac069831d199e029405e80cb154e041413281078b7a193404c81fb040608dc1614105803a3a849ac8e590b5103fe1ba877f168a243c04440d3a4a60262051d1f7003902860b685cc813323ac3c1408f8bc648fa043c1c705fa265c528899280af05dc321401d85a60072025c54b1b81007616d801c80870b9c776402990d60abc3b94025811e377c351401d808600a4025801d00ae021c0048271004a35544ce81c512a2067462393ad03e5021e00482d9004a453c30588bb01fe132c18a80cf08a2026202bc04300120074025802905b2009405181070a7500761c880a501a6012c014804300120b64012801d16e6015c36c86dd0cea1a1c3b0892d010e02dc06187a502a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e48e8812891bf301c00d8e4d06660dec1ad93a291a30bd497648bb85e23aea43bc27b100521ce1be83f32225219e31191288c6715346bd93a50c661be242fc5231605217674e8541041e006a3d2c7a513d9214622384b8907f049c6e641df83be360a3e3c5ab0356304a1b2c36512ca19342a487c6906b12f4898480780ce0d1a3eec3d31eae3f0a3e7c3d306fa31041d3803504622a1c09b8a1a832b0fcc0ca8c408daf152467e43e586fa0f9213fc27f0dad1b16138919d099e1b123e3c7011e651ef60e28c648f7311142d3823e8f63002c16f47a5850e3d7a3bcc4d10a3e145432a81b28ee70cbc2054769a79648ea3b0c565039218d23aec44707851d6e2a4925a8eab133c8b7474f85ce2a2a3a2c1ff0ee11cf625e86a10d523cbc6c3473b897a06ac7af4733897614ea397c5490c691cae1f48f368dc312f478f46df8a96378236bc4d719a91a8e00b93228d1b314c628467b80121ee21c8c4d30721190e21092a08c7b13549eb462387ea35ca2fec5ad265d17c62d9908e8bdf16ac81145e5899220d2114c1ab0451178e2d991ce86230fcc18889608bc349dc72345dba476142463245d387e635e469689628b770fcc8b743939f12097c1c945a18b4a4a5a2cfc5dd0a7515e619b833f227a434c69492f28a77381c842854923b1145e8d984c9067e0cdc89e86e107ee16a2287c34f1455142e3e784168963001c7c243d1a36626f41e844839af2359c939844e876b110c1da44759b720dca21fd1891c8507860788445023902660f08099130910f63e388d08873168c9934435898a374a20dc3f1066e2c6c1e8c33f066e3bfa1e1d24f1af20c2c9b043b587e248ec1ab83b3866e105a1d6d10f14b10826104917087271474554439184f643421bfcf070036169c1a9843e86e737cc91b83f1088213f458d80cc86bf308c91c435d81e21114987433183e2047205dc4ef0176409a191c56123cd0c5618e8bfa862313f49b042e386fa05fc105801b080211b404f85a8801b179400642bf84164cb2157c37d13c90a6e0c585ee85330db42a48d40852b058c3d8423d83961fda10ec3d3096108062bd8c211a8107ce54582bc83b3227c02e880883a70ab443e41cd998615aa056c2ed024e02b20e3cb7b15a106d60f582fd12e1067e4df857b076906767e68d96820f1bb4246844525cd04160e78eb518cd040e6948af4820327440e7401d857e007206dc5270b09034e221841a81471e3c3ef805d0f9502660f0898b03b2265200ec2d30039023e05b80c3003502268b98dee80af080c014ccd71bea3702011c2ad10e9007616d80890012008c00e920900ae10f416c80990b5a00a40698b5313d205dc1268de28113227402b40778b5a1b6a02bc05700122b7202bc1070716015c0048023011e036c081831101462dcc04486690b7a194c36486150c9a01dc12a89e9055a00a4386887110ca05dc08282ff24a6421c6ba857505ca0cc4191819f07860f442f880531a1101de3e88077208a4b62070c6690d922fdc2bc40db899e159406d926080af0404047800901c2041c0818f1b05b209544f48057055a16b40a3c75910d9041e070810305b209540048263028d040e01180090c06446a070c1010012040c16c80e08207008c0048e0105b2034a080c08f0046159442b40db8aca485c92d408f85b2008c004808f147e036c40c887b112e1fcc96088fd049a2a0206dc0090046023c51f80e116a6071c156835d10e9023e004808f15b9028e00492092235023e004808f01c2008c0518c7516a6093c014911b13d20ab4904809902ee216443585ad07c63cdc780907b08e2174a051c08f0012038412a80a3055a2194436885b0b5a4a62051c009011e0384131802301b6149405140e184c61fac3e887d70f1e2b4417181771e0224740af893081b7002426489f312b5023e0048add0012008c7008101013216b4673816912ba1bb40e98549011e41ec5a9408f84c61f443eb878f15a21fa40938a7d05322aca011c2d9004501de3e880770f1d02260e387f080ef08743f4402380463cac0478009011201dc06980db055a21ea06dc00901a62d4c1278b0704c6112449a8b970b7a1ba43268679020630f418e8e6a81130024131808f0046022410a80db09124d1c9c285cf02ca484c235839d073e034c3e7852b00f22d4a06dc089042a098c4ae80e1020e27a45a9824f055a21e442c80db10d5041e40c88970f8a23f446e8203024e093455b408f811e3cac0114105897e03fe0d28f5e811f023c00480ff2236031c2ed884681ff03fc0478107033a04142d586dd192621dc5a985ab0db61aac12781a51aea37bca18419d8012041c131931b124a09540a3c3d50c79041e00481cd26360802050c0a10b9503fe00e80f5888e47a2070c2630f961fc43eb878f15a21fa406dc203024e2ada05fc2031bad023e0118077075a46a203bc0230aca023c03b80090a5502266e18565014101de05f8d4080db1314036402385b2008a022c32f1e3100a611e87ea804b009443485b710e900962dc85bb1195008e0148315001203d40a3802324d2188c0444023862a00242d391eb005203d40a38025004607cc147934e804709d410b8009004649a4311839101a5008e08285ab0a4a01dc070839300461ba40d2868f0fae1f9c8eb878e804b051c07a8009062a346401283d31992) (ReplayFast.packedGroup 6 0x4b40488d6703ef03f419389fc81fb228445387ab10fe228c239872a81230c7442389fc80cf00b400480650c2e136c03389911bce243c89e809101fa148c16a810d13fa24fc18e81c503ee107481785a3045d0436487893481fb243c89e80090b56072492886510f160b8400d8ea1072207fc36e8c9301fa375c2a483550a3103f64258cd311290246487913d0cce24fa033c02d0b56019c04880d301c2494c18e83271ace1372070c8e70f861d6447e4091925a0192033c0650c2e16ac03380d305aa02446b380fd0f2e1372048c31d00ca019c016800909b627f49f18345008e03b424b8917022d019e00481c90ec2159467e91231c3a110c04840658c2e01944c888df01c2359c20e902f07ee019c439801a81c3185c16a831d01c2237c032861724ea034c016810d24a61d3647388ff0f86233446d874d1129043619d861704b60fcc6b6810d03ee4f7c09b8128821b0cec48883f303ea04344f9c93b0549237e03289910c2e038493a80d313e60cec89e866711bd22463e088fb11ca232c44888d90e9b05dc1f481270e9927f62d586e90c263c644f787c111ca224494288d8931b403c3e440658c2e038493a80d3005a01946b382d5105b16ac07e85ab0dba1a1c3cb898c80cb0c7403240e18c2e002441689911bce2554070856709b6148c2ec8a7b13de0c746b389f589362fca070c617105a03844f9c41d0b4e243c3338b3081c3185c41684db1322379c4aa852300120c7419d913d01c2126c3a38a7913df16ac6178f1905162122070c3f301c125560e4878b121e25744aa482d905a034c00483d50b56136c2918065063a359c24d874701fa2fac53c84bd17ee3d7c145884c80cb16ac3748f190d3e0194472482d8b561b6c2ee882d13de257420e49ef805a072430b84db063a33344f7804719f60d146038f7f061236549de89ac93df07d41249253115a239c3ed88fc905b27bc01681c9105a16ac26786350a92257436e86870e8e16a413c843d0dd616cc3da900f118d27be0e489eb87e624ec97649e580120b7c17886950961276e0628333082644f47518c0c9387002444449c1838a0a7c14a816d1d49268e8d688fa931b2284453887f0f56475c451497b8f7a48ec1a9927292eb494c26d89a315d912be4fb84ae92bf22841a788aa89bb228445788a711462fdc4f0435f911213744e040d387e2110c1af80d289bb16ac36d86ab1112361c26e8327100903f607e88e4887b10f43e4875911d922262d589b71e32205230bc02d0c2d13760d584dd1c4e20aa416c4431059193e427884310722a0c41146178012129632782de805b0b7401640fd91b222ac46583c513c101964559401201500b607e806500591206445919f108504c6444919f10790196060899100ca44f494b40fd805a03f462985ab101e202c40d84790262203482d8f4c8263314c405880f103611e4060899100ca44f426d83f3026212949c588190c2e205207ec02d0902019407e8873180d0196060804706760192439c1c50e2b03b475840fd98a61c5407e80090182107418e89b681c303842d4471598a600244bd849b09b61d1c2918b350356213c42688431092185e1e58c3e890303040168c530012359c18e848101fa26da26cc8ff0c2e2252252c0c11ace0cec4c8913d18a603f4252413181d204c2252c0c107e6264443985a912ea1362240c02d05ae03046b3833b07e6136c4bd85230182264489e8c53001216a407082a70ace17645bb8b3723aa29ea070c4d711bd00b662985ab005a0384407880b100a257c406847307d21ba436d8c1f0d3e177440b848105ae12ba240c80f100a120440c87150949257e1f9812e81c300b44e1800918a6038485d89b70cfe0c74193868d1142228c45388ab07be2632070c00912be038418e92531345270e01680c10012359c18e9253134603844dbc5ab20363c6442440e198a61d82016c5ab005a314c407880b103641d4402402d98a600242d580e1136e1d1c85d86f9005a213c42188391c060bec654402d8b561b6c355901b0356361c01689c1864e22aa4dbc009018216ac6b3831d1e32406c016884881c3314c00480e109361d1c85d869b136e21344218ec1105526de26d901b03560c7459a895f0a45038606085ab1ace0c7480d884d04a603824d8ccf11aa926968ee89969347406c42549a18356265a4cfc1ab185e433c4cbc5ab1fbd18de35386371fb6399a4c9c54920f50dfe75081cb06fd245622289148f7b09ec3de498b8a923a1a4c2c5490a9a18d4425497f888e2452269c44725d6071413d87f6839b073491440fd818226440e4851f0caa47243c584d301f925ee060899112be072419d913d0fed258628f9202805b030428f81c90caa07e4010841d005a464c08691bf02b1257e346895d81da303a006c1e9001907de0e281f692b73bd40fc92ef23350476636811c92a348dc8aa81cb0f5d252e31184d12042072c975477582da1dd249fc703003524d69c69296921f011c487470384fa03a4381423f888a03c4607823e925f03b495382a2925b0724468492b81da0a940af811e9247111c311892302be03b4492c1c90546047c023913c92470724328912104f62b3a48ec3f324d234b4939897e922307140f883f324d24f7c93980e90252056c08b490f80ce031419d803891d70ccc1bd93b691bf301c46f827d01d2)) (q (ReplayFast.packedGroup 6 0x1400f823f03924e4c46188c11166202444191590b6606ac85288bf0e5e13566ff906689a30f8498242398e5e22fa0e0d1090f25007e0e0800b003e07041a282390652270a1a2c1c90a3e4b8211cc1c113f6001400f88b70382230c00584d1001220cc0788809047206ac45e83451b0e16c42ef44d185c2321c8ac434588e211dc71688b48473072428f84ff1fae303489f8513117e220c8ac939504ca15249a941c183820ca4002801f001216ac4598833116e134411c88c325be0b7444e88bd0f6622fc2db90870b7a19a41a2828b0c2a1a6c1ef8d4b22ed08e6002801f0aca13420e0c005003e112400484db09aa096c30b81c1047213742798115107113ce1a785b7187a312433b84710d6e262c2e544dd919630f433a8e548473001400f84d509ba185a0e0c0f903ae13cc0e4851f148a1e2c0238ea10a2a1bdc0768b4d17122a6415282390382059456346178aca230c929889d117d159645b88b308f216cc16e87b302ee360416a915889ab007c26a84dd25be270a26ec00909b913fe0e4896089bb16ac08a86e9108620e4784884e89ab001400f84d1889200244598809106606ac26892df117a0d3c1ad8b2889a322dc45985ab005a230a251c5b7097a3afc1a28f5f0d6e17741f681a109f63edc2eb86211d5d021e37086b70d521bf43658086887b1a6c37c81f08123024499a435f87ba31021a2c4bd0f490c3e1f0930505ba1f02185c3e11fda347217ac5b10aa61b6c36689fe8463154c6f041fd83fa22da117c3e10dd21b74982869f181207c43e4401f803e001411783290b5622dc118880905ba07f2118c8b707963764602422f86522302111c3e10b6e1b4a0f8c479094632a2043c553010d04ae26a812a82ab0df44d7402d8b6611e483e8f7c803f0014004802d02aa007c00281f10b561b6c355939083e3002441988b707963d8c404800b03e107f63ac87b283e322dc2d588b313c222d492988bf12ba27720dfc18b05c20b9c6a68279112d062e47c85b10b82171c46e84711c59055600288c10012213408ac5ab1f060a2ca17410f84760246831879e810f4e1c772401f89b60014a08834107aa4f0c043801f185d021e2918bca803f136c002941106820f549e185ab0dba324c00f821b01f2075c14984f30392021c5a5844903161084078912302aa06fc54b82e10c42189430d8c310c7e31f453882b71f06467c441402d8b561b6c36c86ab0cea2aac45e8f351091007e26d800506820f54016801e810f0f541a0801e805b045426d800508920f541a080f903ae0a4c07887bd22460554108816528224f0c54b8b4b158a31dc5b14005800a00b44bf8005005a2b6c22384db0ed2021c12d809103921cd4087847103e216142a485ab0c3a43d4375409184b6136c8f0810d0121021e002802d010e04560e48064821f03b4972408789b6021c032410d996e111c004810f186a12cc0b682a4810f111c3bc402d800a00b40438adb121e111c311913d25d6199c26d89230ace17642918bf081c3043c1ec84b8810f00140168087088e16ac26d82dd0a460384062810d24e6301c20b831d061e1ba43348f1924a619b436488ab11f214ec47b410d803207da070c4470012107c18e89ef14e9021e00484db03920b74043809103ea30d427f82a48123111c64e841f07ea1eb41a2408789b6111c26881c912ba105c0d9851519d624aa016c00509a60014016806580120d7a016c065196e0024223825f010e00b461a8c0f082e0c744ba4087888e072403280c501723a8465b825f001200b40878c35181e3f5c492841700cf0c2c4d7406589a6111c20f831d0012136c4448c9d07ea111c20f81c9068a011c549402d839207d2002c0650c2e019c0028db9021a00b446881c525d6044c20a811104b607f417a835b0b9a15ec043402d8c2e01940338005012236e405c80c5005a038416a87470b561d3444886dd181238a47f5898c821b185c0328067000a00b400484db022a148c08681f70c46044c16a84db13fa0c741ee885e83ef03140049273227a07140fc8c350545045630b806500ce00140488db90172031426d85670a4617644fa80e1a7be4e344e040919b720b3404883f511d500160338db90c2e00b4070806500ce0b5400485ab03ee045416a83f3000a096c482823481c300b430b806500ce04542d593c301c2494c36d83270bba22ac11d88ae822b02446dc82d527c620b2048c0c50d1649ca033c0650c2e07244bd80670122096c28f918712950246496809081a73d641114091805a019405c8067123a185c0628ea1022a25ec2d580d30dba1a1c60481c912aa1d34311810b012210f4152854d05c223a465488ce81a7276c4aa837b0c7a08c41d440678c2e019406280b91d4225ec0e4806704b6147c4ae91c90a2a461c3d04067805a185c03280c501723a8408a897b0392019c46880d2822b09e408a92f681a716ac36d86ab03922574069874d21f203f2069c3c3021627ca033c97b018a02e475081c90b5618d43b0854913d61d1c03382d512f61d840e489eb0dba1a1c60486350a92257420b80918e8e042c21e90ab0549019e2d586dd19261b6c35581c900120c749af8e5105aa09942a2822d03fe07d426f8c350b2a0a9437582e1057a226a032c61700ca019c4c8890f11a2071449f40678c2e019c93a80d3005a019416a80090b56) (q (ReplayFast.packedGroup 6 0x19a437c8da711fe452c6eb40fba72a230c46089c7117d0326407873f02e61e6205fc27b0ccd023613d81c51b660232059c4cf06a60dec199831a80ff1aa43cf407b8a9a1baa032cdbf0ee500862d980fa800b002400285130042001400484db00ca37cc03d862519e61e4403f80b3017e127c80382d7141502fe00280091c023cf4251855b241a0c741b98edf1e8a0d2c449820306da0f4c71f861c81670fc40e4815080ff00240028065004201ec3128e011e7a48dc6f984410c5200240028a550a9a12fc1f884dd019a383c4498d2d019101ee0108065246e37cc2208005001201ec27f800b06e61a8c16b877d00fe10b203dc02100ca483418e80050012380479e844114aa01ec25184bd0b62154c55586a518121a5c7728f111cea1b0c1708471086d01ee004800514aa0194010923707e211042d581c90eaa133c31183530a32224c2a4855c80cb008456d80b30012001415980210b563cf42d9807b09460c4403286250ab602fc0048f3d0ab616cc004876b08e2170c0cac6fb0d52209a032c00905aa128c79e82b30b56136c03283d3032a1e44845912a862302cc002800900f60acc3278009000a295431e84a282a3147c4ad40b3804200141888adb00120acc25185b70b563cf40a886250ab602cc05fc0fb0f2102ce00486250c663cf42ad85b7093e02fc059415180120acc25181510f22002479e912b217619fa0a8c00909460fcc31f879702a2224a31fcf3d094616ac52a863f04620f1c449431186222b6c0104311800a072400482b306221894319851f0caa256a319cf3d0b6616ac52a854d1be21bac1b6847108fa34943c84311801200141598f3d0b66072401085ab099e18cc3c886d908fa0fa47a686810dd60b842a482a525a61462059c61d05ba0c4441383d30165193e00480050c4a3cf42b38009000a128c2ad82b309b6148c1ad8bde82a30f4c1be87cf02a20b7a31ec00500123cf4327879108fa18f2327c00500123cf42a984bd0c7e383c449463f87e63cf469f84710c7b0d3c6974633839232d42d3848b12764bfc23446298946295460586288043002400280210a2518a6005861c804318a44fd8009000a00842518f3d0b6210bc2d586330c4a156c31e86eb1be222643c84633800a002401084a30f2e224c79e8629085e18cc3c8863d88ee16c42d5866919421a6c31ac2fb1add18ce1f884951a7d18a60048005004221dc15984a3085e161c4498621864e3e0442a45878566128c1a7844f085e03243118187259e0d6473142b390720acc3b644a38f020acc42440c98c4644a419d80c9083d05e61e58fba8043008403dc2ef18350086010807b13f60014004851f09fe49d431284bf085e16ac79e84a30566127c3fc82e702f23f148a68f01077a161c6e044a38eae1d248b2873e80f70024002802114aa10bc03d83cb0b5637846ba854905fa416462a407b8b5619a4364869b0db2197c00280091e7a07241e58de10a92153431284cf0a320d3403d8e1706d501ee602800b0e7d008600280090b5600849288c1b1e7a0b84310402189460084004800525be01ea312cf39109501ee2d586d90dba1a8433a8c090c9e0acc54a876680430014251844f0a3e195443b81c9004201ec20b84dd196a006c1848eb28c431b7460486210566450c42146218ef632a43b6461d8e7e0acc3fc4565a1ce1d9a251c009000a128c289c5130a2b4e4c419451385664e4c3b344a38012001452a844f10ee07242d5807b180e105c20c84dd0946033226ec27d01263032251c867242a44a49e18309195e378203dd2350b4e32d200fc32724a5001600f8adb00f60b5400240b39c5e1aca002c0b3000a0024114c513117a145441940b380f60b5400f823f000a002426d80b309fe185ca088229022a20e4986882a845316ac4198809117e1b6c0d590bc816701ec60d82e10392007c11f8005001202cc114823986520452114c009109a1fe426e884e8167230c4608833101222cc2d981ab09aa497411c407b803e2b6c002801f016608a4251861d0b56136c46188bd11060b9c2d88797113e01ec3ee44a38452007c0028009052615949a584a30c3b0ca400485de894722f446088330e221c4c459834f17b20c8419684a28acb08a49c985648bbf16ac78c81151091159600f8005118622f4460888305ce16c42a9808713c622cc1de8884845302cc93a801f15b6001400f80b32726072411f85ab09b6230c4608883116645642d98229282218cc11c89fe845322cc2d98229117e130e4e48d7a845322cc2d98009106609a4388821b0a5a18d42a489e30b8a0f3c1e086f90dfa1a9c32285dd09be1dc42ba84c3049618a2059c01f15b602cc00f8005001208a42ef8005003e02cc114856509b6187448a94111385187600483290c3a26dc405461d86520f84755901b1dee205440088350ce108a600484db047e185ca0882291066186e81f88388c2f07240768183054a05b47e642299f3e147c11483291f3e00244ba4229918620244419395117e0b9c13484bf07ce334c2a482291f86227a2efc8330ff20ca44db4565917a145639d88088167007c56d801f001202cc42687f9109e208c17384dd1092154c2d884d489bb002411f81c9107216cc4c284d48167001400484dd0166144e194888889e70b9c2a984d48167230c45e88c11012220c17380b289bb) (ReplayFast.packedGroup 6 0x16ac3f587f51efa1f9a07dc2b50e7d0326043800509b603f407d82db019105763f982b50f0903ee16c8d5f0bea03c4138801d038e098c169816d182e03ec0e5861127a503ee29284390a25032604382d9000a021c00e815d01fa065c13181c7030e09c4169916103be03ec56f80c91639077e2d580870b7a195c002826304e20a8c14f879505c20d2c39087f3189e1f2a07dc01d0b561b7435880a5182e141c281854122fe03ec1ef918482bb098c0e3818709b614940ae8adf01931c840d280c8832f3554043415d84c6071c292815c81fb021c16d808705b203f20aec187041a2b7c1b18b4082a3136447340fd800a098c0e38087003a09c42d582d31aaa02940a8815d02da31cc0cb80c7016e184411e8ea112da4a4c36e86d90422006c53f83170e8e1a1c33a854507522e440ef891901a60dc407e41979aaa007463982e1014a0b4c1388187133632d460b829d0396065c95a802f08962a3c5048738832f09c44cd81cb256a112c9958503172d05760438d5505a609c400e85ab053e0a8460b81cb0126058c0ae8611252608a424d874716aa2dfc15d8ab882bb09c4150815d053e072c4cd92b508962b9a0a8c0871aaa0b4c002801d0a2a31cc13184db038e05b45cc94010a4a16ac36e82291812146417084db0a4a36f40e78079032e2d1c40d88171026054228ac00509b61494043801d05a6098c0e385ab0dba30241148515182e146658687eb0fea2a0c3f3451597022d5c15d8abb02c646ec289cb47047315b42ec8b9a8453222c443802d113508360c382fb15bd077e3d988a5110504562d58f5f0db2166c25e8675081222f206ec5251639021e06e8adb022a021c42785ab03be08a4419832924a6212c2de86490bbe19342ce820d23521d144114229822a077c28980dd010e213c2d584db088e0b54411897f05ce1da47ee88391e9a20f20efc0050a260374043884f0f9a16ac26d852b109a44040ef8849221620ac3148514822b001404387cd01ba144c3fc81a5045232dc08a4229800a021c3e687f9034a136c06e85130b561e8c1268c11105608a44bf81148453098c31e41159b4620ca043c23905ba001411c851301ba32dc88c8087022a382a043c51301ba08e40438cb71dae0b5c00285191db608a40e68f028473001411c855f010e03740028f672266144c2d584db088e0b544bf87691fba45747f1933f2575021e002913309b63cfc2958087047308e488c40878562037428980050b56021c70583c7064e1ba436d8cf90c9219b42ee87331e05021e00286291b721fbc043915c8c53111c4a8894a8abf001428c8f670abe001428c80dd0a26111c4cf455f8dc2446229fd41106822c9a120c20318260be466b41a784d22c4a06ec0dd05ba069c002865501ba09043e68f750b561e8c09681771e06421c36c81e51e020b8463485cd1092002c2a488390b6e1cf2120c0dd05aa090204bc2e708ee20fc0938096848300147ba81a72266090400580dc8483208c17385ab214620e20d3c0dd05aa0b743d880050caa069c0968f031eea3d9c2d5915d04823f8c84386690b7a199c145869b0c2a1b0a120c5ab08e60fa41588f370fad069e06e82dd01ba0b540028f75226616ac1208f03210e19a40d386f90c52157a120c00501ba090489985ab0cd216f429f899684833dd47b39133034e0a2c3eb92b105ce048c09387e904824464754855f8f624572120c5ab1d4a11c40058f6922b903760028f750caa03743e687f9049a0694120855f05ae1f343fc824d034a208c5f0812d1095157e3d19087217605dc42586531f360bfa120c7cd0ff20694899824105ae069412685ab10460b9c5f0884b21763d7c60986f91515037606e82d70caa157c002851921e219440968f028ca300146f786a519260ac43eb826917c2080c17c82bc8abf037416b80050a32157c76d8f028c532a0c3eb455f800a44cc002851921e216ac85d89a10b7a14fe7af86f905121934158869681bb001428c90f10caa144c8438f0305be03744fb913281bb3dd485d86f9210e3c0c2d589a120361ba47af8651014a0c7434784bb0b2a166c3148d6701ba152429f854106da07fc70d87c7049a1fa228cc2b10f9509063fc88430b561e8c84386e91ebe212c34784bb0b3612f442492292352157c1b681ff1c36090428c46f78b561e3c3eb87f50fce4cfc3f446e1815e2682369c7c3015e22fa366c2d51045195632a8843000a440442685ab1da91a5e3eb874f0ee1195632a82dd0d2e199e00285ab0ca21b6c36c81a70d5619d43334697800a3dd432a82d5000a3d9c28982b10b5616f430a86690d3600143eb86970fd21b0c052828b20f2359a361c3f31a951a5e2d586e90d1e16f430a8127250a32c4145915d0c53110c314468b8f1e1f8c26887e68ccf2a543f146558caa00143e687f9034a213412785ab210e42ec42586c90aea152478786da8cab136c00290f10c7d19464cb9119056202bc3c7464f901202bc3cc463f84c6071c31ec52b163918ce3e28f3711b918a64d28c2e8a3320ac4b2883c8a27001472144dd9afa0bec62e4115865e04520efc5b10aa61cf4365857503ca077a21bc5b10b661f92216c9d1039e32d21bdc97103d62b4a1b9cb1703d6260a1a5c34b06a72c244c0897c869707940ed81e913110c6e093919e862320343cc881b10024cfc40541518b56)))) (q (q (ReplayFast.packedGroup 6 0x4b3c79e879108ee09820f5cd790ba6106a001c00303ae3dd41e581eb1dce000c0eb8571038e35d20f5c00303ae3dd400181d70ae200141e581eb1c86098c0e389330d220f520f8c9371ae907ae7a190471021036e4128db88007000c7ba8003000a238c421842f03d61ef43d7839311ca203c42185af0cd21b2421781eb0f7a001447180db1a0241ec47688e70a9242e4264874083d7203c00288e303d622dc1c98253118e07c41f088e520da229c12985af1b8a35d483d831d077a152c62088e683e30f842d788d51fd216f468e906d063a18bc14588a7045601649a483aa83d7001447185af0ae2094c6ba86912785000e00181df0f99073628e84c71d3247220cbc37901c905ee45988bf012222f2001c3cb039a065c1c983cb032e077c42487f9180a1b2436586bb0d52000c334858d0b1e3b9c0bd88bb2172401c0db84c909ee152c312417b9dce1fe441189c507a2212a001c1df0ff20f2c60286d10d3e1b2c35486810cbe21240bc88390b1a163c2c8834f094e0dac27d84f5085205ec122800283bf16bc0bc4197800a065a0e6c005039a0e4c1e581df0b1a163c2d7884f10921fe460290d50aa61b2c17082e70d52208c27b827923f9077e1e581df208220520efc3cb0322410440d41cd8796065e7a19041102106461e5823082fb2c640f481db132a2cf47658dbd142e08845a84171899225920aec15d189101e623c8078815711e4055415d8d02045618e86890d3a116207dc20316d9036e06d80dd8b5a0bd206dc82f01a716bc17a40cfa49643bc27440bd898a0c2a055c4a11afe3c42053c63523e9021e1f093050b66094c6e286db06163474195831f0c5a029c1458bf9045606442ea85eb19a235d203ccf091cca019637f86810d3a07c2024c00f002e03cc1fe87752529011619a833d2279010e19f840f066e45ba019c5ad0b5e20c2002c0450066180c04382d9010e00cc16d84db000a01140218271003a16ac1698d551ca6184405280b7047a4e2c750801b25260c3418b87f7182e151437b8049245650440328b0f127a4e52032c4db034a2bb2024c01d05a61bdc26d85ab038e098c18881a50c79010e043801d000a136c16c8043032e09742b780da808700cc0438045000a136c6aa80b705b2184472982db04e239343fb8cbf01f212746de81cf0a8a006475a837d08ca0d240c192492822149c29f825d159228a4579807902f900ce04382db010e0b64002808704e20114021804900ca032486382d30b56355405e80cf006600dc07d80ab205e034c0d2811501b903ee13892af090e46748dc84310a1a0a52067c043010e09c4022804900ca0b4c05e82151aaa274478380cf02ba03cc89f40bd89b600140438045008601240328d5513a209c406490c705a616ac2678a4f233a1c1454480330156069406e81cd04ba03ec197837280cb09c49ae4049810e0b6c04382d90092010c02280bd00c904567d580fa80cb001404384db022a037406481a501a609c416982151aaa029465a93ad02ba00cc01b817112e616a41ef8065039b45f431f417181ba034c8bb902f00cb019407d41158e6e04543c7415d810e355400280c92656140c12e815198e601e205ec0490086021c169821504e235541c8899b2569012604382d9000a021c1388043099e32d42d582d3039a305c0ae81c70a8215246ee4043810e0b6c0438045008602f40a882d9009102ae39b878f0fd21f5c3f181710156241a024c4db000a021c1389303019235544d893ad13a200dc0198967205e01243f887e30fbe4e6c1cc4151810e0b640028087008a010c06484411be602f4169821504ba31cc50440bd810e09c40228043017a0b640a88049800a03240d280871aaa27440e78049005e09741a940bd9be602f41f892371c990546002878f010e011402186c505a61fa43eb8005010e1cdc0b885ab1f5a241a021c08705b6010a06ec2b50ecd010e06e808705b20014043801d01920b4c02181a502a1010e3fa87ef086e1fc43eb855b0085065e29281c704c608e206ec08705b20372024c0050192069412e804906a503760228197000a021c00e82d301ba324406484db0b5602940ef81a50a4e261c0f5825d1639077e39b87f50f1e1f9c3eb8171267e1fa41f28fa90fbd037606484db02ba071c13180dd034a1fd43f7843709e61f5a0a8d08701a504563f391d30fc5011604382d9008903ee15a875e819303ec3e54045810e011416d801d000a136c1698d551ca6184405b80c901e2357c2fa825d182e05b4639837f1c5a025c07fc52700f1025e3cc880f1036202440080971019032604380451ca6355405b80a5003a0b4c30880c904e200140ef80fd034a42ec08a90870df208f49c58151011e0c4c2b540fd901e206c40584dd1011011604382db0089034e15a8782808b032407e808704e200142d582d31aaa0294022916113a203fc07d81a51ebe421c25d919d01a608448d440ffa7261f8a022c0871aaa029400e82d3000a03fc02280fb034a0452022c5ab0fd61fd43c787e30fde1f5c1068097008a1fa46a487de81ff021c00e82d31aaa03f413880050b5602f41f880cb1c66393425d820d01fe03ea106c7f50fde1f5c8a887f081fb021c16d80fc83bf1fac3fa87e309ba1f9a07ec087003a001407e81df21761be415a87870ef61db4541875683bf0b4c04340fd8e42) (ReplayFast.packedGroup 6 0xf8405e82d70fae069c11b8f02817b4c143c7408d80061fcc79583f31d2e22ec90f808d1b72390a046c7cb0fae000c3f980050fda0c8c3f882031e561fbc3f3835b069e2c445b4828b089e295c06082de80cf27ec033808d25be112405e85211ff604140968311025e3efc6ac9112825f14847fd860b1d324c7a096c067011a12940f641058d2a0c8c1788210817b4b7c2d78005119223bc45c85b7025a02f447840efa2f6120c00d857917c502361f9812f13c9019e001800511e6019c52a83931901019e00185af1032019c46088cf07c2023447e81a71a3a225c16b8ee8811b233c22488c10ec223e41ad834f011a4f0c1ea8bd6811b0f84832835e80cf000c03384931a6e2952033c3f300060014479819714aa4f0c033865b258215e4346406787e613243b0808d25e639041ad827d04f244f403380ee81fb16bc0538003000a03f43f987ed01361e3c08287e30d160fe496a87df02aa09e48158dd5087d05563e585af0fae04c43f882030dba4c1468686b10b36048c77e8538826313240aa4105800a1fb400187f3014e04140f584431c8504161f980050fda026c3fa87e708f241d43ef8339248a3fe46b3844f0fde03148d980e517de3c0a07ec0a7020a04c407e81bf013607b41a28049809207240e641ed88a20a520e6c3f9071e03c429080130eea46f20e4c5211ff6182c9ef41bf820a03f42d78003120229541c986dd181206fa07ec1050006073429080fd1ff2072472f40fd820a000c0e6809b01fa112414a85af03da0884374822f0c2622cc3da88a102ee49f2117c5af0cd208bc21e88c2844314847fd860b1d32006c07482ef237907b629080cf1ff6026c6888217041a03b40f6420d91a6232c4439151119907b622481ed2296460c47d41ed889211e47c683bd17da2bbc0b68c9903da0a9207ec64f01f907362d78901005a233a098c0a7020a04c40f58443039a14848e091c71ff6140400d41cd80062952098c0a7020a065c1f985af000604c4290809b2382471c7fd913d0036120c6ea831d039a3d1c11084711a4a0db4106880b1142218c3da420d9d56083423c87c91f4a22c2110c09b044209161e286e6841b206c400880508f20b9c73041cd8c3a224c43192ce826316bc4808131119d065e1f981ad0672113c8268d670d1a120c062819682634f0c7c64105800a000c47988f50b5e041445c8f49039a23241a288ef041a23c40988db504f240ea106c00511ea0d147b583f9041a09e46a682e11d3e22a496a8ca11a6a1efa106c00511ea0d147b580f7091e42cc6b041cd8b5e00b2098c37511e213142ad8dc0822b3c243744105800a16bc7a480db000a23d401688c8814f000c05387cd109a041400288451e56148408a89fb109220e422480cf2105045600288451e5621242908ffb107a47048e38c07227a16a44fd84c91072212c23985b7069e4a6c41582290b0d041641e8005108a026c3d18177109e35bc34d81051dce19a2082c005108a026c3d18177109e35bc34c8c0908ee14847fd91c1238e301c00d913d020a26f4079884b181a3fac4244105909e0014422883900ca375442440a7822a029c00187f30fd200143f68f2b1c8616bc09889fb0209069e13485af230a0a2c1204105820a2342098c7ef02620ed43f3413188e60fa48458c60822b029c0018115039a148479585af034e1e4409889fb116a23642d788c50b6e0602098c5211ff647048e38229180e006c939913d095e03a409482a109621b7409182e1192604c20d3c0a7000604540e6820d13f6148479585af22ee11240678313062e091423885cf1f0a172c17088870ac2069a122d077048a228218bc47320ee420c12288aa862722f445985b7069e4a7a188c4a30c3a0acc06782d7069e127c108832316d2080c31242958aca061c96780d11da108362908ffb1e5647048e38c07003644f42d484bb099227ec38185af09460acc25886cf04d2127a0e6c003022a237452a85af041a23040e690b905290a7683688ae852b225c40c826907c616bc7f49185063a0a2c12091b311f909161f18f3a839b233c2399077115e05740e688f882bb11cc1f185b718c20d3c0ae867e841b08340608c532356233c23983e92116318447c851d2399083696087c5143222bc98881fb119d045600288d711e6001410688b913f60f8c96f88c911de11cc2db8e65069e41dc33f868118920454454420d800a3d242d789e505ae314c44692df119209a4477847307d23184367867f0976131434488f119122ff2053c003000a029c3f987ed0fd21fd404d878f1c8605dc23b85af203e286434d87df0ce6083430787e2841b0ce49888ff90fce01943f7418b9f120ed2053c5af0006083405385af0316026c2908ffb048a23843e48177143222c411488c307c64c12130c5b11b0109162908ffb013616bc334869b048a1edc0169283118a228c07883930c163a6446c801b252a26f41708db511b509162d786690df21a6c2908ffb013611dc80582210c163a6489e801b01d230341148245137a4a541708ca10b9217042cb9439260a1f02122c49b08922fb2114ce9924e6309a110d00f0f55062e2d7890111ba11dc3348e03005a1be417d88cf0726062a053c00511ae001447a8003014e23ca032d12b0d0a0192053c0050cd200b434d88c9014e0d147b5420d800629540028f490136)) (q (ReplayFast.packedGroup 6 0xbd43e493051185039e069881a8003224c30e92cf01a21d9400040d9817a0acc30e8a55094611341a7835b04be094c5c640bd8066000c05e8f890a42470496e8ffb019e471c98e801b056618742518893069e036404d8f3d259e01c402e82df12161b6434084250f22122c7c340d98c3a14847fd810509620854312849f04062daa05ec0330726000c05e87f9109a094c41c80331092036422381ad105632dc1e387a3180a017436486cb0c5619643548227072e1e7c0ff836d0bf6212a06cc003017a20e4424884d0ff2036456d884e81b316dc2a984d520ce0b8417386cb093e1aa413c91fd077502f601983930b5e000c019829301ce02f407c8447196e392c0d68a6b08e204ac46788f911ba16dc1a783e90db218cc3408897085609e417880d9054104ae0aa812b02fa04c4405417d878e41041e3880d07d229cc6f08c1d0532205a095c8a1100a257c45185b704a60fa46ba907b0dba43941e083cf0aaa19f45e2842a817b039c2d78a550946187401985170179039e001803301ce111c0d68cb70b5e04ac480881b026222c2095c5af02aa04ac06988ce82ab205447c88ab0263094c885412b8b5e04c403880d3103222bc02e834f06b628aa073cf3d14aa034c2514033800600140198f43108a00147a4857711ae1ef43d788b907c61114078823f11de055448a8adb1152504447a86e91f6619e4478840b025602943dc81e1008e039a0aac0051e9208fc47788f305ea4d2c47a4033800a000c0aa817d0066211400288c911720f847a48195037e23bc30b94111b8906fe0c288b907c21b746e2867d282247fc73241a787c211f42128c490cfe0c74a088689219a48aa0cac00511920f8440888f3032a06fc9288761111a069c47841bf800a1c6438d808711e901960028064832b001447988ef0b6e06540cbc6dd20f619f42a490591cc9065600288f50aa6135416b80f682fb000c0aa8005108a32dc7a44155800a055442288c90f7e05f400288451e921efc46488111e86000c2238adb12fe23d445485b300ba16f430a8195029e02941458d6d1822235c17c8f4c832b05bc17d90b30965055600281550317211446487bf02fb134445c4155800a000c7a18845102223cc1298f4909a6442c45441318f821f143e487ab0aa6157207ec44d0eca034407e412d89920aba000c05d00e20002094c5d91dce213c46988fb1186226c47f89a31d560f8413484c51a0503f62ec856714ed03ee1a780fa81b711cc70240bd8c4a12c42a584c51ba6127a033c8ff229604c447d406585c2306c07b40498a423fec3059314800701940248f7513f6019400188e9000a238c0248f2b11ca231c2db8843101e16bc2908ffb085e041410988e7098a019c05e80da80cf00144718f2b11ca239c26285211ff6231c1a785b70b5e019c06dc30b116d019e46a88e71e56033c8e382290962229c1c3888b06e22d9a024c065000623a40338f75025203f400288e3085e036c0244129800a3e2447140fd9eea239400288e3013623b442185af0a4210bc0c580fd04f2353427582e10992456a07ec7bb108622dc05788d511da222c17381270902116c325406780ca000c474800511c63e2403380fd1ee9045686f853481fb23b446385b3108616bc00288e30a4210bc07e8181116d03f62908ffb11da16bc1f991c1238e49cc00d81291e8e048c4458073a5721b72033c065118e000c47488e5069e3dd424d8747000a238c04d8521019e10bc033844917b5019e2908ffb0f76203c8e0822900e6229c02e8a2c80cb000c03381d700ca045407e87f9109a3cac424812d09264ab49378e431a6e3e14781914d0a923b9c098c4c51b8104b603380fd022a000c4268f2b109201943fc81d710720d6c1a78e43049a04b4224825d171904be12e817c825b075c1f98e9711a10456001800501fa21144268f8900ca019c07e8003109a04541fc87f9000a211404d87a3109e075c72180f101b605dc6598ee71432099413c882b104604c41738cd71e050456002884501361e8c42781d7107216cc23c8f89109202340bb901f1e06360434e82e10d023bcc63089dd0b2241d4705408d8b6606547f5406580ce075c0018065011a03f4426883d1e56212405389fb1071029e23983e918c219fc34086890d3a2ff4250900b06da0ef4415815d18864462046c0052595019603381d7011a029c04d80fd107a1e8c427847700ca03be773900e80cb03bc427883d01361e8c41c85b302ee01943c488490a923fe428d89a912c503f6158806681e71a8c2778a59023903be0c58e42814f00149658066811b000c03381d725a1019e0018005014e019c42287cd0ff221342908ffb011a3cac082884910961314077849324de173c7c2854905c2208c8a68dc10b260f9a077c5211ff6041479588491072033c05e8449210502f62908ffb2382471c0cb80ee811b14847fd884f01361e8c04683f9017a3b9c41992d51056403c3058e99271a11c400d8dd501e638aa05ec5211ff647048e387af1dfe468c89e874901e6131c0e1817325fa0a84424847105c20982046c84f107211e40468ee7022a20ca046cffb0ff2471c0cb848310560c741e2900b1aca28f2033c0a7000616bc07e80670fe61f2c79587ef011a124c956926f1f0a1fc42a484350fad023605380fd00ce02343f180030fe600143f687cb0fce) (q (ReplayFast.packedGroup 6 0x46cc5eb831d035e351c61e40bb817601fc2248ee7000201948fb88c1109a23a447c83e10b6e0d3c09588fd098a04b4277924b01e62ca2096c34f063a43bc1118287165104ae8fb88f9118213248d98eeb066a0b8c0ae88dc821f0d3c3cf8b290516212a06ec4c91dd60b8a05dc07f000201948fb803301ba024445e830f109102462248ee70b6e02ec27784bb2496024445b830b108502462db8ee7069e05ec0488b2907c2212c079c28b050e37ea05dc31d017640fc45b40bb869e02ec0bd40dd889202fc26491b31a1e3bac19a801b01d2443c198878a81770f2c1b3407f800201948fb80330d224f0c03f80bb119e234c41c88cb0b5e037436f88cc81bb02fc26491b31c820cdc49f40bb8066019434893c307aa47dc06e884d11d223e42d7834f01e6278477088dd0f8a15e405d40f3a3ee0d6c0798bd681bb01948fb80dd11ca077c42440f3a366010c68740dd80fe00cc000806501ba03cc08785a109d5043e03280330d224f0c1ea91f7021e43bc021834f17ad043e82684ef099649cc813404389ce010a079c8ed012223fa06ec0bf099227348d940d1866e45c203fc06523ee01fc4678839118e232c2d7819080ff00cc00080650d224f0c10d807f11d2178c1738c2a80ff16fc01980650d224f0c8fb80d111ca2124455940100fd034605580d3108502d62d7823080ff16bc702406580ca02d400288c911720f8403ad06d11510196002807500ca2b6c47a406580ea00cc05a8447000a232403f85b3000a16fc7a180651e9a235c89c8ca080ff232429188ef069e0d6c5ee407580020b7400280b51e8623cc471807500fd02d606880b5000a062a05ac033016a248c01980b5088e4bac311852310e607dc64e40d185ba000205ac00105ba00147a188e311e60f2c03fcee10f7d00ce019807f23ee128c52a889305660f1c1a780b52366145c18e83670ac902d652a8893078e043c312407f80020b7405a8033000201fc56d91f701fa47dc2518a551e7a154c26482af05aa4b3c159849f1b3a1e4203fc0b514aa00048fb84a3067225e46a891b309e2169406882e100fe2b6c79e40d19f2a034203fcee50df60acc03f862481a30a7c15081ef01263b1406640b580020b7405a818707aa113c4498a552786251c57f82fd221502d6019844f035a03440c3842f0eca07b43918a52806700149544003888e4c7460383b28003000c56d80dd0066000400180f31c8611142bb80f1030a314c907912f02363b9c88c802f07c6029405a8d290dd219e4791840a81e70374000800301e6457c0958cb7025904ae000800301e600cc06e809b0256071c968817d1dce4d22095c00301e600048af803301ba05f488c809b0256131c77391331dc606048979373227a45bc57a81cb0e2906061f0847d1fd2346c60e417d81820ce4037412b8a52071c1318d0f047103ce0008e4281bb000c56d80330002000c721918d1f2e037407984451f12098c0e392d1025605567c480f126de39bc19e804518ca072c2848b9481e703740198f8900023e5c8c68263038e4b44079812b9c1601740388909221503ce000803322be4dbc18e8339207e446206ec003000200cc72180dd01c3111407883b5087203ca06ec001000600cc721915f1f2e463407080dd02560ef41e98e0b02aa4464192905f20aa28f20aac44701da4be2095d15f02562144096ce0b01ce4462095d15f226643d47cb8d4f1f9a111c2389119025634ec2e1412b87c21be437d86730d021024732876e81bb03741de92d1038e098c29481f081bb457c89990f5097214a42238ee72232060406e40e1800600040c18e42810f4c4c35940178992320c7ce84ef002e4fea019c001000a4b32000c0330726000c56d803301c214847fd80871a22000c04d8475260e0004222835d0d460552070c0030066021c09587bd088a03c41ae86a3025a05540c2920f01c2046a0aac7af01e2111452c81e1008e006c5ca830909dd04b63de87af088a04b4918920f030a2962096c04700360cd4277412b800600cc0438a5509463cf40958893078e04b47738230825b110420d920c825729542518f3d0c3a02f4773855320f502f62208242810f00cc001808715b63e2401980870a4202f40018ee7019e026c095812d02aa05f441c80e7105505f67738155013614846ac817d101622843da832500ba02bc3748fa51a6219e41b6812308da0fea0bec5211dce05547738eab0301055604d852100e2356406788b3035e22f43d988c303b216dc2de861502aa280c17d89ff1a2250e20aac7b302de05840a58a2d024611f423488b4825b34449bd412b8566128c2269082810f00cc1c980bd1dce021c3fc884d107220cc4248197010e02f441980dd909e213406e8848810f021c56d800281cf0f8483640d9863a3122043c0d9017a000c0198ee7010e039c0c288cf11820f8447c834f1d5604ac14e835b025a159c2ec8afb05fa097c5c7412b919e23041f093a924f1039e46788c107c24c143e240879dce039c40a88cb117a1c7c38e808711f5039e07380d311a5039e073812a82630bec93e412b869e034c461938f116104161e3836681cf039c7738105030a0d6c1298eab069e04ac098812d05ae04a2098c8c311c23fa42de8d751a3a0c7431783bd05163f2c1d5412b84a6154c26a82fb04be2b62082c105025a176483d4105a2ee) (ReplayFast.packedGroup 6 0x14ac053808b0545029e16d82d3182e0542019c00500020024019401780020b6c00b408b8212263a033c6eb00cd005e03c800100860b64053924905a6029400480c90116030c05b8d2909de005c1ad8c8314263e7418e830d042e493451780d98f6606bc9ca81d91421022e045900909dd032616c92490012394c04580c909de105487780d1056a09343b68781069e04ba068c7ef0fce028c28740a78002010c1698079014a007416c80092636029c06180b71a5234cc277831d21de14a406883d3154614a410e847107a6029408580d901c203b4338840c81db302433e80ed11a6399447d40eda1ea44ec2e3854905c20b9c2c482a51aba44da070c1af1012093409740d98fc61fd43f787e7069e43d462440d1863a3e0c45e88c3116e22cc3d99159019f16c498040a7a63609c4004842c80ff1f7c3f180e70fcd010e00280431172232403c80a51a3901e66aa8000808700047298009000a00ce3f682b50efd000600082dd025a010c03c807f088a03c4019848d020e481c632403380fe01e40028043025a00cc96680a701a2146c019812d008601fc00292cd00f2029c0688e0b2266033c96840d181e21114263895101a213a2067c3c7025a00cc00292cd098e033c77391190dd2378433483250cda1534364853b1e05033e3d7827b0bb5029e222815480ff001401992cd00f23e2403c807f000a00cc73792cc80ff00cc096807922be01fc88c83e120da382c0538005259a131c77580cf006639aa067c4c7066a01148b7823d080230a402690b1003501fe0028043025a00cc96684c70002111c2e98e4125d2000c00c81cb07220afc104892e80f30014021812d00664b34070804315b601fc021803322be01e488c918f0b6e0d3c00292cd000244cc05380cf1c160c946248c6f06cd033e1a785b722323f342388e650d061adc4138f030bca03648be40a7825a060c021407f806604b403c9119231e457c1a78005259a4b4429484f11ff60c7408681051c1501e6021812d0066111c0c184b302d64be203ac55307c20d3c2db8c3d06ce19dc33883cf0cc21adc604867d06d20eec7728f0d0851010e00082dd0002002c03f80751f12010c019915f1c86463c03c80a704f64a5a053c03322be010c8c780ed00f344647ba80792265010e03f80751f1200cc03f915f1eea463c1a780cf003213347fd827b209a49c41ac804326be4bcc5338b29225e0a2c05340cf8066033c076ce43039e2342067c07f00663dd48c79133019e382c8af84792016023434e8f030cbe0c548d940cf8d22390a03ac0010016033c13d803301da072c14f81651eea4b441e5807501e63dd2021c043089103b6067807f1ff600cc29440e983ca06d2068c03d0239033e000800b00fe033c263812d006603440be8f7501d2382c1ea812b01da440c88c40ed81aa03b408e40e9898e3bac9b78335003603a4887811c82fb1124068c03300fe033c2638e4101a24dba079d15f01e611c42398ea5225d03ce96883cb20e21b9c2d7910081a3131c06840cf8002002c019807f025a03cc2948449019e05f4636936e82fb2bbc4df810d07a905ee1a78b42821b0cd419e810c81e702fc29480f3238e006c89e80e91965057620b833724e504b60198e4281ef168c26580f6825701fc1d683d5006604ac9b78031278629b459689b9051607a43e6412b86864dba086c01b039e1e2a07bd13d2632006a079c33f26dd02fe2d18e41180d02ee23b8c591bd501fe00292cd00670004005803280a301446b740759dce3eea032cf8303fa2302028cc571bd500ce01980010152019456d8033000a2114954800100ca232447a805111e201fc45c83e100ea0f842d9800505ba185c3df88ef015e209c440840880ff096c002807f038a21cc0fa810d193901460028033119216cc42292a90002019438c825b0ae2075c05f84ff11de0d3c03f88b9034e0f8446b87cf06b622a4a08834120be31245c2867105aa11fc17c82fd192600ec4468cd3015e014470a407f888e32dc16a92eb0f7e3be44468fdd1766235a032c001006602a400288e31e86000403288a90dd21a7c94182dd0f7d0196002803311920004471806511ea3cac47785b7255221147a1825b05ba22743df88f1069e131403f88b91d1602bc1de8d850b1219dc2a48fe080ff001479588ef113a23c4262890f05aa223413486cf126a235a032c0050002232400288e308f216cc2df800511c60b743df81771b020b5407b4033806601fc03291f701762134079812d02562b6c480412b91f223f426288cf118216fc6d7856707c20d3c2db85af02ba13bc925812a82bb0d3c18e90ef02f6088a096d1b3063a233c81f88c0825705ec68140d3909609a444a40bb80fe04ac03291f701a6057403291f700fe04ac069812d23ee13bc25d8adb017504b603f812b063a01948fb80d315b604b20bccee723e104b681f88c281a7034c87a812d09de12ec7738179117a0c2c424412d863a04b20bdc287165504b609681799dce0bd20aecadb11a504b681f88bc81a720e406988ca825700cc03f806501e7111c285833f066e000c89e880281773b9c461884f1d560c2a03fc0bb119e02ec03f8ee702f2231a05dc07f089201948fb80bb07aa4f0c07988af118223a447c9103069e43bc5eb40f3a3ee03cc04888ab01ce22f2079c44927860f5477391f706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x12f4071832904b101ce034887b00e61cb443e87a7008621b41be922910ea0b54005879d019e21a2039c06910f60b5c03982dd033501ce09f82db103a00ec3fe804310da0b5c42c826906fa01a443d922910ea026c43884bd10fa16c407190bb13da096434d83df063a2102021c37d00d221ec91488751ad61f3c915809710d2009416d87fd063a010c16b881d10ca21640cd83e1013621c407084bd22621a92034c0690ae2023c0394069810601a418e88710b560df46c48f1910e901a62b8835f010621c41be8571011e1e9c03487fd01c631041de8d6b008621a4432832909ca1ab435386630d922fd42b986d710e9020e8d980bd010601ce3d382d700e5020e19c88650b5a020c0a340bda366007440e85af02e2152419a80dd20f61ff2047c87b011e21f400e89dd103a0f7c1f9930510c9023e041886d011e02d64ee83f307f2219443484790f26070437f831d0d3e349c6204083816a0df4914808310f502d609f8433012e0abc2d184c91a7e21c409f809710f616ac219887d011e35ac8718a4c812f0df41e987cf0379020e041809710e216ac303887d05aa1e742de88590c9a02d440e92ab19a6048c09381ff150e21aa05ac2d901071ff412984cf010621c42d580e3182607fc4c985408107025c05a82d3003a21f43fe808310b102d640e8f6f0eee14744328ce3015e0c747c14097a3ee03a2044c59d03e501e62d7854d0dea19a436e86f91926172422b92aa80e71e7443e8859027e0b6c40e8073011211c404b886d08f221a41fc8d3f00f1022604782db103a09a409f91110b9207fc37c86452556048c543807980a600ec3fe407390b20b6c40e85af10fa216c039847100f23814436407390b60b6c40e85af00e6219436e8c932556048c06b80e710d101ce40e85af1d4a048c039407988e2121c244886910fa190c3ce90b710ca46bc03c911a80a721e4101854d00a6216c061808910ca16b43068d62811321e42a68203011221c405a80bc81871534101808910e2014c42d831d0672030c432408981c60222061c54d0bf902f6101854d10da0f2c2b9854d0d921b1c32286bb181248bc6c793410b3a11c423b886905863e2c43540838106216c26491b31aa20c7443285ad017a21b41e58fe91bc2023c43540bd8106216c2648d5110ca46cc18e85ad0dd219e461e88691ad63a34435408380a6020c43c80b50992219419280770cd6167a05ac2b9043602d440e85af017a216c06187a7196e40ca05ec5710572086c2df8f1b067225e46a881ad017a21d48d98411249621a42a988790ace0a9c07d40c380a60f1c710874b10f102d62b885bf00124c6c0e3826310b60bdc3ce89312215020e02988791a1e21b41e4805310f215c41c583d5010600248fb80b481070ae42df87d127824124061892680a7014c041886c816b207405a887481871f44127857104360bdc3ce826303b62cea041c54d0406020c101836d06e221ac67b90e3018621942d68dc10b7a1bac2ce864d08e2424416140c387e6349423680c302461be432286bb1b560b0a041cd450d761b249be405380a61ff41e482530106002440e85af1ae9020e02980830f4e1ff4129805d079215c41c582631aea01c4484405380a60b6440e408381060f242d790410ff903ce16c87fc81e315242ad80ed82e221e2074c2d91edd014e2b8805281c706ac0d2881d00121f42070c1ab19bd030e238848721c6170a029c87b0b5e1b6c35c86690d921b6435085bd0c9a030c43884bf1c4e1924270854f0982216c18e832d03420b743d380e30a9215342a8887d01c235d41e7805281c715cc635853281c3095c12585af0b7a19342a4854d10fa014e38682d50b9a21641708053233d030e43d85af0cd21b24061885b078e08ec43a91f71dba1f42061c87b0b5e1b6435480e1098e21d43cf80c281c313bc6a882dd063a21943d380af1f0503268d9833501b9030e0058868812f216404780c30df2025c87988791ad6438a061c2690c8a1aec9558771024607fc54388790a6e029e16e87fc812f0b5c42c911721e6172487184711c75023e2a4854d0aa621e440f8874811706ac13482031b421a943578c930c5e089415e408385b62072021ccb7008501e6004903280870b6c8194033806600244218d57014a090c47180430d5e18ec03c800b101d01e60d58001051a099c436404387e200cc0048843082e0c7412188e30016399c40740338fd600cc15a877a8067482442182ab000221b200bc6270fa500162d791628003001400b800104e2431c0198f89098e4dc48968d55018600dc053808b003500ce00b800104e2001486380330bea072c0478290800b005c210800104e200241428293000a0b646aa804301f20b6c33d86031abe17d490480f1016e13340c982d3233a04f4277801d012e09740af8c7318da255c4ea80e3209e17fc302838b0bda190415b80e903d20dec5038aaf010633d2021c001133a000400b80051aaa002416d81011aaa09c400483f11c66032c63380f6800b005c0008009000a00cc16d867b0bea064c6aa82d91022097463980fe802f005c0218f89002e00040648079011709c411e40798002022c03c80c904e2023c37880c281930004138801700f232d404581cb098e37549a180a7018700249b740a785b62a22045c00105b20014000800900f21fb4408826304e2) (ReplayFast.packedGroup 6 0x147c1bc858b073e0e740348047090600e422480a5158103ce7c982d3058e11841b682d70b5209e4162847109163d0c36d86e90d721a7c07987c3203e239a079c02319fe3d942a485cd219503762238068816f0b4c074406f85aa01bc1be80b708c236cc10940b785a60b1a037c2d705920b2c2358cbd08da0fcc1ff80b7074e0ea41e98161063a273c1a38011006201bc2a4816b092e11244fc8119146e037205bc2d505ae0b2c65e846d07fe0d541f98c9900d606f4008803507a601bc224819e80df11b42d189651cad014e9988ece808703e40008751103a007443e806f10e20b643fe82d313ce0bdc42c804310f2014c101887b016e36d47c48022816f0854494404385a60b6c05b800110b21e9c00e82f713ce1f4400a82751a1e0a449e080c71906010c435813d024e2ad40ed8ab0816f000416c82d310b200744f391b3016e0cfc19e803710ca03cc14840b781fa0a4405b8211277503f626485a704ee288a079c00105b21ff400e887d0b4a09942d385ad00ee335c36e85dd10f23024649877103fe15042a489ff1b4e1724871802308e2343c28d85051e4e21ec9e18c0480df000440e80f901e6000407185ab003a1f443a882db0f4e03f443280c705a6279c1268f01185e05dc18e806f10d903f600080e31b4503e607c806881ef010c4354069823a01a2078c0011c49034e2d58c1c819f0d3c3da40c98fce028c39b878f069e406205dc37117a90246262855b040609bc07b4085a54a126a03cc453071101ce28889b3277a1bcc4df84a901090036004806900f2003427891f709d612ec96e8d0f05ba18040048073001643bc18e821b004602ec083831d021a0d3c2db83e11892101c1b384710cee0ef433086b7096a0da43cf8111012229a205dcc2b118221344678269044501ce8fb84f1001643bc0394079801a13c48fb800b21de4b7422480738016002405d8bdc80570004a0a400d801a01cc34884bb23ee002401585490016008c05d81070b6e05e427a402b85aa0034264807900e61a448fb802309760b7430080090b9611c4005802b00023b9c7bb8e25020e0f842a580d3192d00ae00684cb23ee0d5c16a84c9099a086403986910012008c27384bb03ae086c26d800b01762f1c5958b6d005606340d886190c3e05e427a84f90b723a0c0dd40bb81ae008a03cc2d500e61a4400482dd23ee008c00684c9097618042ec800b025243d403a85c50df61aa406b84f480eb00044f3406585ce01e2006c4ef00ea35442f2805923ee002c877831d05ba180400680651faa1122032c16f00760b54005800900463b9c0008e251eee041c01283e11c2a0324359810e801b13bc00691f700ea0e8c6a882dd0c02002405d8cc1019e12e4573806502d2046a067c00b063a112425a8471004600047bb8107004a428205dc4ef1aa20b7400480bb221e4a3205dc4ef23ee01d41d18d5100160b7405d84b50fb212e2064c673080e22fc43286d5110502ee87780090892048405d4075a3ee003411a8001180213bc0fa85f723ee003411a8001019e13bc16a800b063a354416e86010012075c1c584db00ea03f4064818301e212d207ecc0101fa33a417b40fd8b9e159c07e4075a3ee13bc6a8807481fb279c2ec8b251706289414d8b4880eb1244005831d001201d2078c3bd01e1012e262804a81e30c0c7bb810702f6430206bc34f020d033e0008d5109de002c22491f721de0b7430083dd001238941818107218a0d3c1e58bd681771d94078896880cb0c7477380a500c90246369884a808b3ba4426400da3ee00340228d411aa20b7430080090176002c0008e250606024408340bb801a01146a084ef19d6354416e860123ee00240058233074e02ec0b084a902d6124408f80fc8177002c05d804509de0c746a882dd0c0247dc00485d1000201d671283031eee432c03a8106817701142778ceb063a354416e860123ee00240b2816902be05b40008023017612d41de800b1eee472c08340bb8012033c224845101ae215c05d8116819f002406740bb814a38947bb90cb218a43041e580ba808b003416e860123ee15a411685fa801b07bc2778ceb1aa20b7430091f700120e74005822d001a2d1c0b88ceb02be05a40b684b5008905c667586310b9e32b40b580458892033a006c2dd0c0247dc2b4822d05aa0b7430091f70012003448f9178801b13bc19a8eeb001a0bdc0b49152801b002c27783a11aa23bac16e838b043605c402280fd0bb2279c07c8b25144a00344d34171801613bc2d49035053e10047ae8a7f0bb2279c01d8a6315860514512415586e21bd2011c0010606008c00487ee82a30fa485a41478b6a0bb48fa40238002008a097c001153504b68d984ed0acd04ae2b38c01168d0476004808e821b00047bb410b8f4e02bc432410988f21b943c94107800220e41548868820b0044910405580aa3372080c453093503460f180d081ff489407f922321e21fe207fc7ed24462042016c5ad005903ee00082f681ef0bb41f340f19ce2299a074c0011edd038681b82d081bb1ca4393873103821c92067c11f00d1030e29080bd98da13ba05ac521012f000400e8f6e811f000488d40838fe21fbc9cd8cfe80e70024034c0012065010e021886d00d221ec396887d06fa48a443a89df10ca01cc43880f1016901ce03987fd00d221ec1be922910ea)) (q (ReplayFast.packedGroup 6 0x388c42a400d816e0444006802b007a00c441d84890af6364c6cb4031807a146c290803700623a5a01bc02b022200dc243806f096500de01e851b0a42020c01b81af0b5a03a405b803d0a36008c169834f041900de01e800d009e02dc015851b004600dc1ad808d05b20b4c03880990176023c45f80e7119902ee40d914b00ba0854508408f898a054c2ad808f09ea4e5450086b2813322b444f88b122d221fa046c0fd0079020e015803d0a36008c2908083069e4eac0468e13056a1db2046c2b11071020e01e85210106023416c9132811b02dc01e8083001a22c429087f50056013c28d8023006e0d6c038881b00ba28340dc80f2810702dc006802b009e00f428d8023006e0d6c2908083115a1fc40468071102e017450681b901a10236015800d016e0b6442583c3088e3ce2041c03d0a36008c0a984c50ab613d435b86fd0d661aec0158031243900de0a987ab0f861f243da88270d6619cc35d905f1f7a1ecc1b683ef011900c601e851b00461484027802b016e168c2d383f913a602ec2778c6d0062033c3e187c90f1e02642ad857d010626d2018c02b07f200f428d80230b4e04444e980bb0b460ffc1f9800d1f3a13bc01a80b70a4231b406c8c83006e013c0878167096a1604090831d07be04e401840d98b4600ac1ff83f3001a3e742778035006e320c2d38111007a0fe44e9851b0a4202dc16a803b021e059c25a85e9135902ee015800d007a148428d83f3190600040e8403d8056356401e848b08cd00f6796803c809f026c01580b7001a4e1201ec00d016e0e0a015c03d0056146c00680b7004602ec2df809b01b21f0c3d587b30f6e013c1928fbd20e61af206cc02b017600f4006851b004602dc29080d90002038446d9053117d038607088b50fc60edc43240e1864a045c08a80e110d504562ad84c506e2045208bc55b098a2ea43f481159f7a425408a86c1028a3e8a08ac3712322367c7de40d9817600ac28d80230a42003405b87df115a0364142804301c3156c84b91fb1e65036601e800d0056227c2d688a307c6146c01180bb016e22b42ad84c50a421f7c2d8882b0002216c0dc82671a0902ee01585210176030e3fa800103a502ee05a802a811f16c42ad811481072d3c0ee8b2a807b00f408880dd0965013e3e187b706e21eaa015c02b00d100c66e280d8805f430486183711ddd00ae2758031088e00348ba84f1099600c4223800d02223a1401a802b013634ac0ac402b8062131c0068023006a132c2238e85088a492c05b8319099a00bc088811702c600ac0e7810f0f861edc3d580cf017500c601e8111096500be01e800d0222013c01784eb09e216940188cef009b111c259402f8a420134061802f0b4a0a4407e404f8106148402740838bee13c201ec4910136020c04780e10a423fec05b800d0152084c004811102ce05b40b582df05a2169401e84e881c3020c2908ffb016e02a410980092382471c0b3816d01c20b7a01ec03d023601a2047c083095202dc24885211f12404a041c11908e20444047825d0106162c0b584a925f1020e074801d000240c400680b70a36020c021415b9096156c427400d82220f4c656809b02220f4c05b815b001a01ac0de8013153a0e220b8c10b10390036006811882b704441e980b7153a1d8a00bc001002d020e15680830fe90456262811509e9054e2d885b711a504a626584ee823f038c42740f3800221f2071c0012191034600088788193000486140b78222132405b83d31f9a0324068800904b64034290860b24820cd48d3816d0136059c0de82df0a7a0382068c0c9016e0f4c656825d016e1324518822d12d5032605b83d30b1203241d3837d0a7a0db426484ef066a0cf418e8d512592290404d8fcd1fa631b40b6816701c2054c1a5800113b1032605b84c909de35441e98a4101360e842f281bc816f047c064801101e637dc07184c906b6453c27781cf006200d419f80b71482026c0948183089a0342094c0e301e637dc264835b0192453c00881cf004613bc01880b71482026c04c8035006e043c0b384b4816f032426484ef006a00dc01880f31bee008c008914f039e13ac08f80e306b615ec10091e7016e048482e809a8243026408782cb042102de26484ef09d608040648037229e047c256815f1976026c05b815b240a0a4416f410f92a64eac4ac40c98192343c290804c82070ab402140c99a1e03cc08781030952290404d84ab0a4237dc07184c906b613bc011811f1d02122c5dd8dbd069601fc42880c8823f343c08ec52102330b6407440998f1e033c04c41039a1e040c2bd81110969040e68780f309921624081810f09922e1c7ce8ea509de046472d809f262d046626484ef23ce066498b410f821e04460c18068821f343c25c84b309161324081c20109dd03ce0798d0f01fb148407440f380120b6412e40e380de132427784eb15464abc100406f888a01a2003c2d5000e39ec05b914f0c1616942668213020604ec7c3816d05a1001e03780e3000e02da071c139150d001e037800701c604e47e387fe81c705b409c846a808f038c43840398c464bc2003c06f05a60de41638463000e00440b680e0800f01bc16982c708c60b5c1bc82d501e60584245816d02d6125400382d101c20a0401c804706764a340188073822e01a2023c4950b4a147c1aa80728073) (q (ReplayFast.packedGroup 6 0x1314296801d005e3b9c02b881d0ff2449c0144057805e077c7958023003a3b9c02b40a9803a4b12043c00b1e56009404b80a9021e008c00e8f43098a021c00f803b020e4b14067881d10da1c341348ee118321b745ec8f5f079a0efc1f583ed19260cb40d082050205033e0878f2b004600747a1825b098a09bc63182a910662f647068069063a0f7c20b841d022607d2043c097003a3cac01181b70422043c7a180cf0016009404340d784d2099c42c4087803a12f40d280d7097a021c27d41a5907219a41a781a4819f08640f680971e56008c108810f097a00747a18217103a208c3fc85b904de075463383df019d08667958c0123be135c0ea4217812e08440878f2b00461cec0ef4215a5021fe2108cf2b0a423fec0ea420d831a1f32104c49301f9057e0af880e81570034046401f803e007405580c8803f007c10481ec803f003400f810e841312442f34201905606ac40240cf8cde1ad435c8647019d07f6346806883ef06343f141f39bda041a0afc6e90d3e380c805815e80a7006402941f18dce03520f6c00103da21e20f7c6f90b8d07b60c682a90fe20024425402b864e00aa0e1c84f038603c20f5c3f301f905d60ba809a83d3309407e41e79ace03f20f2c3a7100e0e920f1c359198648a209bc20b0ddd003e007813683c30db40eec46701f905b675280fc81cf05b43f9402984de00a2046c2dd00d2061416b8cb7011a043c0ef81ab0002279c142811f021a039c2598471065242dc2ca825881cf0a14034844501ce077408341df80023fca0eec10f021a0ca41f088371fd203249bc80fc81cf0a14034810f01ce03c2046c28500d232dc086810f011a427407e40e78002279c142811f088e1114086810701da039c19480c909863fa415480f6825f2114004812e83b716bc36e41d99d5a03f2087c12f0012043a0ebc0090185074e209899883a3023407e41cf91e643a46f741cd8032000a0e5c4fd235507263488068826f122c09b9440838b4b0c03441c38a9a212a0ccc665033107062f68198832715242a9819282bb111c0ae40fd81fa00240c687e8837f0cbc12c41bb9136225c2a6889483730a5c213419b9f6e066a0c8c19101a906d616c81ac80af131402b40ab87a602aa0d8c01d01e106be25e84c511e103de07b8878834b1acc27d40a3911a06ac4114091803a00243fa81a511e900fe074800d0046002400e87f50fa20ba401f809b023a1f2c0d787e905a60bdc3eb80910fe213241b287e101463a041eb8a1e835f00243c7801d0fea1fac4eb812185a61f5a01fc2d9001200fc2a4801d018604840068001031a1f443f5810905d23ccc38086ff0cae1a7c17f82490b160ef425341ad815203a20d3c4490d22113a0bac2dd005d04a60b382d0807f09742c2402f805e3cac01f80b5866e04a201fd243093205a4447402f805e00fc00680b522d900be017852104b900be01f81a7238e0e0c927803f001a0f5c2c18563034e008c00e8001005d00fe0ba8e910672069c4bb803f10c2332c1d44175867200340ba83a5075206b420e8e8f18e506b62d18dbb0af602820bac01d0672069c006817b05be3a3c1f98860805f0354083802f02ea03f20d3cd11012d067e00e810c833b30ec82782828337066c6cc4103820632120cdc1030bad066608185f2832f040c2fc415d817e057420c41958a9a154c4258193a4b6008a0c8c3cb1051063615682b103ae010a02bc26900ad062e3e287c30a9a1f2204fc09f149d061e1e491b3063a1b8c14c8de082ff133c0bf41838b5a16f20c0c82b0f4601743fc417d996e01a20bdcfa1006d05d62398bff07d216dc1a7879a82e716ac2de410382e60aa4385800902061c1a0b9c0010e1d05b600480f082d7007406a415f8f5605dc453415986123912087c10f108900fe01f932482131e3c0bb87ea81db438c32188d2802b005490c40ab89224d14656408388f2020c702808307160f2408485590aae12742b880ab07b603b40b9817502da24e40b3816b05da246c5e2891281db12740558083071615c41ed83c902c22482055c08307160f2424e84790ae22522041c0830b5611e471b4083815603b41e580830bc60bb4000886e8157057c05580ed004605641be881f13ba15242d383f313960ef4084415988f205ec34d815882f71a2485d91d711ad03b60af847902f20bb400083cb0106042425085490d361a248eb80ed10d505e61e585e282cb0f2c7c6415f8ae212749e185e305da000442d41598796128200ac01525d632e209cc47720c104b6176904a8243007404d40ab879602aa08dc0010f4d040e1588102806f00dc1c141199ffe04b2059c3f10165045e0008b06822b00044f4411180023e62087c0011de103f600090c081e707fc5fc408985ce0222070c5dd0cd61aac71383270e6503766c88dec81b32fe40f3906681ab000486240d18b5e1ba2067d0a71bea466205dc0f1050a002408187f2816f02dc4108001017502de00487d5000202da05dc2a910a502de1568852811b392406e801d1dce02346f285490912173c71a815f15b620ec1de8de11c4902661c087b4811f13f422380d4811b12242e78165091211ac046808f19d20df46c5408f891241740ce408d82be0d42041c54d021101be662804f80022162023cc95109900f602387fc806f001c1c4403187d217ba015c3c50736) (ReplayFast.packedGroup 6 0xef47fe908080b306b433486530ff2313c1708001103a0ba42e7884e80ab01140d687a3000e3f341e9884f02de16f436e86150d0e052c0a48059014a45f41d3831d06da0b7c0bf8c4b08be20cc6f98838808b1e8c06a817700aa208c022815f0cd216f434d8615031a342402c81af01ce001c4278d6f01aa05fc7ec83a682ff03bc163415f8f4603540d687f91fe220aa0a2c0ef02650116091805510461e8c06a8177035a1fe433486db0ca618b4022815f02da20cc09980fd01de0f7c2d382c7230a03c40a28c4f1a3e0b840ff82d082bf06b43fc80d502be19a437c8007109e11dc0a7cecd017904965ec8022808b06b43d180d502ee16f430a86db0cd6048c4158181029e05fc06a816d008a020c08e836d0249011606a8839215a3df4022417f81aa06b40c0882b0cd21b6c335869b02fd01164278007008905fe3d1812508ae407a092c3c5072d01563d180d502ee06b43fc8709057219a436c85bd0ca61be435086150c9a06340e5884f05ce2a0c6278f01000220e4128881d0b6a300c1378c5b1e66329c73b81ff224e087c103847b0a920154091812502fe02240a791e710563064087840508ee020c08e836d060a3e920e5c0d502ee001c0b080f11056313c129809d0576400a0e2c1d101aa001c07884711d8106de2f08ce4835b000c0d6800701e206be3d1866901aa05dc34d9180835b000c16a88230f46074409385bd0c9a069696c80bc82b7114c201413d88a60e1209dc453070d04de229813c81fb11a407e413388d603f2094c46d01f9047623780fc81df0df407e40e1891603f206ec49701f9033e24380fc815304ec07e409f826603f2041c3f901f9004e00981ca80c70c340e940138026073201ac18d056d00862d68020805305dc8f1400385aa213c0018f43104600a406a803505ce328423c81a48053069441180031e86213c03186dd192619a437c808905ce3d3407e802901e21f3c41580031e861b6c3558e27021d018e01480f1010615240ad802300c603a2041c03500063d0c42782d510460b9c4ff4035819e213a014c84f0ae200d40e180031e8600a201ac84f00063d0c36d80a9021e020c26780e11056027c16a837d24d2378441183bd24be31041d381e5103a00d42dd4083909e000c7a186690df2020a054c84f00063d0c07e80a91e9a0692014c66905aa00a2067c5b50179027e2b8884f0a92154c0e1881f0045020e01180a91dc9003e1b8847d01b9000e16a8823109e000c773800f001a03c433482e70df23b9401191f701d1000e001800f90460b743d181ad01aa213c07880830349000e427809f001620e42d9882305ce003c415800d01e20f1c06784c91c8201a40018a3b0a92278a067c75d00d1027e41180fd036e213a014c6f9019d003e427800f03da06b401480f100563b9c33486f920d602f2014c1ad109e035409480fd013e49c44bc802924e601a204fc833035a03c442780d5001e07b450086f926820692007c2dd0f46213c264800f001a047406a8dbb02fe03ba007c4c91dd60b743d1884f01e20b54411800f01aa04a404180fd10720df409b82af27be027c65e400f85ba0b5441184c91dd61e8c427800f035e03f20dbc2dd0f4606be1738bb3034b002c41c400fa4d2003a059c0d5016605fe238847708f203f46128838816702cc0b2c339236502ce07880d51e8602cc0058165107102ce07880d5079630fc01184cf016603f40bf83f3059e354a059c3cb187e008c7a189e11bc220e40c980b307e236cc4f081c5107105860af8f4303923b9a0afc0f12712035209ac1ed1046213c52480bc825f47dc0114067801a001c44d85af1f1245aca1a90f500cd026e003809a825302f416e87a305aa275c41140cf904604b405ec001103902a617386cc814316bc0c0890c812f0a14086408782464002039c44725d500de0048114805f1e8c00dc2a90235003e09b800f003500ae38b806880530ccc1ee8b8a803f05dc3cc4019831a1f5a003c001000e0b5c0144007831a0004014802f000e021c015801f003200743e68521025d00ae00e882a803f007400f808701aa0004014802f000e01cc01b81810055021e00080191e56021c290803e810f007c0008029005e001c0398037003a043c7c788550d5a19b406a82a903be26ec08d40739e56008a017c02f00020bcc014406ba4a607b2017c5cf0d2a059c000802900320074622933d13e20584017806b0a420eb405e8072805f00dc017806b81fa00dc00e80011e56007c01181ed021e3d0c0d79087026a043c01e81ab04ce203c367880a806f000416a802880330064000802880330b5400f80a1234e0b5c00e80190b4a00dc64c84eb1fca4cf424b80fd0ec611c40f68f43021e04d476d815e806f025c79580a90032169c3a981f8803302848d3801904263f94179812880333fec00f8f2b003a3f9424c80190046043c06a8087020d006600880a1234e0b5c0358019006e0e9a054c0a1234e12c2050c2d5015215fc05040a9803e479416b801d267a07b4054800701fa033c0878f43026a3b6c407879903f6202a09ac0d5107207ec3d140cf812e3fec0248213026902a600f83d6810f18840644029805222740f6405783be1fe2014c087003a02a40148f4300ae09a406787fd007a0902067c2a900af00740148f430152021c10a881c805302a40438f2b0046)))) (q (q (ReplayFast.packedGroup 6 0x1ac431c8e19051a008c0d58194812b01740a68ff480a74d2c034403f88e204ca01cc2d3002a1e8c773803508e200e4246900f01a900e600a8ee7006a11c44198033909e280437c814e802b052c01f810f000203ac0348c5324a607b400580151c02043c2d58c2f0c9200f42ca82a90345005601f80cb0886314c04a800107e24f0c6768053018e355c0199235002a0b3401c80cd014503ae18e8ced00d1032e1f88069088634e404a83bd029601a400580cb007e30bc08740cb807e043c07f80cb04020c9c9298bd903da008c28f92f4819700fc2218ced06660c7400a803f021e0fc491a8104812b052c0af80cb012a01a401f810f19da0c741ce925303da1ec4221803f19da00541f892352662083c50d40cb807e025407583d50016001c08785ab0002057c06483270196207442785b5034503ae01f810f0b56000470080eb103a213c2da817d034503ae01f800b241a0c74087808d019716ac06580c8812b002c04a814b007e01a42218ced002a0c741f8923518a6014c08780eb020b041481b9157024904160348ced063a00fc087925303da30bc5ec80ff1f3e008a075c095007e052c0348ced063a043c92981ed2662031c1f885ab01e2378408f8db303250336000903710ba09fc8ab812a8147043c92981ed0b5604d42de8669185e193437c803d014603ac3e4889b0636213a063c03f19da0c741f8810f24a607b49988db324b20492051c03d021e1fec0d580a305da213a04ac06919da025401f810f063a031c004800b05a614ac293925303da03342b540c7863a314c01f800b018d033601f81591bcd031e0878c2f021e16ac1008e551c3e1a840c08e6703bd0256034844317d100fe01f844300d100fe6ab803f012a01a422180c719da10ec074833723ee0d5a065ce1f003601740ef4095807e01a4221930f1c65024e04a8383135500fe01f82d7007e024c1f8902b19da0cdc96140938126058c0b482d3020a033419f91b31ae21d0a01fc00b007e00240348c5305bd00fe0af80cb007e4dc414787b08197032c0628e42807f00040498d2909d614a47c4803e8347213c10990b3006905963fe81a30fa10246146818d04ce1f4202ac01d0122206a026c28501e1012e025882b009a1e5c011404d809620ac07887f921761b242d586dd0d62094c02687db01a901360e886071bd207b2025c04b0b560ae43fc884f00aa0b9c2de86690c9a1be400081a5011220740e685b504de115406f404b8ff2058424885ab01e23ff483d40478ff20584078804b08e2011c773804c808f1fe40b08e011072059407881ed041a008c2db834f008e27142628fe68097012c01181e5041b1ddc10641e58ff20584025802303a23b9c108822106da36240f68adb0b7a20743268e7680971fe415c816101e20794773822503da449c025422583a2084477387f904420db44c98d40844330740e841e58ff200ac0b040bd80061fe442786db0d561b746498c09071602f40068221021e00d416b882303ca022426f41e5904607b48a690af07320b041b681e484472c540874221806a0b9c16b8822843f41b4419419190663b9c374869f0db219d436d866b0dba324c60485710716087c0f6906b109e07440e280d50322027c0ec813310720db46c28d0b0cb5027e091809f25b2208a10fcee70dba324c16b8823180607fc604821f109e064c799421f90663b9c374869f038a1b7464981d101aa0b5c41192d9024604cc1b683250dc500a63d1803508e200a210ec7a710da05c40e98f1c843303c406a81870191085e06a8473020d00660048018842b47dc32e8022837f165408785b5021a00f40df416782ce21a2059c0b3109d084e174881c82b7056c2d44157901e0f2c40c413988ee3c2c09c815706da1b5a103c87b040e21b2108c3e3033d081e0c3885a83fb40b40fe415190b605444504173916205cc799885a840b0f8420541f99a8207b20fac18d0fea002408f41e5824604ca0ead1f70079074e3fe805d10b5073642790a91039016602c86ea8397213c41c8021106506be194810e832f01543fc4195a3ee043a0bfc0f1078e20aa0b9c8af0a9a22c20b7c8e917fe233a0b3d01111a5057e629806882974824034414983d610620a1d01527a223b209ac0ef0252059c0ee403f831a00fa05ec82b001a0c9c0874055838604d2022c1eb03b900d60d687f9006a20ac0c0804501e2094c36e8ebd181207fc000881d00aa213c2e58549078e420202ac0f11e6615240ca404580aa06b4022800d021e00d40c0882b02de0c9c7988e1e80ab0114006810f035a1fe401a882b0f46001c42781730db619ac30a90bb0df206040a581230002207476683271f720db422b8132806b011401a80f1000e3f34006884f02de043c85d86530df2000440e82e91e660bfc2a48249195500d602281ad0ff200d4026c6690ca63ff484083bd096a05bc62782e10b9d00d60d687f904a615c402687a30e12213c2de86dd0cae302402a81c30aae15640c981ff1d7a050c02d8c4f032e0ba407c86410069015679980bc809b011402a804d03a21b7460480df0179016642780f10a92070c2a9805881bf213c0788f331ce615240e18059804603bc67e404d808a0154078805902de01a406f804d1065037e0d687f9008a0154078805902de01a4073884f04a6037c23e8839088a4d2425b40e7896a) (q (ReplayFast.packedGroup 6 0x141c5813f03da0aa4386806d03fe334c172807d05ba1ff412981a91d7a301483d808100c20ebc0e0407d97f2029a036c5af0db618b433486c924b2008c0369405021e0b7406c87fc80db16bc16e87fd007a264c8f34031a24a006601882d70032208a018c2db05ba207400580f11dce1b746498c0303fe19a437c82b90ff2449c036803103ea064c0964031800a011c018406d80160354036811f02c20012036c0f11dce16fc0a380df032220aa005c00700fa3b9c036800b109e035433486dd0df2324c01682d710462a0c41c8001103a051c766809f00fd00b64278ee7006a11c40a7400b8002002c03e8ee7005a16f431d808b055205c4662400b80fa3b9c01686dd19263afc35593130df2002c0508007023e015c044809a811700b415c800713ce002c03e8ee7023e03a41548095007900b6005806d00fa001c0758049023e0434088802d020d002e16e800b013901b603e810d014201f4773800700da213c045882305ce02ac41583d3000e213c41182e7001a088c2388d23006902ae003884f001a02f423882228117001c00180490c3502260d5808b09c602240f6406d80fa001c08f806d014201f477382e70156076c3748c930cf24aac0918093081646441ef8597216603f2036c00d011a028403e8ee70dd20aa433c80010236216403682d5009221a204dc09b021d028603e80e9013a0c741948fff021d027603e810c801701f477386d90cea02746c2800b020d027603e8ee7035a024e057801a80ff11c4063407d80120a14003818d00861f8c3fa85b505d216b416c87cb00fa1f7c0c1864d13fe152416d811501261f5c024807e812716b473b923303da07fc2a191e706da3e9c087407d85b600240c682d90f96001c3fa87e30b5a0a1402182e90b6a045465085bd08e21934090826f25ae46643048123028a07b2036c0af0409017e000887a8053024c0664005800a049408283c90052005424e801d000e0f5402f883900da07ac03e836d1986027434d927f1d8205dc23887a302da3a3c18e86e31282108c0b18912813b0f2400a849d0cb219a435f894712820c741b0844f03ce044c481407d8052001400e8125020a005402f883900da07ac06e81dc80db0f2406d929d08e60fa4814858d03da3b041b6869d1b121a0462f802280bf001409281050b5e4a6400281050b5e049417e90ac80a746cc0f64029803a001477386e90d3e0494014882b1066087c829832507be07140f086e2805300a400e8ee7000a12742df8125000e4f0c02981ed0192043436e8c930db219d436d866b20a60c948568e051f064514371839b187a371403e847101620db41b7848507be1a4c08e85ed0246498c02f4053803a032400e8ee7000a04940c38005093a001c9e183d5003a3b9c092834128222f2c371878d0a450016003801d01e20014029816b03da01b4087801d1e8604140e88371003a1b746f886870a921bb42e5847103e501b600e80c905ba07440f6837100da008c09e809d098e1b6c33584ef063a0f1c846409d800e00742d7817f07b22512036c1d106e20074014854b1c321ae475f86db0f461644036407184aa491a002c053003a035400e8057013a07b40e880290406007475f80050d720b840388c15019102760e88029057200740f687f91056449c1b88d5b024e1e8c03481d1003a061465b8ee70422307c23880e680e315242e6405382d601c404e80290063043c0e8801d00ae181c011804b04d2014c0d58031020d012e003801d0095027600e80711e86043c0b581d1000200a416e81ad04d2181c0058023004a3a9c083407182d613240e88069000200a415c934b236603d400e91c3187606740ad4029803a02740e880d5024a04d407f82d700e21b6c31686e90c2600a408281df003601740954071826a0b5c07f8070813b027400e814b01421e8a0a5c09d0036028616b8134813b000404e4029800e00740788029105501c6003801d0b5e01c204ec01d01fe04fc09a8049000e052c3fc882b10720fa404e807182fe01c4003801d07b2028204ec01d000e03c4129813f006a1b6c04e84710bba07fc60e8c1f06da07b42fd8547021e008c5ec838d1809052e07f80070b5e0aa442d87fd03a621ec12980d1013a304433681ff007a34541b683710bf607b209ac01d01e504ae1298ff71e39049600381b0820b007406440ff803a0b54079c82301d7000489240cd870604a2065c5ab13fe165c7e740c7810603f2024c2d7009102a60008172814720cc026c00903ed012601c8001009a0124154800d021e0a1400a8171007a265a048c59d04b1014602e87ba8093000401c82850b5e005404880491a7a0872024c01500720a14000804d012205c43d3886d02ee001c43e80e90146219402483fd00a203dc054852d02f604a2051c8650b5e00f437486d90cf218e479240959a223e240f68db5004502461548038809b024402680388123000401c81df012a00e4142811f002a00e414285af0db218e415481710122028c4d0810e8123059404840a38b5e1b6c2ee8214812b00e414285af002a014c05181710ffa1e9c436809502ee094c132927b0db64994091862d050e0b8407982d0814700e40ef803904ce006c04ac015033e014c04a82112609025614280d501d200540cf80af0b5e020c10481d903ba048c1b68095019207a40f686dd0db2) (ReplayFast.packedGroup 6 0x6ac02085ab19421b6c06986eb05f20bac316830707621f1c608822b0a620ddc02d8198803f002c00a8011002e041c08f80010572279c00f80491766006a00fc00100220ae417b89e70016005400b8107023e03b4034810f003e111c026847102da058c590404d8016000400889e7002e047c00a80ed03de42ec087401f8016005408385ab1f62035200bc00b002a00040768069031a002416981170fea1f5c00b801f03d63c1408492670fd500e6008811e804b004440d810f03560154427401f801600543f38bb30f1d0046087801f0072004400580150046007400385ab000202ec083802505ba06b4134834f031a000425e85ab1caa2f6415486db1ebe30643548321065a1c342ee81a107da066c27d4011802204d201cc0110062007c011810f003a1cec02b401f803e0b7400e80110016043c00a8f29006207b476d8056803f0044005801500d200e479481ed01ea007406a80110062043c2d5804d07963b6c00f865a809b043c2d5801d000e1b6c35581ce8073043c00e8069009a16ac0d6800102220aa401c404d81ea002a025c897016e09cc78a4031800a001c00e80311045004603482d5002100e6003887b0eb21e9a008c10f0016012c0088447081e0014003803906da0f741d24039801607ac2d5801d07be005410b8c1c8023002c02581eb07ee168c0038005021e16ac00a804d01ea4bac008820f0dba21742a286870a920db40b7907b00710136005810f03da01349ba841e809b002c025800505ae031403183f503d601e4072404b800a002c087804b0832188c20b923501720c7403590371c99012e0058447000e007416b810f0b5619a434d86c901aa03c41e584a7180a007a024c3e9109e208c3d1881d08fa02b2023c1eb002a02140224043801600547c680991c3d00fe00580151202233c7c688e88067002c00a8033107100f60058015116222847c688a68073055c6f0403791d2225c2f8805e8067213c06a881d0be2208a016c01503d603bc04280ef008900a60f6800b002a04ec0a1810117ca253c3758371116100860f580288033008c2ec8da68017002c05d8019005a16bc019803900420b542de82a90c76024c0374021807200dc0198019005a16bc142803f0a5a0004154801b023e015c08586d904a6304431c8c1310b601bc0ff80f70092064c0108106807300dc01680390b5e0a1433486c900020aa408f80e900ae085401e4039805a006400d802d0b5e00dc16a86e90cf219a437c85bd0c9a00fc0198285015e038c154800101d2279c42c8cd31dca07fc011819323ee013201bc03f0a5a0004002802d055203dc00c810b213600ce04b802d8146006401b802d003a00242d6803f006616f4326818d00861fd43eb925f21c20184601403385a600b62d68019001606b401a8471006600b40028031104600e441c83e10096280400c85ad035a002c0028031104600e441c83e10ff200d423886530cfe313c00081b902e100b650086f9005900ce2d68019006a11c401985ad003206b400580050062208c01c8d1d107100fe00c800b007e00740028ee7008e20cc0d68031104600e441c8d1d007e006400e80470f4620cc77381ad001600140188823007220e41f087f9006a11c4334867f0ca600040b8804b0372313a025c01d02ee03540a090e503a1011e01f801d021a00fc00c801d1dce011c1f083e303a2012c00d81070222021c0ec404b8032024a023c0190126461201fc04b0032002c023803f009e00de01b87a2809f002c00c804b008e00fc0f685ad009e15340eb81c2809f013c0eb884e809f19a437c8f33009e16f432686690df20b9c37a89ff0b920db42cc8471234a048c0938132807f16b40f685bd0c9a19a437c803f01c615342d686690df201d405782850b5a1ba433c89ff1dca165c011840b063a03a4276804d8196043a01fc1ed0f921ea40c582e72556019437a85c902460db401f404780320134004802f009616b40f6800b0cd21be402380a9009a0024025806d003216b400582d50cd21be402480771e6601f401a8839039611c42d9805880fb0b5402480af1a3a0004434407791a61344427406d801207b42a6811e809b07b4026854d01850136005804b0b5a0b5433486c9038e15d2023c04700970134086404783da16b40fa854d008e012c33486f91e66013a025c1f50b5a07b416a80490cd21be40258d7b000203b2025c2d3003216b433486f9005a0b5400c81830c2a077c098801a808f07d42d6818300ee193435c81ed0cd21be42a682e7031a35ec80e81550b9216642d9836d08e24694091811d01061f9c00481068033000400c4031803a012c023810e80330b5c00c828500620432030c1ff0eb6008a018c00b00320a14078801901ae00c403089e705ba16bc154887d0ffa094c1588cd70fa207b436c86690dba1b6c07c92650c721be4343862d221a008c036838b01ee075409c8cdb00dd01b6018800b00320a1406b806113ce0b74154887d0b5e1ff466b86dd19264694091877103fe1b6c33581ed10b601b4076807d037e06dc2fd407d90b6020c07e8129019e0db44368207035e1afa036c5af030627fc326854919a607fc8f3810f065e406a030c019001637e400c85af00621b6c31686dd0d62018416e82a90ffa080c5fc821b138a00f4097816480c300642d786db0c5a1b7464986690d92))) (q (ReplayFast.packedGroup 6 0xf475f866b072a0db4022847103e1004600285bf0002000c0058015202a0404597828b14dd003e004800b016a00142df801503ce4dbc73491b3023243d46d78028800f0024005801500210016003800502d623b2002c009001607d40158004800f000416e849d0012002c00a8007001e004693880bf034e4912007c0051161001e1c5800500210006000801d00910006004801b001a000400383c70175001e00b80c88003005c064800700b60002003c00f005d000602b80090036003400082530175000600380170012006c006800b000207ac0078e95004a02ec0048e1f21020c742a680528037005c002811f0002005c007800b03d63a5400a801b107220ac06a8181078a41d41eb890c803716bc00b800b002a041c064907501a9001e00b8006801f002c00b8005001205d416b800f00724f0c00d85af003e008c0168075004d00b6002800b002a240401b88ce804f001400490d51162061c476401f8012003c687851d01d1006e002800b002a01d441c80f101aa05e4427400f802e0b5c005800902ea00140cb800f024605f42d780052786006c2d781ed007e34340c7914a803700144008897037641ea007c001002e002c0f581fd0251001e002811e8003005c002801b0012002c00a80010046054c003800f0b5e076c36d86870bba007c46789011ea611f4375836d0a9235046d7401f8046001432e8c05078e22c2007c00b002a20e442780f108fa31c2003c00b002a041c00382d7002e006c000800f0192002c00a8005001200340a181010046007c81281ec803f00240068023001600541ad8e81069e250c516907500a1003e0028009001a213c47687c90b5e07ea000c0170036001400380090016005400088391056213c00f80f104a6003c0f682d702fe06047408d75004b097c484401f8016005441c884f08fa0024006851b02ea04044a680348003005c00d800b002a041c2d786db0bba0014004800b002a000423e8143116200349b4890080030fa42d786db0bba076c3438c090db2001460e836d0002419c75c8901116248a4020400186da002400580150a9235040f68ded0a5e00040a8401b800a0024005801510161fe4402881b07d216bc23e85b30dd6307460f854906da07e200bc00b03920022003c057003e0024005801501e6005c003800d11a6213c0a1817507d216bc79b87c8802f007c08f80050062005c1b68ebf0bba00940784017806203cc0058015020e034434783e917fe1174093801700350096004800b20ae310a00fc009001600542df801f110e208c2d983e908fa16bc3758c1d0a920db46a080670375007e0058015020e0b9c004800b0b662ecc98585af0f4605d400b80f1079643f200bc00b00d232dc06a4011802e047a004c00b002a007c00880090286009c08785ab000203b436c81670d024a22004c01f005a043c00482d505ae0b4c0648327185e009406a810f064e00b42d583c5008500260048047009e03a2023c2db01d20026004802d021e011c026805500461e5c0644055804e0044005801509fe48a428f89e705ee330c5d74047803e00b4008810f0b56002c9e186e9007a19b4193839506da011a026c02d021e07b492983270191007e00f82d505ae015400080590099016e02e805680b3043c0168f8f064e395435082a91cce1ff202ac2d3003f004400f804985b6005a00fc00b000205f4026802d0022043c2d5800b002a01a4046811f020e006c00f80f3088e4cfc0f581b2805b0154008811f0016012408785ab002a03540168f7d020d00b6016804900b203540bb801a80b30124016800b0022043c2d5801501aa1e8c427883902ee3df202ac02d009f004400b40498022012416a80fb005a012416a800b002a01541aa804f003e009c008800900ea14ac5d7401f803e03ca02ac00b0c46264416c808e809f002c1e98069088e2a8a024c02d0022005c0878057001601a42238623005a004400a80730002047c08380ed009a012426b8355003e03cc107854506da03bc1f4847d01a501260d5800b0b56013c0f6800b002a041c22381eb08fa01ec07883d31f9211840de402d805a00e60be800a805b004416b803900aa00b416d80270022002c00a884f1072208c06a9127150611e437c86fb0c8a1a044b78770805b004401c805500160124016405585b2000a024c00b002a00440a181010072012416b8075004e50b40f180fb1759012600582db016500e616b808d00720b74142801100160054000810700ae03544f3804880730a1401c4049821e16cc00585ab195247d437c81eb0c6d010660f81ec806716cc2e3847108fa05b2013c02705ae004408785ab00160004034804105b632dc01940418016009c16b80110002279c00a810f050a023408f810701aa32a485d86f8804f002c0008011002e043c1a6801f01e60b5402b804d009207ac0d5811f002a041c03485ab009e035423c8027200a12fc0f6802d048a0322013c10f0b56004400b811f00160d3400f80f305aa015c33486f9002a041c0348001009a06ac02481eb009e03546548793048e0ee42de8615003601042ce826d04d60a2412c8f1d0602009c02d8102809f16ac36c8639088e327420b80a5063a0244146404d8022002c00a80ed021e16ac0d14049801600540088017020e047c23e83e9069a007c07982d500ae0004076810f0036) (q (ReplayFast.packedGroup 3 0x24003800b0056001c0048001000a16fc00185af05aa003433486c9001e225c43f81bb1c0d003e00285bf0002001c00185af0dba324c33486f90d920024006800b002a0b9c9558019024647dc01988a1119e01c43f3400780020b640348001001206d400285bf000e002c00a83d52786003c0088149202a04045f34011800e00142df8001000616bc16a80090016030405c8011066e006c10c802080374f0c1ea80050b7e000400185af05aa002c00a9015020204dc566803b024e012a008c00b018a002405c8188801f001c004800b016a003c20a904d24e5003e9e183d5001e0c740088001000a16fc00185af0016) (ReplayFast.packedGroup 1 0x105b2000416e80170016002400080030992001c006801300d2111c0ae820b0a8a33940708e5c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36854 : (runProg 6 (evenMask 217) (s36854,get4 s36854 0) p36854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h79 h82 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s36854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5233 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,Z6938,Z1030,Z1030⟩,(R u121 Z2128 121),Z3425⟩,⟨⟨(R u7 Z338 7),Z5545,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z7193,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2423 u15 15),Z3719⟩,⟨⟨(R u28 Z554 28),(R (R Z5872 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1663 1),(R Z7483 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2642,Z3886⟩,⟨⟨(R u79 Z788 79),(R Z6795 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7703 u52 52),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2923,(R (R Z4896 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5333,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z7005 u44 44),Z1082,Z1082⟩,Z2189,Z3500⟩,⟨⟨(R u65 Z431 65),(R (R Z5723 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z7289 u44 44),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3763⟩,⟨⟨(R Z598 u92 92),Z6329,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u36 Z1715 36),(R Z7534 u82 82),(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2705,Z4733⟩,⟨⟨Z873,Z6851,Z873,Z873⟩,⟨Z1957,Z7771,Z1957,Z1957⟩,(R (R u57 Z2948 57) u61 61),Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5397,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z7059,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2269,Z3586⟩,⟨⟨Z479,(R (R Z5786 u60 60) u124 124),Z479,Z479⟩,⟨(R (R Z1471 u30 30) u61 61),Z7367,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2515 57),Z3808⟩,⟨⟨Z653,Z6633,Z653,Z653⟩,⟨(R Z1759 u100 100),(R Z7586 u52 52),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2767 u118 118) u125 125),Z4783⟩,⟨⟨Z942,(R Z6880 u44 44),Z942,Z942⟩,⟨(R u36 Z2036 36),(R Z7796 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3231,(R (R Z5049 u60 60) u124 124)⟩⟩,⟨⟨⟨Z269,Z5468,Z269,Z269⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z7142,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,Z2332,Z3656⟩,⟨⟨Z517,(R (R Z5837 u60 60) u124 124),Z517,Z517⟩,⟨Z1553,Z7453,Z1553,Z1553⟩,(R (R Z2582 u52 52) u54 54),Z3861⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6726,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u36 Z1822 36),Z7660,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2853,Z4861⟩,⟨⟨Z976,Z6900,Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z7837 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5275 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,(R (R Z6955 u44 44) u82 82),Z1054,Z1054⟩,(R (R Z2159 u44 44) u46 46),Z3443⟩,⟨⟨(R u7 Z342 7),(R (R Z5564 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1291 28),(R Z7223 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2430,Z3735⟩,⟨⟨Z574,Z6057,Z574,Z574⟩,⟨(R u65 Z1689 65),(R Z7490 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,(R (R Z4305 u60 60) u124 124)⟩,⟨⟨Z811,Z6807,Z811,Z811⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7708 u44 44),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z2928 u118 118) u128 128),Z4907⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5370,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7014 u52 52),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2213 u44 44),Z3519⟩,⟨⟨Z452,(R (R Z5741 u60 60) u124 124),Z452,Z452⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7299,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2485,Z3778⟩,⟨⟨Z618,Z6457,Z618,Z618⟩,⟨(R u36 Z1726 36),(R (R Z7548 u44 44) u82 82),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2717 u100 100) u124 124),Z4744⟩,⟨⟨Z881,Z6857,Z881,Z881⟩,⟨(R (R Z1975 u110 110) u118 118),Z7777,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4977 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R (R Z5410 u60 60) u124 124),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1182,(R Z7068 u82 82),Z1182,Z1182⟩,(R (R Z2289 u100 100) u124 124),Z3594⟩,⟨⟨Z484,(R (R Z5805 u60 60) u124 124),Z484,Z484⟩,⟨(R u94 Z1478 94),(R Z7375 u52 52),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u121 Z2538 121),Z3827⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6677,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1763,Z7604,Z1763,Z1763⟩,Z2825,(R (R Z4797 u60 60) u124 124)⟩,⟨⟨Z952,(R Z6887 u82 82),Z952,Z952⟩,⟨Z2044,(R Z7808 u44 44),Z2044,Z2044⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5056 u60 60) u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z5479 u60 60) u124 124),Z293,Z293⟩,⟨(R u57 Z1242 57),(R Z7156 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2344 u110 110) u125 125),Z3672⟩,⟨⟨Z522,(R (R Z5850 u60 60) u124 124),Z522,Z522⟩,⟨(R u32 Z1560 32),(R Z7459 u52 52),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2607 u118 118) u122 122),Z3874⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z6744 u44 44),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7669 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R (R Z2874 u87 87) u103 103),Z4868⟩,⟨⟨(R u28 Z984 28),Z6909,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2095 57),(R (R Z7844 u44 44) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357,(R (R Z5170 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5301 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6975,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2166,Z3455⟩,⟨⟨(R u1 Z398 1),(R (R Z5579 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z7257,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,(R u79 Z2437 79),Z3741⟩,⟨⟨Z585,Z6209,Z585,Z585⟩,⟨(R u65 Z1698 65),(R Z7505 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2660 u123 123),(R (R Z4581 u60 60) u124 124)⟩,⟨⟨(R u1 Z830 1),Z6818,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,Z7720,Z1931,Z1931⟩,(R u57 Z2936 57),Z4921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1110 94),(R Z7031 u44 44),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2222,Z3545⟩,⟨⟨Z460,(R (R Z5752 u60 60) u124 124),Z460,Z460⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7311 u82 82),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2501 u110 110) u128 128),Z3784⟩,⟨⟨Z632,Z6497,Z632,Z632⟩,⟨Z1732,(R Z7560 u82 82),Z1732,Z1732⟩,Z2735,Z4750⟩,⟨⟨Z887,(R Z6865 u44 44),Z887,Z887⟩,⟨(R u7 Z1990 7),Z7781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57),Z5017⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5421,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u32 Z1196 32),Z7075,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R (R Z2294 u100 100) u124 124),Z3614⟩,⟨⟨Z489,Z5815,Z489,Z489⟩,⟨(R Z1499 u125 125),(R Z7394 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2547 121),Z3831⟩,⟨⟨(R u94 Z686 94),Z6713,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1791,Z7636,Z1791,Z1791⟩,Z2829,(R (R Z4811 u60 60) u124 124)⟩,⟨⟨(R Z967 u67 67),Z6892,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2050,Z7816,Z2050,Z2050⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5100 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5497 u60 60) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R Z7165 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2401,Z3707⟩,⟨⟨Z529,(R (R Z5858 u60 60) u124 124),Z529,Z529⟩,⟨Z1592,(R Z7464 u44 44),Z1592,Z1592⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3878⟩,⟨⟨(R u32 Z770 32),(R Z6779 u82 82),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1879,Z7681,Z1879,Z1879⟩,Z2878,Z4876⟩,⟨⟨Z1006,Z6919,Z1006,Z1006⟩,⟨(R u121 Z2112 121),(R (R Z7851 u44 44) u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382,(R (R Z5188 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5310 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z6988 u44 44),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R (R Z2185 u110 110) u122 122),Z3488⟩,⟨⟨(R u65 Z422 65),Z5585,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R Z7268 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u79 Z2446 79),Z3758⟩,⟨⟨Z594,Z6265,Z594,Z594⟩,⟨(R u65 Z1704 65),(R Z7515 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2665 u123 123),(R (R Z4685 u60 60) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6835 u44 44),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7730 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2941 57),(R (R Z4935 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5388 u60 60) u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1135 7),Z7044,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2238 u123 123),Z3566⟩,⟨⟨Z470,(R (R Z5777 u60 60) u124 124),Z470,Z470⟩,⟨Z1447,Z7350,Z1447,Z1447⟩,(R (R Z2506 u110 110) u128 128),Z3801⟩,⟨⟨(R u79 Z641 79),Z6581,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1755,(R Z7576 u52 52),Z1755,Z1755⟩,(R (R Z2744 u54 54) u61 61),Z4774⟩,⟨⟨Z926,(R Z6874 u44 44),Z926,Z926⟩,⟨(R u7 Z1996 7),Z7790,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),Z5036⟩⟩,⟨⟨⟨Z247,(R (R Z5429 u60 60) u124 124),Z247,Z247⟩,⟨Z1205,(R Z7114 u44 44),Z1205,Z1205⟩,(R (R Z2316 u46 46) u61 61),Z3620⟩,⟨⟨Z493,(R (R Z5830 u60 60) u124 124),Z493,Z493⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7437,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2556,Z3839⟩,⟨⟨(R Z700 u110 110),Z6719,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7652,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2834,Z4825⟩,⟨⟨Z971,Z6896,Z971,Z971⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z7825 u52 52),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3323,Z5114⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5504 u60 60) u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1274 121),(R Z7170 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2407,Z3713⟩,⟨⟨Z546,(R (R Z5866 u60 60) u124 124),Z546,Z546⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7470 u44 44),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2636 u52 52),Z3882⟩,⟨⟨(R u32 Z777 32),Z6788,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1902,Z7697,Z1902,Z1902⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4886⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z6928 u44 44),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u121 Z2121 121),Z3388,(R (R Z5206 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5234,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z6939,Z1032,Z1032⟩,Z2131,Z3427⟩,⟨⟨(R u7 Z339 7),(R (R Z5549 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,(R Z7198 u44 44),Z1282,Z1282⟩,(R Z2424 u15 15),Z3721⟩,⟨⟨(R u28 Z558 28),Z6009,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1666 1),(R (R Z7484 u44 44) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2643,(R (R Z4113 u60 60) u124 124)⟩,⟨⟨(R u79 Z791 79),(R Z6798 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7704,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4899 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5338 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z7006,Z1088,Z1088⟩,Z2207,Z3501⟩,⟨⟨Z436,(R (R Z5730 u60 60) u124 124),Z436,Z436⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z7293 u82 82),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3764⟩,⟨⟨Z599,(R Z6333 u44 44),Z599,Z599⟩,⟨Z1720,(R (R Z7535 u44 44) u82 82),Z1720,Z1720⟩,(R (R Z2713 u100 100) u124 124),Z4735⟩,⟨⟨Z875,(R Z6852 u44 44),Z875,Z875⟩,⟨Z1963,(R Z7772 u44 44),Z1963,Z1963⟩,(R u121 Z2961 121),(R (R Z4950 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5401 u60 60) u124 124),Z141,Z141⟩,⟨(R u7 Z1146 7),Z7060,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2272,Z3589⟩,⟨⟨Z480,(R (R Z5788 u60 60) u124 124),Z480,Z480⟩,⟨(R (R Z1472 u30 30) u61 61),Z7369,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2516 57),Z3823⟩,⟨⟨Z654,Z6641,Z654,Z654⟩,⟨(R Z1760 u100 100),Z7587,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2769 u118 118) u125 125),Z4792⟩,⟨⟨Z943,Z6884,Z943,Z943⟩,⟨Z2038,(R Z7799 u44 44),Z2038,Z2038⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5052 u60 60) u124 124)⟩⟩,⟨⟨⟨Z270,Z5469,Z270,Z270⟩,⟨(R (R Z1234 u72 72) u96 96),Z7144,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,Z2336,Z3658⟩,⟨⟨(R Z518 u15 15),(R (R Z5841 u60 60) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1554 32),Z7456,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2585 u54 54),Z3866⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6732,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u36 Z1825 36),Z7662,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2856,Z4862⟩,⟨⟨(R u28 Z978 28),(R Z6903 u82 82),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2089 57),(R Z7839 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,(R (R Z5155 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5283 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R (R Z6957 u52 52) u82 82),Z1056,Z1056⟩,(R Z2161 u46 46),Z3445⟩,⟨⟨(R u7 Z343 7),(R (R Z5570 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),Z7227,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u79 Z2431 79),Z3737⟩,⟨⟨Z576,Z6073,Z576,Z576⟩,⟨(R u65 Z1692 65),(R Z7494 u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2652,(R (R Z4307 u60 60) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6811,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7713,Z1924,Z1924⟩,(R (R Z2930 u118 118) u128 128),Z4914⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5371 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7018 u44 44),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2215,Z3528⟩,⟨⟨Z453,(R (R Z5745 u60 60) u124 124),Z453,Z453⟩,⟨(R u28 Z1396 28),Z7300,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2487,Z3780⟩,⟨⟨(R Z625 u15 15),(R Z6477 u44 44),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u36 Z1727 36),(R Z7551 u82 82),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R Z2718 u100 100) u124 124),Z4745⟩,⟨⟨Z882,Z6858,Z882,Z882⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7778 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5010 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5413 u60 60) u124 124),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1191 32),Z7069,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2291 u124 124),Z3595⟩,⟨⟨Z486,(R (R Z5809 u60 60) u124 124),Z486,Z486⟩,⟨(R u94 Z1481 94),(R Z7388 u44 44),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u121 Z2541 121),Z3828⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6697 u44 44),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),Z7607,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2826,Z4798⟩,⟨⟨Z958,Z6888,Z958,Z958⟩,⟨(R u36 Z2047 36),(R Z7810 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z5071 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5486 u60 60) u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1244 57),(R Z7159 u44 44),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2345 u110 110) u125 125),Z3675⟩,⟨⟨Z523,Z5851,Z523,Z523⟩,⟨(R u32 Z1562 32),Z7460,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3875⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6755,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7671 u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R (R Z2875 u87 87) u103 103),Z4869⟩,⟨⟨(R u28 Z987 28),Z6911,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2097 57),(R Z7846 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372,(R (R Z5176 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z6978 u44 44),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2171,Z3456⟩,⟨⟨(R u65 Z415 65),Z5580,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z7261 u44 44),Z1341,Z1341⟩,Z2439,Z3752⟩,⟨⟨Z587,Z6213,Z587,Z587⟩,⟨(R u65 Z1700 65),(R (R Z7508 u44 44) u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2661 u123 123),(R (R Z4583 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z7725 u52 52),Z1937,Z1937⟩,(R u57 Z2937 57),Z4926⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5380 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1116 94),(R Z7033 u44 44),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2224,Z3546⟩,⟨⟨Z461,(R (R Z5759 u60 60) u124 124),Z461,Z461⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7321,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2503 u110 110) u128 128),Z3786⟩,⟨⟨Z635,Z6513,Z635,Z635⟩,⟨Z1743,(R (R Z7563 u44 44) u82 82),Z1743,Z1743⟩,(R (R Z2740 u54 54) u61 61),Z4754⟩,⟨⟨Z888,(R Z6867 u52 52),Z888,Z888⟩,⟨(R u7 Z1992 7),(R Z7783 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57),(R (R Z5019 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5424,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 Z1197 32),(R Z7078 u44 44),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2295,Z3615⟩,⟨⟨Z490,(R (R Z5816 u60 60) u124 124),Z490,Z490⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7400 u82 82),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨Z689,Z6715,Z689,Z689⟩,⟨Z1805,(R Z7639 u44 44),Z1805,Z1805⟩,Z2830,Z4812⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6893,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2070,(R Z7817 u52 52),Z2070,Z2070⟩,(R (R Z3263 u123 123) u125 125),Z5101⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5498,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1268 121),(R Z7167 u44 44),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2402,Z3708⟩,⟨⟨Z535,(R (R Z5860 u60 60) u124 124),Z535,Z535⟩,⟨(R u79 Z1595 79),(R Z7466 u52 52),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2613,Z3879⟩,⟨⟨Z771,Z6784,Z771,Z771⟩,⟨Z1885,(R Z7682 u44 44),Z1885,Z1885⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨Z1015,Z6923,Z1015,Z1015⟩,⟨(R u121 Z2115 121),(R Z7852 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384,(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5312 u60 60) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R Z6990 u52 52),Z1076,Z1076⟩,(R Z2186 u122 122),Z3489⟩,⟨⟨(R u65 Z424 65),(R (R Z5586 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z7278,Z1358,Z1358⟩,(R Z2448 u103 103),Z3759⟩,⟨⟨(R Z595 u92 92),Z6273,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1706,(R (R Z7518 u44 44) u82 82),Z1706,Z1706⟩,Z2693,(R (R Z4687 u60 60) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z6837 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7732 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5391,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z7049 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2239 u123 123),Z3570⟩,⟨⟨Z473,Z5779,Z473,Z473⟩,⟨Z1461,(R Z7351 u52 52),Z1461,Z1461⟩,Z2507,Z3803⟩,⟨⟨Z644,(R Z6585 u44 44),Z644,Z644⟩,⟨Z1756,Z7579,Z1756,Z1756⟩,Z2757,Z4775⟩,⟨⟨Z938,(R Z6876 u52 52),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z7791 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57),(R (R Z5040 u60 60) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R Z5462 u60 60) u124 124),Z261,Z261⟩,⟨Z1221,Z7137,Z1221,Z1221⟩,(R (R Z2318 u46 46) u61 61),Z3647⟩,⟨⟨Z503,(R (R Z5833 u60 60) u124 124),Z503,Z503⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7440 u44 44),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2560,Z3840⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6720,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7655,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2836,Z4852⟩,⟨⟨(R u28 Z972 28),(R Z6897 u44 44),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7827 u44 44),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3326,Z5138⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5506 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z7172 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2409,Z3715⟩,⟨⟨(R u28 Z549 28),(R (R Z5868 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7473,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2637 u52 52),Z3883⟩,⟨⟨(R u32 Z778 32),(R Z6789 u44 44),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1903,Z7700,Z1903,Z1903⟩,Z2910,(R (R Z4887 u60 60) u124 124)⟩,⟨⟨(R Z1021 u92 92),(R Z6932 u82 82),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u121 Z2123 121),Z3415,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5266 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z6942 u44 44),Z1038,Z1038⟩,Z2145,Z3428⟩,⟨⟨(R u7 Z340 7),Z5550,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z7203 u82 82),Z1288,Z1288⟩,(R Z2427 u15 15),Z3722⟩,⟨⟨(R u28 Z560 28),Z6029,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1668 1),(R Z7485 u44 44),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2645,(R (R Z4115 u60 60) u124 124)⟩,⟨⟨Z797,(R Z6799 u82 82),Z797,Z797⟩,⟨(R (R Z1921 u69 69) u103 103),Z7705,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4901 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7008,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2210 u44 44),Z3503⟩,⟨⟨Z440,Z5732,Z440,Z440⟩,⟨(R (R Z1392 u92 92) u123 123),Z7294,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2478 u46 46) u64 64),Z3775⟩,⟨⟨Z605,(R Z6341 u52 52),Z605,Z605⟩,⟨(R u36 Z1723 36),(R Z7538 u82 82),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2714 u124 124),Z4741⟩,⟨⟨Z877,(R Z6854 u52 52),Z877,Z877⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7774 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2962 121),Z4956⟩⟩,⟨⟨⟨Z162,(R (R Z5406 u60 60) u124 124),Z162,Z162⟩,⟨(R u7 Z1148 7),Z7061,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2275,Z3591⟩,⟨⟨Z481,(R (R Z5794 u60 60) u124 124),Z481,Z481⟩,⟨(R u94 Z1474 94),Z7372,(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R u57 Z2518 57),Z3824⟩,⟨⟨Z657,Z6653,Z657,Z657⟩,⟨(R Z1761 u100 100),Z7597,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4793⟩,⟨⟨Z945,Z6885,Z945,Z945⟩,⟨(R u36 Z2041 36),(R Z7801 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨Z291,(R (R Z5471 u60 60) u124 124),Z291,Z291⟩,⟨Z1235,(R Z7150 u52 52),Z1235,Z1235⟩,Z2339,Z3663⟩,⟨⟨(R Z519 u15 15),(R (R Z5845 u60 60) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 Z1555 32),(R Z7457 u44 44),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R Z2586 u52 52) u54 54),Z3868⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6733,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u36 Z1831 36),(R Z7663 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2862,Z4864⟩,⟨⟨(R u28 Z981 28),Z6905,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2091 57),Z7841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5290 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z6964,Z1058,Z1058⟩,(R (R Z2162 u44 44) u46 46),Z3451⟩,⟨⟨(R u1 Z389 1),(R (R Z5575 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),(R Z7236 u52 52),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2433,Z3738⟩,⟨⟨Z581,Z6081,Z581,Z581⟩,⟨(R u65 Z1694 65),(R (R Z7499 u52 52) u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655,(R (R Z4361 u60 60) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6814 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z7714 u44 44),Z1925,Z1925⟩,(R u57 Z2933 57),Z4915⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1104 94),Z7019,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2217,Z3531⟩,⟨⟨Z456,(R (R Z5748 u60 60) u124 124),Z456,Z456⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7303 u44 44),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2489,Z3782⟩,⟨⟨(R u79 Z626 79),Z6481,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u36 Z1728 36),(R (R Z7557 u44 44) u82 82),(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2719,Z4747⟩,⟨⟨Z884,(R Z6859 u44 44),Z884,Z884⟩,⟨(R u7 Z1986 7),Z7779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2971 57) 62),Z5013⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5415 u60 60) u124 124),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1193 32),Z7073,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2292 u100 100) u124 124),Z3596⟩,⟨⟨Z487,(R (R Z5812 u60 60) u124 124),Z487,Z487⟩,⟨Z1484,Z7389,Z1484,Z1484⟩,(R u121 Z2542 121),Z3829⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6701 u52 52),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,(R Z7608 u44 44),Z1765,Z1765⟩,Z2827,Z4799⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6889,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z2048 36),Z7811,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5086 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5492 u60 60) u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1245 57),(R Z7163 u44 44),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2346 u110 110) u125 125),Z3677⟩,⟨⟨(R u79 Z525 79),(R (R Z5852 u60 60) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1566,Z7461,Z1566,Z1566⟩,(R (R Z2610 u82 82) u122 122),Z3876⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z6760 u44 44),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1871,Z7672,Z1871,Z1871⟩,(R (R Z2876 u87 87) u103 103),(R (R Z4874 u60 60) u124 124)⟩,⟨⟨Z1002,Z6912,Z1002,Z1002⟩,⟨(R u57 Z2099 57),(R (R Z7849 u44 44) u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373,(R (R Z5181 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5305 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z6980 u52 52),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2177,Z3458⟩,⟨⟨(R u65 Z418 65),(R (R Z5582 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),Z7266,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u79 Z2440 79),Z3756⟩,⟨⟨Z590,Z6233,Z590,Z590⟩,⟨(R u65 Z1701 65),(R (R Z7510 u52 52) u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u123 123),(R (R Z4641 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),Z6832,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7726,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2939 57),Z4927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5381,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z7036 u52 52),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,Z2226,Z3547⟩,⟨⟨Z467,(R (R Z5766 u60 60) u124 124),Z467,Z467⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7323,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R Z2504 u110 110) u128 128),Z3787⟩,⟨⟨(R u79 Z637 79),(R Z6517 u44 44),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1744,(R (R Z7564 u52 52) u82 82),Z1744,Z1744⟩,(R (R Z2741 u54 54) u61 61),Z4761⟩,⟨⟨Z890,Z6868,Z890,Z890⟩,⟨(R u7 Z1993 7),(R Z7787 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57),(R (R Z5027 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5425,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u32 Z1200 32),(R Z7103 u44 44),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2308,Z3617⟩,⟨⟨Z491,(R (R Z5821 u60 60) u124 124),Z491,Z491⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z7407 u44 44) u82 82),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2550 121),Z3835⟩,⟨⟨(R u94 Z692 94),Z6716,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7640,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2832,Z4816⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6894,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7821 u52 52),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3317,Z5108⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5501 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R (R Z7168 u44 44) u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2403,Z3710⟩,⟨⟨(R u79 Z538 79),(R (R Z5862 u60 60) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u79 Z1598 79),Z7467,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2634 u52 52),Z3880⟩,⟨⟨Z773,Z6785,Z773,Z773⟩,⟨Z1888,(R Z7684 u44 44),Z1888,Z1888⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4882⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z6924,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u121 Z2117 121),Z3385,(R (R Z5192 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5325 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z7001,Z1077,Z1077⟩,(R (R Z2187 u110 110) u122 122),Z3491⟩,⟨⟨(R u65 Z428 65),Z5713,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z7287 u44 44),Z1384,Z1384⟩,Z2454,Z3760⟩,⟨⟨(R Z596 u92 92),Z6305,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1712,(R (R Z7520 u52 52) u82 82),Z1712,Z1712⟩,Z2696,(R (R Z4701 u60 60) u124 124)⟩,⟨⟨(R Z859 u82 82),Z6848,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1951,Z7769,Z1951,Z1951⟩,(R u57 Z2946 57),Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5395 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7054 u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2240 u123 123),Z3582⟩,⟨⟨Z476,(R (R Z5781 u60 60) u124 124),Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z7362,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3805⟩,⟨⟨(R Z650 u69 69),Z6589,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1757,Z7581,Z1757,Z1757⟩,Z2761,Z4777⟩,⟨⟨Z940,(R Z6878 u44 44),Z940,Z940⟩,⟨Z2030,(R (R Z7792 u44 44) u52 52),Z2030,Z2030⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5041⟩⟩,⟨⟨⟨Z267,Z5464,Z267,Z267⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z7140,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R (R Z2320 u46 46) u61 61),Z3653⟩,⟨⟨(R Z514 u15 15),(R (R Z5835 u60 60) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7441,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2570,Z3841⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6723,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7656 u44 44),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2850,Z4856⟩,⟨⟨Z973,Z6898,Z973,Z973⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z7828 u44 44) u52 52),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3335,Z5142⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5508 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z7177,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2413,Z3716⟩,⟨⟨Z551,(R (R Z5869 u60 60) u124 124),Z551,Z551⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7475 u44 44),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2638 u52 52),Z3884⟩,⟨⟨(R Z780 u15 15),(R Z6793 u82 82),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1905,(R Z7701 u44 44),Z1905,Z1905⟩,Z2911,Z4888⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z6933,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R u121 Z2125 121),Z3422,(R (R Z5220 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5271,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z6948 u82 82),Z1046,Z1046⟩,(R (R Z2157 u44 44) u46 46),Z3430⟩,⟨⟨(R u7 Z341 7),(R (R Z5557 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1290 28),(R Z7204 u82 82),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2428,Z3733⟩,⟨⟨(R u28 Z563 28),Z6041,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1672 1),(R Z7488 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,(R (R Z4183 u60 60) u124 124)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z6804 u52 52) u82 82),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1922 u69 69),Z7707,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2927 u118 118),(R (R Z4903 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5367,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7012 u44 44),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2212 u44 44),Z3505⟩,⟨⟨Z450,(R (R Z5736 u60 60) u124 124),Z450,Z450⟩,⟨(R Z1393 u123 123),Z7298,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3776⟩,⟨⟨Z609,(R Z6381 u82 82),Z609,Z609⟩,⟨(R u36 Z1724 36),(R (R Z7544 u52 52) u82 82),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2716 u100 100) u124 124),Z4742⟩,⟨⟨Z879,Z6855,Z879,Z879⟩,⟨(R (R Z1974 u110 110) u118 118),Z7775,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2963 121),(R (R Z4964 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,Z5407,Z181,Z181⟩,⟨(R u7 Z1149 7),(R Z7064 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2281,Z3593⟩,⟨⟨Z482,(R (R Z5800 u60 60) u124 124),Z482,Z482⟩,⟨(R u94 Z1476 94),(R Z7373 u44 44),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2535 121),Z3826⟩,⟨⟨Z663,(R Z6673 u44 44),Z663,Z663⟩,⟨(R Z1762 u100 100),(R Z7601 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2771 u125 125),Z4795⟩,⟨⟨Z947,Z6886,Z947,Z947⟩,⟨(R u36 Z2042 36),Z7802,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3234 u61 61) u64 64),Z5055⟩⟩,⟨⟨⟨Z292,Z5472,Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z7154 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2342 u110 110) u125 125),Z3671⟩,⟨⟨(R u79 Z520 79),(R (R Z5848 u60 60) u124 124),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u32 Z1557 32),Z7458,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2589,Z3873⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6739,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7667,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R Z2872 u103 103),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨Z982,Z6906,Z982,Z982⟩,⟨(R u57 Z2093 57),(R Z7843 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3355,(R (R Z5163 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5296 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z6965,Z1067,Z1067⟩,Z2164,Z3454⟩,⟨⟨(R u1 Z392 1),Z5576,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1320 94),(R Z7244 u44 44),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u79 Z2434 79),Z3739⟩,⟨⟨Z583,Z6185,Z583,Z583⟩,⟨(R u65 Z1695 65),(R Z7504 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,(R (R Z4363 u60 60) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z6816 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z7717,Z1928,Z1928⟩,(R u57 Z2935 57),(R (R Z4919 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z7027 u44 44),Z1105,Z1105⟩,Z2220,Z3534⟩,⟨⟨Z459,(R (R Z5750 u60 60) u124 124),Z459,Z459⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7309 u82 82),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2498,Z3783⟩,⟨⟨(R u79 Z629 79),Z6489,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1729,(R Z7558 u82 82),Z1729,Z1729⟩,Z2731,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨Z885,(R Z6861 u52 52),Z885,Z885⟩,⟨(R u7 Z1987 7),(R Z7780 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2972 57) 62),Z5015⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R (R Z5417 u60 60) u124 124),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1195,Z7074,Z1195,Z1195⟩,(R (R Z2293 u100 100) u124 124),Z3613⟩,⟨⟨Z488,(R (R Z5814 u60 60) u124 124),Z488,Z488⟩,⟨Z1490,(R Z7392 u44 44),Z1490,Z1490⟩,(R u121 Z2544 121),Z3830⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6705,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1773 36),Z7617,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2828,Z4803⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6890,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u36 Z2049 36),(R (R Z7813 u44 44) u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),Z5088⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5495,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z7164,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2347 u125 125),Z3701⟩,⟨⟨(R u79 Z526 79),(R (R Z5855 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u79 Z1591 79),Z7463,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3877⟩,⟨⟨Z758,Z6764,Z758,Z758⟩,⟨Z1874,(R Z7678 u44 44),Z1874,Z1874⟩,(R (R Z2877 u87 87) u103 103),Z4875⟩,⟨⟨Z1003,(R Z6918 u82 82),Z1003,Z1003⟩,⟨Z2105,(R Z7850 u44 44),Z2105,Z2105⟩,Z3375,(R (R Z5185 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5308 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),Z6985,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R Z2183 u110 110) u122 122),Z3470⟩,⟨⟨(R u65 Z421 65),(R (R Z5584 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),Z7267,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u79 Z2443 79),Z3757⟩,⟨⟨(R Z593 u92 92),Z6257,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1703 65),(R Z7514 u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u123 123),(R (R Z4643 u60 60) u124 124)⟩,⟨⟨(R u65 Z853 65),Z6834,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7728 u44 44) u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2940 57),Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z7038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2236 u123 123),Z3564⟩,⟨⟨Z469,(R (R Z5772 u60 60) u124 124),Z469,Z469⟩,⟨(R (R u28 Z1418 28) u60 60),Z7332,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R Z2505 u128 128),Z3789⟩,⟨⟨(R u79 Z638 79),(R Z6525 u52 52),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1746,(R (R Z7566 u52 52) u82 82),Z1746,Z1746⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4766 u60 60) u124 124)⟩,⟨⟨Z917,Z6869,Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z7789 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57),(R (R Z5034 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5426,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 Z1202 32),Z7111,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2310,Z3619⟩,⟨⟨Z492,(R (R Z5826 u60 60) u124 124),Z492,Z492⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7430 u44 44),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2551 121),Z3837⟩,⟨⟨(R u94 Z695 94),(R Z6717 u82 82),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7641 u52 52),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2833,(R (R Z4824 u60 60) u124 124)⟩,⟨⟨Z970,Z6895,Z970,Z970⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z7823 u44 44),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3319,(R (R Z5113 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5502,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1271 121),(R Z7169 u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2404,Z3712⟩,⟨⟨(R Z543 u67 67),(R (R Z5864 u60 60) u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1601 u87 87) u96 96),Z7469,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨(R u32 Z774 32),Z6786,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1894,(R Z7687 u52 52),Z1894,Z1894⟩,(R (R Z2902 u54 54) u64 64),Z4883⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z6925,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R u121 Z2119 121),Z3386,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5330,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z7004,Z1079,Z1079⟩,(R (R Z2188 u110 110) u122 122),Z3498⟩,⟨⟨(R u65 Z430 65),(R (R Z5715 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z7288 u44 44) u52 52),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2463,Z3762⟩,⟨⟨(R Z597 u92 92),Z6313,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u36 Z1714 36),(R Z7531 u82 82),(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2699,(R (R Z4703 u60 60) u124 124)⟩,⟨⟨Z868,Z6849,Z868,Z868⟩,⟨Z1954,Z7770,Z1954,Z1954⟩,(R u57 Z2947 57),Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5396,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z7055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2241 u123 123),Z3585⟩,⟨⟨Z477,(R (R Z5784 u60 60) u124 124),Z477,Z477⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7366 u44 44),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2512 57),Z3806⟩,⟨⟨Z652,Z6597,Z652,Z652⟩,⟨Z1758,(R Z7584 u44 44),Z1758,Z1758⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4782 u60 60) u124 124)⟩,⟨⟨Z941,(R (R Z6879 u44 44) u52 52),Z941,Z941⟩,⟨(R u36 Z2035 36),(R Z7793 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3211,(R (R Z5045 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,Z5465,Z268,Z268⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z7141 u44 44),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R Z2321 u61 61),Z3654⟩,⟨⟨(R Z515 u15 15),Z5836,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7442 u52 52),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2581 u52 52) u54 54),Z3854⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6725,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u36 Z1819 36),Z7659,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2852,(R (R Z4857 u60 60) u124 124)⟩,⟨⟨(R u28 Z975 28),(R Z6899 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2083,(R Z7832 u52 52),Z2083,Z2083⟩,Z3341,(R (R Z5146 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5540 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z7184 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2418,Z3718⟩,⟨⟨(R u28 Z552 28),(R (R Z5871 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7479 u44 44),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2640,Z3885⟩,⟨⟨(R u79 Z785 79),(R Z6794 u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1914,Z7702,Z1914,Z1914⟩,Z2914,(R (R Z4892 u60 60) u124 124)⟩,⟨⟨Z1023,Z6937,Z1023,Z1023⟩,(R u121 Z2126 121),Z3424,Z5221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36854 ok36854)
