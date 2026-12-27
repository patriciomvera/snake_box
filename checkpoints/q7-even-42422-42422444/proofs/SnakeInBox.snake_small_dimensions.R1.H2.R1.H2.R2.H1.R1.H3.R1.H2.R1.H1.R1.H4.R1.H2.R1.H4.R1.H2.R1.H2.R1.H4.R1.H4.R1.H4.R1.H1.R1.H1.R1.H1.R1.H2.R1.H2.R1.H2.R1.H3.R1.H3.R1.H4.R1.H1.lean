import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7305676356389798494246) (lf 90117)) (node (lf 123156108132508) (lf 85764591550488) (lf 123156108132508) (lf 123156108132508)) (node (lf 55530505150531) (lf 7527172402059630149686) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 8191029983444245594120) (lf 1843297) (lf 1843297))) (node (node (lf 79790579942186610048679940) (lf 3506533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270563) (lf 981901273039798296) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 6913040425) (lf 6272559594774731063308) (lf 6913040425) (lf 6913040425))) (node (node (lf 5436219409) (lf 819740903416971292) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 8486457122796149047324) (lf 1433767) (lf 1433767)) (node (lf 7449731143) (lf 9150639015030982262860) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 6493974571253223391252) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 1035930178205564986) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 1053962166686400552) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005383) (lf 134702523777060) (lf 14967005383) (lf 14967005383)) (node (lf 3293449) (lf 7305658335394219212826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3178821) (lf 7674737338654227218470) (lf 1335429)) (node (lf 12013887651) (lf 109955994943512) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 8412670160794827784246) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821457) (lf 6125057697579801018376) (lf 17248821457) (lf 17248821457))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 1117019159478976536) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 9150539929242110165056) (lf 120410282221763) (lf 120410282221763)) (node (lf 8120770601) (lf 7453178237092054122508) (lf 8120770601) (lf 8120770601))) (node (node (lf 1946329107) (lf 100064886702120) (lf 1946329107) (lf 1946329107)) (node (lf 11879694508) (lf 1008900880973791272) (lf 11879694508) (lf 11879694508)) (node (lf 6510223439) (lf 8634085152666482901082) (lf 6510223439) (lf 6510223439)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305586188) (lf 1026930675263766600) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581215) (lf 9150422824656682041388) (lf 1581215) (lf 1581215)) (node (lf 50033349713947) (lf 1103496269726875696) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7305649331493499338784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 8781559999676346351658) (lf 2483101701)) (node (lf 125355869642914) (lf 900819985864507416) (lf 125355869642914) (lf 125355869642914)) (node (lf 56629748359235) (lf 9150620988537844842550) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095354028164) (lf 3383707) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8633995070778330677320) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 828755799320117260) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 128652189450280) (lf 1237015) (lf 1237015)) (node (lf 20669825044) (lf 1026922976333217832) (lf 20669825044) (lf 20669825044)) (node (lf 6107603027) (lf 1103478674856214536) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7305631311597431685142) (lf 1941725) (lf 1941725))) (node (node (lf 8117414155484147122316) (lf 1026937269984591879) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559217) (lf 8633977040986658373676) (lf 12953559217) (lf 12953559217)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 936849888300892192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 936859785516154954) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1026926274868150296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 9150503897146556252218) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 7305793433487435923464) (lf 7449927751) (lf 7449927751))) (node (node (lf 1302663) (lf 105562444922904) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 8412580074508629049372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9150593976835685220424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 6493929535256949604372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261025489527668744) (lf 918834384642424843) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136352328261814) (lf 1035937872303685672) (lf 136352328261814) (lf 136352328261814)) (node (lf 186922681647172) (lf 134702523645972) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 1035951068658057312) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 8634085127377715462188) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652513787934) (lf 7231790284410349322248) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195179) (lf 7674593222366639472676) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 7305703377987562766374) (lf 286727)) (node (lf 1335331) (lf 900805692213133336) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 8412616117599299239990) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 828747002958528520) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 79791760605869320014209030) (lf 3506539) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58827831861283) (lf 1053958868151468056) (lf 58827831861283) (lf 58827831861283)) (node (lf 936859236700815496) (lf 8412616123096857378880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121016393) (lf 7305577262904345001996) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812127763) (lf 900805696709787676) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 8412697168098940895260) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 7674566191972782178324) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 900825487919087680) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1117015860944044072) (lf 12685107357) (lf 12685107357)) (node (lf 1843413) (lf 1103496268921569316) (lf 1843413) (lf 1843413)) (node (lf 3244301) (lf 828755800259641370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3211591) (lf 8781559997477323096102) (lf 1335431)) (node (lf 2751766563) (lf 123151745089560) (lf 2751766563) (lf 2751766563)) (node (lf 125907571875973) (lf 8265123229802647207990) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 7305649318299359805448) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42334217674757) (lf 3449251) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633913991695816810634) (lf 864776894657396764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509461699) (lf 9150566950839874437184) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355992209000575549482) (lf 7231844329804901122060) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5704458261) (lf 109960223064104) (lf 5704458261) (lf 5704458261)) (node (lf 450611) (lf 900819985864507432) (lf 450611) (lf 450611)) (node (lf 6510223433) (lf 9150612001129799385178) (lf 6510223433) (lf 6510223433)) (node (lf 140754200461496) (lf 936849887495585812) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 86322065875085) (lf 1117002667811340360) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532079) (lf 8043645201829859950636) (lf 1532079) (lf 1532079)) (node (lf 12765696388194831515674) (lf 134703731900490) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 7305658338692754096160) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 7453367408067613327408) (lf 4630618117)) (node (lf 1368103) (lf 1053942375476805656) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8043645209526441345082) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8634112179769926238370) (lf 7453250292487068925960) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 136348770959367) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 9150404801462079504412) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920055308) (lf 8412670170690432434248) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726061) (lf 891813890684928012) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256524826167014998022) (lf 900814492802809900) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1396180759362289686) (lf 900825483422728232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 17248936159) (lf 828753600967917590) (lf 17248936159) (lf 17248936159))) (node (node (lf 2214846487) (lf 1117009264881107028) (lf 2214846487) (lf 2214846487)) (node (lf 17248559289) (lf 8633995055385167888428) (lf 17248559289) (lf 17248559289)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 7674728328156437577760) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3162463) (lf 1071971072872398928) (lf 73735)) (node (lf 2751782949) (lf 954873077803057176) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453641) (lf 8634031091878768312378) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 7674737322161552801800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 116557292929048) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 7822320292945868685340) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 9150620998433449492552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909393) (lf 7674521155976508391444) (lf 909393) (lf 909393))) (node (node (lf 50031738724379) (lf 981884783385329718) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 981896874993221672) (lf 1531963) (lf 1531963)) (node (lf 14295916741) (lf 765696607303057434) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675))) (node (node (lf 35736342749213) (lf 1117015861950873696) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 8191020976244990836744) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 7674611236765148987428) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 891813892429758502) (lf 548875)) (node (lf 2886000675) (lf 1026906483658555416) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 7822338321638029361206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 6051252706886319079432) (lf 15101321425) (lf 15101321425))) (node (node (lf 13422895238) (lf 3408241) (lf 13422895238) (lf 13422895238)) (node (lf 90068884532267569981440010) (lf 1035947767908483096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 7822338327135587500096) (lf 50032947060803) (lf 50032947060803)) (node (lf 827465) (lf 8781316788803793485836) (lf 827465) (lf 827465))) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 9150593952646429409308) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1035933476472012864) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 1053968763756265512) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2040033) (lf 909818392448942118) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 909828290133966874) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342663) (lf 909828291207708714) (lf 1597579)) (node (lf 6778331173) (lf 136347495235608) (lf 6778331173) (lf 6778331173)) (node (lf 125908377182341) (lf 9150566945342316298294) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1008892084880736284) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8634103152771341254720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 828752500785184780) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670547) (lf 116557292929064) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 1026920777309929512) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 9150612004428334268512) (lf 123709085573321) (lf 123709085573321)) (node (lf 3113082) (lf 7674737328758622568468) (lf 3113082) (lf 3113082))) (node (node (lf 103914654638221) (lf 1026932874555457612) (lf 103914654638221) (lf 103914654638221)) (node (lf 864793395251757214) (lf 8633941012189639344172) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 122610245066907) (lf 1103496271203270726) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 7453250305681208459296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 8191264192615101841456) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 954865381221548056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520195) (lf 7527172404258653405242) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 7453277314084833198088) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 9328459800) (lf 385031) (lf 385031)) (node (lf 103915728511117) (lf 7822257242551085383708) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 8265123239698251857992) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 7305793435686459179020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159251) (lf 1035922481624170540) (lf 12282159251) (lf 12282159251)) (node (lf 12416639127) (lf 1026926274868150312) (lf 12416639127) (lf 12416639127)) (node (lf 14295916691) (lf 101164466003980) (lf 14295916691) (lf 14295916691)) (node (lf 17181819102) (lf 7453277321781414592534) (lf 17181819102) (lf 17181819102))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 8412670155297269645356) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832803997) (lf 5534689829625983565832) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 8191264183819008819232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3318163) (lf 8191291226307494019142) (lf 1122439)) (node (lf 26940786647049) (lf 1035937872303685656) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 8486484160886587736122) (lf 4899512329) (lf 4899512329)) (node (lf 131407143297191) (lf 8191264170624869285896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 123154362794008) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8486403079600620503068) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 202317522141232) (lf 6272586620770541846548) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 85232590831888008332066826) (lf 1053942377691824182) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414197357163397146) (lf 1008922871206674472) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14295802005) (lf 101165808181280) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 6125057707475405668378) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1035953267949748324) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8043618185729653817398) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 909828290805055524) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 94560953106456) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 8633995060882726027318) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 7231844327605877866504) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 1117015860944044056) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 8043735284817523802176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 6778593321) (lf 6125012663782550487052) (lf 6778593321) (lf 6778593321))) (node (node (lf 12013756563) (lf 1053928084040663068) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 9150638988642703196188) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 9150621005030519259220) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 828753600833699860) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 918844284475113544) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581243) (lf 7527091331768779194412) (lf 1581243) (lf 1581243)) (node (lf 16711950537) (lf 101166881923120) (lf 16711950537) (lf 16711950537)) (node (lf 3293455) (lf 7453376403172240179226) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7453376411968333201450) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1026915279751708696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 7305658325498614562824) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 1116978477548240924) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 6494001588452941152268) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 116558702747794) (lf 125353654517800) (lf 116558702747794) (lf 116558702747794)) (node (lf 837769598262853778) (lf 900822184887795752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159329751244) (lf 9150639028225121796196) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105533) (lf 8781559987581718446100) (lf 2105533) (lf 2105533))) (node (node (lf 6936696433977169445004) (lf 1117004867103031372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 21475368992) (lf 8043681230626878980140) (lf 21475368992) (lf 21475368992)) (node (lf 999920078253867162) (lf 5534653800828964536328) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 8781442900588476366880) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 936856486981271620) (lf 10000375941)) (node (lf 127005875298467) (lf 1116994970222805016) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 8412616119798322495546) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 909828288926007304) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 100064886702104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 7379562406379015110684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 9150566955237920948296) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 8191264172823892541452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13745439023113) (lf 900819990092513334) (lf 13745439023113) (lf 13745439023113)) (node (lf 828762948696850582) (lf 954873077803057192) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569923) (lf 1103496267310956556) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 7453367393773962166294) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966595743) (lf 1117012562409111563) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 8412697176895033917484) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690034767) (lf 6124985639985762959368) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 6494001601647080685604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 981896874993221656) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514274869385) (lf 9150593969139103825978) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387475110) (lf 5682263784414951669772) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3288473609) (lf 136348502523928) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 9150503880653881835548) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 981886982677020730) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 1117009263874179112) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 909815093914058784) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972785569808) (lf 1117019159478976519) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 7231799291609604079624) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 7453376408669798318116) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 7453250308979743342630) (lf 155653)) (node (lf 1008911880453079196) (lf 819740897712504856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 5903651732698609958920) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 1008922871206674456) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455598217) (lf 7822320312737077985344) (lf 114912455598217) (lf 114912455598217)) (node (lf 991335) (lf 6493920523659648335884) (lf 991335) (lf 991335))) (node (node (lf 1204243) (lf 837755301926486044) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8634031075386093895708) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 828750302298767380) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 1116994971498381370) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 1117012562409111592) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14161600663) (lf 101166076616740) (lf 14161600663) (lf 14161600663)) (node (lf 3326217) (lf 7453232287984164061210) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3195205) (lf 8781541983078813581350) (lf 1597573)) (node (lf 15235113123) (lf 112155286634520) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 8486457137089800208438) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 6272631650169745866760) (lf 15101206689) (lf 15101206689))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 1117021358502264856) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 8265123235300205346880) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7674539165976971395084) (lf 1925227) (lf 1925227))) (node (node (lf 5704425491) (lf 102263909990440) (lf 5704425491) (lf 5704425491)) (node (lf 12886352046) (lf 1026915279751708712) (lf 12886352046) (lf 12886352046)) (node (lf 53331750395977) (lf 9150593986731289870426) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 828759098391920660) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 1035937874518523976) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550856879) (lf 7379562415175108132908) (lf 12550856879) (lf 12550856879)) (node (lf 12765696389844703002698) (lf 1103512762401538096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 7453223284083444187168) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 909828291610361904) (lf 4630585349)) (node (lf 125355399856260) (lf 918834384642424856) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151028807) (lf 9150639002936354357302) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891447050372) (lf 112159246352395) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059301) (lf 7822239228152575868956) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920104516) (lf 9150503904843137646664) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071985919098699946) (lf 7453250294686092181516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238247673875) (lf 136348502523944) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 1035930175722176552) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 134702523547656) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 7453205264187376533526) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615890572) (lf 1035944471588290644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 9150485875051465343020) (lf 12953559201) (lf 12953559201)) (node (lf 14832853205) (lf 6272523563778688778248) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 999900283084193824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 999910180299456586) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1053947873035026456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 8043735281518988918842) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 7453367386077380771848) (lf 7449927719) (lf 7449927719))) (node (node (lf 1433735) (lf 109960223064088) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 8486367050803601473564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 8486529204579442917448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 828744804740546580) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 918834388870463542) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 1053952271081603112) (lf 16644513974) (lf 16644513974)) (node (lf 186922681647124) (lf 101165002874900) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 7674755344256643710998) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 1576312102422429726) (lf 7305577260705321746440) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244331) (lf 8781397866791225835556) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 7453277330577507614758) (lf 548871)) (node (lf 2617548835) (lf 954848888546885656) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8486403093894271664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556703776) (lf 7305604282303086018568) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9195012228) (lf 3539307) (lf 9195012228) (lf 9195012228)) (node (lf 90067113590792198824411146) (lf 1117009263874179096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 8121016361) (lf 7453151215494289850380) (lf 8121016361) (lf 8121016361))) (node (node (lf 10134659219) (lf 954848891969896476) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 8486484144393913319452) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 954868683447631936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1035953265466703912) (lf 12953559213) (lf 12953559213)) (node (lf 1745097) (lf 134702523793446) (lf 1745097) (lf 1745097)) (node (lf 3260685) (lf 7305676349792728727578) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3227975) (lf 828759099868315690) (lf 1597575)) (node (lf 3020202019) (lf 125351036780568) (lf 3020202019) (lf 3020202019)) (node (lf 125908377247941) (lf 8412697182392592056374) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7453223270889304653832) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 900805692213231644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 8412724209487914467392) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355992209000575352874) (lf 7305631306099873546252) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5704491029) (lf 109960491499560) (lf 5704491029) (lf 5704491029)) (node (lf 483379) (lf 954863182198259752) (lf 483379) (lf 483379)) (node (lf 53331750363153) (lf 9150621008329054142554) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007723) (lf 7453367392674450538516) (lf 1007723) (lf 1007723))) (node (node (lf 103914386186389) (lf 1117002666804314123) (lf 103914386186389) (lf 103914386186389)) (node (lf 1532063) (lf 8265006130714777223212) (lf 1532063) (lf 1532063)) (node (lf 122610379350219) (lf 111063023444042) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 7453232291282698944544) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 7453376415266868084784) (lf 2483200005)) (node (lf 30239321546787) (lf 1116992771199516696) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106405347334) (lf 8265006138411358617658) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876069) (lf 8191120055436793167880) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 85770966892568) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 7084387479601361141788) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 8486457146985404858440) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 909828289194442764) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632912558071889926) (lf 954857688331354156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639155) (lf 954868679756480552) (lf 12416639155) (lf 12416639155)) (node (lf 1745107) (lf 1103463281961631756) (lf 1745107) (lf 1745107)) (node (lf 2105583) (lf 7453232285785140805654) (lf 2105583) (lf 2105583))) (node (node (lf 6375612447) (lf 1117009265149542484) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 9150503889449974857772) (lf 12953460897) (lf 12953460897)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 7453376406470775062560) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3211615) (lf 7674737355146901635140) (lf 188423)) (node (lf 26940786663433) (lf 981894675969933336) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528713) (lf 9150539925943575281722) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 116557561364504) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8043681221830785957916) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 9150639012831959007304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909361) (lf 5903651739295679725588) (lf 909361) (lf 909361))) (node (node (lf 50031738740763) (lf 981884783653765174) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 1026932871938015272) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916693) (lf 1103490770692259866) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 7305631313796454940698) (lf 3293443) (lf 3293443))) (node (node (lf 35736342732825) (lf 1117015860944044043) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 9150638997438796218412) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 5682272789415183171592) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 828759099465662500) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 909828290939273254) (lf 286739)) (node (lf 11208532131) (lf 1035913683047514136) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 8043699250522946633782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821471) (lf 6125039683181291503624) (lf 17248821471) (lf 17248821471))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 1053962166686400536) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 8265060184905422045248) (lf 58829979623499) (lf 58829979623499)) (node (lf 827433) (lf 7231799293808627335180) (lf 827433) (lf 827433))) (node (node (lf 10403111059) (lf 1026906486276390940) (lf 10403111059) (lf 10403111059)) (node (lf 3288703017) (lf 8486529180390187106332) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 8486529211176512684116) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7453223277486374420500) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1035933474257109003) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542839) (lf 1117019159478976552) (lf 12953542839) (lf 12953542839)) (node (lf 2040009) (lf 1103492970789290026) (lf 2040009) (lf 2040009)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162443) (lf 936849888971980842) (lf 1335443)) (node (lf 3020201989) (lf 900814488306286616) (lf 3020201989) (lf 3020201989)) (node (lf 8412670172896167502018) (lf 8412724203990356328502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024067) (lf 6494001586253917896712) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136398098442) (lf 3375485) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1026906483658653724) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 9150611986836148224064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 7231862344203410636812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 116557561364520) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1035927976698888232) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9150621011627589025888) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 8191246162823429537812) (lf 2105589) (lf 2105589))) (node (node (lf 121506840682637) (lf 1035940071326973963) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 1103496271471706186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 7305703374689027883040) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 8781560002974881234992) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1008908577555300376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 7822320309438543102010) (lf 13893181639) (lf 13893181639)) (node (lf 130307497435301) (lf 7674638242969750470664) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 94567060045848) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 8043618171436002656284) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8412697192288196706376) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7453367388276404027404) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1116987274916986924) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 1035933474257109032) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794259) (lf 1103490769752735756) (lf 1794259) (lf 1794259)) (node (lf 2105593) (lf 909828289865531414) (lf 2105593) (lf 2105593))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 8634031084182186917932) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832738461) (lf 5682263782215928414216) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8781559994178788212768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 1053952271081603096) (lf 3288670245) (lf 3288670245)) (node (lf 5436416009) (lf 8634058113476532584506) (lf 5436416009) (lf 5436416009)) (node (lf 130857387704518) (lf 8781559980984648679432) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288473613) (lf 125353386082328) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8633977032190565351452) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8265123241897275113548) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 828747003763834900) (lf 1007735) (lf 1007735))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 1026937269984591912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003002017000365523092) (lf 1103490771094913056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 828752501724708890) (lf 3482023) (lf 3482023))) (node (node (lf 87045020344130017658339344) (lf 1053967666459263076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 14967070927) (lf 6272568599774962565128) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 936849888569327652) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7305793449980110340134) (lf 1106053)) (node (lf 11476983971) (lf 100059182333976) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 9150503894947532996662) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305041) (lf 7305631303900850290696) (lf 15101305041) (lf 15101305041))) (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 1035953265466703896) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 8265096213702441074752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991305) (lf 6272586616372495335436) (lf 991305) (lf 991305))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 14161240211) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 900814488306286632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750412365) (lf 9150639019429028773972) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 7305658332095684329492) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635348) (lf 954873081225707592) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953510047) (lf 8633895976193365557292) (lf 12953510047) (lf 12953510047)) (node (lf 136354475966664) (lf 1103490772168654896) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326223) (lf 7674755346455666966554) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3293515) (lf 8781541985277836836906) (lf 1089541)) (node (lf 125905692565667) (lf 1053936877918584856) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 8634103147273783115830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 9150359765465805717532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 8265060189303468556360) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 828753600296828940) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 116558232961156) (lf 126452897726504) (lf 116558232961156) (lf 116558232961156)) (node (lf 20669939748) (lf 954865381221548072) (lf 20669939748) (lf 20669939748)) (node (lf 123159329751240) (lf 9150639029324633423974) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007277) (lf 7305604289999667413014) (lf 2007277) (lf 2007277))) (node (node (lf 8117288054694580748428) (lf 1008922871206674439) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 8265042159511796252716) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253801626) (lf 5682227753418909384712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 882806692772347936) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 909835988728627270) (lf 11074117765)) (node (lf 819750800901554310) (lf 900825483422728216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503843527) (lf 8486403096093294919738) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 936849886690279432) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302667) (lf 102263641554968) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 7822284264148849655836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 8412724213885960978504) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943847) (lf 5682272796012252938260) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143619768329) (lf 900819985864507403) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 981894675969933352) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569875) (lf 720657312494387220) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 7674728322658879438870) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 8634058105779951190060) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690034719) (lf 6272559592575707807752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164741) (lf 3514795) (lf 22541666164741) (lf 22541666164741)) (node (lf 1400875) (lf 1008918473160097816) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9150611983537613340730) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 5903624713299868942348) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 136348770959384) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8043735265026314502172) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 6051252713483388846100) (lf 1007715) (lf 1007715))) (node (node (lf 102814874558611) (lf 1008908580441292858) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824107) (lf 1008926169741606952) (lf 12550824107) (lf 12550824107)) (node (lf 1827015) (lf 936836691678330912) (lf 1827015) (lf 1827015)) (node (lf 3211529) (lf 6494001596149522546714) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954589) (lf 1117019159478976523) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181763) (lf 8412580088802280210486) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070879) (lf 7305586267904576503816) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 7674755351953225105444) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8781415882289246978086) (lf 286725)) (node (lf 123158188531870) (lf 837755296490422296) (lf 123158188531870) (lf 123158188531870)) (node (lf 55530505183301) (lf 8043681236124437119030) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556818512) (lf 6125012661583527231496) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 1026937269984591896) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 8043681241621995257920) (lf 13490495625) (lf 13490495625)) (node (lf 843849) (lf 828743704692031500) (lf 843849) (lf 843849))) (node (node (lf 1543675923) (lf 864776899690758172) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 9150539909450900865052) (lf 1958063) (lf 1958063)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7305631310497920057364) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 900825483422728199) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 1026943867054456872) (lf 12953559227) (lf 12953559227)) (node (lf 14966907031) (lf 1103489671851704356) (lf 14966907031) (lf 14966907031)) (node (lf 3178765) (lf 7674593216869081333786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3342661) (lf 7674755353052736733222) (lf 1138823)) (node (lf 8338730055520019054755) (lf 116553870016536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 8634031089679745056822) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821409) (lf 6493992579054663139336) (lf 17248821409) (lf 17248821409))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 819740897712603164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 8412697187890150195264) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1946361877) (lf 105562176487464) (lf 1946361877) (lf 1946361877)) (node (lf 12886352044) (lf 1035922479140667432) (lf 12886352044) (lf 12886352044)) (node (lf 5436448841) (lf 8486529214475047567450) (lf 5436448841) (lf 5436448841)) (node (lf 25233924214) (lf 7453277320681902964756) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397517) (lf 1035937874786959432) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550856863) (lf 7527136367765052981292) (lf 12550856863) (lf 12550856863)) (node (lf 12765696389844703002650) (lf 1071953476592713776) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 6494001599448057430048) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 936849889374634032) (lf 1409392645)) (node (lf 1026915284114751620) (lf 981884780365135896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 7379562422871689527354) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15772442819) (lf 828755799051681800) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453707914) (lf 123154362793995) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 95119232770189) (lf 8043600157037493141532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 8043735289215570313288) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726117) (lf 7453277316283856453644) (lf 15906726117) (lf 15906726117))) (node (node (lf 30238650343447) (lf 136348770959400) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1053944574500093992) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 1103490769484300296) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 7674566193072293806102) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 1035944469373550603) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 7822338316140471222316) (lf 12953526449) (lf 12953526449)) (node (lf 14832853197) (lf 6493884492663606050824) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 7305793446681575456800) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 1071967774337515594) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1116998268757737496) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 8265096210403906191418) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663))) (node (node (lf 1695879) (lf 109960491499544) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 9150449837458353291292) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8634103157169387765832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7305586274501646270484) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437673631771) (lf 954863185621057590) (lf 32437673631771) (lf 32437673631771)) (node (lf 136352328261814) (lf 1117002666804314152) (lf 136352328261814) (lf 136352328261814)) (node (lf 1531270608053633044) (lf 1103492969312894996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 8191264178321450680342) (lf 3227907) (lf 3227907))) (node (node (lf 1826975) (lf 1035951068926492768) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 8634103141776224976940) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 7453151213295266594824) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 828755800930730020) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7674638259462424887334) (lf 155659)) (node (lf 2885984291) (lf 981870486713761816) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128261) (lf 8633977046484216512566) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212113) (lf 7453178234893030866952) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 109960357789828) (lf 3244399) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884478223274941366282) (lf 1008926169741606936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081294923) (lf 8633977051981774651456) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912811049) (lf 7674512144379207122956) (lf 6912811049) (lf 6912811049))) (node (node (lf 10403094675) (lf 954848892238331932) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 6125057704176870785044) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 1026926277217255488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 1053967664244621352) (lf 12953559197) (lf 12953559197)) (node (lf 2040021) (lf 101166210834470) (lf 2040021) (lf 2040021)) (node (lf 3293453) (lf 7453250302382673575962) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7453277332776530870314) (lf 1204363)) (node (lf 3020234789) (lf 126450682626072) (lf 3020234789) (lf 3020234789)) (node (lf 117111747289221) (lf 8486484158687564480566) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 954848888546983964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992207350703931434) (lf 7453205258689818394636) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5704425477) (lf 112159246352424) (lf 5704425477) (lf 5704425477)) (node (lf 3959873587) (lf 981884780365135912) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9150639022727563657306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707))) (node (node (lf 103914386186381) (lf 1117002668079775816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1499311) (lf 8412580083304722071596) (lf 1499311) (lf 1499311)) (node (lf 121510733439131) (lf 114361558327376) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408153) (lf 7674593220167616217120) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 7674737344151785357360) (lf 4630683653)) (node (lf 30239724216359) (lf 864793387331960856) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106338197510) (lf 8412580091001303466042) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 828759097586614280) (lf 6778560549) (lf 6778560549))) (node (node (lf 647185) (lf 85771235328024) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 7379535384781250838556) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 8634031099575349706824) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632915856673923078) (lf 1026915282369413164) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957911) (lf 981890277923356712) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 2105567) (lf 7674593214670058078230) (lf 2105567) (lf 2105567))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 17248559265) (lf 8043735273822407524396) (lf 17248559265) (lf 17248559265)) (node (lf 15101304989) (lf 7453115184498247565320) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 7674737335355692335136) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3244383) (lf 7674755369545411149892) (lf 319495)) (node (lf 3288670247) (lf 1008916274136809496) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 8265123232001670463546) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526567) (lf 8781541966586139164680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354269830) (lf 119855827861528) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3154468903) (lf 8265042150715703230492) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 6051225691885624573972) (lf 7449747505) (lf 7449747505))) (node (node (lf 50031738707987) (lf 1008906381418037302) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414197357163462698) (lf 1117004865827602472) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832804037) (lf 1103492969715548186) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 1117015862219309152) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 7379535399074901999670) (lf 15235326147) (lf 15235326147)) (node (lf 1843423) (lf 5903633718300100444168) (lf 1843423) (lf 1843423)) (node (lf 3522861) (lf 7453277329477995986980) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 936849888703545382) (lf 548883)) (node (lf 11476967587) (lf 1053928081825431576) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 8265060179407863906358) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321377) (lf 6493974564656153624584) (lf 15101321377) (lf 15101321377))) (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 1117012562409111576) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 8412634137495366893632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121000009) (lf 7453160222693544607756) (lf 8121000009) (lf 8121000009))) (node (node (lf 12013723795) (lf 1035913683047514123) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 9150611967044938924060) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 8634103163766457532500) (lf 16040714439) (lf 16040714439)) (node (lf 134155586912434) (lf 6272640663966070390804) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 18143888236557) (lf 1035933476740448320) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542831) (lf 1117021358502264872) (lf 12953542831) (lf 12953542831)) (node (lf 15101239497) (lf 909820591472197674) (lf 15101239497) (lf 15101239497)) (node (lf 3244303) (lf 7305793443383040573466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1071957877793341482) (lf 1597587)) (node (lf 6778363941) (lf 918828887084204056) (lf 6778363941) (lf 6778363941)) (node (lf 7822338331541218279556) (lf 8486511180285328752694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181459523) (lf 828753600028393480) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 1035913683047612444) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 9150620994035402981440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 7453223273088327909388) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85771907383428) (lf 119856096297000) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824099) (lf 1053942375476805672) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 9150639026026098540640) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 7674755343157132083220) (lf 2105581) (lf 2105581))) (node (node (lf 103914386137229) (lf 1035940073810214988) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 7527172396562072010796) (lf 175926222913568) (lf 175926222913568)) (node (lf 120410684874907) (lf 1103512764549021776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7453277327278972731424) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 891820490707484740) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 1026922976333217816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 8043681238323460374586) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 882806691161735176) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647199) (lf 94567328481304) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 8264979100320919928860) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 8486484168583169130568) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960551) (lf 7453376395475658784780) (lf 7449960551) (lf 7449960551))) (node (node (lf 819742003734659206) (lf 837769595577647158) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388631) (lf 1053947873035026472) (lf 12282388631) (lf 12282388631)) (node (lf 1728707) (lf 1103492968776024076) (lf 1728707) (lf 1728707)) (node (lf 2105569) (lf 936849887629803542) (lf 2105569) (lf 2105569))) (node (node (lf 10805829783) (lf 1117012562409111559) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265136760400524181660) (lf 5903624711100845686792) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227943) (lf 8781587015776552484896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 1117002666804314136) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614661) (lf 9150566947541339553850) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857387704486) (lf 8191291192222633558024) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957261) (lf 125353654517784) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 9150485866255372320796) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 8412697194487219961932) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 1116992772475125814) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107371) (lf 1035944469373550632) (lf 12685107371) (lf 12685107371)) (node (lf 1827027) (lf 891800695404544032) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795))) (node (node (lf 87046200935750735069642768) (lf 1117018061242564708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 7379562420672666271798) (lf 15235375299) (lf 15235375299)) (node (lf 1827035) (lf 6493929528659879837704) (lf 1827035) (lf 1827035)) (node (lf 3375413) (lf 1071957877390688292) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7453367402570055188518) (lf 1138821)) (node (lf 12013854883) (lf 102258474024984) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 8043735279319965663286) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 7453205256490795139080) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155211) (lf 3424627) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 1053967664244621336) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 8412670166292385923136) (lf 120410416455883) (lf 120410416455883)) (node (lf 991273) (lf 828747003226963980) (lf 991273) (lf 991273))) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 954857684640038952) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 8412724223781565628506) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 7453232284685629177876) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635340) (lf 981894679258415176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581239) (lf 9150404810258172526636) (lf 1581239) (lf 1581239)) (node (lf 1794139) (lf 1103492971191943216) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 6125057710773940551712) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7674755355251759988778) (lf 872488965)) (node (lf 125905692565637) (lf 1116987273641295896) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 9150611981338590085174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 6863008536317934354460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921869) (lf 8412634141893413404744) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 7305658327697637818380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954848892909928580) (lf 126450682626059) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669939732) (lf 981886979388424232) (lf 20669939732) (lf 20669939732)) (node (lf 123159329734856) (lf 16443179131) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007261) (lf 7453178242589612261398) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939732) (lf 1008922871206674443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 8412616112101741101100) (lf 175926222913568) (lf 175926222913568)) (node (lf 990912328639266970) (lf 5903588682303826657288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 891813892027105312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 936857586492899398) (lf 13221601413)) (node (lf 1035923583015338118) (lf 954868679756480536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 8633977048683239768122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 999900281473581064) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433739) (lf 102263909990424) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8043645193033766928412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 8486511190180933402696) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411994799) (lf 5903633724897170210836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 900819990360948790) (lf 18143619751945) (lf 18143619751945)) (node (lf 12886417590) (lf 1008916274136809512) (lf 12886417590) (lf 12886417590)) (node (lf 1744981) (lf 1103472078591655956) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 7453376400973216923670) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302683) (lf 1026943869403299936) (lf 1302683) (lf 1302683)) (node (lf 9445602263833815416992) (lf 9150566939844758159404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913153249393756454942) (lf 6493920521460625080328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 7305658340891777351716) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3424613) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841543503907) (lf 1026932871938015256) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455614601) (lf 9150620990736868098106) (lf 114912455614601) (lf 114912455614601)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877))) (node (node (lf 3288604689) (lf 85771235426332) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 8265096193911231774748) (lf 1433771) (lf 1433771)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 6125039689778361270292) (lf 1007699) (lf 1007699))) (node (node (lf 120407060603027) (lf 1026922978950807610) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824091) (lf 1026940568519524392) (lf 12550824091) (lf 12550824091)) (node (lf 1826967) (lf 1103478676735262756) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 1117019160754192486) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692867) (lf 8633941017687197483062) (lf 46734143692867) (lf 46734143692867)) (node (lf 1827023) (lf 7453160220494521352200) (lf 1827023) (lf 1827023)) (node (lf 3506485) (lf 6494019617145101828134) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 828759099599880230) (lf 548869)) (node (lf 123158188531868) (lf 864776894657298456) (lf 123158188531868) (lf 123158188531868)) (node (lf 42336097181701) (lf 8265042165009354391606) (lf 42336097181701) (lf 42336097181701)) (node (lf 193520556818464) (lf 6272586614173472079880) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 79791760605869319544422404) (lf 3457387) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 1035944469373550616) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399305) (lf 8265042170506912530496) (lf 14027399305) (lf 14027399305)) (node (lf 843817) (lf 7231790286609372577804) (lf 843817) (lf 843817))) (node (node (lf 1812111379) (lf 900805696441352220) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8265123215508996046876) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8634058127770183745620) (lf 14027448519) (lf 14027448519)) (node (lf 13651140118577370775602) (lf 7453205263087864905748) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 6862900449933387776138) (lf 900825487650652224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 1035951066443415592) (lf 12685107373) (lf 12685107373)) (node (lf 122059885166742) (lf 909817292937314340) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195149) (lf 8781397861293667696666) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3162439) (lf 8191264187117543702566) (lf 1204359)) (node (lf 1351717) (lf 119852807553048) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9150539923744552026166) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 828752500516749320) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 837755296490520604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416439491) (lf 8634058116775067467840) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355992209000575549514) (lf 828750301761896460) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 46731190542357) (lf 105562444922920) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 8634103167064992415834) (lf 6510223437) (lf 6510223437)) (node (lf 17249018041) (lf 909828289731313684) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682651) (lf 1117002666804314119) (lf 121506840682651) (lf 121506840682651)) (node (lf 1532087) (lf 7822284272944942678060) (lf 1532087) (lf 1532087)) (node (lf 12765696389844702937114) (lf 134703329247300) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 828753601639006240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 1071957878195994672) (lf 2483134469)) (node (lf 125355869642884) (lf 1026920777309929496) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 7305676339897124077576) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 126452897726475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 8412535038512355262492) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495237412451287052) (lf 8265096218100487585864) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 882806691430170636) (lf 15906726093) (lf 15906726093))) (node (node (lf 84022336846697872777953286) (lf 819749699509993516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396180759362289702) (lf 1116994970222805032) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6107586627) (lf 1103492968507588616) (lf 6107586627) (lf 6107586627)) (node (lf 1153055660864929980) (lf 7453223278585886048278) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2214846491) (lf 1117009263874179079) (lf 2214846491) (lf 2214846491)) (node (lf 12953526433) (lf 8412634126500250615852) (lf 12953526433) (lf 12953526433)) (node (lf 14832853149) (lf 828739306377019400) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 7453367399271520305184) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3539291) (lf 999913478834339920) (lf 1105927)) (node (lf 22542605918217) (lf 918844280247222296) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416071) (lf 8486457139288823463994) (lf 5436416071) (lf 5436416071)) (node (lf 65428391780423) (lf 7453376393276635529224) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433759) (lf 112159246352408) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 7527172387765978988572) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 9150611991234194735176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1076488969238724782) (lf 7453160227091591118868) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 32437539397651) (lf 954863185889493046) (lf 32437539397651) (lf 32437539397651)) (node (lf 16644571321) (lf 954875276826345512) (lf 16644571321) (lf 16644571321)) (node (lf 186922681532436) (lf 1103492969447112726) (lf 186922681532436) (lf 186922681532436)) (node (lf 3252619) (lf 6272613645666841002010) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 1117015860944044039) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 7674512142180183867400) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 882806693175001126) (lf 286731)) (node (lf 3422855203) (lf 1008892084880637976) (lf 3422855203) (lf 3422855203)) (node (lf 97926090784102505085681668) (lf 9150485880549023481910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 7674539163777948139528) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884532267570048622602) (lf 1026940568519524376) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829174317131) (lf 9150485886046581620800) (lf 58829174317131) (lf 58829174317131)) (node (lf 991333) (lf 8191020978444014092300) (lf 991333) (lf 991333))) (node (node (lf 12013707411) (lf 981870490002604060) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 8412724189696705167388) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 8634085149367948017748) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 6272631656766815633428) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 1117018059967332392) (lf 12684992669) (lf 12684992669)) (node (lf 1843401) (lf 1103492970520854566) (lf 1843401) (lf 1843401)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3293511) (lf 891813892698193962) (lf 1335435)) (node (lf 55528357437477) (lf 128649974317080) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 8634058111277509328950) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 8781388844198808289288) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 981870486713860124) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245323) (lf 7674566187574735667212) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 83418980732527781374738436) (lf 112159514787880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 1008906378532012072) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 8634103170363527299168) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 7453376399873705295892) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 954875280248963148) (lf 88521223348365) (lf 88521223348365)) (node (lf 1499295) (lf 8486367059599694495788) (lf 1499295) (lf 1499295)) (node (lf 122610245066955) (lf 1103492972534120516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 7305676353091263610912) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 7674755358550294872112) (lf 4630814725)) (node (lf 56628540153895) (lf 900822184887795736) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512067) (lf 9150449853951027707962) (lf 13490512067) (lf 13490512067)) (node (lf 1603336999258325028) (lf 7305703361494888349704) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 9060024344) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 7527109337371195686940) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9150539933640156676168) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1071957875780075532) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256632915856606773254) (lf 1035922479140667403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639143) (lf 1008911876090232872) (lf 12416639143) (lf 12416639143)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 1958111) (lf 7453250300183650320406) (lf 1958111) (lf 1958111))) (node (node (lf 6375596059) (lf 1026940570868416602) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 8265096202707324796972) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 7674755349754201849888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3277151) (lf 8781560015069509140550) (lf 581639)) (node (lf 2751782921) (lf 1026930672914726936) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 8412697184591615311930) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 7674755336560062316552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 119856096296984) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8412616103305648078876) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 8486457149184428113996) (lf 1695823) (lf 1695823)) (node (lf 663601) (lf 6125012668180596998164) (lf 663601) (lf 663601))) (node (node (lf 85231410240267290920763402) (lf 1035927976698888203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414197357163462682) (lf 981901273039798312) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832803989) (lf 909811795379175450) (lf 14832803989) (lf 14832803989)) (node (lf 3416479) (lf 7674566195271317061658) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293661) (lf 1035953265466703883) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 7822257256844736544822) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 6051207670890045292552) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 882806693040783396) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 999900283486847014) (lf 548899)) (node (lf 12013838499) (lf 1116978477548142616) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 8412634131997808754742) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490641) (lf 828750301493461000) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 221195) (lf 3539313) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 1026943867054456856) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8120999977) (lf 7674521151578461880332) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161207443) (lf 1035913685531148316) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 9150620974244193681436) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 6494001592850987663380) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542815) (lf 7379517379178834346028) (lf 12953542815) (lf 12953542815)) (node (lf 16711950549) (lf 134702523875376) (lf 16711950549) (lf 16711950549)) (node (lf 3260687) (lf 7453367395972985421850) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3244363) (lf 7453367404769078444074) (lf 1597603)) (node (lf 6778298373) (lf 981879282806915096) (lf 6778298373) (lf 6778298373)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1053928081825529884) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 9150639008433912496192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 6272640659568023879692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 954848892909928580) (lf 123154362794024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1116992771199516712) (lf 12550824083) (lf 12550824083)) (node (lf 114912791199944) (lf 9150621013826612281444) (lf 114912791199944) (lf 114912791199944)) (node (lf 2105565) (lf 8191264177221939052564) (lf 2105565) (lf 2105565))) (node (node (lf 121506572181645) (lf 1117004866834595916) (lf 121506572181645) (lf 121506572181645)) (node (lf 21475369008) (lf 7822320301741961707564) (lf 21475369008) (lf 21475369008)) (node (lf 999920078253867210) (lf 5460866824533992112136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 7674638256163890004000) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 909834889216999492) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1035930175722176536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 8265042167208377647162) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 891813890416492552) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647215) (lf 100064618266648) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 9150422815860589019164) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 8634058121173113978952) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 7674755338759085572108) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143619768341) (lf 900819985864507399) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282290327) (lf 1116998268757737512) (lf 12282290327) (lf 12282290327)) (node (lf 1728659) (lf 909804098797781004) (lf 1728659) (lf 1728659)) (node (lf 2105537) (lf 7305793441184017317910) (lf 2105537) (lf 2105537))) (node (node (lf 1319071) (lf 1117012563415990362) (lf 1319071) (lf 1319071)) (node (lf 141300197695665) (lf 8265123224305089069100) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826911) (lf 6051198663690790535176) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 6272640672762163413028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 954875276826345496) (lf 3288670217) (lf 3288670217)) (node (lf 13490512069) (lf 8486511182484352008250) (lf 13490512069) (lf 13490512069)) (node (lf 127008761233574) (lf 5534689831825006821388) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 2214731785) (lf 126452897726488) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 8486421093999130017820) (lf 1450159) (lf 1450159)) (node (lf 7449747535) (lf 8634058123372137234508) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 900822189384204346) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 1053958868151468072) (lf 12685107355) (lf 12685107355)) (node (lf 1728711) (lf 1103492970118201376) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 7453223280784909303834) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 1053968763756265483) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 7527136373262611120182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 828744803935240200) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 7453367401470543560740) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7453376409769309945894) (lf 1204357)) (node (lf 15235080355) (lf 105557411561496) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 8265096208204882935862) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 7674566185375712411656) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 1117018059967332376) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509478091) (lf 8486457142587358347328) (lf 129206509478091) (lf 129206509478091)) (node (lf 598057) (lf 7305604284502109274124) (lf 598057) (lf 598057))) (node (node (lf 1220629) (lf 94567328481320) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 981879282806915112) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465225) (lf 8486511200076538052698) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 6494019607249497178132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279038238836817932) (lf 1008916276754251848) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581231) (lf 7379535393577343860780) (lf 1581231) (lf 1581231)) (node (lf 52232909840411) (lf 909823890007081008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 828752502127362080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 8191264189316566958122) (lf 1409359877)) (node (lf 94569074278532) (lf 864791188308672536) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 8634112154473037873206) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 8191102041038283653128) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907278172292) (lf 3539325) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 8486421118188385828936) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 7453232280287582666764) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 116558702747780) (lf 126453166161960) (lf 116558702747780) (lf 116558702747780)) (node (lf 169328146415636) (lf 1008908577555300392) (lf 169328146415636) (lf 169328146415636)) (node (lf 1728595) (lf 1103464381204840456) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 828750302432985110) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939724) (lf 1008922874092453972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559225) (lf 8486403088396713525292) (lf 12953559225) (lf 12953559225)) (node (lf 999919527894007962) (lf 6051162634893771505672) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 909828290536620064) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1071965575314260038) (lf 11074183301)) (node (lf 1035927981061849222) (lf 981890277923356696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1071957875511640072) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 105562176487448) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 8265006121918684200988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 8634085142770878251080) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 6124994653782087483412) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261025489527685128) (lf 918834384642424839) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136352328261814) (lf 1026930672914726952) (lf 136352328261814) (lf 136352328261814)) (node (lf 46734814781461) (lf 747678910258659348) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 8412724198492798189612) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 828743704423596040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 7453232293481722200100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 1117004865827602456) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512009) (lf 9150639005135377612858) (lf 13490512009) (lf 13490512009)) (node (lf 6913040457) (lf 6124985642184786214924) (lf 6913040457) (lf 6913040457))) (node (node (lf 5436088337) (lf 774704907143184412) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8412670146501176623132) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 9150621000632472748108) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 6272613642368306118676) (lf 1007667) (lf 1007667))) (node (node (lf 120409073885339) (lf 1035930175722176523) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550758555) (lf 1035947767908483112) (lf 12550758555) (lf 12550758555)) (node (lf 1630359) (lf 792723702625468452) (lf 1630359) (lf 1630359)) (node (lf 3260681) (lf 7231871359099246788634) (lf 3260681) (lf 3260681))) (node (node (lf 105563922088092) (lf 1117021359777448042) (lf 105563922088092) (lf 105563922088092)) (node (lf 46734412128323) (lf 9150449851752004452406) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826975) (lf 7674521149379438624776) (lf 1826975) (lf 1826975)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c404651e580a242d28f1c79701b1478602a90b4811b163c04651df8a0e03b28eec50901d91e7e447879ea26f0f9489b51db904e1de28ecc7b51051475e0c881fe84ab095406c51d585da446a8e9c829106b22c441a51d181420bcc07644b3814612ca8e7c06901b21e444578779010a001488e44b7814612da8e6c07505ea03b28e5c46f0a5947260758320a38f00f405851c5840a18042f051c38efa1f8a8d9c0f909f246ca8dfc4f100d20f948df51c180d246fe2348446a37b03e427f866523651e5606c87950efa02128ddc6230a751e6e3cd80d8a3730abc19051b78ae2166a0a4c06902b605228dac77d109546ce13b846b0ecf01a43b351b18f22036288ed11d04a5226e45b889b0e0d46be26c83e70ae210d28d6c05f0269455e03482670082020289dd13b0ef1004e0ad80f704d60ba4009515180d2010c2388082a2530ecc191401380d21ea443887d904a2004c00291288f5301a43c087a922ad09568a88254a357039c19151a9855e0c7a8d3d141063d44d600c80d9226a1d8a8d2c8710fcd468e10a82dea343042c8bf4831902220c28cfc3c50645467602d82c52337085411f51998f2603628cbc19103e546568ba81f2a28f084c8a351938efa1e22889c07522250a2e04c828aa3230bdc16d518f86220ef2403c8b7100d463644787e48f1f213c408878ea3171f9c438878ca3130b3418f516785ea0c8a581c09d059a459a544c8a7102d285650a812502522c0a50aca89025628523b5c8710ed5461e1668320a30b0bd412d48b58e62229445b88b48fbb1fec44a87dca2270bd4889512da25a1f8a42fc8b710bd435618c83b6914f22a445347998f320362429c8b710a52016195833c8fbf1f7c86a831a8eef0edc3bb8804a3070cac19d51818a1603b28bfc07303c20d440aa517d878e07fa8b8c32b22e145ee14680d9226a1f828bcc8af0fbd45de45087d4a2eb1f243bec8a10ef945a6036826b22d145ce0358148a29b01ac8a65171867644041b7516f918220128b6c623040945ae02990a6a2d300fc040478791621e1a845c7070e62422c44c516780b602fa8b2c09900da08448ad828d0fa71f4c8b1c8b10fc145468a887d4a2c301b48ad514b813a014405f476d80a2014c0e047618fa21f643b0876d0ef220bc8a5482b8f2a03623b3c0d90f221e543b087670ef220ac8a5d14b0109457e450882aa2bb1f64438882ea2b70844129515987ca11328abc0810006051a8aac0ad06361e1c45887f08117014c045515381461414076514fa29e03623d2c8a10f4945464508794a29f1e5c8658146a29b03643ca87670f4a053a3f9c76d0fe5452e0038446a22f02740d79116a29322bc3d0513180d644c28a3c301228b01d41a7825aa287223c3dc5141876607ca892d1250fa144fe0e68146a27b0c041ac513b8ec21e840a45139915e1f423dac8b10f69209e4578826a26f03643ca87671056111289ac8b10f2520e63dc888f107144ce3e281f4a2330ecc27781f301b244643e2418b813e062a898c109225f03643ca912d8ece1e940a4512b821605523d3c7a7111e1f5a894c1470102449e3d09125915e1de23cec8b10f39091e0508246a247065447f50c181464302890c76d0fb1447e028808aa23b1f6406c876d0f31091e17e82a8848309040108246831f027c0c7511b842209420c7c113031d1fbe18d80d90fde44664578790a22f016405f511580ea0c04889c21304b544462b8813a912701d4180821304b91dce3b98892a21f0bdc852510d804600dc11f509f80ae427a459c8b30e61442e04f818ea20344044025109843a087c38a510782d2066a3fbc8b70fed441618383b68eeb21e43ba881b0771204e86180388eef1ddc409510383e20ee2400c8c110011fe63028853116e21d23b8c7f907721dc440b510191821fd287fc33d218b1cc486287f8a1fb0ee487dc8150edf1dbc45a8730913b227438348559152215287cc1190e291ebe3ba87aea1ef219443d880ca1eb214442ec8c110b943ce3de90f191521fe2877c22305fe0a9a84ac709212943b61c68746a1d70bf415250e985f60a9a873c5cf0d9610ac27150e58c0a229c4548876a1c71d4c39450e1803e00d421a50df842e08541c150dd8706436e050821505fa0a9a161c21505860a9230fc3ef0c3d4366051850d07de12da86bc10b0269435645787eea1a70e1c1c150d18eae433e1c58746a19b20b4865c88f0f4d432606f80e50071431e398887d218b22a445c50c3842e086438a50c18a1e12da85fc071090e023285ec1d503fd42ee28b80eca173172c27450b783aa080285ac071011542ce0388485011921a64578868a163042c09b50af8b9613b2856cbb3070e313a855c6192153142429d50a780e2023a852c3d50645428e2968827115e212230fc0a30a1a12ba30bc6270c3e1d1a306c6170c1a1d1a84ec0a307d24272850c50700ee11d41f3845ca13f01c4241808ca13b132c28284aea1371cc41db88b5116e205284cc5d3071e1d1a84bc70b212b0e34849c5d30e8d42463968493211f168c846c73110ba422e46088b2a113086c15250878e5a124c35550858572420e39887eb112a22ea840c70b0d9e41fe2e58746a0fb1cb424985a88a6314c4076507b8e3e1c922a8c54f0aa200e283cc7250df20cea83bc72f065a0db283ac317057141ce292852919f5) (ReplayFast.packedGroup 6 0x489e26c80c2a3eb0f9c21c483d80b202fa3d4c2e7038e03f40ad87a9068602648fa8081000a20f43e851f585ce071c07e815b0f520d0c3c087f323e948961e4875306c1470e1068041051a470c0404d9180d203f40e38d9105ce02640c9815d020e00fc04087790ef61dfc3e788330f3a1f2c0b8812f03ea1504911c5d9211d48860048fab23ca3afc0ca82e71f5603f475f82b3204f486c813521f940228bc50c838f243b1b2416f521b808e08348c5c0ad23160a3290bc35106b9363e04c82b1041a1f42004c2e71b1e3afc15980f30012485c90352198f4a45ca90bd1df1e3a065c02280ad0f0a45e4146820d204f47847ef40099d7e03cc15982e70132485c7ef92191e3a065c02280ad0f121e143be9179051a00248f08e3b010205647a5857d0afe409c80f81cf09fe20ca90cd0131d7e485c7ef81d7078e46848f08f4b1c76073401e806b01e60acc173809903fe08140c880ad0f121e143be8833010a147c3119024a42f03cc15981e71b2202641069215a1fa1f42909c81d0771363e6c791e5240f09dc71d4d8fa40e363c80943ed87da0fac38a521180b60b5c27080c2a41f016c16b80c30d8e28ec531c31714c51ea63d4913f234a432c146877f000a02026c7c34303ae363c1a887f11e963c748f28e3b01f2056401f920d8102449c89f5207a3ca38ec13b901323ca38ec07c81d71b1e481c3f88f1ca40f0f1c0eb81ff040a06c49038f4b241745fc08a838307620c14904c7550bda1d42903c03f020e07340ac92058102480e3bc91f1a29245ca8efc0532169472e45c91c790f218128e0c4c3237b211445c51b38a82100c2b051b18fae432c0a7518da2ee47528b8c15b227d459629d88710a6d1fc602c81af0fe145768ae8446a2b304048c6512d83a244b28aac1cf22611f4617387d0a23b02548aa48c180da447212ac06d04a922fe04d91b2917b0ba48de476180de1d8245dc0fb239522de27d9158916307248f848af80ee477a0a4c1c90291004e0e48012915313cc8e048a1812a471a44ec2ed22c922563979170911f017c11f408580d20212040c0690101021e0348086810701a4041408980d20222355c72b0d551ab639586ac8d531cac35446a78e561a9a2d3c72d0b4d168e39685a282df025c0b7425180da0942058c095016102d604a80b4851b02641464171812e05c20b9c09702e511260378448888f01bc22340ad812a02b224bc09b092d11160378444889b01bc226444b80de112a12bc06d04ad094e0368252829f01ac0a7414b80d6052a0a6c06b0299051e0358146892b026c24a449981361262057c095015d02ce04a80b2910f149c261429181320a4224dc09b09350db6397836c8b531cb42d445a58e5a16921b9c72f06e50dc6397837086df1cbc1b7428f81320a3a045c073011521f6454889c90f722a443e4841916e21023b2c8a10ec920ce45791b08ebf22bc3af481f915e20ca40ec81f1039203e40f880e8fff207c3ff47ed903e1fb23e1c81f0f851ec640f87b090f321ec43c486590f6219242cc87b10b1211643d88448f8321ec3e04883912a221a421c895108521fe44a887e8ed323043b448739182220a408c81110e5213e408884e904b2044412486f911e21ba3e5c88f0f951d8e4588762904722c44114731917e1cc245cc8bd0e61227e45d8730913322e43984707913e1c1a3b4c8990e0d00663b480188ecb1d9400c47638ec600623afc75f0031110607b80690881475603691d4a27f0424035913ea403071c900518580ea46128cac1d722f943be05090eea1d3028487450eb814243aa871c71721c50b0e05082c2895f028c25740c7813a031a061c09d0185195e38c865684b701d412d44b1814612c225ac0a30969098e03a826284bf01d412f425d80ea0972130c07504c10ab605082ac854b028415242a781420a9a154c0a105514226050908885570284155445d80ee11720aac07302a9024603880908183027406040bf813a02fa062c09d0189195638c86548cbb1c6432e46598e32196232dc7190cb515ce38d85728e531c5c3944189813e06220c3c09f030d063604f818ca2d3015c859515b89ba1d1a88dc7550e8d1f7e18291808fa31f7c14647b384d603f40e38211012e0ba4036810702ba064c01f91690ef222bc3af87b30fa20064900817122b6446c319854706d61c8484547938d961d1a3c8c073223d11068ca808081b313fc06c911d0f221e4c45788b10ef21d8c0428441003144ae039912aa403025c083819302dd47fe3228038a3fb136429b51fb8ff61fae44a87eaa3f303e48b4487189ba185a3f8c09d018202fc0ff81bb0d9e0e2c16d41bb813a030405f820103fe1b3c16a875d20fd06e60dd8745037108e603682390fc51f9e3f3819503263a2a3f3cead032e3c1a3f0c28d0fc21f9c45888710fe21e3418d80ad0766475a8fbc2b305623ad28fac83d063547ce1ae8fbea3cf1b3c27147a1821207343bc88af0f42052289dc0f900da44ec8b4518da3ce180c3c888af0f8a0c5c0fb483d87660d723ecc1d90c2a08023dcd18d0f711f56408883c8f9f22bc3d9423991421f3c3ea82390cfa094a3b5c0190ed61f628f8c10502ae051a8f7c09f03be47728f6c2f5064147ae10982428f2f03643cb888f10de1772047c07100aa023a2d0c5a1211547a6289867aa3cf040427a80d8811b)) (q (ReplayFast.packedGroup 6 0x3f40e3806d05ce02643f2916322861f2c8cc91e51bca064c08381f502e207cc91585d9076638ac738920f0e9e1afc5174d79801209b406c44e18f3246942704871805208fa270c313051903660048211013221c407c80d909c235e475682b3242948a6040803d1d95456e108913922f2094414883431f8f0da41d844e181b221c400484e103ae03e410882e703763b2c0eb806d01320f1c8d082051d2a18040e686230c2a3b5c76c84f523c635de43785e08fc303e410882e7113a0a343f18685245113860eb80d910e2002410881bb1d1613841a191d522421e048fc8ecb02b20d4474a44e18012084443881d7037603649248eca837703e41738099056600f43f040d9837603647df4239a242456a06cc1bb01320b9c004821110e203e427080d91e0e46847a181cd021248bc07481e51fa2493c02c8d7701f208e40da81b724c2030c7e38fcf1ecb13747b24fc79aee03e4108806d05ce026427a8799105646943be828d05623e8c912874724223f1c021846f01094986108806d05ce026415780bd051a458c8cc84ff09ea3f2c7e7847b0a6d48be8d08f4302120734917924f868646c48ea522fa3423d0c02c8d77013a03e411c8191036a06dc91782af0562030c7d19231a44a1d1c3658240a45f04240e6821100da0b9c04c889d051a1f443f291630766450c8cc816f24620da407183b0847301646bb821105ce02fc41e82af1f460a34020823881b301b4083803f02b23d0c2bf857d1f963f440e780d889c306ec438800909c23efc8d08f430f4e0d0c92e922f1f454936901923788e60222917c05b1aee20f40da81b71ff2030c9178f648f7305bc3dc8290a45f1b1c5174ff985ae3d9241ec05b107a030409f82d705aa173c7b2d2250e8d13860dd887124ba3e8c02d8d790012084403682e701323c1c08391f9007e1de43bd913922f21d7c3ce825122c20a3414886330e420abc1b591f3032202fa0ddc87101f20024108809903ae493c270923703ae03e4108806d05ce026479381591ea636a49158ff100b648bc0dd81b31ff2081430086230c2a189483090630e8e073c27a82d7242220cc0618f6520ad3fe60eb805b037606cc917809907660f343e88747055e030c3658579218609127b2c849097222ea6b3c343010a359689291d489c3075c07c806d05ce02641e3820503fe17340d781b11ff2482c6b2805b09c1359601f81591ace188c30a86251ec63d943a381cf09ea48447ac882b08de1df404244e19aca3b9c31186251e6a1d1c92684b91aca18040e686150c4a3cdc3a384f509c220cc795884911753fe60eb83c7040a08441738ff90ef244e48bc825105220d0c1b483b1060a1d5430a87509ff3075c1e381ff035e081431180f924c200fc0ac808524c6499423482b11e8e15fc7fc52658d0a2272931d22b1ff5498607c8f131e6a0ac4020889d010a197c376845f08de11a479c8f2b1e5e497e28a925587ce11728f9d1f3025d493e0eb925524be016c92e821100da0b9c04c8da91b561fc40dd8f270322493a92fd2551fe2497607c82e70562470a92ac1d704220b9c1e3820503fe17340c881af0362361c90792550ef244e412883430eaa1d1c38b8360a4ab483c0ff81b1035e08142e691f91aca363e31287469b0f084403682e70132363c1588f131b0e493e08391f9007e1de43bd913922f21d7c3ce825122c20a44319812f0e420dac8f9d1830a861da43fa4d8f81f2084417391c3051a3c4c3f1877d23f121c6004821105ce02644388d8f1d5a0acc07991f29b1f363c0798dcd1d96084417383c723c247dc14687e3246b45dc92a4d8f84220b9c04c8d8f1b9a0acc9274d8fa46a47841088d8f1b5643f291ac21105ce47848ca91f703220a348d2878d216a00ec02980ad1d1648ac75a487190e248d28c6d18d0fc521c6438810123ca39bc72c81d724b70f1c8b6525987624946182875090e3075c00491e51a8e1fc46f2922b1c56016c92882af018621c472c5257860a03b427785170f32073c7384871a45e351c0eb83c7040a21c473792571bfa482e1a8920aa4af0f1c108806d05ce02640e686151ce213d43cc912124ab0944929c34306b9494610882e70132493e14687d10fc60ecc8bb825106860d7472c524d85ae030a3b5c66507c21dac8b0524b87c2111a924c3c706b9491e1b480eb0761491626e80c2a48736a43a3866320cb1d2c83252418d920b6a8f9c28d0fa21f8c1d9917704a20d0c8f942dd9d5a1f9c16e8f06a47f073491ec10922e548ee18292398a2a03b26c7c0991b1e1f441598eb485bb011405642d985ba1d0c16c5237a22e06bc15787d1076607fa91ad1e51c3948ce11f82190d8148c627786d701da0c147e9522b84220b9c158922b051948be02d82d5036202fa916d0cb22e548ae10882e7009608e2910d0c70c9d456e27f87989f57359c8ad8f628f4f47543d3913e9e970c1407647a9820e07348b9400980123eac7a587a8a40f04249104f4b9e96481a910c7a50291409e08887149e970b9c07e91e51d7e0acc0ca90269b230ecc1d847a980123eac07e92211c761ea475f82b3032a00f4056878920261df46c880811e3a056c8d08f4a8f531ea480952298efa0222812c1c7032600fc22047a99b223c748d087a91e9540768a481488f53056c02c80fd0f520abc3d080810112010c80e8473204a) (q (ReplayFast.packedGroup 6 0xacc07981d70692383413581ba869347848ca8f770322486a023c00905d201b406c80971af23b0c7d880f3008e392413583491e9e15f42bf903f2072073c45e4349878e075c04b81cd22da3b0c01e903d107a20cc3bc84730109011e1e380f305d247848ca8fe70322082c15b8265008e02b491a878880133e0c004900281b3479406c900b1f1e40b472885d91f6a1fc4270904f04de0d226c9c0370485359e19d885f8fee200e40a83b686931fc407b81c7012e0bb4108806d013a359c04087790ef61f3c89c917910661e748ea9161052213bc19687211b263d441a4807303c2468440180ed1e4a217c1828107032604bc829875f02e2150c28185a29b2704249024d6785da0844036803b0086412426c80c3055e0a3444e87e322c6197c3be919921420224221904a8fe305740ad8f2523423d42270c0f7038e02743f88f5103c24684792826f007e071c04b9025076613823f8c26f0fe1298e86182428fe3042492645d99f1e40b46ce83450bb23d447928159007e09bc04b81cd0fe2042417682110f4e0d0c5319203010d298e1e381d71b3a117c0ff819103621ee492391648fe30f1c0eb809d209e09bc270c0fb05da01b4040877922b620cc0718ff881b3479406c90031b263e34724806d05d209ac07c84e11e4246847a781cd021217647d8815b0fe240f48d08f4f01f209ac90180590112454422f846b206e46bc81c4895a406455a3f8d1a11e9e3e340e680970fe220f627b84f520821d3c81f47f182b620cc3bc92368bb3075c3f844e181f23e3404b82e900da041c01f84e11f62071c0c9815d23f21de43bd877f0f9e20cc3ce87cb240205c409781f506560db42a085d9101a21942d144e19f1a041c1a28f4f039a056489d4345878e075c10281ff0362482a06cd0df04da0362128c2d705aa1d1a0dbc1b709b6030206cc4e121be084417391e501b203f41288d6f1c1a225477b805923423cf40ad801303920d143f082af018613647cb804301021de48bc92150521094627080d901fa437c41e8a6304a2056c6b34d8787920d9a6b3d1a100b214646c382af017e030c0da81b709b23eac7ac9225008611c46b34d8784220b9c146889d0fc6197c33286850efa3d7404290a100863d623f0c0fd042201b41738099051a1f8c8b1877d0f4a4664040808909de000c021845f0a6e13640a48f5884a349748d08059038e03f43f082af017e030c0c881b5036e136426e8d871eb23d1c12891509b0f361c3f04daf808602026c3c059055e02fc0c881c700260d0c0db81b524ba361c07e8251244a45446d787469b0f03f47fb87a122a1298e0e380fd04220b9c04c809d14c605740ad8ee700e607842be857f1e6e3cbc27f88c10cd21f7c79c4a639b0e016c0f387e1055e02fc06184db09ba298c0de521586de48468b788b2a03b40743bc41118ae204ec0198111021e0914907c6510e29481e12086c5246541b61f384349adb071c07e821100da0b9c1468ffb0fc6481c7b144e1a1be084403682e70132479404e8d6d04d638347378d79038e040492b84e09adb437c108806d23ca036407e8d6d1c1a3e6c44a8ef700b2468479e815b039249747fd8f77055e030c7898a2e912b0844173815d112935b606c90df107a35b400f805900b645fc6c3815d02b63b9a7fdc2e701320a343f191630efa466428f80889e271b1c9194d87a4ba361c0c98f129adb35b48d08ffb02b61bbc7b14ffba342071c07e925d0fc20abc05f80c30322174c0da906d1ff63d1c23987a1011141b68d080fd04a202248a884731b6641b47b1921100261d1c1a1922484a303f410882e70ef21dfc89c87cb04a207cc1a183b306c2489490787170e8d35b60e380fd03ce08441738099013a35b40ae815b1dce01cc915857f118219947974d6d8fc20abc05f80c30322174c6c381bd0e86298e1c68a6281b3437c10882e723ca03646b68e0d1eda075c1e3820503fe1fc40d88ef724163cf40ac8895a4ba47e43bc9179112a0a428c6c051217d437e0048f829ff313d47fc81e520a13fe627784f701da0c148294f658cc61994829923b209539ce41991329c57184429d4a63a466298a6a3d0df047d20f60048d79242a48bc6a3805901fa071c108806d05ce02649188e6f107a1e6489091a504a20a341a182af017e030c0da81b71ec920f69188e6f234237f40848d4700b20b9c9308e2b107a06d40db8e73055e030c26e8747249e4892739c4ef1a8e0844173889d051a197c3f186d722ee39cc12883050dce0d0c3a58ff90e8e1b1c061483d80b2084405f883d055e0d0c8c6828ca4c313bc108806d05ce0264158889d051a197c3f186d71ce61d3c73884ff1cce428423d8e6308ba013c1ef8764a463351c02c809d042201b4173809924ae1e6489091a504a20a341a182af056202fc0618e2b036a06dc918525789de13d427984f71ce2399c73981e500ee3d2a917c059216948ae2778f3509ea13dc79b8f3903ca3d2a6c8c3431b2148560f3821105ce4854915828d05220abc158836923ca3794715815700b637f405f80c306a207842be85d3037a1ce41c69258a457027407e81c700da0b9c04c9163234a46648f28de502ae37f403981e10afa495c73885031ce5485610882e7242a0a34158922a8f3f1e7c00c522b855e079c8f28e2b00b602fc06185d3037a1d0c9198a2ea42b) (ReplayFast.packedGroup 6 0x480470e820503fe0e2490547e19ada39623d0c3c503ae475c7a8451b9e7a0c7a059c2f71b5202946d580b303c23ce428d808b03721e840e38fbe8f430bb40888071042202640368ff100aa3efc3d087c503e60ecc18f82af0fc20a3448c916301da13bc8cc47a1a2f23e5a28dcf390a3502ce6d582ed042201b47ae80b30a3604443d081e51ea63fc404782ed013211fc831905b09fe4552792d14922651e866d5806d04220bb47ae80b30a3604440388f251ea6007401782f705da084408487b906d23fc47df823f055e0a343f187e50f4a1f2c3d04f259eba0bdc1768211013201b407684ef106646643e2916305220a341b482af1f1e0c7c8a08f429db318e432a451b832a3efa059c0a505ee02641e291df063e1f9c157828d0fca458c8d287cb23321e3416e80ad016607d402280490a363cac84f8f349b530bb41088f251b52479475681c701161f9c74581070f720da47658ec583c20bdc1e28351076136a6176821100da3d747628e951d96042417b83c5063e0abc14687e30f4a44fc1a191df0fce1ee47b283691b523b62762cf5d1ada3b147a9809d00e20bdc176821100da04243dc83691f1e07948318f651f2f46e41464f8f85da026403680ed09de20ac3d2913f06863e3c7df4ec59ada3d7417682111d8a0abc14687e30f4a48f47a94f8f81da44641d84f65821244b27aec1c7039a3d0a792cf250f223ce47654f259e4a06447a891e51d293d460eb83cb05ee0bb410881cd02121ee41b483b106863d4489f4f2583ae0bdc8ca8f5305da084403681cd1e4a3b2a7a8c7a3063e458c79ec2af05193c960388099013a452c07682af09de45ea762c191229602fc70e80590326379275acdab001136be07585349b570bdc1e583229b5307941d84d9f80d2488c4194d9d8b9e1d1a6c8c3cb05ee46226bcc009202635b61e287f185ee0c8a3f0c2cf0d82086431c82428fbf0bdc0f291dc8fa3079406c47b38c7e1b023d0c1f31b2244fa36bc3e10889004e85a8a0100a606e2004c0130012410a270c063086911060f080730fbd0dae0fa80af06931e1c3e3400980260024818425187da10e211cc03d032a11020ddc3550e29036618290ba808f18e4360400980263e44004821105d2011c159828d234a03cc04c806d002635e40e3819503761e641b5803b0092396482b909f20c213cc82d8479214d011e0098f9100263b2c6bc81c701fa026400482e900da004c8f28e5904d6011c0ae815b1e4e3d4c0f0810b02aa15f41a1857f20c6475411c905a808f071c02380d91ea609ac92e8ff100b203f410882e900da0d2483081b704a202fc06181b509b2137482b804301021de489c924322c109466d4821101320ba403682af04a20a3444e916323321b5c832434981fa02647fd91590afa418a06cc26b0282011c02c81c701fa03643f082af018613643d08daf20ad03661358141038e03f404c82e900da41846b687a122b2022483184690af6416a023cdab0f663c9a009c0d90026402c7c7902d1d8a011c7da81c701e2138472887f1007a0d2479291a11ea20424137920486931fc41a4476b81e21dfc3e5909b03e51386762900b05da3e3c7da819501e204448f08fec82230ad490d4047a05a08447c782ed1d8a36740eb83c7008e3944077803d09c23c94137863303220dac15782b51fda017c088904905da11c404287792272456c8b080dd01c63d92319c1d703fd138607783c703ae025c176806d069205647a8857d0afe414482581cf09fe478c43791c48693367c137834886d700f4077918a8693065c083803d01de084404b82ed00da02043bc877b227245e43af879d23aa458414682910e4218cc15a836b23e5011e1e381d7205a0bb476291e1232a08147f68191056a486c07a8623209d004e06c8009008e004c1748f8d1d420844159828d0fc645dc04c80fd04da1dac3e8401386921384761801302ba056c6abcf2123423d3a009c03d032a365413581c701fa02043bc87cf0e62203c6ab8f2123423d3c084801320ee05ba6abd2011aab0cac1b644e185d20844270803d037513866ab87b31d16468407e826b1d2a042427080431da6355c3d98e8b02b6497475a805f1aaa1e84044845f08d63b542b883e7027610e42bb810f241d13860ad901d01010d261a48e4909c21e9e3d38f4f1e7345fc79bc01f21691e9e0ab91df1e41138613684e08bb3130405744e186923b0c0ca8e4903ce3b0c50081b900a6487c51782af056e481c7f343498692138401d87a7216a176241ed1a11d151e9e270803b0422071c04b80fd05d201b40ab87a71b9a3794159819500920a347319163234a15c48cc878d027602cc0168035097210d424092571cdd1e9e01d90b48ed747541d9925289c308440e3809701fa0ba403681bb1b9a138474a917f003e040c2be857f1db23b5427f882b0eca0f848598ed289c309b417482110376055c74580530212025c03690a7090a11fc769876b1da90d2613684e1069117666e68dfd008a46846f243498692468474a82b3032a487a270c4e100761e9c1a18211012e03f42ec82d923ee2862270c7a70686084404b80fd05d206ec6e683490422014c2708eb50bb30d7451783b30fa20abc90344e1844e0ac416c8a18837703f40ca81ba8693079c3f381b9140106ee159918a808f002417480d9008e3e347508f6d0422)))) (q (q (ReplayFast.packedGroup 6 0x17340e148958086119422387e5a3b6020a3f0c7e11c3a03bc75647e181ee03c46e647b98b82172c0c4801f01811ea602880c08f4f0be428586e68f1b17cc313c5530b6d185e0ed8113030d0d2636784ea868b0bdc1904111815a0d240fa40b38aa617042f285b6808f1b140234013830e062c08d85b68013002400980b3022239241a28fb102ba056c6ab9030868b443c81841119b563ec43d390308167004c0048111016603dc07d80ef112a0d143dc86271d960f4e1e99117035e016416982d1040e04fc38d86168c4f1ee43c68ecb013a075403983cb08821f7c10286270ea10d1676b90611b660f541a28f6302b23cd488b81af05a60b44103861d1b1d02ce08887e5016638347b6807101e2447c75040b38fca04446bc801300121f840598d6d23be3962059c2ed042202cc6b68487214e01443d447e58012246408887e51b221f948f28e588fcb1f843dc80088fc304443f081e701fe1f948f28e6e8fc3044475a87e09b23418407a8eca8fc338748f287e482233ad40888d7905da08440368099002600243f082f71dce3b0c8d090631f7e15fc0e5905b09fe3642773c57d1d870bdc44a815b233e3d4a6cac64723fd36463cc91a51f2d2ade33587148fc3364455b92170fc136461e28ab79e4e05747df47e18fc23d0c0ae8ee68fc305640ad8f0687a7445c0d7805905a6030409f85cf0e360f4a3dcc3d501b11e367a981591e4d04460048eb502221f8228dc5d10e8d02ce70e81c71bca02cc0ab87b88223044416ec4870121044600480131af2477c17682dd23c23db477b8f7723ca3a840cc811085bb4784176821100da0b748f287e70a350b760388099223e42d43f3801d00760bdc1e28f39063e3d74157828d22c646948cc878d24560b7405681571d2924661e580d88a373b2c0888ff081b3075c8b640138012004c28d80d91c9203dc6d58fb08473449412940d98a36004c06c8fb101e2479476140d98a36004c06680cb1af2479476180f5207a08e406c916b23c2427c22f847d1fce40dc81c820b0cca0f848ae825281b335e428d82390a363e348f28ec31e42065c00480d907aa40c244ec6230a79146e009851b001203dc6d588959ada3efa3d0c3ed08690f6e0d987a107a70f6c1e987468f4306c430b8323064a03ac05e85388b0b141c22e451b802635e428d8e0d23ca3a8407a8f9b23c202447bb847d056a3e6433282691139146e0098d790012161428d91df1b9a03c470e8e5923421e846fe483d827617440df451b8b0a479472c91a11bfa042417b83c50422032428d476b85a649122c2c5851ada1dac3d447e58fca03c407f8ed68fcb3ab407a8fce8f533b2c0788fbe8ed735b417b83cb03ae1dac85e82050b9a07041c7831e8ed7075c1e591d71ea23d4a2c2c5851bca396406580c9020e084417b83c50fca37f428dd21901961f8c28d458580a236ac6b68fbf214e03fc2439060816737940c98e1c802735e400480b30026161481846338a82168a2c2c26f078a0bdc7c68d95060e161479091a11e9e073408487a91d8600f4040920d0ef20d0c3e7863302de0da43b583b103ae3ec2319c3c5032206543198fb08f533c848d08f4f021207341e282f7231222547f345859f1a00fc04087790f9e1ea47618197107a16147a7483d820e0f140f08ec506d248040b78fb1039e40fc2f682048f5300fc04087790f9e3e342c28f4f068a3b147d883692401161601f80810ef245243d4444388fe429a009c0b31c9235e4009823984d247847f340138166002472490311f1a477c79091e51d86065c00980d98646477c07382f901b206e455b86bf0d920c9206cc1ff040a28bc2e686bf0e860702009cf8d23be3c848f28ec3032e0f5400940b39af2002405980d904723a84137803d01021de47c78f908473036417b823904ce3ddc7c883c5231108e606c8f9105ee0f148c48f7705ee0bb48d491c281b309bc11c81cf038e0bb406c84431eba3ab47e8803d01021de489c91610e9e3f4c33485851f95110e06c84430472071417b82ed07963d9206cc443047220f46c8809d039e071c06a81c505ee0bb47ae8fd100e63ed406c87df0a263f4c7e78fcb0cd211a43b09160907b071c0e282f705da455c3bc915b07963efa221c239039a071c0e282f705da0f148ad877922ae020401e803f088620f474a4443878a0bdc8c48f47068a3e8a11cc26f12323eac10882ed08863cf4148872f04713fb6862833e84730c1c7658fbf213608e27d5c9191e7a0bdc17683cb03ae3d968ad877924513cf610882ed08863d9248cc2f71b563cf43bf87cb1232099c19183b3078a3fc47df9197160524661768f3d0ef208448bc828d055e0a44397877f0f963eac7df8fed12323c9a7f6c2f700b202fc0c891a69f6b01cc0f080ec9f573cf43bc8f8f85da08448bc8f65851a0abc17b83c5063d3cf617b915706460f148c38ff09b2336447f84ed584de02021e7c3cf0e8d3b4e01e846f0982020c6d4d193015d110e176809900da1f8c8b1877d22ee4664040808922c213bc021803d08be110c32f8ed324aa3b526cfc6c70d8124661768211013201b4083803f032602043bc877f0f9e1d7c3e5817103ea151c6cf40b39af2002405982f706460f147c847b99bfa39648d08ec51bca0da408387b8816702cc3f047e583c20f148d08ec51bca0da414887e52286) (ReplayFast.packedGroup 6 0x64c751520b8a82245648a8898a40f3fe42b052058e8a0f728ffc5530bea16fa8fbc2fb043609728e9c2f523a547ce02e80c2a3bb0a14459916f06d9475e39982218442088c38a51d3842609728e2c0c3071e03028e1c4f907ca11348e9849aa37301b4105875ea35f13f41f286690899469e25884b7234317144335197813613ec4194f7f9f0612fc7bf519583ba0dfc0c3519383ae03b28c5d09d0b7215b430d859aa3130764076517b8a0e14da8bbc2f3057e459610a82a4a2bb075c17b83cb0761456e317864ea2b34464076809f0705455625e84bb1d0d22d645a907aa2830c5c84d47e58fca111289fc6c30d8e12ba89dc5150ea13ab6756844a87e315ec1f887510cd61172899c3c724a544be01e84bd015d44b62cf8494a24b017c09d4f4385ee0ec2005c4fd0d4a0bbc07a84bd015e1e148bc881f092e126400580171e8605ac148511f90f222e288cc0a105fa03b288bd0d90c3e443e36386bca1d70c0412d50df8bea442a85ec105021239e2307c60f0366080a85dc119221542ce3b1877aa0cb01ac897506385660844145505b80c600e2829c20d056a0a2a828c7550ea1413e3208714a09714043308446a0171434805504983ba0dfc17e83b0a0870dfc87550418b12163c21a503f85a6030a81cd0f1102d40de2e980bd038540b63ad8746827f04340c34139827e007c09c502585fe0b0a805c3ef08b9067e3e1819e93a70cfc381864e887b274c26344338866008c21e500387d210d27fdc3290ffe0cea7fcc85911713f9e42184c69fa715342b94fb18b8a02f40bf81c09f4710ac2b94f9b908221d27c8c89f11061ab27c6c70f0cae195403183eb08693d96215865a9adf0a6c86949fb8bae16e24fbc855101127be31c86ba93c7171425285b69327171c4c949d390e620fa4c9c17f0b7125fe31e8038922b21542b14847914a1c92406c87510ee214c45385630dee1c923dfc7bf0eaa278c04d8095108e202c4218f8d0f7e1d5c4c9875513c6211c40687c11eca24548b788b3012e026c396872f0e56274c4bf89f7094a05fc6b7493d927a0cf24e2c1330ae525be31e863b0071211e423896f0bea274a423c84713a625be4d988a512dd26ce396876e92df1efc3a989fb20f625bc4d983a712fd26ce04b809906e624f637c8724908f24f44fb85530f7e1d544f1875713261cdc04d80950b6e16e425289b30a4e131442388430f86227c7b2872f1389253e2a685b6927b1efc395875513c61d5c4c98737012e026c04c88b911661f044398f650d5a2454381837312fe231e0bf88678aa616e23dfc9ef0f7e278c7d889d30b8224f4433880f118e1d1c7d1894e918f1efc4f18fb113a617042f4870b118e16da4f7c93d10c61fac04a80991f3627dc36286c91f2227ba7cdc93d10c6220c3df89e31f62274c2f4809b01321aac3698750929f3e6c4a74fd18e5a22e27d8c93d0e5a42327d1c09701320e1c7d14f9b927a218c3f5809501323fe26b4c3870e8d2a2654483b883f707ec07649c592fe05fc48a493d8f7e278c7d88fd113a602cc463c8c713661efc4f185e9138a1d4435786b7127a27ec38b87471ad23e6a7dac12b033d35a604b80990e5e3f9c6b44f9b812e026c04a88b90e621f04422880f098a3ed428c89150c52079c0ce493d8d3a24f24e2c7510a222712463c7bf13c617a43a887bf13c617a446385b7094a12744e2c3050dcd231e3df89e30bd21d4418288c7094a127437348c78f7e278c2f48751060a1b4c29f8fd3138a231c049809b013216ec7fd89f70dce1aac2858885110621542b083f91f36138a7fdc1dd0ea20c1436f80ec9fef220c44f4fe786ee25fa7e9c7bf13c617a42a685b90b6e1c6c04b80990ea20c1428886e70d661c541be8ff69fa31efc4f1809701363d3c2c489c49f63025c04d85c10b92274c7a789c49f2f0a6c35e47bf9f2e3ec47f389d31fa6264c7e8897f0f7e1d1c385871713f63fec7b2891502fe17d42dc4ffb8f7a1f0c4538f5d8e621bcc39247bf812a02647ae83870f7e253c3f58ff9857608b449e4ff792fe3f3e3978fce9fcf3ec47cb8fe7122a1cb404b809b1fee1d1c38d88b3138a21747a74ff78e5a025c04d8ff7211a16a27fbc09701321c14459873122de1f0c1b98f6512fe0e144c94fe78e5a3ec47cb8097013642347a789c50e361d1c9088fb5812e02641c48fa29f633ed47d889149f6b3f4c4c98f650f7e1f0c4218fb513a61cb43984fd39fa20e644bf4fb1812e026c2e885c70ba627144e989b31e9e3ec442188629fa31cbc04b80991f9f48441b84fb59f6217144d94fa386e225fa7cbcfa31f2e3ec44d986c70d9627dc7d589ee9f63026c04a8f769f2f210c7d889ef0d8a3e5a7d8c8470fda025404c8fab13ee1b247c8cf91129d3eae04d80991ea13e8e04d80951112220c4228f8d1f371b1c7cbc9f70e56227a7c8c2bb045e24f27c7c8b50e493e364d98f778a4e13127b2c097012a3d4a7aec097012a0e2448a8f5383de06727a8c62f0d593d3e2a085a89e8f01b4417915f224220ac00782529e87026c27e88329e7b02740764f39803e08fa790c5c50b793bde02e80c09dcf017c1214ed78f0e20a2761c3e508d63ad62238eada3b60212750c1d923b9387603588b7219a053a6c8d1490f09363e0cc80ac9af31c641214d6d808603e413b84710109355e31f86ba9233)) (q (ReplayFast.packedGroup 6 0x38410283232582411413588cea58301cc0388f551cb6056c7e052bf8d9a197295ec07700ea4aee31b8676a573006c0148242a56f039429d4f678e7e3d9a95ac77f105a11a4222800701054ace1748f46a5630ba446047618ec2094a957c70f0e260892956c2f104a54aae02890a6a553432422e52a78a2a1172952c63f0d854a8e0748204a543134494fc3e9095d4a76083819702e116c62d8910aa1bf0e6486f529ba212096a849c38921254a662cf8172a52f15541fa8714a52b01842b8843a827f06a409f52938b8a12743c652918862017c32d528f821a442a946c5110d660fd4258528b83f640ca944c89f11061a9a943c88310c549c69388a1102522bfa938c12502562a12931c8cb025623a2908c1250252242a905c3850e8d433e2a58714a1731d7486749d38812274c2b287010e0a193c934833c93a7215c42d887f0ffe274a845c6f70df2493a819c5cd0c5140c62a985b72016161a812c1d72231157e380855f0c9d400e31c8047204a1aea7f8c4a509d53f9631b86549f13195c32a806320053dce31c82950d793d6e0558f13913e210c2644eb1a37a221a752c6d50c621a9a749c38f0d9e02f416f4975883210a401c497180ba031a3d9c0a301421eca4b6ce35201e119480849219ffe404c352901891b327f43438944919318dc11cc4570ced05b60b6872f014e0e2c04e80a104721a3c34e89390d9a0b84140c22724c108e646e896702da1cbc053838b013a02844ba8945065a1a4c4fa86cd05c2089c92140a7814e05b64b5816ba4c6260a054c2390109029e0538591014e495446c892111ba254c48e80a90b9605ac75289da82d7254c92a891d065a05a40b5921113fd05ae051809d0142011c36389f521721b04299863f135a19fc4fe40a9813a027c4dc80ab24ea3a4c4ed40a791b20cb449088dd014602844b5895312da25544ed89711372029c81889fe814f24844b588dd11b20cb44b68971137225544ed89531192028c04e8093003a0284017809f008e27d412282351ee63ac47f88fe502d605b405480a704fe0a042464e9382d23a724b8c0df014602742e7897113fe1b1c9384971a3ba254a4b6c92112d6254c46c832d0e5e272c4b689711d2647744ff4e978e4218c48454e938146028436386c10c5618fc845872113f925c6051809f0a7e150479089da92db037c29c88dd124225ac4a989ed1372272c0518031003a0284293896d13fe011c4fa843b081641624b6c285206525ae46e89678eb61ca24b1c0a3013e171c2dd495d92ba3a5c25d8e9292bb12f425f8f5a928f0bb44194903805e096a46cc92111ba25d448188d9244a25aa46cc58d11b1240688f860691b323644808967071a25b406f8031003a164c4ae89470ba6258c29a84350a46100c82c49478e5e027404f81c1023e482a46cc96d01b600b400e809f032205a42c6896711b2080409b81ed024e3baa481c8dd12064954480816912e2251a481c0a3120525c6051809d003a028404f8f891d3a0a1405582b512e2258c7898f72a0630a1424990308e0f1c1c942c8590ac14a0e04e802d003a027c09d81c0a50349b4402527189d649c4274527f8ba613a293ec6f71f1d248634e872f0ede229483d8920a4f71cbc45c52798e3e1cbc7c752779e063bcc0ca8e84a4eb170475252738fee2012938c4210a7549be19e926d8ffe22b4392526b813a028416f82d90d9a48ba934c87f0ff5499e194812506794996194833ca4ab0e3404e809f24a9498e34e892289233bec0ca8e7c891b12342489134833f067c39848dd91ba0d8a930d0c52305497611682351271484614292109d4b028c04f85e90b753a6e0508e9b1d4a06540cb8efe9d4b3a6c04e80a11d02064c75252558b9a07f40df48dd91ba0e341e3883ca41f124c3534edd8e5e226276dc129067a27369238976933b04a44bb497b8926168a46ec58d11b92556051809f0b86491246ec02d003a04d447588dd12aa2364480896706560cf43fe87af0f8221644bd856301ba00bc12d80a3013e14fc2a0896b01663c8492a896c92f7240406d80a303ce08040cd8169120702cc4b548eb9206049409588ea92072334094890c91bb2374016801d026a0374017825b01b6243448185910401240e49988eb003a42d447781ed0b2226fa46ec8dd12060cb419e87fd10b2158c2a09225121d23be77e8dd504d60f1478048dd91de248c194833d0ffa1ebc42c88dd014602cc4bc89778a82158a46ec8dd12f607b40b0807f0b2625da477c02d003a04d485a920f01b6027404f922511de16441008edb0b2626740b48dd302b63baa4cec935139a26740f6807f1ba93b6e76d8e77032a3b72477c32d11de495e19e81690fea45bc1b75255814602740f681610ace3bf473d8f07097e09bc497525389261ab2927c563249b0cf4923c7ff10b520f604e802d003a027c41e81b8a48b15342de5243a18a0cea91ec6931289182643c8608a4770c8c16c52118e5e48441b952378716027400e80a1005e43447b3cd7905c13bc614283730d52220c4054e9b813a028404f8e9b1ece0664778523585be48ce06e83229d8713e476152318c6e1c52917c01d005e090a915cff70d5148a644f87730de14896051809f23fd488e397876ea3bb1cbc8ee521f8a7613a290dc32b21fd4866051809f242f154c2de520f805a036c0aa4ea38332) (q (ReplayFast.packedGroup 6 0x1cc2c3856b2019051e00d845f0056051c21a85691bd2175c03b88e780e6161a0a3c027003644440a348d380e601c40e581d11bd9051e6f4814711a6239c6e8846b03a2180427f807500e2019c6f38dd9099619946f288b71aef35dc4164dd180e601c42358dd091cf234c0a3845f08d6239a1ebd2cd079f0f5c1e748e780e2039497948d388ce051e03b8147260e3cc21b5c07700e61c3c2c34147a5fe37a422f8f6b260e186c03b807126224c3c31087470c460384039802b004e006c6f18ee51e0a056c0a391c5086a3a242cb92df11ce4bd4465818701560e1c469414780e201dc6f180731dca056c07b81d100ea3c6c30085d701c2019c25c84cb09b23cbc74484fb007a051c77a8377002606441b5414782b603dc0a3531d8ffe0d0297fd2ff2642403297fd31d08be00ac00d9321086a132c6f480e51e4e14ec31190df01664bfc476859f1de54c8698e845f26414c8e31192b6a64303942c4853aa63b01c498e932108d6396a990c46726394c7e40885e0a63b01dc82e807100ee4c1298dc7130b0d051e0848146a6330844460505385da414a8b0c2ed22c14c3e072930ea62f382c98ac387030d4c4e13292b0a62300ac00d871b0e3210e2987c4d70a6d4c3607183209b9f39bc25f8dcea36f11ac82e4de99bd246dc2c4900ca61700ac00d84390d9610d2984cfc108d23ef2983c571201946de8db88df0d3627a2982c4731cad4c0e37c833c9e6722943fb92649bd337a403b8f331e633cc403b807108e6378a799c0771bd23ccc980c6111ed54b7e03b8ef51e0a06e496f8e889bd311ac6f452ff81ca0384013910b03120e248fe8918828f06540a352df832a232a6f4c07125be37a2979c53b1bcd4b7e2f680711ed64b7c6f351b780e2180429492f3236e3dac6f352fd905a457c865882b001a45ca8dbc60125e614a422f80e500ee01c48db853b1cd14bee46786a111f146de979845f01ca14ec8db52f98c6e195a8dbc0710a52117c46f91b725ef118c73252f5871a0d9a979d2f30a52117c235847111be039403b91b70a7641aa979c46b0a52117c07280770a763cc2978c0e104094bbe23290589ed7117c95b4147812a00f405787890f0a1df43d28833010209340a34e9f9d3e3dac0cb8eaa9d3f06640c98e9ea5db01dc0398f4102b23c127d1c54b0b9e3e8a975c4a50d750b46168831ea5d31b3c05e84eca5cf0f9424a5131839a44c2972c0e1004e0624849910aa5a722943fb833a9c0736f46ea8db7032a374a6ded2d31b7a065c70152d38332064c6dd52c781c2081486f48efa0aa395a46fc8ef11be4b4c2c9858d258d4b8e03b807108ce395a96fc07700e24b8a963c0e1040a01dc0388027003604ec963847325be4b840ab92e388ce378a963c027003604ec0708205133e266c96389289d6b005c0028eb4a58f04a496352e180ee01cc03884671bf54b7e03b807108ce386a716c3891c594b7620888230ef523be47792d391be164c96988e2a1bf01cc03890dea0ab11a42379054a5b71de44138444a5b33b5c05748efa5ae164c47752d786b6259a477c8df11de119c239869f00e201dc013801b0b1a04ec49881291bc523be4778958a5ab090c76fc6cd0e8d23be477807500e6009c00d858d133604ec09492d51dbd23be03a8071004e006c2c68967133624a409d812925aa376413b815b1e2e0f5447752d5925201c400d8029049e268c95e89a1048608c41378dd6a5a714a44784d678652359a968c7f7102a4b3e18c83bc912b0f8444a5269a4d20cea4c6c8cf131a235a86fcf3f21be377c03980712363055c6fb50df80e63cfc0388e169e7f3cfc0ad815d1dc53cfe78181591e7d095e8d88256a06f37fc0ab8de6a01b009c00d813a9f5b05647aa4f4d81c208141c682009dd30e3c81b4e2d8b8e05fc0de499f933e238c0f8898693230414832493b82b605747744877a1e221da46fc59311be24a44c8893b0b1a233c03b8027003624c409d812908d63cc249dc92900ee01d4038802b003639a471e84630cca39942c6893b257a10e24c8c593256d23ce3328dd891bf437c2c988df06b60394479853b132127762e98200932301dc03a8071003600a47168243257a26447348e3d0cca1a7c4d1499180ea01cc03f89591346093c7a6827702b640341ea8fac91e7238c95b88f2931b093c47b48df81ca4b3c4c888df131a14ec47188f391e601dc03a846b04de4082479c07700ea01c47348e3d0cca1a6447b92bd11e5263603b807500e207c44cf807f256e39a44ee8e3c91bf03944c388df00fe14ec03b807500e239a44c68e3c9323038410280e50a763eb24c6c6650d32264495e898c93bb199434c89e1257a2772967c0e1040a01dc03888cf126e24a449281f1256e387c2358fcc9c2b384c1368e14a59b038c1914fa584de09dc7d252cba306236a931d21124c54b262e38746a58f01d40388efd04de3752961cddd04de3c5a7f0d24710093eb603a80711c3e09bc7d64e2d80ea01c49618fe104de38b2961c07500e209a413a8e3ca1bf164c86f52c180fe385a959c26b04ce3faa86fc0e50a76419c96180711cb601d480a807720ba01cc7aa80e1004e1d3c83482f10cd2140486f8f93012e073496083cb208a03e413592b311824b1600b844ca58301cc7aa81cd012e01c472d92c11f8203dc89852c380e2396c03a901501c6) (ReplayFast.packedGroup 6 0xfe41fe807700e600ac00d872711be175c2c6836b0b0e10e421a930b11d2195c29f85530ac24b9442d87ff1b761d1c30e87b9118536ee113814724c60e249654d75828e055c4788591028e055c478845f0056006c47c8589087235d438e92bd11ed35d60a3815711f2162447483f90e4a2294429807700e617b42c3853f0ac135ce10593129ad7119c05643d987b24bc26a9c3cf06cd351688f860a8a3b1c2c2c343758c361472161c375058524b611f865a86f3025c04a809901c603840388027005224b46dd8dc306f20a941c78186925b025c04d8071003606b48e284cf1c1923162318e189187047c0388dbd0372232a438c3bd0c1621e440d43fd828e047c1fe90df00e202b422f807310e237dc23493231f5921c603883fd028e056408f90df08be4c8c43843fd80e21ee41fe8871a5c6396a1fec07100e61ee46fb88710f560ff470b81c91ed618043088de11cb921c622f932300e21ee40a380731bee041470b81c922e51fce07291fc8c3b00ac00d84df0c391ee623580ac8c2b072418dc10522e50b460e89172815b0b4403b831b015a117c07284732376417218dc45f028e0b440569323063601dc03a87b902b204141e392f10c2a11cc810904d20e247e40e892028f7301dc03988708f0317446f244db862e0ef21fec45f26450f5e2388de686370f5496642c783621d1a056c2d1028e01dc03a82c71f7a3ea418d8fb3015a4c3416983fd059a3e84133801b018201dc6b9845f01ca0f5c49685cd0a6a24dc2918fcc87fb4c3416980771ae60f5c26d84df0f7102b603b80731e82041403a8fa9023e4bb401f845f00ce00ac00d8eab012a03bc3c083fd0f1202b405782af0972147c7d0915704161dec3b1879d07f604bc7e2855d08690ff603b8eab01de01d47d4811f25da00fc1fe47b99f8a11bc7e6478180ee3aac08f92ed007e064474f802701c2061c1b480e300ee0f148ca8faf235201d403b8fa904220bb4077828b0fc60ff63be8ed48637051c03b82c700ea3ea408f82d125da038401391f905d21de48bc83fd03220c6c7558e9f232a061c7d7836920c50c6e0a382d1058e01dc1fe8191023e4bb403a8fa923f21e043f982e904d603e400d80bf055e0c6c1dc881d00ee35d439843fd80ee01cc7a08105023e4bb403a8fa923f21de43bd879d0f0e03e401f845f00ce04bc2ae84731f9a1ee47e2840307fa02bc97b8eab1f5e46747d091b90136230c2678fca8f7301dc015801b086a12e426c80af1d550b1e16388c50f7121c62398f5e8f730b440a3815d00ee01d4039887120423d7c82681050f71231643882c700ee4174458c3c5259921c623982d08f7340748fc461d8ada10d20d6c0e1004e006c0d69315017d184e2f4853a858f0b1c0e4807300ee072c9808f60858f117c072853b05a2051c0ae80f7007e0b1c3e4877d0d3e020228fc01b10e10dde1e7831e858f1804168814702ba03dc0708077004e07d40c882c71d3e061c1bb80e10322009c03b814705a20b1c74f81890b82066422f851f261e11c4768451f80ee354c28ec6210e8d0b1e0c9819101c2009c00d80c10b96136426782c70a3a02cc0c4451d80ee117c6b5901a858f064400d80bf0326057407b803f01c201dc03a807300ce009c16382d5070e061c7cc8f751f163e547c08f3b07c6455c08292f70ef50b4603b8071028e117c07180731a8a395c6fd81050c3a386c0ab81c922e61e943e4851d0a3e39a430d861301e203f46e58e4f20363d5c1e782d08c27186c300807100ee01cc6fd81c902ae35140fa88b10332406c6e5451f8c0201c403b80731bf60724082815722e61e943e487ab102235140708027003603fc0fa88b1032206640c98dcb1c16030405f81890f721b3c2ce87470c2639ac27a85dc8a3b01c403b80731bf6051c72b861d1c360724082815722e61e943e4845f256e39a407f852903ea06440cc8dcb01fe01c403b80731bf60724082815722e6432c03a8e3900ce006c05f82af0a3a391c16085290a3e393c46282e923c5147607f807100ee01cc6fd81c9020a055c8b987a50f921e8c8b180751c720384013809905da0844832828b0a3a0da40fa81870326382a97ac19925e94bde04c82110ec54bd607880ae8c3b18748bec3c725e1187603b80710c4601cc6fd86151cd6074430e917d03fa0d9a8bec0e122f9251e0228197025d187603880771cd2185473584f50c4a187403a8e391a8a117c07180e100ce00ac00d80290b2e444498584350e8e12e41e881ff032206c41c4838f1b960a9404a804501ea02bc72389470f0922c6038807700e637ec0e480e301c2019c97a81f50f921f1c3d287b511620d0c1df83b106d20ddc9008e0aa5eb01dc03881991b96038403b8071004e006c0c88193262e02fa2b5c70f0ae5051e22f80e50ad614ec0a352f38b9e37962a58572828f051c6f29110a5bf01dc0388e191c3e118470d511180ee01c46f4cf2f1cc211b47344de180e201dc72b84ff263d15ae6f28de900ee01c46f0856b1bc5406e3108f570e8d37862c48de09eaf039426e85369bc3051c6f28071201a118c6f04f3180ee01d433b4f2f88ce4bda772c07300e2118c6fc4de588e211ac0a380771bca379e239906a9bcb117c072853b00ee051c2358075203601cc7ab86231f8a056c13788ce8ad7175c2b54dd18bba20443d5456b80ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4e060aa9030970b08b45c2537f87f2047c2b9537d8b8615349bdc06300be15ca9bcc31121354d561839354a50b0c446b34881a50a22029bbc1290ac54dd62059206a6e7018c21c537182c609ec1c1536f8e3a3e3a44dc541240d211e194889b108d4db60948fcaa6d7102c966536984f63d42926d24d0acd4d9e1168b76a6cb079c1dc472186521c843b453638e061a9a9b0d18f16f125fe32e8657085e25fa9afc1f11a894d761138656a6b716d438a5359814a0af29abc12914114b4e969907aa68f0e240bf93468f63216c3d88160a6ab079c1de5353a4d2193a9a8c05b018d4d3e11a934d86520cea9a5c40b117222647de884510f6131c15a8d6a9dcb171c1c48ee4a63b4c7439853498da619ca9a3c5b9268b1c2c3a34ffb9ff61cc29a1c51101d90aee84182baa68302ac45c8845098d4cfe0958fcaa67b0ca4999533b83de43f2845c30705b53f2e8458fcaa673102c095932aa66f1c142b25335814a0b82999c22706754cc62ad81850b714cbe28284b0a65b1ff43ff88590e621bf42b24fc59f8a1592995cff90acd4ca61f7850d09614c9e3699288a64b434c0ee8188a5a70ca496952898e5618bc94453238a0a14ea990c6a10d122e2a54bc1ef03d62a5a98fc13100714c5e25b850509d94c560f68d44a0c7418c57049c58b9e10b44e25313871640b2988c5290c154c3e05689a8930f02b44c344218b9e108409a8572a61b03a40aa530b85e60ab2978c0e701d24bc21b8c16306e14c1e01a9301804604ea97fc329067d1d6638b87590e8d4bee3ab8750a20344046aa521b8e5e486a79dc8b31f22217479d508da11a3d3a97bc3f525eb0fa432a52f1855a00dc25b52eda1aa2e52974c4231fc94b960ed811303113f2e39288a50fee214c7e552e38e0a158a970c77124c94b7e0f781a0a59b3fe42b252cb8a52351295bc1550b0d47e609591f8a56b00e419b92ad8aae1c5294cc5411e9e43d42b052138e1e054408e521182a2480e2ab811ca3fb018c12151f983de46e693291a9a0720ef28cec023048540b638b902ca1f743ec1dd517d81ce081289fd21310b53cce799907a95132a2483d511f885e447611e865aa22304ac3988f910ffe1c0c19e50efa1e20cf2874c1d301d94226094812b141d3e463958f90a0e30bcc191506383da298280ec12b2035241e0568906a037159c9238340a00702b44cd4ff183de066a7dec72b1f793f2e2b18fc58e0a0cf27dec62f1f21067e095819e9f6707bc6a2411181e204427d8c0f322393d9e39d8f669f5f03ec95a4e1d83a238721bcc6c906f1251e08389469f5b1d0c8014fa9839e4a627d0c5c51fe13e6638d90ce8bb303d42ec460f83b2183a7cac2f72325363e0228d8e9f170e247d84ed381ea3b4a45bc06f116d3cbe2e38f2e9bfb170c6fe4f75808a4bd27b9c5d325d13dae3648f72918f171c46348a181de22824f7c6c513dd16c60ef85b085870bf416141b780b206da7b0c6b521dd3d7e17d90889e9b3d340614f57896612c42a683e90ae53d360108023054e03ac2584f418cd21d8279dc7010b513cbe0bf85ba9dcb05fc76ac5b90e260e0a768c2ff01d93aae29386049c7b1cd43a84e198e5e227a700c235057537fe0fe90329bfb05fc3dc4df98af619ca6fbc21304b51fa63f490f10fda0cec37f8730903320641db4def85ea09826f6c033003e090a6f5c21304bd379e38886769bcb18e436286569bc344fc35e4dbb8e260d62224c3e1089136e628882ff0d6e1b9a3b0ceb50ec135d62fa88669ae7017c09e4d6b8816456a462c691118934fe34886850d3634da671c6370ce5270e341869d16c123c61c182bf21b9234e4628ce70d3a2d7a462c69f0d362e3a41cc67d0d221a3c67447f399ce1a0c67145b1823616c23dcc54d0b71189632180388a3f0e141c143fd843643a21ecc11322fd0de614d82da86ef080485c81fe828f19a495640ad815a11ac0a341ad8ba6070a0a3c07107b201cc0a380ad1ed6119c6ff4147815a11ac31286110c4601cc03883d9015a051c22f8d3f1bda380446987b906ea06b41bc83771b7106b627f807300e2006c3f991c5035a37e425c84cf1bd60f846fe81070326167c24a883902e10dde039807107b2189469f80ad0f720dd431186111c02234c6f6861b0c02051c22f80e1004e0114078819908c637e41bb82af071e0e1c6c781112422061c3c285690b2e37ac3e7918b253a167c6fe437780e20f6403980751be202b433284ff1a7e0ff4071851f1bde35cc1bb8df48f73117c9878ee48c4b0f643dc807300e24b846ff46218b9e15ca1ecc7b907b2051c05680710c42055c31288f10c462312478c3d92221230e0d280c08c4b047c22f80e501c218942cd854b0ae617442e782010a6a4b7a312c45f00e2163446f8f2f0bae14641b58f3111e118861ec80ad0c42117c03892b71e5d188634d859111f118762a0856087b335ac1fe80ad028e1874461815908be189403883d91aea4c3c70f858922f90f6607280710c420f644e14d7588be4c440ac86250ada1d1c07280710b123d344e1c53b1c3d1896015801b08724af447846218c42189470f48f180ea01c447886651c7a4c8c70948f18252270a461d2fb0b1a4bec30e8d6b07f201dc03988e90b2223c446f85d70b0e14fc2b0885310ea182a30ec14702ae4bec6ba8601028e055c0f3845f2622) (ReplayFast.packedGroup 6 0x73c2a3816f064e0cec8d987b68c6b4f8444c90f117d60e9c9df440da6060e9c6888bd519e2149c9f24233846610322a4c20d0eca1f8c145440d881a0e9c2a4872b24fa22e442c88b50ac604a45224549985e2f6c1948f5d0ffe0cec1168b80881b4c0c6838bcd113243c41d38c1d06520cec1168b6e84671da420682330a821cb422f8389074e22e444c88b52772216443290f1114e0fe42b1811f024604b42a4863502c650142a38327279118d62a0907d0e4a41e49d78c3e8a930fe41c4864b173215240b19405276a41e22a4c95f12c23d3c1f1841110421d7c11590788a8f0e249e9454588ae19ca119c72d260608cc1d3854509261cb445988731f1e1bd4a0686a70c6e115c9a4454597a63094194889921e24d9c19d423384664c0c3968bc5113243c42a28c1106520cec1168b668a8b4c0c3968bc50ede20541c98c91062e29dc209c1f1077908ce981872d08be06443258369137a26ec5e78d0f19da124c45c8899108a219487883a7183e0ca438f833d067608cc11585450e02151c2a48f910ebe0ad44108413098d1516396909110fa41f40e78635020e30a2206c3a70ed210322a1c5410926100c29185610986123e4218856881b06444a38c03081a4f843b788b90e6221d442288590ffe239c66c8c311a5a27544ec8bdd19f2100c29192070ace351430284c30a86151409681cb091e178c4ab886c91cf1cc43ff88b910ca21640c888e70a820da42b193b9024604b420183ff181e26ac4d38bc319d6424483e85db02de1edc4abc76504564d32473c5410e621ffc6808c1b06524ee474b83f919fe18dc9da934c881b305420688e7114a41ec9ee8c051172100c42c927d0ac1103660a85410e5a0da447393b911721cc445a88a5081a100c1ff885910ca1ffc4ad8957181a2e5c2b1907d2122048c2ed816f0f6e41e48d9c22b0ec9305660a8cf718263cee39588b4982b1cb445a869b1801300e4969231125a30524a3d3032366300c6678bd519e2148c9f2479f8e621ffc87f833b04560ad479d81070f3e251a9f2cd091a0e22e46788d1b0926211426280a5184e0ca439887ff1a8a079c9a693e5056a047c79d81630371300e68388b50d36300a8d9cd071a2222d460f4c2982de450c00c4c159172216445a8c15180e46cc61450e5a1ca1c929e9d40521ba4e2c32d80210e824a129ddccfb2802348c83e8d34a50b030c0e0523199f6338469a840327a5351e2a0907c9a43008401b843491cf214c3b7872d0dfa1cac4738560925b1cb43958d208df31c6491846a19eba1ffc19d86ff0df23e3a344c6a10d121a2c5ac48e799ee100c66b47698ed2216e2fa88c68ed31b2c3b484230ba64f1c4969409262e027432a863d27da1d341b547698ba61da46ba9409071250143658d470cad1da69e3817f2812502c20e87690e1e18dc3a688e68ed305fca0583a707f21da442d93e1113243c490393b90e0a2e0c9e78bdc90b705fc365940928160e9c3b483f90e32195c113823f218614fc2b0885b10b21ffc45590788ed350249e387570d964c0c38c8657044e08fc10990c30e9614fc33a92851a0e5034a07833b0fea1da49dd86310d43332c3508b749a0f1cb43958d06a81f0ca434e8b2aa81b1c7c38e8c22a81705fca0486cb0caa197431e823ea813174c3658023017210bc98b540786521c7c1a354058e2218f49c5540382764fca942cc2719422de49428bd4a803348c2a08d1091cf05ec04f93a92552239c9f6521f813a028c06f921e853b02b447142258052089414e80eca7ff027c017938a925b00dc011863b12594ff60e180a51e254fee287851127454fe6293935ea7ef18c436a86a8a7e70e249f8d3e303ae06f2981d3f1260610c4212841f0712152c9d493f327da4fd61cc93eea7e70e644c353f187664c0c218841f08560e242e893ef0a964ea49f680e123e608142b881c2a7df036c102883ca7db0e249f4803927d705ec9c553d3a7a6348a9f4c335066e00e29f3c09f013a0702981d3d926054c7e10281bea60717442a585730266047c2c593a90b1a0e2438c93e50dfe0c9c38a938b013e4c0c987931ea61b4364259930d0b0d4f9619e93e521e21bcc44c53e5867a49bc9f090c4a7c708140de53e18e5a1cac69653df8e5a1cac65353dd8e5a1cac6174f5d915a3d7298bd31709d54f6e17982a6a7b317d46fe53d787d212c29eac52723954ea638c93a8a7a733ec670889f0926210c9e8c52509854c7e2e8870f0c7a18ec98f8572a79f08b419d53cd8c7a18dc95453cb82c641f29e4d3330cb14ba636592e8a78f1c643659092a78b4ccc32d53c3a18608fa9e0c1630b514efe6218b95277b08b49a653bb9a0e346c612872d11694ee6396889aa76f07bc9cb81a0a76b089c32c53b38a4e02ac2624c3f8e3a1c7c61f53b1903a0eda9d7c227275b18dc32c53ab8e5a45029d4c3350c7a1c529d3c2b706814e961f484b4a7471d4c3a853a1862e08d46b350efa1de1bcc37f926ea73f08d47fd539d83de181a9cdc1ed03351ef63de87c321e21cc49ccc6ff067d4e5e3de87c321e21cc437f833ca70b08d49c25395846a4dfa9c9c6430e294e4611a938f84622c9a9c6c07f02c14e2e1c182fd054d4e2611a8b1ea60722648788573023e4c0c7c7538786524e1644c937fa1e221ec19f937f0c9d4e0e0558f52a1df3e3c44c86f921dd)) (q (ReplayFast.packedGroup 6 0x2264878938f269906b618a8bb1074e0e2442d839927c22f4c0d68cb72742310a0d6c541178e0c5c522876f1132227c54e8859102a43c43f583bb03ce2f6c2b18561023e19349ac81ac97b74d3c60d4bd3a28232a25e4c81f0f092f1e3498b56977b17f43a84bb18d1e2ec25dbc69716552ec642d8d07062a2f5411a889921e24d341d38c26964309ec83a48478e3e211a18ac3a716420c540918c3316420c545c2c12317be34bc395889921e22e149a64b218732216c18a8b21195a2f844969140953b1cac54e4b21862a0e9c590872b1132164c8788691269e301a590c69316412e9e1c4803327d52e961189388972f058c0de4b6b8812481a54ec49326952a162938d44928f251c5424a7d825228d644c90ff10aa4b8a209c3170825274e3b7881509b518161fc864e89a718bc35443158732164c18a83a7024628d4269860514fa2f945de8a390e56274a53ec317153a14a49d58a8f14fa349a54eccd314de1cb44a3c1f121f518162c686050d22251a51dc72d0e562f6a4a3cbb7177228cc5d58b968c0b08d418b86910c0a1cb43958cd68c0b22643b790f1102a4d341de81f11481134e3a987172126174c1c4817f0c0a1c4c1938f2109a606fc0e081e7023e251c1dc4a358b260e9c091885b146a32945308bfb06523b6c51d4a35a7be28d411a889921e20cec194869117e929260f8887094871cb43958d26946b2e8c3488bac93a714a49af49c1a206251e81c833c8f3f1fdc3d646058ba618141c493ff27160e0c01482fd075603b2302c5f9093a16ea2fdcf4f098b4a1c353440780ee48e218ac39906290fee11a9242862b048c1d3831507f62f9461d84070e5a216c6934407913243c49a6822d17190fee18a89d30b26048c1d3872b146a28ec2fd852326be0fec3028a8e87f71cac291935f117221144598493128e130c2628097080e0fec2c6872b17a2270461083290f3d28ee2c68c9c946b2ef45e38c08862b164c1d38315146a290c5248a3b0df61bfc5e98405153a048c3a9871707122daa54ecbdb046a4d4a51dc3a7147529261d38a4310b6329a521c72d148628ee44c90f1153a148c9af8a3b269e292254ecbc9269e3062521cbb1273e2ff251aca9d0e5a216c66b431593a6164c09183a70e56290c18a8ba5146a148c202889926be21ec8ad82350c0a28da5d2c72b1172226442290f110f62e9429184050986456c2458235174e2ea42e8817f24892a4e7cd84c2862b048c2c989d3148618bc39583a7152622648788c1702fe22641c483150ba215346fe85bd0bae17e4258803712024e2c0f88327272a28ca60bcc05269e2ee218ac31519892a4e6428c8317462fd42e3854d046a4e1a521c72b074e290c5498a350a46101424991c0946b1cac44c90f1146a304e3b78bf9902a440a549ca430e560e9c44c90f11526124c94486d32746175c395890103e216345344a43874e290c39588b9113221148788ba50a4610145fbc49309852e965d2934f17ed290e317872b0712320c6408ba317ea174411a83291132290c389937e93a7164c1d389d2978f2264878934d045a2d7a2fdcc17178e17ec44c4bd390b633da5b5c5c70da21d1a54ecc0d273e2f02549cbb5269e300253cc4092771274e2ae8123062a274c53c8bf919a6349c5478cf50a4629f6395935e94f31cb453c8a7d1526150c291935f15392a4e5378bab181129f653e8bab182d29e664a8c890a8632c24e9cb6b17f229e466b8a9317b604a411a89d294f31cac53c8c130a464d7c51b823517a5304e6028c1514d529e653c8c1518252fe652f93df17f23056094812c96d71cb42a093750e5a22e444c885921e2267451a4a4389261cb44598fbd26e2251a4b0c4930816187494c885702c6220c9b483828bf72dac87893bc862b0e240bf85c7062a25844c985bd271617e42fd833709624c049f14a3594fa28d49a78a42928f2174439894698071cac5e9d0c71ad52586010803312c1218e7f38862979f06f40df8bcd80b204ea5d5c3291db52e66094924c94ef1954031823e948b1cac45c49f981d214d24f5c6371bf1279e36985d72745276634e8b28889f0c645d143f78aaa113c1fb49d5862e0c4c5a649bd8a1e12ca4ddc5550e2926ae42e81631a8d269e18b922892c304ec94247f98806148c3fc861c90c3218442a861c82470e64091431582fe171c1c4831492bf0c6458f495ba50a255e02e81c0928f124c83e85a70e02175c35386d32745048e09183a711cf0d74871487d92ea19523f1c32726651da62148658862b1c4c2ad938b0042500a184c3150612478a37ac6f517560c6459046f5862e1bd23afc12921fd1bd61898b4e8c0b1dbc43a817f0b8e0e246a2860503ce175c0df8ed51e9a16ea31ac5530e29176e28784b08247216c09145478e561dba119c6370a89048e3b4823302464f845ee889921e20e9c618934d081b08b45c143ff8ce605be181825a825b0ca487f4123881a15049f088b910b24ee42b1811f0252048c09686350dea0e9c51e93e1117221942a083f90a8e2264878838903220da45258e970ebe41f41ff909102c6025c2eb85db02de1edc3f192bd1fca1cd43a0875103821b8c37283ab1e791f8e4fc89568ebf33fc31b93c88a8f0c9c19485472796306a37ac3f90a824c0c9f0889921e222e4432819106d233ec4f589e717c64eec1ff909102c6) (q (ReplayFast.packedGroup 6 0x3e5a914c67117a13ebe2798fae8c2b055c30a49a9817a26a22f9c5c70be537fe3ae8dfea23f1b3c88f4f658d963d921bcc38706f13e863638fa09b1f03c46c752278ea6494279cc5c11e71226e2e3889a9ebb1b347ae4e978e563a5a246c09b0919453e035914ea31712048c544e780d64bf2272c4e70e8213923ebc46f0086020a129c7d70efe020400282528fcb056c7d784692196052400a80030fc944c604b9130a35346a440251c18ede226440a90f1274e0ef28d9c31d01d942463aa85c1212146c60958804a2b7441c86ed0f31009433e092926ea18f0e841cf80eca12317a4314507d80ae429a83cc6bd1ebe19ea687c09f013a343a827c09d014613aa271d00b0b0a138a819c15106b1409e27d859f25cd3f9e5ef92ac925b027c04e80db12593ef631d841f0ca91e362e3878c9f3f197432b863b086937d60ae81571be93e6e3da877a92330e340fe89189f2315042b2478d92c216f43c681df01d930a62e88c2900713d7631e823b0cad3d360e9910a9e7f075c0dc42b9850a0ae279cc5e510cd3b5679f8e172362377a6fcc42b09d9360e20f854f0ae535ae2a589c49a5f09ec6aa4d27813e02841c14d1591aa247c03f89489a1f036c98f4ca581463292683c0dd063d33de5ef8634913705f444d4cf585e60be435e4bfd8c72195c5fe8ced80c619522ecc0490bb129de388821714ed339e1c983629963076c0898154995b07748854ca780663ce2652c3e90071327617e82ac992b0fcc2574c918ee20cea61fc30104b930ee289845c986b4c2470b4c338b8e156c0be8c330bb616f2619c5c712c216e4258817d219130be0bc85b8985304c40bd93f2965f02b45978928984b2d945c4852316d930765ef8714983300fc0414b2f965e389c9598fda982f0cac8ee4c09845a460a603c46726092ff631c86c12336195a5efc33117bd2fee02e922697cb15e438a4ba78aa62582597cba7165d2f86285853497bf0ccc01c4bdb8a1214d25e9c0ad12512f46181825c978f07c45d84a3b94764f8a5d8c5230c152e9e13882651c692e964ba8b858aae0ccc38a4b6b817a49fa597d0072566393254ec33907d929e6030813a8eb317343ac4a47821e409a521c35d0e511fb63f6900704de393251dc1d9037926a62e9834892c3171c2db492d840a06e2463cc350d0e2cba44dc55b0b71054e0a985868fdb09b413b8e348da30e3c31c86c905361af4368817f0b8e1d3c76a46d18c721b2414d86bd0d82144436892f5095d1b461cc86390d920a6c35e8e9305f20c8a2fdc5cd223517ce0bf85bc87fb162409142238246162411143158c5e1a9a111c68f04460c54091832f066e1c4c1c485ed24120ea41d585cd07fa05542c78587261e48e2269c6d324110ff600e813b27cd0c562c881228447048c111831507fa134c9f085f31a0234b4205889a8be7088c18a84d30246163c09183fd071217cc4b08a79198517ce5ee8b8519f1134e11183150246346c67883fd1a121026249932724110ff62f288c6862b048c2e683890da21d62111c38927fe048c2f6885b07560ea42c7859127c2088c18a8d2d19d615045b5431582460e249ff85ed07560ea490486d30b1e0e9c2c8822310b60ff45d885410c5e4f841d5838927fe048c26981630bf6122c90383f9081226a418a44d3974e048c2e6838927160e0c010827b0276134c0e0888b014a1fb470043fd97ba30c466c8235065210241fe42239392088c41c87550ea240cc37181fa862b1d542e6822309ca069481985ef01d9088e29780ec835b4a1c83e41238446048c54e85f30446048c0d693d914860c5469c83a7116a30ea2f9c399074e048c2f982230e561dbc40a88b517f6440c52345f38732048c1118315035a1cac6598a9f0b164d7c2948ce68447088c5d2892d10b60cbc1938f5d0ffe0cec11a8a3b0be524b65d2831517d6088c0d685d10e2624b49f08224925b2e9418a8beb046a06b42e88223065e0cd43898123071205fc4c985bd073217e4496813306c209146c18224937b26f49864ba58d1e06b411183270e262e9418a81ad0b162ec63488bc2974b1744317872b270924b62e88573038213447ab4223835a174411193d9176224b45d28be0976306b45e3822317621a542c58bba978f088c18a8be317631cac0d685d1174b152c1124b9b8e2a189632086248c0b106c2b945f3916a2e6a111c68f04450ff6934915a84470e641114225846a089444c4223835a088c39685d1062a152c44c8731103a089411a8bb3220628f2112c87b21e20d0419d811f0e0618142b94223835a0c5411182251706162c34c8cd88447088c1d38123048206b42e8831506be152c9f985730b1605fc8b48cd917062a545d2807f1c4d088e0d6822327b22e92111c315035a0d9c09182410e360e241fe938b0706088c86743fd834605fc7cf8ca903e22a52112c38927fe08921cbc0a5098d08960bf838321ba4e2c1fe838902fe0e0c1118397118e17cc1124b85846a300a4a3c555209d06b60d68123128e2a765c283a71865251e1cc8a9d035a048c4a38bb11f9604a451c4bb1953a048c0d6885b14860e9c45a86a1045a2cc24a3cbd11a2a1cac64e8317128d2a760d683150246345c09183151a721cac45c885910b634a4522c99d153d1e3e3c7852c835b1a3c0d643bb8e2219ca0d6c31510b64f841d381ad173a) (ReplayFast.packedGroup 6 0x38c471d8dc31c8213e41f2866105de1b644f8888d22be1a44223486b90d621b633289f113fa164c4d28699127d21ae06e802f04c6036c016886b02aa37c2435c0dd005e098c24a874f1c7d125604f8e05039a028c71d83e509f200c400e859f0bc621b4435915f106a111424a845f08c612e421b8e369b8738c43528e408fc306540fa47d393721f8487189ff014602847228e590fa61a9472f47d38fc2028c72c809f1c12438c4fa874f0d2226b43e98e5d13b51f8628f8dc30fc20d6c1cc88dc916f22dc8ec8fa88fc302843f08e23013e381c1ae865f06860d3c1a886791be61d3c0848e1d1c95388e4dc80dd003a00bc191835d074e090c04e80a105b2383434989f3129a0a144be4e0d92824ccc14289228fc3037401787e1228a02840518e49013e383432f80dd012638ec33c82ed04221d3c73881cf09fe2304136919f1ca11f86051809d1b9a036c07a87e124b639ba6e1d23d13e91f4e051809f0fa616ea683cdc31c460adc72149b98c7e504a3e9c0df006200742e089550b8a14e421d84888a3f028c050809f1cce391c70594590a3e27d44dc87410f6627fc3528e6d0e9e4efc4ed89550b8a1f4c4e549b99a0e1d3c4dc4d07813e382c051945a9373028472380a31cce39b433986a50c7e27fa3e9c9b928be517228fd0e3013a037400e80a1005e147c96b82431c5248ec04e8dcb0142391c15a8d07123e09cc727451f8cbe0374050802f013e096c33b87110fa6147c46e47d381ba00bc12d8e39003a515c0508e4704d2414c3e99160a0a70284723809d1b96037406d8fc720a55166a2c867d0d0e24e2a30c9f50d022512a2fc031003a26e421d849312aa276aa2ec40b1cc1516e2dd93bf13b5516649f80dd003a00bc12e8e3904d2515e1218e2892ff1b2c4bf5455a01616142745453806e00d419c54518d961952a27c637282d15ae2e7842b0ad63d92a26c49d0bce16daa25c639006a0a6c19b8f97008e434c2888185095d512605080a3008d447636684312239511e14d8387288b030417054438c7a08ec7b254418e563e3a8bac5f50ea107e68ba81f8a87f2a642938a7ea87b127c35d5429832250a2a1dc2fb0ce93d9e386873f005e028400e809d1a4e3d9c053543981f603e46d0414b820a052a8edd1db0895364e0318d93087150de1188ab8a86b476c98f5433899e141429b54318ef20202a17d1db010d428e27990a3263d50b6268843aa857136477b542981ea4c7c25e92d88faf03ec3eb5427962204ac6885425846a2a7aa11c1291609508622b941f8e321c5c9f6437386560a141b9541d8c7e1af2a0dc63f21171b6c35e5077a0ee0edc13d908aa8331cbc84d451b8e360e3c28d541785f619eaa0ac29721a5504e36d8672a81f503c54c869d14515046366910ca81f164c536869f145150363968898a8171b3432b49eb93d64e8a7f3cfe70071408e36d93a2a043129479750098db619d26c3c5531929002e81090232012002c75e47278e4e361aa04c06901f20b9c8f154058af24a6aa01c68f16251f7e3ef93a2a7ff1d043a282dea6b7016c061506fa6b60e0a74ed06f27fe3a72a00c6cb0cb94b762e88572a0df066474e4e998332064c74c4f418a023d02814c04307c612fc96e901f81de02123bbc77720ed3c16782827304d2401a782cfeb04da3f6a77acef5203e19848144ef58cca198c8374eef9dde3a22753cea71cfd3bbe78281951de93a9e77781951df93a7675381931d394ffe0cb8f68a7db4fcc9f68b8f0cfa2e4a9f9c69d0d1e1a0c5c553ed8d261a1c69b4903920603b29d7c041275d4fae0208082a7cb0c0494d53e3994e04d29efc26b04a54f76884825ca7b3291c09a46dd821205c214fc6dd053e1af29ebc38d037d4f4e11082a4a797143c2d9929ea79307741bf80129cbb167c72e53bf9cd6167c73353bb8b3a143c94f53b58b3a06228bad17501014ebe1388080a74f00f4041539f8a0a4f5a9cac0ab14794e260c3801f27114e3e196836e9beb3b846fa8ddca71300d421b4a9d806e00d454e47ef81320b9c15887eea70f1b3432a42fb84360bec12d5385a7c607540de537f80a6435a9bac05302754dc6008801711814da61fa85bd0b7219642edc3e90bb54c0636293009e43129479053678b8217a42dc50f3a1e6441a9afc5c31ae9190632084590ced0fd638785b90b7a0fd42ed53598a1e12ba9a9c5dd02e21ed4435534b8d8e40b28d2c4ad0b6d45e62678538a1ef17d45d3483ba1ee1692163c72f26290a4e03c87ec851f0a841498122851b06cc163400b8d4a0bac27e84bd00160acc0038005092e0a348d2883a801712f415986a505d6040427e800b01621e148bc881f051e05a424c404f87c6013c00c5349835206223cac0690f294cce050809d05b2247a7cdc03f020e064c07b81711f36020a993c1d106354c7e27c83e508894c361e683c30e8d4c16243861117b54c0e28284cf0182008c2574ee182ba056c77053018c721af2403c80710291ee62e187b8a5fb0e741b152f58d9a3f92971c77f01054ace31f8f96a53343cc0cd4807900e49a2943c12b24c949a6195836ea4a303dc0f99175010549162e890eca4870d8c86f523980ee01cc918c5530bea161a859c07500e627a6388835893c342cc0424937926e278434e89e893c3278403b807511be175c1b5867693c31a1c4f04f978d92)))) (q (q (ReplayFast.packedGroup 6 0xc4016801d005e024c2c992a8812705b40b3801d01b6024c102809d013e06e4016858d0275059e2c6801d005a04dc04980db02da080c27480dd013a028401788eb0b2e1ecc39487350e720c8c4fe81668f67024c06e832301260d740b6801d005a04dc475859709d2036c101800b005e059c12185770f4f0d2c37c459984de09dc78b4167803a429c04e80a105b2059c68a84950fa5165e06d820301423a6c77f88cd120a07c448841678142027416c809f1ba637544c091231b6d024e00584e901ba028c016801d014200bc04f92d712ce024c853825b11ba0e0c2bb857b0b1a0c9c1e383c50b7e04ec41e816711d608fc2cb82931bae09cc6ee459791a224cc76d893489d3115c0054495856a0acc788416d8b2205b2248c3851a4d0f5e36487b284ab09544ff42798d9e426212ac279128905b646c800b08ae26b434f894482cb028c05092a481270e2c1c280a6804b11ac1eb400b80160374012849502ca024c191926a8127024c42f849501ba0c7c13a8277003a00bc11f87a70fb90596049885f092a1ce439481650e721ca413b826f01b60e3c0ff816d0596124413b84e9003a00b409a809d013e36fc235825503d60494780449181b607fc00e802d026a027404f890511c204947538f0106a63b820b6c0db03fe0074016813504ea027404f816d120a238409284911dd905b613a816d09d3233403f8593121105b600e802d026a027404f8dbf08d605b412ac59311c905b60f581251df505961a787dc8127217c04983a71245024e38b849510be438c1a7834b0ea621ac46889270686036c051809d012600b400e809f06d205b41c788fd026a07fc0f581251b7e3a6c7758e7b1e0e3bf427c816501de1994176825482db1d143a180dd01b6028c04e801d005e0c7c48f823f072223cc0b6820522da165c2cc84e91f3d21ae06f80dd003a02840178d27124621ac191886d123e08fc47994492576383449f86e71b8523ce491832b1272497419d87f522de355470689b90cfa24fa436c09d003a028401786cd04860b62435c0dd013a02843a3886b06464ffa1dac1eb076921ae195872f123e47744a0944924ba498242fd0e3092a0d723eec0dd003a00bc18f823f0525125696b839912d50a4e137827704ea3f620b3c09d003a028401782d910d6090a012c0df01ba036c01280a1013e251413c8167052649541c684951306048c6e290d31206379c46c4495928a09e44ff872b001609d49304293801625141498167128a09e44ff800b04ee09bc04e80a1005e0e9c4c18495071e48cc9ff82d905be4f9c3668ee6892b0374050831f12a60a147fe834f2055059e005894504ea09dc13780dd003a00bc0b3898307321254683831f047e3f643d3c34f1fd51256005894502ce260c1cc829381be037406d802512060d7c191829282cf251413c89ff001609d413b826f01ba00bc0b3825b073a265c42f918285131cbc0f790fa84f3512434989f482cf247413c828902ce027401680a1013e3de475b8fd7032e46b478a428981460274016809f1fbe3afc7c18197235a3c7213cc09d005a027c75e8f811fba065c8d68f1a82cf002c13c809d08d6059c75c83c52832265a0b3c3e509f21a941448285050e01a4049809f01de00f40b38f871ef63dc424a80b10f12147e8af931e892b1a8c051809f097212f47bf8f8528be194433b87a682cf05940b3913484f301a4051809d0126028404f90131d763df48088fff01de00f40b2816709f20f941438289226905b604e802d003a00bc04f81b91b7a223c09d85710cb9002e13c802f01ba09743ee816d092a512406f809d005a007404f86e711b2147c47f85990b2e04ec4a8800b0c4606e4479886c92a324fc34f89a491ff147c96b80df01ba5124373802f04ba036c04e802d003a02844ca89b527fe174c2e78203047e04f44c088ff12a126d63658dca932b00bc06e825d01be14e4005893f132a27944da83190a4e394a005c00b1b8239026e5d21f0846413a6e2c32f1a4d002e0508dc301463bd404e809f0cc619840058f809b87370c33186612001370e81d8665200937063328e6c8fbb09e43ee816c9b7b0e3c41e4d078142027c19790d291e7027404f8dbd11e636fa3eec0dd06464b5c46c427982da125406e86370cee0924683830706420c8c36692d707264be44a28983044e09e43ee91829a0f147ca2480a1074e341c6e089ff128a260c4a98313050a390a683c3a72892027405082d9044e341c6e0c34f21c5341e4ff89830e5649824fec2df047d23fe04e80a1013e341c4fe86651c8e38a447f8de293fb0274050809f1c6238846ec88ff856a36f447f416d93fa0e640b649fda466147c4fe4dbf9d3e3bba4fec49513fa21ac1cc8dbe90d7027405086cd10d536fe00e802f047e260447389529a0f372c3328dc093fb037406d816d0761260604e80a11a0e26046df82b11b89260615982b51c49245e1138ffa911b37dc97c486d91fa245c3468908892b147c24a486b870e0b7a401c0dd01b6029c1d847d3813a02847408e7d05623a0a36cce7d0c9a3a1a28fc01d2169125636c83a70db21f4c28f880328c2198433280dd005e438c12e8e4106a21d3c6f884951c7d200e06e801d005e27c44fe898125ae265412e893f048608c48c18e210fee09b440146d98fa6147c06e802f04c6028c050886b10da) (q (ReplayFast.packedGroup 6 0x352c5548e848007039c00184fd9282096a10fc2dd09f9000e01090b5029a000c73b414d83ae39ea001cdb713fa03dc0ad80031d2205341098e7d008202043bc9149038a30ba10ed0bd22e5000e6db815b01ee07144f8821d043e00040018041229e39f417582ef1d062744740421f843e27f407b821d241a077473c49fd9282039c12d8021042642d44fe8db6985f45cc0ee90bc8db30c84741414d81ce09749148e8904b60d0c32f81c50db236dc23581e51d1e13fc4a58e77029a112a36cd0b522d201549d686d9145527f613a8e7c843f27f410f8e7a95530d4ca0249fd82b627ce0f08e76843f075410f8e7693e314042818e8913db15ec74749e58afe3a2210fc15b1cf63a1407386eb214a3a0a10ec34301ce096c10f82610da6087433949dfa2e239e24eec2bf0641274688983a522ed26c603482f10cc6230441980052861252600589b112923a024d8c2e705de3a0c748850b2399053641690cb0299269618185150dcd265e16e8e8c92a31ba474646138dd63a0a224c7db1062112227ec6ef1d19095e16e89511d19003e22f847108ba0f9c743400d801a003c12b44f79d2203ac27b85010a0613f47468e891d1e3a2c22c8457132e18fc3098de0932f115c86c85e521510d5e1ab8e76932b11ec746466f8cde1c524c7ce85228e39f24c5c6a30559262603880ec93030ba41768e8323a23a021f6c3ed20b524ce74786ed126525e689481f68437086c10982d912f225f61e28e8492f3086c109916705b108766a5821f043a247a4a8c95112d71bbc741496781f602124a8ce8512a20be485249518dd23a424a6c46908c236dc8b48e8692970d4c742494985f625061a78e8488f311e483e493f81324c62080c10105e209ac2348f4091b3132c9cf40a98cc62364000800f015124e64978e84926b1bb474849338e9e3a42497ccb11cf2071c9248e7a925719a41f085010899249e1668bfa92071cac48149239d3a49da48fc5770e29244e6c48d8509823532488cca102562b92484c5c7185d240e396872f18e523fe8aa8f2c91fb23f479a84bf1d1923f626084bb1d1523d61f0904a91e71c648f548dd80ba1c6438d88dc91d7018409e48dd87d250b246cc2f104de473a46aca2502562802468d06509ce21b600a844484d321b413782691c4d21b67ed82751c6921aea29871490bf284c0948b00907b3e9470a47d384d209bc71745998fa616623f3c7e71f3a09bc70847e784ea09a470947dd8e2a0dec36047d38fa607c40f68aa88fa72d3c0f58ab08b3328a450f81ef1401139627292c28b2f04640c344e58b3209b46ec42938b2e0a4c2728597052638922cbc27304ea09a471944e584da3882262c12523711246095933721fd0f5e0f7910687a3171c90b416d8a4e182a0b3c12b21fd024e365816c8017024c0058167003a00b409d809d013e06e447590ee82cf002c34d895502ce43bc1e881250b1623921e8c58b1211095609290ee82db173c215904e82cf002c34e8093013a027c0dc883d023e0e243ee90ff0656248a049c09300161a3c34e869b127224ac36580db02ce108c29989dd209d024e2cb816d03ce002c06d809303fe173412a811f27ce0e241c787dd0d360f444e988e1131204a42ca898a87a323544a481290b2a252a12ac09302da079c24884c509ca1cb41eb83d104a91396005868f13a10f5e272872d09260956005868f0d0627cc4f890fb07ae0c5c12a44e580161a3c4d84491801605b424887e70fa65124005849309c91f9e3f3800a892305b400584910fcf1a7449a47d38d3a24ba248c72d2892024c005849109cb1a744a044918016079c34e849121f6249a248c6eb113e43fc441936287a3227c87f90fb11061c0c37586a68127165c0fe84910126002c47585950d36239409289088127512400e802d0b2e07f409a800b0e460274050802f216a139467383d107aa49ac11f80931e3e3c3c7408ddb04ee0adc48f44e5803a42d4016859703fa04d46ef83c3079649ac791827709c912462cb81fd02da079c005868f11ea244c4e881250e5a4e5c87f9107064e12444be459782da079c00587e70fba165c34789df150a26c22cbc0db040a165c0b687e70fba08041c6809d01421b34170822700161a743e947e781b60e64102459781b608141cc80db0b2e08123eec72d0e5e25e23e9d26112451ece1958eda89cb00740168135013a23f449788d1123e04940558e84898b002c347898e84ab002c347894c82db036c0b6809f1e720802049c093001505b62e3921881271a74706400b8016024c0b689db0146027c2bb857b0b7d05b6049816d098a13944c1891d13da23ec04e809f065609540dc883d023e0e344e0899684ab024c0b684c509ca260c39682550f660c1c3e98953113e1fac15c822d12891f4e049872d11b2251434989f524c218dc366935c8f67024c262891d01b605b4102838d09ca260c195872d013a02843d993ff05b24f9c113811f1fd91ece04984c501b605b410284e50b2f0e74053425581260952274c09d01424872272c91d07124fd2262c09311f605b44f681ed01b60644100800b098a064447d802d003a027c09a81251dd5131647d89ed03da036c0c88201098a00b400e859f026a04942bd8f0a898b0644051809d005a007404f8f6d026a1f9a101c493098a168a0b3c0a3013a108c27240938016) (ReplayFast.packedGroup 6 0x33c0818343229a000474480171cee040c013802d000627440768e8d0a1214147478e1d1d1501b6019830109f9003600b8e77012e073408180cf2299000600b8e77022e098c73f814f1b6e09bc01a802d004e007c00b800d019e000432f80a9029e36dc24d834300063a140368e83078a0ec49f488af1d1a274449f8e812092480a036c0171cee3a140a78db70002197c0678103155209ac03683c71cf6056c916825280db00040a6866b019e02a432f814f1b6e003424d8343006a007c013802d0066000c6a5806c89370bdc17e8e831d022aa4135893e84c700040068343006619c48c284e6829f000422b80d7803e429a054c4ef0002009c016800301da446418284f680db4ad41d84001806a01b422e899513da274401a806d08ba005c73b81d109ea000423f8db6800300d4036845d08be005c73b80cf020602a48b990652196000497140a9801a005c73b815b1d0a44cc73d406d801a0d0c00b8e77019e040c00f803301d613bc289850d0a0e14541318e8f1d163a347488e7f03a2026c4e88e8520ca01b485392491b6e056c73d406d88be11fc0548db6801b005c73b80cf0206003427785130a1a141c7478e8b1d1a074404d89d12299003600f80d70f7601b4741800d1d1a00d406b855708ba005c73b81030af63a3c0e8814f2196126c0ad91bb1cf5126e554865f002e39dc0678d4b27be39fc337867102323a4473c8503226100364f689d1006a035c22e865f0aae005c73b80cf0206352c0e884f5229a025c0068e791cfe046433740d781ae432c3bf847f1b6e01b474184771ada3a1a06bc0171cee035c08bc1d113d9035e00b8e770206053a036c2f7004e00b400180ec802f005c03680d3860a3a42036c01700da0bdc741406d822e04540198d4b00da39fc0698e890cde054412f40d380da39fc5548f371b6e09dc74281131cf2045408b80cf00660d4c069825e80db09b4554857d1d1e140c06b806d022639e404b80cf1056457c3cc91210afe3a243348147a58a051a06bc1131cf2073c2ef4017805a009c00180ed01ae39fc08981150416005c24d826d1d063a1476283c521a60c7a24dc0d71cfe082c00b8e81022639e408b866d1d12144c28685151d1e16fc7458e91039e167c352849b170119b63368e8d01ae39fc10580171d0213bc03681131cf2025c06787d51d22145c2888e8f1d16073c4a691368fab084427781131cf2033c00f81470cd21f6c49f8831039e24e474783e50a1e3a2a336c20b002e3a0427780d71cfe044c73c80cf005a141c22085091d123a447478669039e24fa105c00313a23a341058db701f203dc7418e7b079645b2105c9d1132d005e00b892f1d09005e27780d71cfe01b40898e79012e033c00f91e30f3220ac3cd91432242457c3ea820b1d2219b428685051d123a343348939002e051c1368e83129725f4191493989de111c454845f0f77429c6db466d822639e404b80cf09de035c73f806d23c6450c3cd87d50416040c0198e8b09360ab41b48fa90bbf15f4747449b9d163a442778097019e01b43cd87d51056457c35189ef0936167c74785130a123a24746866907ca111c2928496893713bc01a801f093612641f283e309723a247438477086d082e27781030066145428b85111d123a3c745859f1f520f9410542ed8d661c52153c027005a000c4e880ed0a163a3206bc94b01ad082e24d83691315034e6a580d31d22140432f809708d624e43b340cf819e250406782e501af00cc12d40d38cda1c52067c003005a0b94067802701d9033e73f82f11d22144474585151d120f9428b8e8f004e260474682ed1d020ba474180d701a6034406782e5020600cc36f82a7055a0afc1b4837f1cfa39e4105859f1f521edc3dd8765102201042ef8db70c0626c24c0c2f11d22000c2858980925f0d4449749fd85f24602273ce83029b1bac748400589ce1112001c14d000600142398e8c93e715ec7444003800605366db814d1d12036e23f80908007001474689d1000639fc13780da93a303ec07f89fc9363095c73d414d829a27ca460c6030bc1087623086d6829b08740028e8d03ae39ec0f28e8f0c0613cc0e2814d08be35dc225414d800a3a340eb8e7b09e603fc3f2814c843b000c3328e7e800b001416e8db6829b02446db4005800a03dc0a64005800639fc13780051d1211ac06dc0db043a449c0444005800a036e0eb81e11cf6056c73b400588f6339c745809b000639fc13781e51d1e30bc0e280e101b6352c4d88e9113a245448ab80811d0e39f401d800507ce42842bb865f0cd61c5446092b127d20bb474191771d0127460018e7f00da071407487790efe45243e791970f960bb417481d703c207744e88e7b1cee39e429d90bd0b3e18040b9877703ed339e23d8ce6815309bc17880a899cf0fbc0018e7f04de079407480e71a96402c32f8ce71d0e010c23880850ef244e48b08e811a0e43648d385530306345611082ac9a0f18fc35b867499cf03a46394c2f800639fc13780e903ca3a3c27d8e8b185e117c2388e8718e7132c29b4c2f819a079474784ff1d1230bc3bc84fb1d160fbc042803b008611ec74384cb208227e2617d14903ae07840ee8e7b1cee42f40a44aa981fa03e44fece7b04ae36da10ec1c503c2077410e8e7693bf03e49d749d183ae07840ee8e7b13be39da001c00301ce))) (q (ReplayFast.packedGroup 6 0xebc2c78c0489cf4af44e744cd8dc61b9434e869b001617b4266853116b513363aa928b0b121bdc379858f14d6331457581271229126e68f858f19a9112601a80230269111e094812515f5110e5f185271795101e051807506064d0a1f6c0a30a1e46221eac533215d0eee7aa8f2902b2396a1abc64513750bc60e9820085d304ac7f08566857702ac15d42c3a3f60cea153cde526d109b686293bc84af1b2414d86c0843f00e432382a3043712946cf420b8d9e2daa0a7c305232505360869348828f03f4153411780a6110a080c1dd1e7d02a641c87f280db017465240038b260d9a000c00301523a3400081171cee0744499400380da3a0405080a91d1a040474480770002000c0a380ed05fe24d20a3c00102023a240548e8d0a2a24d2036c0a91d1a051c0808e89000201b473f82e9043636dc1358aa900d2026449f882b0cbe1df40a68e8707ce053c9538934829f086c6db800100da39fc13580a91d1a1df40a68e87020211dc744414d808611bc4b340a98152040474480770a0e000c0058f4a828f04047448077000627c474881471d1e13d427d8e8d1d160c148a94147820227ca08bc9e50203045c06a8100822f086c6db8001155201b473f82e904d6199412b4101800201b473f82e9043636dc1358aa90202197c08b8e91029a095a08bc00100da39fc1748aa9022d0406000806d1cfe0ba455481011d22045e2808116820300040368e7f043636dc33287bf117a051a036c06d060602a674886eb000101b603a800301523a348a98e8b020201b4744410181523a3403a80030a0e0402036c0a91d1a01d4001806d1d1e1424080c00b01d901b60548e8d00ea000410d8db70006002c076850b1d22198417588bf00da3a12054c001060e25aa000c0011d0501b649781d11ced0006000865f0202000400580030cc619947488e89001f0be420340019d0a22c410d8db7000209bc13a898f1cfd000610f8e910016000c0008e7f04160bdc0764001801e087c005821b1b6e000c8e684ef08b63a241dd80011d1a141428489491d163a3c0a791131cfa01b4054414f843636dc04d846b029e01b43b34001843636dc235800b0002352c4e880a91cfa084c1f68e870422010c418878312cd003e0078101820239fa054c21b1b6e11ac02084ef1d59003e10f8e91043636dc00182f10416474474080a922c244e43bc800f1d12140412b400f843636dc007821b1b6e02140218e8707ce11dc22e420b85e2002c10d8db7000603ac277820b04ae3a24457895084af11ac3b0421f8016086c6db800313fa0be474680ed13a214542888e891d1646fc41791210dc6087c76180411cfa474c73f91611d021b7c8bb82c306fe0dec478421f843636dc13782751cfe474c73e421b8436197c10f82571d05086e1ea8e89043639fc33283571d22002c038800304ae3a0c377826d1d1a142c84f80ed1d0e0bfc2318e810892458212bc3d51d120d5c748800b04ae39ec038800313fa0be41318e8d01da3a2c4e884f308ce145c1f28e8f088e180c8af884b0a5a45a48aa421b86ae3a44005807100060c0c5e880ed0a163a3410d86ef0db10f561ab8e910a2a002c03880031e950d5e374899685db0bcc4ee42a785d620aa131c51105f22622108c4f308c2492a0a7c1d106ad04064a08dee81a718e432d40cf82aa0d345f240a99b6e01b607b8e7b15523a0c4e88e8d00063a141ea916c802f11ac825400d8396465a000cd4b006a0004744800d1cf2046408d801709de140427f84f91d223a3c74585b305da12da00bc0171d2208440a3401784223a3c0698263001a39e40008e89002e39dc00f802723de3a340368e7b0fca42d46db406d81a601b40a78e8280db0004744806d1cfe19a41088e8f01a6098c00b8e77019e009c016826d0152072473d82571d4236dc0808e8c81a701b473f80011d12034c1828e910cd20bdc17e8e831d0209b437691611d1a1f6c41891af12563a2c84e8e8681a7034c0068e7904223a3c2d98e8b0b3a01b473f80011d1219a48e186a505fa3a02148c6010a59098e013802d0006274407685091d19094e97d90488423005c00085d7001a39e408d8586829f429474241178cd209b4054cf4726e21132006c00d01523a44013802d00060be415380ed01523a4400b8e77039a025c0008e8900d6033c27785110a161e6c7458e8d1062045a006c0a91d22005c73b81cd012e0004744806b019e3a0c554814f0f3620c400685110a163a2c746811787ca2534222400d9d062aa400b8e77039a033c04b806b029e1e6c408919922c600347428343022e02a4748874f1d1e094c740806d1cfe084400b8e7701523a440e680cf006a000c6a5874b0bc617842ce859f1d1612dc25786a30d5e0a441b483b1078e0efc73d87470c0613347464253802e39dc0548e911d061d3c7478aa9039a033c04b806b029e1e6c40880350bc616742cf8e8b0d6e12da0a7c0a91d220004744814d89fe051e3a78e8e801b045c013802d0006003427780ec801b3a0c554800c822f034c054c61305ee0004744806d1cfe19a40818027005a000c054811713a22aa40768e8d1d0614242828e851d1e3a2c1e28fc7116d045e0008e890a0201b473f8669002e39dc0e6809700d6033c3cc879b224220c44a58e8304da051a054c0011d1214040368e7f0cd2005c73b81cd012e) (q (ReplayFast.packedGroup 6 0x1c74383490d9512242e3979260920f0a241c7838b0d1e29840928ae08f372b640928a5a85132a2424d86b3120e162c3cd812b0512242c48781691a0a1a5c5b7490b9a161a5c5b842898f3604ac24d89070b162814144890b183d0a264838a890e5e1acc2c592610f3604ac144890f02d209cc5b7490b893624dc4df8b7115821a2c68648cd83de4b3a3cdc38f120e162c502879b15862ab4466868b160123361c7890b121a2b0434b8afe8f37241c502838f0aba04a44668a0324c62804345879b0d2e2844560c73f0e863d747f286371749201e40383b8921f1cbc14492610e623f3c18382270f8609ec16c80a51ea5241e1c78e1d120e1a3c34d8aee920f37cc70a8e1d15121cbc9b781f1071e241c544872f140a047c391849b0d661d142cd854b0ae6360c7d1843115ee18dc5608f99121e2f7c5624af7a7f22bda560c7450a9615cc2188d83071e241c1c5849b040e1acc1c3873f0c6e0d9c83e8f991daa34fc2be857f1ed23f0c2cf8fbf0146462c60e8c35158137ce1c78df31c3b3854544872f140a047c09581250d1e38743978e218a523eca70ec29d0e8a23945378a691482360c2a5857308622f7c37c936f14e1385624d940f09360e3c092869b15d92a261c3838f1512162c34d8acd024a293a544c387071e2a24095869d154d2a261c3869d167528161c58387071e49e4526849b1c2a2b5450281f1151138561c58387071e49e4526849b024a294c0f78a88949b2b2c0928a4c9c27452430a4e11a4e62052706c5931599381634788d299331c44909495182d204ac4a8487d9eba21f241dc1690a8220ec9c7493d81ba2f7c89e48bd888e04ac540449b993216242c785910d660e1c24d893d02563f2c7028a95117a2962702c12b1f961acc1c381eb1c0a336463a88050ffa1ebc704c16100fe2e0a702c1eb02562b4e89f897695a320140f590f2927b24f4545869b14d124f60f58125127a31ac8ad8d08927b0ee440a88170fee229c49e449b8b220e3c2c785890d660e1c24d8b050d362ba224dc60115a22c345068ad3093604a49404ad19c0a2b4456b4e059c0e38146f34e079fc225da702cfcb025237ce34d8a08993316242c886b3071e0e1c1c582af19322b6c572936d140d32662c48df3267e326452e8c47024a37de19592569be716242c88ca91942379c85688bd92ee05a445e4df1900a07ac94c4de79bce0494a114de7951604ac50b4ddb8e5e43f2058c0f10161324e6498403190d372e5288a348ebf0cac3af4dc59baa09dc7804db79b6e3edc3758fd49b6f1bbc3748fb8920307bc48046b3871e0e1c6e285530e8a1cfc39c85f522ea35d46db83ad0b6e144430b86b31b96161a6e2c38707161d1439c85f51b8a35d24a8d0dd12a1374e0958a0695a33f2c528ca5115a204a45024a51825604945284dd183de04ac9704dcb8cd61b9a6e2c1dd24b1370e5048dc195b207c45764dbda48e0cfa6dbc5531aea1c540ee85969b0b35a48184d778c721d0c32b8f891f5935a62be861710cd27ee0b189fa9a9b154c2fa917526be253c30b858720621b6c9944d4b8bfa44ea69fc11903191f860e387e0927f18fc49f49e591e22792458c1c71161026604c9408972f00cc5cb42238c96088a693c4f925cd348623d917a92cf11cc4b3421d89e608724d2c6711349098e05182629a3f07548b646058b9e1812683c5c12899339e31f9008853f190c14f4ce381de4e9a639c03d203d30ce282917890731d5441c494f8b86253a617c1af0cd92f46243916a8cdf068c3374bb18d8a3b620c7c1db031d2e5e00f8c32971718ec9e64b6b86624e4a5b0c5c7268d1a5634a93209553374418d4a938d761b0428a8ed09027017c40947e181e21f824fbc05d07d2134421b49f38a0a31ca4b3c04104ea259a47ac46311e923be477905c86030c0413049f183de21c24f2c9e502450f662fa8d7507b240c24f6c5c51ae92796367909293bb338c95d92f9060637da4e8c7eb0579273e2e5911a93631b3c28d49978a8225dc2d28995823e2e5a4c7c3f91fc9262e3678d6893031c6476f497d8a2248224b5c12b0acd2546095819a929b171436584a1083a13aa4a5c50b0a7525262fc86df25f51e363c684ab01da24262fb8908928302ac84182bc927f1b6c6ab86c30d923d7a49cc63f0c860ab249ac5710f7d24ce030857121c204ea497c38902fe4e2a495c35906024f720adcfa71e92056c71a41ad892606b435348f18d8e424a069c6c501a522fe2fa855313c522f64fb92688fcb13cc3f248b7839207d2458c15d1f35217e092812915b520e62f7882f8dc61d423f9c42328011f6e0c3818d03be16da3eace65097a398a3e9c95d1eb11efe030930708711eee01980371a4225fc21c479b90be04ac0928a86819b20a43bd8445019a020a3ccc505095d1da627d912c8ecf06fc02c81bc8ec3017c02d81c08def0a149fb46d98536512c36893248cdf04340e981888cdb016406046698f3e2012310c6c105c2184e28892a08bd717ac33e868516bd17ae5b08691171502a669f80a88bc7148c5498bb08bbf17ac48445b18d8e4baa2abc37f0b6114ce4b786588a631b2414d838705c1140e3e98e4104ea3f8a27ec42d0c4113de31b876889cf07ac09291a88937126c34e8b7a8937126c90444cd83d643f224dc71d0d361a7424d8b7b0d1e139c34d871f099a) (ReplayFast.packedGroup 6 0x156c2ac80388fa725743e98e9509823d8a1eac6cf07a9243e593831716ad21c629386f10da64e8c2eb8eaa840718c436a820290d335cc475865a900f137c77b47bd84ae14447cb47b18d92191c14c86bc8d670e1c14d921c8d1b04ac98e437d83ba0df42cb46818e3636720c0c1810bee219a24ac495000119fe0f081548cd3402c994863f123d17860dc81c30b8e32b2040c03f01ee057404044e788ca1b5c021942e89371ef40d0428985364c02140c7110ce907a6288929e82c3089c64840b1871e0e1c24d828902c219a405881e915ae1cbc1958281160a2c4445c887909ce2c542c58af521fe047c7d18a17178e2be2273cb170b1619fc57a428181620e3c14481e902c22c5c1408b150d022ae2140c0b1070e0e3c14481e915ae1cbc14080b105120e3c0f486b3161a1d0c32e82cb87f24ee20f4c49b05121acc0588669070e07a463c890f024a2a620f4c2890d6602c4334838703de07a427382cb25a22e0a273c66903d204ac0f78ad2859746c463a41e98cd207bc24d8289071e02c40b0838707161cfc0f482cb168e081c52c8367024a3c0c2f0833d0ffa1ebc9c684e68bc329645a3854b064e0ca45f9892b26fe385c03f84e78b16317a165c0b10cd20a2435982cb17062a541ebc31909cd0b2e334816903de201a0f4c66903de0a2435980b1070e34246358169100d02c63348161070e163405881e905960f5c2f08593150e28943468a688bc307bc4a883d7143a295c2c9868d149d0f5e39683d714fa319c59d85930d1a314a1ebc12507ad1696095924e859707a4058838f070e163433482cb08be21c41c3838f0cd205842c680b103d2169416585e10d1a284a2f0c1f100fe267409487b08b4b2a9c50087b315590b2e16585a51db60cac70645a58b262ba2165c593141107a6359838f02c207a45858aaf0d1a164c57541e981620e1c2c686b303d2318c2c98a81198a0b2c5b741e9816219a4359838702c204ac2c981e90b4a28fc165868d18e11696548868d144d07a662a8a6b141e46c2058c6b309360e3c1c381610b1a19a415780b118da2dec5838d0323621fdc40a8a8d03d64b3a058c58d016231dc59f85930d1a315a058c0b115fa422470340b182d202c40f48125150507a66f88a82816305a42a0812b12a246c40f487f50ffa21743e088591e9e16947da856509f612fc02480b10bc221a43c246698512126c359838f070e0e2c3a287430cd2312c6518adf195e05a42c68c9b0b2646c409585410fea1ff442e87c110b23d3c7da8565091602941fc84eb192519a648d86b307160e1c1c78289195231243348adc92370e2c144891b140a328415790ad071e26fc2c58c8f0a520b1c5324a05923605842c6838b193e1a1c5a549bf940a2b9248dc38f07161cb47fc899d1ba625da0c6c18d03164b9408d803501d211742c3469983be062a0b0c38b051205841578699215a246c3598ca902d21e7e195872f24291a660b08289070e1a643598c750e5a246c24d933b18f11a6634c849b05121acc0b0879f12350f5e86e83d6921f282c691479f900a1fd48b7926902d226fc691469992360494359828902c22a541c38a5902d2126c4878a9882c31a6448d816109360e2c3cf8a4d025604945214a4d949a16347038c9a949b381c40287fd0f82441c0f68a438b1a29723cfc16112361a640b4849b0f3e282c86e8ff0941720143fe87c1220e07aca07479f9236126c09581250b1a2a0c2c6891b024a04ac0b0872d0b26388453446999236058424d838f070e0e2c3a186990f3e1cb42c68dcb18c91e7e39685930b1a38846e58c528d3329342c98c450d321a446264699a5f23f942c6822707f2406c62341619236126c3598387071605846248ca30cd32d342c98c8514be0b2e0f68125100a1e7c9c641618b26246c24d86b3071e0e1c1c58207059607ac0b08cd116f601fc50586991a3905860f5812502c228fc11892d1068105863348161147f2cf44028a0f8fee2fe2334c5930e86334c97c8fe50b1a089c1fc901b1989058603f8a0b02c219a463742cb8716126c1c786b31236081c2c98743151a289c53581ef0d322a3c97c858d059604e404788bd1b89246e359838f12362834359838f12362abc1448b0d0b262bac1c58add09362c1c0f8807f040e282c34c8b089417164c3a192f90b1a04e404784471ba9246e144849b071e1d0c48d8b110b262bb45078ab10d322c3c97c8fe50b1a089c1fc8afd0252406a48dc387071e0a24521872d1416164c56b891d12362b0458a943724c1282e1c7838b070e0a245308a3e90e32ab4574887114152986396876f17f2282434f8a0090e307c418c852910e1290e1c58387071e126c1448a61147e290c5648a17175607c48818b05103621e42c5931115e9290e39c838b1485298656a8b11141e16343d98afc947f2b2c572832b140e3b6c502c58d15b526fe402890d8fee20540f783b8920f0d9c7814289851243ba482c48b11c31b6c6ab485f83ba062a383cbdf0072191c7cc4289940a047c359838f070e0e2c3a28289120e1c1c2a585730b16360c21888e1130e217c55f8125147d2386482812511c1217e2a58bdf1f321be44b78c99031603a40ef845d02a51c1e1c582890e0e0e3c42f8a5c8e0f0e2c359838f051204ac56e8541120e2a24195872f0e862434113865d25f2195c1fc8ae30c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d7c4a78ceb20164124038424b80060e9c91285f50aa6216c69e872b1ac6092c2e1935f129e4cc41be8cb10e2a161c818866909fa1892125ca150b361d542e080e1015909260a180e300f6092442d879a8493038c03d83a717ea1bfc37e86f3067a1fd43fe880110b20d1c124824b191e158c2c68c8284971cac0718c8d0d06339c64541a78db64aca0a2c5e920a1050e396814319b21a745ad41438e5a038c642814304962ee418b814519a24e8c2eb81a7076e1ba48e3881a84971cb43958cd700f64acc1448cd50cfa334a0d3c1430e5a038c64282af062e0c946d241438e5a1cac66b86db0285051639681450b2233620a2c7550e5a1cac66b868319aa17b4070414399aa1a1c5ad40e3873201ea056c867196240c203dc72f00f602b462b40e18db61d4203ec5c31a9901ee397872d18aa17d4397807b188a1d5c3958c5d0e5a315403e8c5f22ea1b6c3418c5a80fb1cbc3958c5d204601ec622839d074201f43968c55149e07b456685c711364e0203ec72f00f631143ab872b18ba1cb462a80e1074201f462b81430a7a2a1c07183c71b59050e2e284a50d8e278c2dd90970ab6061a071c72f0a7a2a1c6bd40ad815a038a070c72f0e5a17d462a407b8e5e038462980ad18be1bfc0a187f706760cf40958acd00f608b459c407b8e5a1cbc62a85c70ea61c5c3958c5d00f603945cf4143902a1cbc03e8c57015a317c3a987170e5631743968c5507720edc0f78317159a01ec5cf85c701cb1b243a340e38b22317a070c72f015a163462f40ad8e5a1cbc62a86ff0de60384629854d149e01f462b90cf24de1c94566811f114a4b7442083f90bea02b2070c72f0e56317437e86f30d421c9411388a510a615841fc80d30d1e3162056c72d0e5e31542a6872b18ba253c4f1848b18a22a1c261407d8e5e164462f8a4f26da1624629407b87120e3c5cf40778eea182a03ac0031dca264c14b891a80e71d44369836d0e061aa2038c63f0db638f435e40679e9a070a013c72d211d006e3ea8dc88007006c2c880028037000c2c9800300ce01d40388027003601cc0568bd3053a16344d0899b027608c40948dd704de3c32039c00311be175c03380e300ea01c45e9836b0526502c19040678eb2019c113800300ee01cc2c8858d11be175c2c3853f015a238c4cd895902524ddc92392fe80cf164c001402b87c2103a001c6970006250c467858b26da24c2001c0030d3a4c3a014c5d70da64bea001c0030eb20d8a001c58f000624dc07280e100ea01cc03880670056009c00d80290b1604ec86f8201034e174c2e384af0eb2099c4b989c9136e275c0948ddf1e323b8c793807d00f609341258143028a1232133c0e5005612bc039801b004e162c09d90df03ce01dc133907b114a22ac42988790c0e175c2c3853f26ee05b44d74267a1be079c4b28969025220347938ef30b3e181a014c0030b1623a447c933f1196171c476872d0a821d6446b907b108e228c3158801280e3cc44c640038b16099c1358003005109968658fae8053009c00d813700ea01c41b192631bbe09bc78c4003804e006c09b8003114e498c1e483c500520992135c7590bae099c2c7826b247203841008271119623a446d88d7107623b2138c027003604dc921426b8732000a133c00304ce0f1c001875700ea01c4014826884cf000c1c680e1004e2f3c91c8399221500a600d8029107a08fa132c07500e209ac1338dd904ca3772133c26704e23c5a41ec0030716006c0148d7925a91d661ce800284d701d40388f0d1bae09ac788467b8e36172488d431f8b863f4a001c0290036000c494807500e2038c18f823f0525000e03a80711252038c19180030cf624940398319158a0d9c3ac883d130e37d23acc0e1040a1d640ff4ac5925201d403880e306464ae414940038cf6000c14e4ac189e6111255fc59d095d146e366851a934717948184929815a24a44d185931285268e33d872306cd267e0948fc491ef06f48e281b88d2f4c3c05689290d2e1a2c4d14697815a4af434b89a0902f0e3c05e86cf05c51d661c786cd0eb1032606480828cf7205c871807700ea23e44cf8abf0e3e1c7446b88f721661d3c33d4abfa47223b44d9c72d1f1d267e03b8073114e161c46b855320f623b44d988a4915b072c0fa4817902e009c00d88ad0276163c96348ad8b16205a453c07700ea01cc6dd8586902f229c560811f21c64c3c40b8fcb2005205e49290e3261e02b42c4899f102d229e871930f124a079c0568817902e22b44ac4817a16602b403b80750772205c45386770e4a1c744d148ada0f622b440e92d3077a089c1838abe958715c453c4ac180e601c476a829c957f01d40388b2e930f16348064925930e038c03a8071124a0c8c3f649878006261a558c2a30705255e0308956954f1b246b7870d0e221d1c3a58f9695231c541c093d295131a4467042ff8d761b0417f93d2950f14a42938c5095071b6c4f54a8188465142530d32d067a1bfc38292cc94bb290c12f4a4d8e324ea495a4a438c7a084c32b4a3f947e065c0ca8f08947f00040c98eae94271ea48a585cb23cd234e04f90e8918b381446288d30d262d92507c0ab0001282e97d83b091a30c645ac401192d604ac6de400591a200440024a058b5e143c64a49bf96da1a4c67e49bb8aa215ca4aec40b1e2525464dd8fe69237) (ReplayFast.packedGroup 6 0x25fe005865d0cae25d621887d492e71c4453b8656922b04ac48a4971803e030a4b7c54b0b0d25a63b380c327ad25962a98908854b00dc1524959863e4e243dc49558e36153438a42a18e360a843ee4951a52a12221d2c3a3074a03b24a1c0b105c124f609281eb1e0524a640985728bcf1a3c49444a78bce16dc6838dff094e12ac997493784b219da498c6e50dc603b2494c3a70d3a1c8c4628b410e5e28ac53e858b16e523e647c8d12924b115c4dc491b8e562e3247cd33f162520062aa880091db149c7ad487b895a1aea405c38f101302f42e981be8ac7174c2b146ad8c5e2024405887b0fd6220c3278e01097e1ab2474c71b2489238e363868091bf152c40040fd81fa236e2c688c491af17d46c248d391a6235c25e84bb1d8d235e82b84c11d95006e00d8dcf097613046e648d39d9a418425f905890070e74401832091a317f4417406780ce0702467d2fd07b9232e88593d68be317c407648aba072136a452d34d24ca089c08f88a4914f2a7421b43b7894a0eda452cee926aa205a1b0c38f06c10406080925891470c8c16d428999624e1207ec0fd07320a2243ec12b26ad000e00189ba90af000c46948518006246a423c00312a121060018a4c8e0f000c38348138006204a41ec003127920ee0018a92901b000c43e478d80061e32299c0030a650fb600183ec8f77000c3dd480180062e6a3f7c00322a501b6001806c8fbf000c4fe414f8006053a3eec00318391f56001896e8fa3000c95a47b380061f7a3cdc00323651dd600191808eb3000c614472580063292379c00319ed1ac60018bde8d5f000c9f446a9800625fa34bc00312e9189600190248acf000c8c445518006456229fc0031f290dae0018f3c83f7000c0fd434780061f42076c00301d900e600180388543000c2a8428985120a84644869316910a86150836f00f60d1c1b5933b0d262d721a3ca6f00f629f2150c8c50e2e03f43a9836f13ca0d1c03d82a11172226442c90f10a7e216c20593b9133e29aa29fcbb5269e0e9c60042a1918a1c5c07e875306de27941a3885b00f60a8453e8a66854303f403d867d0a7e29f4150453f834e0e9c03d8c0b182a29c2150ca73054229aa1a3c71701fa1d4c4f2807b19b632f445c876f10f222441a341858bd206121dfc24d1f2d0ba60f78a84853b262c478822284e318941b940fd84e203f42e2829d00f622cc8b78d7502c649a2039c28500e503f614482710bea03f403d839d05d2299c60a8c0085d3231487188c501fa159c14e8271077e14fc205869305d22aaa29fc55307420e749d185c7113614fc87b456781fa23141d0839d27460dbc14e8271197a336c2938a6f058e154c57789610b8e0e3444d853fa05a055435793290b0d0dbe2c888c48027004c2dd40fd84e217d4462807b0b221dbc43a889101fa32e46418cc711a221c207ec29d118a1a5c2c8807b116645bc44c885510f61dbc448887506de32044c28c87081621c4755816d240e159c75880fd0d26072c382855f09f61fbc1b6436f84e20a7446286970b2201ec8a0836f176a09c42a9829d118a0dbc65d93a30da61d4c38b807b016214fc2e3933b15cd14fe2db874709161b249448cc086df01ec44f8843116645bc44c88550816481c2b3853f0e0a0dbc0b185bf0b72122c2e390fd110e064c5764697918a322403d8cbd0ede224443a859119b60d1e1a388708cd31b3c868462582c635d22d2d27d240d168e36793128b0316049e94563871e02f44d481c109164f02246c63f20f10f261c685d326950ee6363908a84e30a2414e82710d262d6c03d93b90c9a4982138c27119a50ede36388e086d71a4c55543618d9e02f4170434786322d7a190c003218d0a86249840b0a82187442b88511106217418a89e70b450a7662c869316710a5e4dc8ce70c3e24fa144ccc90d262d62138c7b314dd09be31f86db0d8509ae1c38aa684cf1c443a786bc849710c49488572818f031c4b880590ae50926063897100b6034a0c1c7130be5050e0a1837f1e41050e36384a50e9e1afa071c9e320421c3c133407b84de060c3958249199a038c646824b0ea6050c03d83a7181a09ac66f8dd115e60e242e38981024509be124872b19ca1cac124869316c509ae2c8824a8493050c2fa824b0e2e050c03d9023074e0eac12486c50c72154c38a87dd066e402c95b42678b8a129410d93c90b750926125824900f6050c3a981852046060c45f859104d6099c66e8af100ee32fa135cae9198e32e403bc1ef0a4e01da133c6ff0dfa169433e8aee843f000c48d91a5007106167978b610d623b920c1c58d028615342e181830ae6061402e807b01c6162442d8207074e0d846b18d511ae206646e14185830a1cac53981430306170c071807b0b12099c0928af3071205fc51d8dfc830b000c0a1854d0b86060c4aa871b00f6061431c8d8304d5061603d81430a9a25542e181830ae606141f485f5129d061600184371e42061410f426ba7d21c52133c0e30e561bfc6468a731382337a0c1c58d030509360018d948307047c0a185c30a9a1c6c03d85f526be060c126805f00b2099c135853100e218fc1508a9084d71cac8778cea84cf17d481883a7225509362e185f52662216c09a424b81c601ec1d3835f028617d42a9807b10b60eac1d380e30e561bfc379824b023e44ac09c926f0b0e)) (q (ReplayFast.packedGroup 6 0x9ba672c6db2601337ea248caa99b726dc1914cd7952a124c53f4cd3a0164a9c35f4cd195722db40558b26999b149c5114c9986323262664ccfd1a52124c69c4cbf99ce4fca65ecc97196e124c6544cbb8d262f9a129c0710db6094a65cc761250932ae37086df01d9259687b85f512c932963498b6c993f2de43498d169597016c5654c9b8442327264cc31317652bde13d848b008d11565a3869318f5114622884548b6312942e28f210b761c3c3a485b080072bdc0014a5d8d8a2972649cbb104a932261cf9164990334442058cfa95bf1b5456f4c778a82009a638d2270dcd31be2fb80fc98db0c5c8424c678a221d4221bc70f0c8a10dc2b94c658d821aec3709164925324a43604965a6522592631c6e90d4d24ee49d903698bb1cbc3958c7e98b31af435f8645095d314e2548a678dbe1aea292c52514cd313624a8f0e90f72e34050824d10f600e20bed22502f930e63418c3898970df49af48d78b86162c46b4c1d983a312c0f88b109897299460e8ae4988f33ac661849319b123f63b78731102a203c83b45df8bbe03b23e9c63f221e3d7c33a401b91fa006c0ac87d2985307741c14c1fa016497c35d4c07980e285a4acccb10afa1ee2275d32309d5176e9d285db12b23d5a43fc17f0b8e156425685bc8abf227c995920710fe157a4c1c953050a260a536d07314d930760f681eb195d301e54c81ef14c92e4634d8b9096832d0470b4bbd8dbe2ef2600c72d0e5e31d25fec72d0e5e31ba5f8c4a31b3d115622a863f1bc12f7e28792fa97a70b6417186c91a29160e2c183589333028c04e88d3133126f62518046806b26f401a84b4978f02ac15e4bb996be2e525dbc91f0ced20069568801007123fe80592a713dd23f647e88ff1e552e9631f8f98973745fc2c34b97806a10e253dc5070a7529b6661852719c1299e533852714d91496294852514f511a62348e3497231a4454f46618cc2198c332905e8cc34044330901888d340442349014971b1af435f80a304990f5603083d496832d047e042b59fb63aec15a8ffe968b00fc01e8000965f2cbc239846d1ca923be4778b4525de396a5b0c42b0a792d7e5b6849317052d6e1428ade86ef1b3c1bb4b45a0aa118472a4b4188de3eea59cc2f90dcd2cd661f8358965f396c2389058858f14a416349858b8e26022b5c7d51309000e2b580930856173c3658d83262e016c0019443017d128640b836105e634520bec6271aea12840be8038963708b45964b0fa3062fc2585c0a1013a48d2584c5c122352c062e3817f07e92bfe2b5842b288608f4001456392ee187408f856295fb028404e82e08a934aac71a43159f560c547a882ef0a9127ee9ce89fb1fe12bde215831e95e708c49a64aef8c6e3e62576c81720e20d82573c9c302fe2f3a571c2e126160b8a570c13302621f5254bc48b0c4d28465088a9720c632aa1f8cd4b07e1200e1cc880280eb258c03a429d8ba60a723ddc02f0f75230627a88c08fcb03dc3f246a98c0a1aa24e1c035172d181631d89c28a9f153c3024adf8e5648aa310c6210d79278603489e083f303dc0fc4adb839e4d4a3c6c5530f191eee01087ba9183072c4604ad98d92511a027c09b009d2b4e3628bfc94232b8450881f1161d2a4e01180bb00c24c5a548c0610875256607489588aa30eac1d48550923717f419045a583fa173448c810d27ad158e1fc856284ab1a0c34e825504b22ccc549869d1236095412c8b2b0b4a2cd248dc2550d3a1a3c12c8b3084ab095434e868f123622d212acad30d3a2a4445a825512aa096453b83ff02452b56464816f04652b4e341869d1e762e42565c2cd01852b162408dfe954b1a0c34e8ab4942b1a0ca01425595261a7412c8a15154a095450d4a158e3e3ccca208a148b4b1cac2d24aab83da182a553c5091417142c5054a938b162552548c58f12a90ffe22b8f5d0c6e0ffc46442818e264a6c1404a878e3e1c7461c432d865a3bc253bc72f0e562d124bdc54112f525964b2855311364ada537c259176e3082247c48f098d2936194816693b309643418c0a92ab255438f869b00f63e3a4aac69b13b11a06367868091bf1c6c46f4025804a37a22fbcc07236e396a2cbc54b0b8616dc2de89550bee165a2d2c6a1044e16941fc93ac93b309644ec45618dfa1582380c285240e1c049154a3b8e3e0ca4094926e930f1c64328898693930e3c4c049c3883a51424e0d301008e24a636f84ae85eb47dc17a43d5948e04da16ac6cd0e32108c4e782d507a90966494858b04b21a744e4936d1385179e34e89c084b324a42f38719001618dc22b8b852576096434b93ad13fb089c35049a18bea170c8184929935e179c38c800b0c6e2e144d0854b16d624a44cfc41f133d24a631b93ad0caa504449449a193421a6c34e8b590d3601ec1fc85a49343179c31b86550d9a1a6c34e807b16360e748a089a08c4f17d431349e38b9a1d74876485190a216da4ebc6cd217127263418b748c5314bc31449a18d3626824c6c03713192036366880c93871a0c51649c18d062d4a4ddc651108d263601a8023221a1b344c642f584ba0bd416d49b781d614e24d7c69b138524a638c800b0caa1d0449449a18d3a2d224cfc63708620a824bfc97f1f7a1c6400586550e1e24a24cdc7190c722e124c6c00b0d2e1f5432a49878ad21c524c2c6b11f31) (q (ReplayFast.packedGroup 6 0x1b445f48317030a4c04369881919fe149c44bc6f12762225a40cc18526020c2463e874b278d061613d8af3196a0c2463e86d117d20c5c31c86c510321fac720407595e632d42e6830918fa0e2469b8d2b02fe06148a08be921fa079c3b385e900e906161848c7d0e56061469d4d378e5a2bcc65a909b189b0c645c94bab8e5e22cc87e873122de079c5d54309989a2bcc65a8309071e1cbc4858731044e1ffc40790fd213635540f3830704f626543a082da86130c245f44bab8ffe2652579ce8315e62c5c1ce8c410e5e3a12579cd8f15e61b341ce8c410eae23a44c28d191a562eac5504af39a6e3b74878839d18822bcc5c947fb86264ef411687fa9d0b226487892671541278e38c89e29b1f363c741c39918f9363e5f4839d18821cbc44c90f1277a2e4a184c309121531361958b170e5e43fc5e4c12515411e2e69b869317250c261168b9284fb2b240958c2684571e2c27d809b01e2363c8f181f3045609f418490848ad300f407785688ed30f8c25f85698ed22f2405744398ad210e224ac4951899386e70d846b08ce387a70dcfcd08e6386a56dc59f15b53a061c584e89cff3fd482382b71d9d39f69c88e7b971e08b45f34ad9871a1c643ab87928c434404402421b8d9a18e4368829b01a6188410d8ad89cf338dc59c4e778d8a048a736c12917f2214e3fb88531cd9146e3a9851a9ce304940f6915a9cdb0cf43829376898b07ac2624e6383de04ac8d44bad844e37925a8c313057308b415c91fb18112c8e5918b5106262eb272ec01d214d396638988ef069a161a72ac23d047600e25a2cb450105394e07b80889ca301bc04d84f91055393e3498a109c97018c02e8ae28553048c1544e499ade1c4412b41858eaa0612723c42501a5390e35286f09c834d7483a449188161242420c54b083e10c4420422f845e2cda71fc75d1c5f1c64717460d947a0a1452c42d780b647149ad82d70c1938f6113890a9c77291c89248bb89e212ec45d486da292209c27f886d05a138e614a82e0859f0b3c1924e3781d60c8a6fecdfd038538ce8d582049bdf0bec6f782d8972f007c5cb4e31a54614ea717c6cb20fd37067848e1f02b23d12643cdc103da07ac643493d991e2bd449e8a748f67252c3d94dfd9bfa0702714c6ef20d1389ea128a3c9c4b1cdc9024e238a2e47a270ed01109fe405a4c1c98313fd2c8e18c8317164520f62148419107a1a5a700ce011c2931c663893a2947f28fc7b78a3f1d463be270ac6cd01a62b8a706c7190e1e18ec6a546a99eba00e411e86a89a971ac46a58038907b05446e6883d04b93816366823d08621972700c6cd0c7a08ec32d4373a1860dca2d1c5c50b4537f60e982049beb1c5c3a982789be712945694df186664842062c0c51479278e36289e2818b29fc09c8de7018a283c50b42ff8aa61c6431c82fe930f10aca0049758d62261a41dc50d107517864ba8ae08187008401980c3027617823c9c5d30f2510be20e842f0d6137a685382689bc329945728ca1189e32a40938e069bbf34640958b169bbb04ac5bc4dd997aa04ac55d44eb89d614f224ac001092a0adc78f4011944a00445004dd79446102c5124dd3846a08c450c4dcf82d249a26e6c33320652206224854e8df71cd43a183dc8c9f1744099895725b9128e25189a885ff129417f455f8abe1bec37e88810c9d0dce110944484cf0a1413383729b97028404e82de908f1c4c4234c29817a0e3c2e98ee9185206fa6e2c29906c136ee25180388b631b1c2e983890b624d146dd45b182fe16c20a1c5c71136050a401c399014e1b1c3ab90951005319e1f68c66905f17e44174c29821a29e2401c3a11852200a6e1cda5102536f69838a79262d36ee25285f28a5f49546ff852f0641369601b919c932b20144ca9268919725a4465910a9b3f09040384c298d8e32aca1e4551a8360bec67345318d8e0e1c14d853101761ab404e86af18521544655849f0d7d1c8613d941a86f3089c1bc462d8c5a1c826cec6db0fa5314e31f8c218db6506c22b941681c7129412b870f01c523e647c8cf70d36308247cc25519ee1a3c34d868301fa249447c439181620e421bcd10506f130e612c8c38877318fc1dc4bf18c8a314a356c64517e1099e11a86ac843f0dec13341439aa2087a071c14301c522f60c888bc80e333dc0384d958eae2ef265fc1c3021a32b2038c72304b209549f68cbf0db618fc17d80710d7a1cec9f24c218b1603f2563cac7267e30824a0c3131281361636d920895cf171c57345dfa4aa173425385de9aeb1a3c34e8b229ae7514c94b4d51813e028c2dd4d4d871a4b224c2c38f13092666477899890a31c944284d4b82a224aa4cdd44901a6266c2b5456190a61582634c72f0e5631a24d1c5c11ad2268a570c70f15c24b722b5c431083e15aa4b8c5d1003e04cc03348cb92e2232a4b4c1fd0b9a0e344b44d3f948e21a222cc80100721c4c22c8586919707f42e685a51195268e2e089a29a73171c68ac6cd0e324342686c2a30eb1342e46883209a0f0e3c38c85fa9a0710949d649779a8e26544bb48e98eae23a24e8c6cd25f11fee4e887fa99bf337c4f74621870e0a6c3104ad995b2017429845618ac21dba37bca2f143228b437b8a1c99ef379412a4aa983a22aa255bcab71933009424480fc940b0a64310490f9932243a038c071140a) (ReplayFast.packedGroup 6 0x47d42e989b5005601848fa83e7086a01dc0d58ca722d600cc015806123ea0f9c21a8077002e0ad431c863704d2048c155900b24be248451742b59b16291a0d5c02b00c247d41f380390faa00ac6c587bb042e247a09ec02b00c247d41f384350d96005c6c5809f021a00e43ea846f1f4e15ec08b90171c6a072c09e81910ba606a40d58ebb28aa1d1c01e857708b6475c40982b50a760444301901488df04340d188688057162c0154415a3be38d21e9c67d0d062a7a015c02b202a10542c683d2882b00ac80a8571201e103c2ae801722d638d402187d70ef6208c20a864b01f9103e230846f2022045c71a43d38ae2403c08f801709823aec9558e3508de43bc53a402b8056162c29e4201a63e40420a6c5050a71021691f8f7c805712e42ae801717a215c471a900f008602140a6901112da00ac412878302b7338c0418ebb01f20f4c803414d88f629ea042d00f17a238d40428fa682930f9427c92db19c5021607b8085029229ec4b6414981ee010c00b80830ef21dec8a488230056103c80880150afe05247a440858086005c22f847b010640443bd88230055005e0a69015010a3e9c31180170173075c1004017810a3e9c0a690150c4602e475d815b1c6a00f407781910b3614ec29e85070a0a142c25c90112026406405783e50f12457c00b459b829a4054240900f08f640441f0845f032202147d3862301723aec0ad8e350b361bb46d590068b3702e475d815b1c6a00f4077814d202a1de43bd88270f0e412c05790190972128e285853882b705340ad41598f02166a05cc14d202a177425180b902b242fc71a4159829a405425184dd010a3e9c2ee81af1e3206cc6c581591e924c3468f44a38c26053480a853d010a3e9c2ee81af1e3219b471a81591e92053480a8d1f0796053480a80851f4e17740d78f190cda38d469090110902403c1f0845f02b23d242be8e1d034a3df425181d5007e025c083809d200e1fb407c89e10f2a3ad417287750cc119b60a6918d2029184e0428fa7029a188c80a45dd829a40540428fa70bba188c10045dd810a075c7d345798b1204e21bbc7a906ee452a251c1cf0afa405a1d2d011263e112c80986130cc10d563749018829b053435442639c6a00f4030851907d20f9c809901108d250a486b41878afe11a20aec10b158505360428dab1f4d04fe2bf9010810b021471a813f1e92055c8ef8f18827f04fc0428e35029a056e16e9014829b03fc0ed857f22d215f4808900f202e3874231821d0c06457c42586ef0a5a401c37484bb2032098c809413f810a38d409f9169201e3df478c81930afa405c048845f090e11fc80a8e1d01fe180c3c791e51d7504fe042808b1c6902160f3807902b615fc03c81e702b6078409f807903ce128c70e901106aa057478c815b021603dc6c5857917ca053475d809d00b21f545e68ac30b16403c4b680430dae20c43c180851b8637a20a6cf7d1c3a404480b81cb01ee065401e810b012e01a45618381201e1b5c3b4882922be27ec809413f80f2079c2518e1d202e072c0ae8f1902b6042c07b8069013e076c658813f1d760254521819103da4b940c391950b3a0e947ff87970bba0bbc4379019109a1104288901508d2404c25e852c827f027c09f81a9029a0e94949866c94874044085803d1486404c5618381201e4c7c25f92d8948702540ed810b00d22b0c1c0900f0dae20a48af89fb8f0e20ac2ec82e50fde40521c0c10b158601e42bf896c86ab01e40f3815b03c2056c1aa83808f1f13043c785d8929b12148b549018af6404243ed1691c691e2e2bd878b202113c6278901290332064296480990121e2240cc84b1013457c10e47939efa4f2c809478b8afa1f947a446ed84ee31ca359d0070dda4062354c6ef200d18160cc8f250c2916c637690068a0738d42359010894715f40ad44218af6405a20ec37f1ffd0ed62be8f4887033e9c71a815b02ba44ac78c416f948605ba1b8c7170ea62792188c7190f2507060e0827b06e10c262d8812285e721f4534812515d106162818e790525046e55681251449038e3188ade80ef038c774838f1012043404f807706c2181472a407781c63ba41c78809021a061404f80bd0e3201dc72a841d129a26a494b838125e242ea03bc81705e601dc19140e381c6046c0c287190c72291a0c2c1850c72447ca248e551b8a00e20c2c41d0945046e302838f0ba602f40e080e328921c6431c8185023643e2071c6cd1a0e01dc2e9838f0e3226d495180e30f26181425b86a90e9a226a0c2c0771caa2bb2071c20b1352108c29d40778ba61c64334407595e632d41848c7d00ea2c5c18880771a32038c6998ddf272e4b7c05283a7188247e409683070e561acc69d40e386221e2c366871900ea01dc1848c7d070e377c5848d2b0e5a04b41d38c4080ef16245798cb500ea2c5c69980771a561cb4710818480ef01d40718cff162e2bcc65a80770b1234ca071caf3196a0c441848c7d0b8615341c38075162e1b3c071867b1a7634cc395876f0e6221d43e1890113f638842eb811f19d24cc427e842086232e4c5f48075162e2bcc65a831110320ed4550481997d208b403a8b17102a1fdc5e4834084d7171c0bf826a80eb01d43c541858b1633a203acaf300ea061469d872b213632d20c2caf3189a32d203acaf300ea34cc1848c7d196a)))) (q (q (ReplayFast.packedGroup 6 0x4bc25c84bf0aba403c02b8483086a2f6c1ef901704560062028c50500a238d4243853680a30144808802b1e3201e407b80850ef21dfc41387cb013206440cc8ebb260650ac2d9900f12da0aaa04cc5050a72005c300861103ea072c80b408581ee00ac78c803f0a0a005c041845f0a6d014680881e700563c6400b8f7d020e064c0e380511c6a00fc07b80850f921f1c3be87b5010605c404c896c810b079c80880511c6a03dc0158f19007e3df40e381930a0a005c0fa86010a6a117c2408083201e1de43be88272292044491f86d71e92078c70e40519efa14140158487260a14d480b861b010a3aec02888f7018104f60158f190972133c7ba8eba82231fbc08882f7200d04460158f19020e071c3db81710b3a1fbc182901905fa044480883ef08f6436488b863f0b0904460e3809700de14040a340998b3a4272042c02b1e32011404a84ff00de180400b8107039e065c3118fa701e21f840888e730f8e0abc17287b502e248042ce836904fe1e641528ffe80934c9c7a440438b3e4a72007c00b0dde1ba4803800f203100f63eb91b5117500ae01585790056180400b8191007a3aec02c81af03523e9c7be81c70092403c021901501fe07d43e4877d0fae42d471a40438092403c01e8ebb035e3e9c0d48f7d038e06d401581910c02005c6c58bd11c6a010c07b81f50f921df4041845f12da141c29b84dd06e9012601e8ebb035e3e9c0d48f7d038e06d402c81910056012426c80850132045e84f8e348133180400b8d8b01ee07d43e487cb0efa02647ed89df200e1dac1ba409997f613646c58927058a0b5c8038fff1c3a0262024c03d1d7606bc7d381a91efa071c04b81910056180400b901501fe07d43e487cd0efa213c024901100de13cc739894d1c6a11a472993eb02120c347ed8acb200d012602484791c69012601e8ebb035e3e9c0d48f7d038e00ac30080170322405407f81f50f9a213c3e4877d00f2012472993eb1fb6042456587ec821312e426884f10a5901262399014807b0124807803d1efa0434561408b81de005c671815d0efe405c3e588ac810b11d48bd403d81163e9c0428e35007a03bc024900f0056064430080170fc21f243e3877d0f0e338c057845f097224ca045c0851c6a00f4024900f00c20644015801703463df40458f490c4640541318187026e12e4820408b802e07340458619202e48fc3d187b50dba16742cf909d2025022e08481cd002e47c480a8e35007a03bc3c2912f015e404c25c83e920810216024894d201d012602480ef082901260c8802b0c0201247a4808517a2045c8b590152022117c279878e810b064430080171c6a3b4c80a86231f4e22dc3e4877d22a1012601581910c02005c2be9017011638d476990150c463e9c0e581f50f921df41c08ce2805704f40ad801708be103c0c88085097200ac2678ebb0356403c024813717a238d209bcce301de36a2042c15b029a00ae0d5900f027a117c0159013010a042c0458e35036e04dc02c805f04ca3aea0dbc1ab201e02140458e350086404c09e845f002e06440db8ebb19c603bc25f8da8836f02142be90172026056c09e847b202213e40458e350356403c00b81b7035e06a47d38f7d0b7603dc2cf88950d0e289a042cf49010a404a132cfdb04d2193481440858356403c0ad813d08be005c5e8847b1c6a404427c8149263e139c75d882d0fda09a48658085160506ae0ad8481027902160d4808482bb03fc00b803d19c61dec3bf87870f9602bc89787e109721e4a044cd91247d001e21f8e35002e457c3be8ce30106022475d80070fda09a4454866105f2461a0add01502b61054207801702ba403c3eb877f0f963e9c07f81911da63aec0d48f7d038e07d4301878b202d05767d381ab02ba3d220d5c13d08ee404424287e51c69056e80a813d08be00ac00b815b201e018424284771c6a40440d587d9026e42c480b81031e92099416841aba02a38d407d9011002e06440d781a31d763df401e8ce30ef21dec3e78787015e44bc25c9013158605740818f49039a21b40b893bb202d056e20a802b0272005c0c881af08b504f600b813d201e45ac71a82ad1f4e056c80a87d70ef2209c8a4821d202215fc7a4923f1efa068c178415b83560ab47d3813d201e45ac71a804314f640440ad8779104e1b5c8558e1c82b7005c0ad41aba2d606aa156c2ad081f00ac09c42ada2d638d409e900f002e06441569015081e116e7698eba881f103c0c8805903523df404b81c7214e03fc00b8e3500d2010c3eb92510ef21dfc1d987cb03ea148441982e5061e0ad61919006855b2f4471a80f7056a3df4156845b0ef2207c854853d0a7630cc80b85072026404425c902688b704f48078bd11c6a010c00b81ab01050ab609e900f17a238d40218191002e0ab215ac13d201e2f4471a80430322005c0d482ad9d760ab405787890efa06ac67142ad897212fc4fc8daf0fde404a155ce1d0dad06ae09e900f081e25b453d9014827b00ac09e8a7882e7149480a413d80562e5c09e9011002e362c8b58a471c6a1944134846b144104f6030802b1b1647d41f38435097204f47be81ab11d600cc081810f02163d240b98637255905ce0e683e7002e402c22e8c3b24be23fc80980eb09de405c91f859f0f461ed441a817309320da41568920835700ac03083e7086a) (ReplayFast.packedGroup 6 0x72c04d857f00923d24865806b009e478a040c019002a072c0029013012e147c728407980320014809801509f6072c04d806f012e4662027c0f70a910066065802b1e320034807804d000a404c00b80191e92013c71a857f202225b404c404f890e00647a480150bae00140158f19009e041c7be81db0212063c5d38616809f00647a4808f1fb60344065800d201e00540e58005202600ac78c801700f23ffc177820d2032013c220894b0f96027c04e86011d3207d203cc0191e9201e480382e5001a403c002901300563c640508081203207844579011231a3aec25f8f751dae23d2040c0052026005427d802b1e321f7c4a581db0c023df40c98ada80f30b9c1758fff203202842204019800a404c006900f00563c6400a861500f238d400c8ebb255600ac78c8105000a404c27d801708be11f4044901080f3432c3bf87a50f92032c172802b1e320034807804d002a072c00b8079010602044b6845f0a0e14ec300808d03ed003600a81cb00563c6400b80f1022e3d2430a87a521961f243bf800d05ca032c0f983b3213e38d40428080801b005408b8f4900563c64082800d08be001480984fb0396026c00b906501ee056a08bc00d213e040c71a4109813e0b94076850b20320bbc20e410388d604fa046c3b3010b0c2c15a400d82063df404f808503b6045c0029013002a00ac78c801700d200fc07b80830ef2209c00682e501da141c100408580563c6400b8f49010a38d401f80f70106384c3bc4085890200148098057010a3aec26c808d0a79040e00a8005202600ac78c859f1162045a078c02b1e3206440cc942b1d7501460c881091ded005680b857b00a2005408180d501e211a2081d01700a2142471540f1a5563aea00ac015202d03560158f190332022a04bc0f101ee152475d40158af6404400290130056005478c40518af64044002901300563c6422f80158afa4c7c0ae8f48800b001404b8420800b001475d80d51f4e00ac78c819901160054807804d002e014425c82dd1c6a25b409b409781aa3e9c0e580051d7600ac78c819901161414078801708f615fc0248f490f4618143c38601027a14d2002c103099e405406a8fa7012e405c002901100921eac40888c0812f2404002c02b1e3203547d380051efa071c04b814d028e040c26790150972005480780a302e60b940f280ec82e7118427983e100de03fc0268833105620848af84110cfa0842002c14d028e040c2679015002a403c23084f301aa3e9c07f80a3002e077c07682e50afa3d240e48004829b040c2679015002a403c23084f301aa3e9c07f84b9202e180c40c41478206133c80a8015201e118427980d51f4e03fc25c802b1e32005c287849d202e05340e5860303ea14b40c8819310923df443692e51e91040e0a3901501aa3e9c00a900f00563c64081857b0afa40447a484f308c21b5c0aed0cd0c29040e06a8fa7028e405407f8015201e005c80b81cb0c0605340fa81910f5238d43eb81030ef1053608187c4828f03547d3805108f650ca06ac0d51d76051c28284cf0c4614e20a3c14d202904be2ce84b682234054182835482070054807882722920874081901081ab0054807802b1e320354088901105ba405404580f50982087427984610322065c8af8f7d10960a44178411181b603560528015201e005c71a80ef01aa15ec80b804921961dfc8a840d59c6a0054807802b1e32005c808896d168a1de441391490dae035470e831b0769022616887ab10621b5a00ac089002a3aea04cd4350105022e80a80f500563c640228017013238d40459013097a44bc09b878908d21e94081c57b0092405a045c015011502668b4808ba02a403c00b8ed31c6a02640459010813320242ec408b81ea00ac78c8045002e11fc2bd857f202e3d2402481050f461e1c3ce85d9015e04bc80784b90aba015c836404980563c6400b857f0091022605184d123e63bdc02e808908ee402c2bd861f26521b240a1829f0f190226268805d07d2005c8208089286605ca044d01100ba134477b91f307d200ac78c801708be1214240858b1c6a405421d803f01f613cc7ae808300da1de4081882702220e947a4857d1135005605180170112117c23b84850902404471a901519c613cc3bc8827088a112c00a8661022214447a4857d202e022c0a78fa6811300ac78c8017013202242bd857f202e3d240e8831b21961dfc671887c8133051c04c815ba0fa38d204cc0f501324044279802b1e32011400b80830ef2209c222801502223d242be9017011605347d3408b80563c640cc860301150536051814d0a22053a0a6d0191b5616c2088c0171f5e432c05187e505a23e9c80b83ed068e0bdc35940998a3245a423440898af6117c80b809920fa022204cc45f0a1a026430f859d0222051e4f99014822300ac78c801709ea15fc7a48aa90a56180c29180951f4e3aec0d28ef68133117c28684b90996134480a8ebb01ea13d404a8f4920fa061a04ac09500563c6400b810503a2419418d82e50f46215c3c38f751f4d022671a857b08be00ac78c803f002e3df404c84b90996134480a81871d7603d47a48197011202ba04cd00b07d2187c3dc8867086a10cc3a0806325f102167a48019839200ac78c810500d6066407880450136005c6c686150c0a1e8c3d290cb0c021e1c3ce87c91eea)) (q (ReplayFast.packedGroup 6 0x106401f87131002379400c87431a064f8437180ed06420eac0eb890f0186426c6f0403f8fba4a6a015c019002a00ac2c98cf7003200541498301069e0e744878e4d04ea3faa015c32505ee0e741e2826104d100662c987f319ee002c6f280151eba02c495f940b0d9a0fe421486970c5618dc03a82f50032029401582db288a270c01e8269007e1b4c0078366807f09a41e28184807b2e545b68b5f0daa10f4353402b814a09ec1608293172a2db49fb8889108a131c264848b16be149c0598b8880331b347ae80b1281618dc17a8cf70c5637941708ae304f600645ca8adf00e900661348399074e0d7200ac00b002a164c1b3859325fa005200bc3450df500568f08015090a19649d6863d187d00568f291e119ee37942c988c900ea42d48b48659257e162c02980151e0a28c45ca8b79164e1b540948e7f1ec2125200ac32523920c82007c91b25f500364858ace800f1c5c3288e3a800b001400680071f4e11ec0079014800b006480b8005201e005471a800d000e3e9c00b804921961dfc3eb90150a0e46ea00cc57b0019001600a8e35001a0014809802b1e32006480a8507007a3d2401f8ebb01de15ec6909017097213ec0e88049012a1e8c7be87b5008500fe26c917a807b003485080151c6a040c0068507001600540038fa7000a1104312853f0cea24843f6863f16c5006600680071f4e003e00c8f4903aa003a00cc017002a38d4239802b1e3200fc07d80830ef2452428c800d000e3e9c18d923f03a23df480b85130222215a00ac0db001b003416e90111c6a11ac0158f19007e003400a8005202640441f2806f000e3e9c04d80171b16052498f80cd1d7620c40d287831efa021c60c810701f21d8c803822907b63f6c02d876a801b003400a80071f4e06440458ebb036206cc0d2845f08d21db4853400d802a06440458ebb202a003401e80fb003100f6002901320224c7c4188783002a06440458ebb001a00ac78c8017183200663c88e34802b00340038fa7216e006480a80071f4e00340ea9011000a404c6c58601002a00f475d80f5097a119c851403d8f520ddc26f8a12802b006480a80052026404427c8e3508d2005200cc0071f4e188c0038fa7216e003200ac005202600ac78c8017007e03ec01e8083201e1e0c427852d097212f477b8eba801b0054006802b1e323d240828005202640441f284f900de001c7d3809b009a4c7c00c87a3106a1e1c69384970b3a1a8c02590170b3e3df40278191034a3aec02280af01e602d43b19007055e082414193db1ffd013e0038fa703a6117c06b818880971d3c808800520260f9427c8f49001a013422680190f4620d424b86311a4e4c7c22f801500563c64082806f0136363480c89210cce023c7ed804b0ec6083c02785a11ef9013e03780052026026c0158f19020a0f940258763041213e441a84970d460dfc64e4019800a404c8088f49001a013498f845f07ca13e400a802b1e32041403780071f4e026c00b8d8b0636052c168923f038a0d0c80b8f7d011e3f6c0258019092e20dc3b28209041a3ffc2ab90490c4a0bf41bf904307960f0c1e685f903162f4c164828c8033027c1a380051b161a8c00c404d80563c64082800520260f9427c80171b1620a441688352196125c168923f0d46405c7be809f068e0066490855706fe326a00acf4920220014809802b1e32005c71a803f0a06006498f400d80563c647a480052026404427c8017001a405400a900f097e3aec8c68e3512da013436b8019905a20c4865878301920c6a00acf49001a405425c80071f4e120444e400d8972001480980071f4e12f425d8ebb201e017477b91f3118606447be800d01f621f2006c1cd00563c640829011000e3e9c0029013001a1e8c3d287b51ca205c4172859f202e07641b5851720320bac177900705823ffa006c1cd00563c6400b831a800f003406a8ebb000e00540348548802b005400690150c0603fc002901309f6072c04d802b1e32005c027882b233239cc8b1819103263df4035800d0032403c80a80ff000a404c00a84fb0396026c0158f19002e0f9c02889911e91014600680d51d760064807805d017e0abc04e81130c2e00e41b4837f04120a2c7ff404f809e3d24028857f00d7001c00680d51d76404403592ab08d101ae002901307ca457c0068ac12029014600680d51d760064807805d013a005480a860301fe072c2eb800500563c6400b87c903ea07dc0c88193061e02fc4038f7d200e0b04166811325ca214495785b6809f0b940068015202a180c07f81cb002e013c80380510f4a1f244bc40518056185478c404f80563c640828015001a405430180ff0396005c18781f70f921e941684019800e003406a8ebb002a405430180052026005c01e8548800f005400690150c0600148098017000e404400c900f007a11fc71a4019800e11dc808400788be0064003900e8033001480983e5002a003480a860301fe13ec25d852d1096457c560400788be003406a8ebb002a405430180ff0396005c24280070f92212c02881f4801b00540e58005202600ac78c8017001a403c0268019009e117c243847b1c6a404407b80830efa3942027c00d201e0054002901300563c640278ebb097e3dd43c487870f4a01e40249010809f00340279011010246344b6404f80320014809801509f6) (q (ReplayFast.packedGroup 6 0x4436581ab00ee06145178de517620fe400393b9144e068c17f4185802206ac03b8a190d9628a40d48a25034a1a8c3958123143a227c44186f725d23f9409f83f90a5206144f391ca835706a45128a01035628bc39581ad143e166487e41ab9bca06ac5d841ad835228940d781a4802328a40d48a25034a33340d68a01002228bc3958fb3143e06be96b8a4d143500460d681a91bca2ec411383f9035e1bfc00841af97620fe46f28227035a28045148ccd035206947d98a1f25ae286c1948010835b288c51481a9144a06942c9813f080606b436286cd145e2864091872b143a06144f393d4835b06942c981a91f1a04fc5118a29144a1d4c87181ad144e150c3fc8a2f0bae18e45418bb1183e43845cd41ada1ee45d49468f888357089c1fc901c835316340d2ca3119ee089c3508a3083473e2c1844199939a4992043d449010d01461c78050832f478497c419387d610e20c7c6c91c7106366f58dee83171704253415d81d205720c4c98d1b49061e0098cac8127190c49b4015812600520c2c72b0e01060e0508d0c82fb1b2450241738c7210da0b8c699031905760758aa682b717140be4159825637da0abc9ef0055053e092939a827f28840a3859116ba04fc5a481471cda053a09fc13f25ae051a09fc13f028d053e2c68b58829b04a403d812c82974bdc3e8414996424c020a3cb6500f6096412a88c51652051648b8de4827f01ec594858d16b23054510413d991e0c5c5e141378c62483a08bc35f0009020e1cc80828227044c11a8317057a43141a0819913a5044e11a87e8822308d4142910123050426a298356820b2ef431f80e104de0ee4a0d85f51b0e12bc39d886a810f021c10d40ad82b2081a01ec0ad18f2164c01e40ad815a162c01e40ad808a02b40948a52815b3f2c022403d98ae1a7c59f40158b9e2bfa009c013028a1b9441c92750aa64d9c0ee80ec802702b40099091075e49d400a803d01d902b62f485c10b1e02b201ec50b0289004e93a8013074e041401e858f1345041e1b38b34820b051428880b2820728f40948bd481ff33046288b511769004e0eb801324ea17a4904814f060a14441d88f2f03fd004e07f85e9073a0e6407580e90026282c848401381d217a41cc85c103fa25f400940ffa4ea0c8207dc235121503e60968c3681ef32ac1df4095812a2e7207ac38b01c903ce0928b1081e32a7c077c2311461036e39592890da64bec99d8a6481af109464940d59f42153418f80851e4103462e5898a819b33d419140cb8e3218e410d911f04760a6c4de87d081930bec88a82da8187055c6fd40bf96322c342498af8816b335c55140af80be4f8a04dcced0cad026653f9395142d025e73e8d808087374c0214095845e30f2046c1830705020e3ab87190db60e7c04180e081171c644eb40898d5e18d2043c63904ae08ec11e944b095a00e2042c059021a06a409a4005849e0012041c6c519ca160424640818ede224443a887080f31c3c328857280df15042b1406b8ba60e3c05e81c106c101a601780a1003a028c12286c90d81014605b82de809f3f9497c89dd00c641b2024cfe508ee2772022c049008a2dc2026c6c914cd012e71e8cf68093344434e8b70808b1a7c2c98cc6808728e41168a2a807f173447c402b805609641af83250d1e2c8c6cc868f04b21a7445a8b30805700ac65d8b2680570c9448782411cfa35fc8a0802a807b00540fd402b96ae1a4c6594019875a496200ac3050289000601588c9003200542c9871908be0d0c6e680050016010c12c898d00ea1994024803f007a3b046e38ec923aa011489c80390ef200ec02f80870b1600040948b78809300ac6e68019001623244c68e55042a20f45d890da807b00ac6e6801900160054464898d1caa09642c98b27000a01d433286630e3200f472b8e451cbe114c02282b3107a39345d88b38807b00ac00285931192096403a86650cc6373400c800b131a39541a1871908be00f481a902f08a6011441e8bb1167240ac1ce890e808b085c2c190c2808700ac00c800b1b9a1c6402d87d5101a44343588be506b100fe02180190e3200fc10c821717c900fe005802b1b9a232400c803f047a3834406403f8056005401f87ec808700ac00a87ed001637344f4880d007f0e74192403d9aca31ca015c00b0e3200ac31b801904262b5400a8b8525d208cc22b86970b1e128c244402b912600663f98cf71bca164c0158b950e5600fc03a801916be3fdc75240198fe633dc2c9802b007a19743a0858b16f2196431e87110e1e37945ca803f00ea1b543188019164e0a9c0b18043125e2d6c5a3404399ee37945ca872b19a2067c55c403d8b261fcc67b8de500562e5401f80750daa18c43958019164e2db400583f90852109420c8b79007a010c55c9341091602cc4768b888087154c67b8de5172a1c644e185c70faa0a9c379816302fe2cdc1968b46807b2db41fc8b950daa18c45938b83007a2d7c2a08203035a02946688ea50bae058c442888b1112215440e88450aca221c08f8b8903722b140f384db16ad00fe2c987f319ee37940158b9516da002c38c8233275a13dc31b88c906060fe420c803f0aa62d7c5ca872b0b1e3ac45c4402b80161c640158233275a13dc31b88c90606106401f85530056232497c84f70e3218dc2c987f319ee002c1198303275a) (ReplayFast.packedGroup 6 0x5c20cac6c9048608640b8c29900c9054601c86af282900362c5800d11b501e62e78a92801b02c403c800d0ada1c9c4c0400da57e00347cc8651000201e431d854b0df21b342c680b106ce06540a8831f02e239541e28dca82e30e4c0b88df0832b1944366871b0ba22b846a98dca82a301e42c683670ade345203cc58b001a3e6431d863d0a961be4058871b1256054403c85c90b9e06547028d4a832b1b3400e80df1cba2bf45c585350ca2266203cc71b001a152c37c892b02a23e6436680b1032a15cc03c8afd0ad50656058871b001a152c37c8f990c7a18ec3668e05032a352c0458b0a832b1c6c006854b0df224ac0a88f990c7a18ec36680b11c0a352c91b8208815b189c05a9060801b1c44006938700db163402bc58b118900960ca80be801b0ccc198806d001a027401c856b082e236a006c58906620ccc036872500ae0cbc38880250162152c2c5858d0ae215b40e185970fb606ec0068fa30a9e48bc358400d86620ccc0368725065e1c4402b80b10ae215b40e185970b161634012854b0fb606ec11383f90a7a0cbc12c8a6d147e003448180ac8377240c1fc8ae30d9e072c47c81ba80db0fe402b833306620cbc38880250162152c88e858900da0184031842700ba392c3a0858d0396070c2ed88f90b2e1f6c62e81bb94da28fc57c80ad962202fc758405786620cbc01280570b1202b4031805d193a075c16c83cb040902b602b8589015a04cc1ce8206815b16342c58589073a02b2036c0b10a961b3c05d84fd00be2b8a02bc589073a45f402b839d00164a8c012854b0e3601b419983310e221d4437381bb08b101b61ce800b2546159a034c74104862bf202bc5890e361cdc39a90d103ae0812012c71b0d92083c38883310666009402b806900da028c39280390b120fbc25481350b1617442c6916b0a6a43441b385d111de25fc07e406d804a15c402b820f06620ccc36487110d82028401c83f70b120094034871b026a17442c6853d21a201b407e90a706ce2cba036c7110d921952034c6c900d21b0405080390892106c4d44069814636ea02bc58d041e0cbc012805f0266312c47c8c0100ab0c9c08f90fe804b083c1998331065e1c443648069031e009402a8597063e4df4036857b128646543dc4055804a1b2410787110a9601a427e861f0d76145419780230b160a5c22e4025841e01a4388911d0a9613f42c4805700c601542c580fd0a7a009202bc6c9041e1c4403480230a9613f4109858d065e063c2c488f900ae1ea402e858b0406085c35d8be1069623ba10bd3590f323962032c9290d79015e03480570ada162c048806480af152c03484fd041e0cbc0c788f9042616342c480b10e36162c2b9820300ae08a4103821684531b2417183cf0a7a17da10bc0690a9615cc02b858909fa083c197818f11f21634109858b04061c4401186c903ee085c35d894b1c35085e9ac879926360d3461a4213841e0cbc034818f0b8635a4918418f803a02c405b897126fa063c3c6406980d2162c4cd88da80d3083c3888213289201a2109c20f0e221b241098655042d08764778ed502d9085e19882428427083c19883330ad6090a108cba5041a3e62107cf99174a162c2c6820d8c7202a2104c03927de04d2101ccd902da317c6708e7115e908065ab8ab903de2e220ffc6f9020d07ee6f38f02820f05441998033020d07de60e8c0683eb2e440b641f38e3210bc4dd41e38e6243fc3ff832b06822d1c1168ba08003164c1ce800083c31cdc39c876080030d9c00041df88521064358871908ae18dc049880083b7365419041d98e5e0e6463541d59ac21d1a0d9c1b31c49074e48581ac83a314a455541cf8b96022a0e6c1152559072e26b853c83930c4c5e341c787a62a6c0e2c68f00e90706559867d156906de09f8313089d06d60948a60811b05fc04641b182f623c412686c70e961af20d7c38f01c906b602181ab0d3e164c0b641ab94b206ac3478a54835706ac52c82550d8a18e412a869b0d0605b46108a568357096452c41a999ee43c499e416d81fa05b453a807b0352089c44c90f104b24d3452041a982da33dc53a41a5845a242a0b6c16d14e603f454181a90085068e84d890b0e620c1c113880f1a5e0b6a0b6c16d0356239c0d281a3146506ae0b68043034a28cc03d92d726f2296a0d2c1a503560e6452741ab81fa1b34021890b044e1a1c97c8a70834b010c0d281a98d0e29c20d2c0fd02da239403d86cd1eba27447f2822707f206941ae8753133e29a434693b91412261453541a5a1c605b20d1c04302da01ec96b826d148105b6351825514e9046e094811a808706943a987170352047c0088a2b0346288c2c68a251bae23549dc85610abe289c43a80430026171c1c78a2901ca33340b68a2f03ce1cac9fe41a9a1de28c42c680111456068c5128dd714c1068e0d181a5834a28c20d1c1a30b2228a20d1c717002228ac3a981a3053a37d450e80431215068e0d186010b32004451581a90e5a1cac5138a2f076e19f451641a9834643f450f41a3834628040d28a310eb606a450c838b073a168c3408a1b144e28943968a4c835306a41cc8a1c8353004407d8a2a834b00443478a2a8347004451581a307921a3c51841a3802228ac0d180430446242c50e41a384aa37d451841858b9a2722008c1a50b22001e0d48a25034a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6391802a80f30d04032c90b14b204a463540618b8a19a2018c805035900b657c8c9703de33ea012c93b1b8100862c5800d01621c6c2c480250d9200c408480210ba223a40168061196201e46fe818f017a0b040b9941b1342019203cc061016200842c485d1004a1b244748d0f0e36003401881090a9604cc09880850412204c14c894280c302c401085890ba2009436488e91a1e1c6c00680310212152c327935f00c204c410488131b8a05c2030c5d10b124fc2016c0b1004216242e880250d9223a4687871b001a00c4084854b005a0184327935f006e00e409893f080c30094364802111d21c6c006803102121624058854b00f2018496e4079826604c4042820f0411018601680b1004216242e880250d9223a4687871b001a00c4084858b031e05cc4538f9902320ce472a8299248100b6010871b0a96205c03b89c514c5008638d800d004a00c408486c90162008401684e900c21b6c5d28d570f6200e408c810f26be26e430f92f3004a01845d28021001a162c2c6871b0062042401a80b1005a13a431f86db0f6200e40e6811926be26e43648d57021e187c2c4820706ca10ac26882e3011e3b540fa40618062235c0588025005a13a4010800d0e3600d4084858d0d9216242c58365040e08347cc93d900c200e408a90a700f215b460f8747263617f43a486bb213a12bc2158c6e80f316242a592f30ae614f439b821d177a1172030c71b001a009401881090162152c0b8807d25e500b60068031004a1c6c01a858d0d92162c058854b00c201e446b807d06ca15b43a3820d1f320ce401680250d9216242c58f9919ea307c08a931b0bfe17f43a490a913121af463782bf1bc901f6861864702f901e61838021006a1c6c0068025006204242c686c90b12162c36d941b02ca2e9431f87b104f60b0401c81cd0232291c1b28207214e3b5449181ad140e1ddc50140618042003401880250e3600d4084858d0d9216242c580611f3201e436d941b02ca1ec415f82c10072429c0e68119148e0d941038ed5124623e450b4079801a162c2c480250b1a00c438d8109006a01847cc80210d9202c42a58365040e4f6497985730a7a0dcc39b8339177a0454853845d0439018631c863f015100862c5858d004a00340188021003e0ce410840358e36009436480b121a2076c019c01d037500c61cc80250536069c36485890b160034058854b0e3600c42e788e3117e14c435690c326f6334c90f87590e9a00cc4b74031804a00c42c5858d034e1b440544031804a069c2c6858b001a00c401a837d0db202a201ac00d004a162c0d3803100661b246b78e490c3e087c4b74033a5ca35bc19b83ab02a900c64ac89a0804b1634001c255001a152c38d8003004a259442d89c50942430c0ad4025800617440c885890b160034058854b004a0d9401892a31c6200cc5368035015a4184623806125ba41643378c2f22d60f8c7c98ecd11a6396c47785690af6419a030c5710ba20a248b483ba80671b3c05e927f1ee6106c25b4031800616242c580330a7a01dc01840338006003401283650ba216242c5854b006629b401a8213015a418465e81f11a6a348c2498cfa8063000c2e885890b1600c429e86cf017a3ba42b884ea8063000c01285890b1600342a5803314da0d940188fc080673ba42b88f72806307d41b2803520c232f466481f11511009600185d10b16345446240038b12162c05880030eae1a0429e800d0a9602c400187570d02162c018807d006a0094010801f06721c6c2c4803306c629b48308f29017e049405a40338e2a008c00e80210162018402f805900a638543248ab7001d00c61cc8002804b00341b180b100061d5c34085890b1600342a5839900fa217c01a80b914da14f40608f9320c2084c0128ecc800716242c5800d06ca081c0fb8213001a0d942c4820703ee000c018809f0b16152c38d85cf0d9e220403c8033026a00e43ed8fa325e6430c11089f7128500ce44085cf196216240fb82070a961c6c019810d02323e8c97987150c92217c0c092310c4e19ac46c8f431b6d01e6440809f0b12081c0fb8d710d5e01e4086893d1e064b2c079940e80f31c6c2a5871511be1f5405440318b12162c10985cf0d9e10b405d84eb09d9000e2c481f7040e00341b2935f000600c42c4858b04261b3c03c4031800616240fb8207001a0d942c5854b09fa084a001c58903ee081c00683650b1602c438d803100061c449ec810b0d5e2204109410b8162162400683650062000c0fb82070b163c0c08592ab023a04945328d7121f904761b28a171daa045433f410b92462b946ed8ad68063081c018809d0406248c48e40038e36152c38a935f0b1200342c5811d0282220405485cf0d9e16242c580030faa10ac08584e312de43042fe853b21cd05060fb820706ca00d40e58fbf188e429c9608bb8823b237c2c58aef01fa1c6c4a3858926be00341b2820703ee35c445c87af0426173c36781a10a32047449a931725562d0208ec5190b12152c08e81410afe14a4984815f281d068638d894715de16249af8365040e07dc6b88fc10342136449a89231a8a2c420d0c5cf11721f0498b92f3014a047c6a281a11621084e29e8a6d1f81083e8d182e2840700bc016820883970d941038255016a07dc7df4037806e05c20ddc02f289201a20b8c6c90c8e) (ReplayFast.packedGroup 6 0x1a1c5a3408d966e1a0c5994089802634c2018c08d0132170c54b803114ca1d5c044810b15461cac44f8883011a02642e1871b1d4a01d441783990c4e0e746b984b0813300ec54c8089287e29fc0858aa3011a1cac0188a65016a1d5c44f884311063ddc7528075073e000c46880990966048c2c582a90c1a14f481e4089811a173c38d810b154600c453287570cd228f404486cb2416305c0d640ad87f23e42046c08d142e2a2c0858aa30e5602b2046c08d02162a8c01d81230c1a06b40188a65071a02cc2458a8b24f63f3c42c886502c603042e99217152a167c06281e7132d031601d810b1546023409181ad0c1a2a647e780b30916058c06085d3242e2a542cf927b10f2181a060c03b02162a8c0468123035a18347e781630166122c1e880b4811b00c453280b30216023403b8d39016902fe4859223112209cc378408d811a02f42e980b309160d2461481e70416146401d8a9902162a8c3958d44811b00ec54f82af006229941c680b309162a2c0858aa314fe50fc05a840b0b8e023405f81ab0aa617ca05fc0b309163f3c0b19216811b18bc0c8848b0e5609ec352808d035a0a1c91192211e26224411b82311f621bc2059c0bf04f602cc545810b15461cac0609111142d03060218693153e01dc021810b154609ec01d8a9914fe1a1c03a80c10d5622243498845153e221c366898e818300c453288fb0da60e743ab839f05f61d441cc83211272388a05fc0bf01e200ec54c803114ca02cc05f822702162a8c1c5872b0d9a0b8405280c100ee29fc8de8f7681832a2c0858aa30e56285c6f38167033e486c193816321a606aa05fc03114ca242c08640b3947a03040e9810b154600ec39581231bce4c7201dc0bf007602cc2c480c4816700c453280b301aa162c0fa40d58b92022a059c013152a00ec50b8de71bee042201dc013007602fc53f80d502162a8c0188a65152a02d42c48a8b016603bc9d6807481df07f42e6838d1d4a2214444885510ca25da059ca950b122a2c08580bf016a00c453281fd0b9a0e3453f8aa307f202cc56285d710c225ea059c3f902da43849e88bcf135620fa01dc58901de047c54f803114ca07f42e680bf14fe042c5518a8b081600ec05293d702c602cc54a8f9121ea351a059c03114ca02fc077930702161794059932f1bfd00ee07780bf260e2a4454f8a7f1516102c08f803114ca07f40c880d50c02042c08889c3179a4dd409d8ea91b923acc01d823103f1044653f810b152a02d42478f9081df042c5518a9f006229940fe85cd071a02fc53f8919037a02940b180ef00422a2c08a8a95016a044208ac03114ca02fc2f285531bfe062c2c785368223102c4318d4681df00c4532838d0b9a07f40de816302162a8c54f80bf14fe28f41338223035502fe06a803114ca042c55180bf01de28f408a8a9f0446044208ac03114ca02fc1c6875d062103be0fe838d0b961d7440b86cf210202f4774831d0b4a177c4d88dbc817f172c06a803114ca1d7405f811503560e1471f8a9f0232262c340813901dd04660858aa3022a06ac0188a65070a38fc50b872b1c4e07d42ca868d1515045605f921a81df03bc6ae4111822206b206ac0d521e2042c551872b1131035611380d5044e00c4532934d0726292a084c109035504361cc81aa8217042c03a86871461042e084803114ca1d5c47d863f01c20c84711850f127d0426018839914c903568c181ac817f16246f3408981122a7a018c031152a1cb4398881d21aa010a05dce3d1ec902263498a3080f30de43464031811222fc0448031151601e40d58aa30e561cc440e87ff0216285c056c1670e0a2452018c079035602240188a9f002610ac06a8aa310b6008439580bf1479022603c81ab00622a7c38c88fb01122a8c39587310f8602b405d8635064e43fc08f8841063d02ee5808a170b8629fc0098a9907ea058c0109383147902b6044801300f206ac1d98109015a2c041b380ba8213004c0448aa30e5601e40d583b30e260c9c87f811f1bce38b448482048113004c03c81ab00622a7c1d98639011202b4197836510b602ea056c031153e1c6431a408980f206ac0188a9f0d8a18e438c88fb0b86153412580890b86360c43f844880f300c454f8079015a036e08f921a80f301e490d40ad80262a642e1831f07f21094215816d14fe189c291848b0986210c70c40799bce171c3978031153e01e455180ad147a1b341c781a2815b1cbc398880f04e101e60188a9f00cb2eb448540318c9600c453f80791516102c530811f1bce02b40778064815b171c1d980ad074e0e240bf826b06ca389c65c895b1fdd01e603c864b0042216c71381d280f3170c0188a7f0c96004c54c83b303ee162c07e8627080a122c2f140318b8a00c42a68079035a1cbc1128021147901e62e280131532189c2fa88bf10b6122c55180db142d00c601888bf154500c632586a30e561cc440e87ff101e042408581ad00f200c41138e27023e01aa085c013074e048c4528a4a8213004c39587310ffe0ecc6f380bb00620e9c1b240c1845a28c205fc3b303ee274a05dc139040e07dc0fd40ad94fe2a7c55180bb015a2a2a05dca9f154629fc395862f0042389c91084050b1629d2056c0ef1805005610d822706820cec08f8327002a021e04386d8815304e438d93d8810b35bc19b83ab01ed)) (q (ReplayFast.packedGroup 6 0x18e436294490e32019c023809b0295019e14d86c50c7205946f2405b84b2095402d86c50aa1016e12c80190d1e2b1c00c92d3044e23e2028c3351561006600c805104aa0074391802b0d8a512431c871907122ec46f2809b12e62b4c653919b171a0e0c83786df03624a7a028c2550da2069c9f9402f813a02dc042817b02ee03da00cc02f071e096412a801900b6171c6a8801d00ce01bc02886e10f190146364889b0d7a2e34387805112123d0a037c6c91136171c35b8295053221ec1d881dd03ae1d9a033c2550d92171c6a885bb12c205e43878cab0d75016e2fa8018805f01c400c82550c721b14017805b094a31946f2405b8032096412a86390d8a00bc67b8c650956007438c805b1b0e430a02dcca7111e08fc19c805b0e2a16bc2da81e1020100be12a815519ee08ec2fa8142803300644fe8cf68033006412c868f04aa2ff445988b91f1e217442c871f150e29bc615806f052d0066391801d0056096412a86390e32006467b8c93031e089c8b28a9d13822a04969869b13b1006612a86e100320bf49804019803a0954370801900fa03ac36487b1052a3dac62c8f7323fa0d8200cc2550dc203ac073809f003a26dc29d85d300321ce403380bd22fa00ba033c45f0096174c12a809f0fa6035c98089ef19ee0854619888f194e019a06bc2590d1e2a1c4d94019813e03ac29d845f0096096412a89b70d8e146437080e7003a1a3c00c8c5305fa175c98086bf150e122c8728c77008903266aa803c81831734941409f84aa361434d86830b1e27645388a3b0d1101c600e807c807f1a6c02540398eae0f1c39440078236001a00ec01d00723454038803f0476027c1ce90eb19ce095204fc9af0b1e01c600e80390e3201c404f82ed0182095204fccf7003901c600e8cf70e4609643ab8039071601c41b183dc80e3007401c823b07161b346e583a1073e0e6468a8757078e01c40d9832127fe319c66f8c9c80e3007401c838b0d9a09640648d150312324c12a8ce70ca226bc01b80d70ba900e601c825480d31d5c71785cb064217b41e18628809b4cfc5f740398072007431c8083006d00e60c48399003a33dc644910d1382095201bca81135d00761d0801d04a900be0df928f0385007600e8259020a200c6cf801d84b20e6400e915d04aa3a040ed401d820a1d5c00e818b005e09540d78cab0e1200e2017c105005e02dc05e801d031606243a0825500d200da01cc7510a1e013201bc037007100be0828399031200bc2e9809f037201c46d2805f032a095201ccbf10071027e0828189073200bc2e98cad00d337b4038402f871a32fc9eb401d871a027c017801d013a01a40df418b8f360414391818a820b096412a83990eae064436d863f287604120c8c1890322117c025872d0d1e1c8c44c90f1038e30e49338a148323064434a80fc832309640c882550d9215420c8c189073209540c7cd9d052d062e1c68757119d06262fa8255031225244b18320831327f447c40c38086030c09f4181a89225d20bed183168505ce9de9039231d05c60b881730b262d2c34f8c8282e70964650417191ce328434e8b4a8187009470d847308ce030c6f141658136466a0afc08f20fa196a0aac23d19ed05260ef8fe482831b2c6fc413b827605240a081490e621ffc1d3815482931cb43978c6b10b6342209dc13b029201146508b0503de057c68d813b1942450437f8c91044e08d46f28d1682bf04ec6508149008a07bc2a3881526c105260098d090e5a04ec8a08ca0827704ec0a4815598d630245bc414983b20e4c0a0cc2704da2de209dc7ff03b21cc209ac7191a7d02fe29380be823b149c4d3889f1bca1b4c3f582270291045611681c881971a4402540c5951e39b4682404b8222012c062811d026a045406586d104a904d609a807702762bac99f8021198904d6088811519ee089c09a825924da4d3458741358e3e04d414b825481971a7406b80ca8277095434e8683124a2dfa08ec04b018a1a3c08e8255034e1a0c692411d97fa22d412c8c2a81972dbc99f8aae818b012c08880c5023a0444485822717061a1c118807513a234a2062c11119b2012c062858b19522e0c3498d290c7204ec11383190d923424065890b18ea1b44a2583a7161a21a41af868d0256358a065c9db019601dc16a8c75161a398c691413b9bca0462062c11119524f845c183192135012e088804b018a2f74654813b02aa05045ee8317260209ec0af8de5044e42120aac155016601d20afc6ff081a056e161907482ab32a45ee86db02834f848a0413b822200aa062c04b02220454192802b04b2095467b8c9303122b4c1af84230f3207a406241358e3a000461641158d3a051a025c111022a336407e81350096315209ac0fd0222336403d8393180a06a444c4115822a04d412a869d0d06020c5bf413597062f7418980b300ea020c69682b9023b0e6463a4115822a04665c186931a51045634782550d06349436d8ce7137211441cc8f5e8223164c08883b311ce044409f858d198a29ac09483a721aa384462a4111990a4b5c2c68cc514d601ec60a8c04821b27544af8ba8821714a452441098252214a078c1ef13a503be2bf905c81ab15fc7e640c5818a38a482340c58dd21bac82240c187820e843ab80f50d9200cc1908cab17be1afa05ac687157102ce3438b828133) (q (ReplayFast.packedGroup 6 0x2cc00c401d809602cc06b88bd0102007400c8ca91a1207ac08487ad1c11035e0408b0d0166111c7e58afa8167162400a40818b2200560408015003a02cc624801d00962b741638a5e8167005404080b30102012c557831902162832059c1ef0196012c29489f10c160c6443a8547167a2df40328b80813f16345b74081803a328c00a803d160e2a341eb8b7a802b00541d38080802b0e9c06b80150d3a30c200ac0d70d3a02cc06b801d013e32a469181ef063223340b991f9102a2f7468487f70d26005469440b3803a027c1d3825527c230c4059832917ba059c0018d0881af012c34d8b8281a31a7c02540b3995203c4691409f80961a7c55740378d3e2d3201ac04101a100761ce801d01020464040801d18622c3401a8bdd170602cc3fd8075015633e49748084806b020400e803719f2012c6188329161a00d4684812b0806493201bc081003a2c340e78d231862012c01b8030810316442c9805b0102027c05ec69f0085027e2c9805b011a2abc01b8b2c811b164c042c69f00b502062c9805b0d3e2dea038c2fb2839019e342869b00e9010602091e100e2019c02080810e7a1c6439f87170e76121c24291e505c613b473e8913010901ee00c8ddc8083507c03d87190e2e4fb404080411a8202346d0847300b6197c3748da30ce2366c2448473010202f46be896709e6476a020c65f011a027c37586ef1b6a19c46d8846b00b6122402080bd80c623ca020c277010250e438c873f0e2e1cec6c480411d8636cc46e8d5905c60adc6ba8e7c813f02343778d48813b19f40e2408d8e321c5c462800b013a020439f873b08f6023405e809f0a160c0c06b82db01da1c2c0a982fa81af027c285800b0e321c5c190802a813f11ec38c87090e2e027a05ec47b0e321c2438b874f013f19cc9f6408d8e321c2438b808c813b027404f87190e121c5c9f691470ced02ee32f93ec813f5084038409d813a369c03180810e321cfc38d873b048236946bc843b09b2083a04ec2270e3209046a18d3d0102365c15787190e2e1c6c13b8d6d0ef61e1c04e8259171e2de4205868d16da228455c80bd1a9d027669e87170e36006404bcffb166d023633b93ec810b1c6438b89be81030204042941f0e1215fc33b4081810a02043f8870d078a0d62042c717010202141a9941f0e321c2446284570a8a147428b91ed00161fc40f2879a810b507c04087f10e7a1c64384873f0e661c5c38d873b0016096404288c5193e115c2a280310252075409c93070736101c3ef820b23be2542042c7190e2e090404b40818fe23d9ca0f87331a1501ee384823900e31c5c38c88c480cf1c6c00c405b80b61644033858d00b5019e07e806700f601c46658cd502da267442c8fd080e3016c03886370e2e438c040834f176d02061a590e280cf01c402d80fd0ea6019c39485530f4d019e07e805b0ea6019c4c28071027e01ec66e8ccb073a0e9c5788c8b18b604ac0f783192351019e038805b25ae016c19281b70102171c87180fd00ce25cc2a986f907b102060b68139040e0bcc6438f0080e3016c473805b0b1a05b4040805b01fa1d4c0338fe513ba27ac541872922d22694038408180f6302c0a68cca80e3016c07e858d027e019c38b804f1fca18dc56c83d505e601c203dc687027d01c61e284e480cf019c3a187410e6a03f4362898100f62e8c6468071010a3112038c06700f603f43a187350e8226041d38bf500e22e8a03dc07b22820202042cb51027d02063a187350e8203f44c0806700b606dc3658bb500f602042c88bba80e301ec136813e80cf01c409f8067073a01ec07e86c5181a09b45e0406780ce0da4351874101fa3454365813f01fe016c09f808516a2164405f8bba810b03f402d86d30daa27ac5a88bbe80cf0e743a187410e6a04fc07e89810d96019c1cc8bed173e314456680ab0ff5019e3a187350e822604351839d00f6019c0918bed04da2e7a038c6cd01f9019e2c8805b828e1a7407e806715ea016c647807b010a0e3c36680710346317a038c06715ea01ec44f8883010a1b341c7871900e2330c3688ceb011a311c75280750c6e02742fd8ce0813b3ac41fc9386811b019c42d8af4810b2f0c02d8c8f00f64502038c06715ea016c647807b01fa01dc8a08bc280cf019c195807b21fe01be092803080cf317c03383a7181d019e02d8c8f00ce04f4262803080cf03f41c3832900f6059c66786cd00ce19ec670406780b6323c03d876f102a23340a3405b80ce2bd402d8ccf025601ec90d812d18be0e4c607405b81fa01bc31c805b18be02ec02d8c5f00e22f0c0338af5198604fc60491fb022901be02d8c5f00e22f0c0378cea80b701c45e1807b0726016c607407180ce2bd403d87310ffe0e6462f91b1006a333a033c0670732317a033c06719c226b409f807101fa01dc661807d817e1b4c0074071834a2f0a033c06713c603f2037cb51028d019e675839918be173407e8d15027e2d445e1405b84da051a026cb730d3e03f400c85931a2d00de933887703a1006612a805b006e1a3c00c8b730d16344a00cc0370d1e006402d933f16261a2c559403784b2007402d8019006e3794113804d00ce179a026d2d3009a2af2033c09f0032016c6f282270e46460c96987f7102a2a9404688cd118d00de03382a326021b7c02393a900b6361c31c803680cf) (ReplayFast.packedGroup 6 0x6408141f7803207da102c01904f901d600c80748407006461241fb8032260a0fcc01919a107d600c8dd883e3006464f41ed803211520f5c019190107a600c8a6c83cb006462e41e18032243a0efc0191bcd076600c844283af006448841d58032272a0e9c019189d074600c8cae839f006467841cd8032306a0e5c0191795072600c8c96838f006467d41c580322ae20dfc01915f106ee00c8b10836f006455d41b580322ffa0d9c019184d06c600c8b88835f00644a241ab80322f520d4c01917c5069600c8bb2834300644a9419f803230da0cec01918c1066e00c8ba0832b00645f94191803231aa0c7c0191739063600c8ae48317006456b418780322d1a0bac01916d9056600c8b2681f700645ab409f80322b2203ec01916f101be00c8b0480c300644e340138032088c9e3802e800700640018cb700260064018801906560da4030806f1a6a000c65b8b19024a39c419e80110ffa1f049cd8163073a00640018cb70eae45d42fa91ff234214440b284b080df162400c8003196e01f4009c39918fd000e07d83a70032018458c8c430006346c94390f100de34d400993e1113101be00c80611632000c6218d1b250e1fdc40a88cd1729000e00c85891a6a000c00c8beb00c22c640f783b302b201bc04f40fb803205d407d8d3482eb006463f8061163207bc0ba8d1b0ee246c20bac01918ba06340acc01900c203c458c40fb803231fc2c4807d8032004c00880611632056468d40618032018465b818f0315018600c8b950032018469a80fb1a02063c63f89ff00f903ee00c8757031e31fc56c810b005e03ec5f54061803206440ca8cb715b20184009818f12d2232c0ba8186832b00640308beb031e31fc18b9418832300640c78c7f00c22fac0178235230643c400c818f18ba2262030c0190b9a063c63f8061071e2eac65b418f8032063c1cc8cb6831f006442d93e10ede2054976418d80062faa0c5c01918fe31748a090fd11661cc45f581e722de1ffc1c781a30e8226520c4c89b002105f62a6801082f30cbc057415d86260c645d7410d815e1ef412b8c95070e095c14d810c803325542c58018819b1b2406682da82ab0554008413f8b6e0042045c13325b90226201805a80c31734045858f06dd00be018802f162a04940308cb303d60224103939721fa066c3968d5b02c600449af8138811300c40178b1500c232cc0f5801300221cb487e402f805e0184015402f805e022206dd1c1276d0186030839902f101861cc806081130044a068855027d018663d80611a6202240ae8011162a16240c4406198f60cac397817d005e018458a80db02ce345a0c4c1591a2d05f60088c7b0e5e22e442c813f8042291468b402f805e32cc2e3885b18f60cac3979419121622cc39890fd22de1ffc0f3836d132a0ac41c78be6805f062409f802e82f305f463d413f82f2171c09f41798aa600c40108d17025205e41c689930be609ac1ca83ed15cd00be0188d3100ae00ba0c4c601011105761cc89f502ba06061cf85ef0be105766ff839d02ba0c820bece7b1215036e67e872f02fa036c245894f0bae4f5206dc72f1d620fe406d831e82fb1cbc67e87310f8600440b4817d015600845f3417d833a07b454f412793da0042017cd170c0200bc58a81ed024e05f409c82071ab629f20bec39902f100be68b802f18f605ee397875e805f18040174179a43631ea017c123005e05e45f3402f834e00bc1d3839900ea063461e835f000a2e3a0bcc3991966216c9d5801081a31b3c2e580d082ef004c00841738e5628d2020c041278505b60208bb682cb01046b940618082018207ac04101e9039602080e482ab01046a641538082326a0a6c041252d052e02085fa828f010414041438082273a09fc0410cd104f602088f0819f0104067411b8082247a08cc0410fb90456020911a822301043e8410d808241ba085c04104f104160208250820301045c240ff80821e8207ec041148d03de0208b6a81cf010484940d1808242e2065c0412211031602090d0817b010486140b380821d1a057c0410e29027e37f872b17d632dc043c8ab067901c6020870f108d019e1978086807f0084057403b8b8a004201bc05b0d3e016c00e86851bca089c362863901362ec40be87fd10b21d4c01b8fbd0302239a01bc04117620fe43628b7512d6187455a80110b8e27249648df31aed0076033805a802b1b140b780708023004401f805b0d22005401f805b003a100c01b809f01a200ec58f401d803a163401f805b0d3e2dba01bc01d0b1a005425c803f006e016c05986cd009e03443428b7e816700fc02d869f16f9027e0688042807700dc0948b9920360ca458d4015803a164400e875b002a0e3401d80b3013e0c4400e8015079202f406580c481af1a4402d40c5920600dc6158c151a0902f60658a8e8167010400a801d0eb6279404fc03f00b61a7c5b44037803a4b5c008c011007e00dc02d4081883e10c4358404b8d0a016a008c0cb002100ee2c6801c802300ec0258011003a0ecc088808117ae04340858a3681030074088801500ee146c040801d022202cc34f809e816739b405e4081808a33cc54684030369012e68e801117b20084062403f8b260072008c0d1062e012c5be803b16f6042c008403b8b22007601f804b0d3e2e0a00ac01d010200542c8803a8103)))) (q (q (ReplayFast.packedGroup 6 0x19e396872f045e019a066c89f1bca210c11393b315ee0aea013c0ad0176019407d80cd004e062c1d3809e819b00f41d3819e804f03ec05d80ad019a01940f781110e5a08bc08b80e9004e066a074c737062e136c074881b0bae182208bc1d90a4e073c095802c822307bc0668731103a07841de40fb817602b406680fb022208bc3968ffb044e034c72383f903d202ec99d82810415044605d80ad019a03ec0888317035237440d54111975a359a07dc737037606fc0db8527028a0c5c396821701d31d443698896819b01940568639289202ec0108265019a039ea25821b04ae091472a40cd817602b401082650c721d1439b818b007a039c0f78229042e02bc3a8824d064e1adc0b080cc815b172403280ad00cf1d0431c80bb026a06340eb81c903a6019c1248a0f0349019e31c80671f2e069c0b781b500ea045c07d40ad80ca172411580e90e5a02ec39887ff015a03b4086c18b02560642076c639021a1f8c10d40ad8e5a226442a87310ffe18e487f8341064e089c08680d3015a0642074c0650b9208ac39687310ffe450405d81b70356066c943802681cf090c1be80ae819b18e406640df8c66169c0b4806e81771744118872d0e62226440e8855017600c4060910302e103064ce803081771734118872d0e8200243a281d1007a45040d181a88143072c0ba8b510339026e26d81d080a300141cc802a808f00140ac8399034a0c6419283a706be366484d4027874e063a008c6c5001303041cc80050712052c091802704f60024245801102a21cb407483a700a21d2c073814d028a011a028c09b00e9011e0c7811d033d009e004848b000a03a403a83890296048c02380ba8013009c002801102a21cb4074838902960e9c09186a30e6222e43ff88650b52058c028838304be0c9c38880090d7a1b7c3a580e7157e01d405d83e92789009e00283890296048c1cc80270c8a0284886865681430014015409b93de02ea013c3890296004400281510e5a22e443285a902c6009c2eb80df0732048c15180a104f603a41d380ed0e6e1d4435a814d013604420a6c72d116601d4017862d031e025463681b481db02cc3a5815681bf03a400283890296048c151828f014236e435c875107560dec39b814d01da2afc13e80df02fa1d843b6895701a63262076c49f01d905f686480fd250905462a0821481d300141cc802b000a0e240a5812328360a3c1d3888d19cd00461d380050712052c09188e901d20044a0d863f11c21b6c02b944f01be0fbc0c18d6b157d04760da811d0399050e03a8687036103a61c493ef0ba205fc0be825100a2193c1228758802301d42c5804a800b0e641d4800500220dfc1918e92802300141c4839902860eac1d4880b00164a8c076400580420e640088005032e08ec060c17f046209e2008c5ed004200140088755075600bc1c480c10ea224c404e40118732065c35180050712008411d817f0462004407481890472028c0a884b125461d9a11dc02f041f1cac06e872b0926083c0e8817108163ac2107c4930e564a24375909a832f0014110800281bb037410740eb8d2606c2071c4930e56503445990f110e61a9c843870304f60cec1139191114500161cc8004812f4be403a4005800a0e2436686d10006025c71b82db04f62744071807481bb072418c8174812f0ea41c480dd075603b2002c28907121b340a580770da2000c00280eb0746098c113872b06be3fec0e6819f0a4e124c29c9060800b08ec11382890d9a01dc36880030e56065c03a825d074e0d7c04b828d000a07320cbc3a70646089c1af809704b6065c3f6428d851a01d206ec6cd01ba372c1cc832285231b5497a807485130e2411889810e9a08c40bf838901d2062400880a30e1e0fcc144428d8e561b547fb813685171a1c03a42898d9a054472a89570cb503a60bf823104a9037e07480df10750a1e0c780ab039907f6349802e80f701ec0e240178b12005c2c881de802f047c48c8591073a0e340fe85cd0eba0d8c00b4125824a06fa00bc3dd01660b4c00b4285809602145c38ab50086099c98a42839c0609c46df42819eb606a213fc42516c109f62828abe82cb059455f42798452085c008405b88ce016a13bc46500b509ce239805a84e311ac02d407f80fe016a137c46d00b509ae231805a84d311c402d42678a52016a132c59d0ba9098e2ce84b284c3167425a42598b3a442a008c5b9002109562dd801084a316f4008424d8b7e0042125c4a5002109162568010848716b400842418b5600420bfc17f002108e62ac80108467156c00842318b8e0042117c5c3002108ae2e080108453154c0084033871600ca00ac01514b905062e78140844b16441b841498d9a05241ff41798c6e05e2111c8bf002108063b781b7102a0e9c04f826d0402136a07cc01901f10886017821f834e027210ec76f102a075c466807a838f08b40d84087825a0732016c1c7037e072401680db0dfe021a10cc0bd0671032e065825e842f17d40084215827606aa109c22d000a063a0a1c6cf02850846291805a841f426c0e4420da67601ba105c02d21fa072200cc019284d082600c8ca4805f006401740978032025a04cc019013104ee00c813a81e7006407940b5803202d2018c0190061080600c8200805b006401641e38032078a07cc01901f1025600c80948207) (q (ReplayFast.packedGroup 6 0xe9c00280030e5600740bb87310ffe009407c80230916009c016812d05d206d2016d265013d009e002872b113e220c10e82051d623a940378ffb07f2102c03a8227275a00ba011c72b000a05dc07c87310ffe22e43e0802303ae081410b8ffb044e08a409f824d070e1d0484d830706fe0b6a011c005070e009c011818d036a0ca41148217067e04fc12682270e82058c1bf93351f69008e932809f1fe208a410b8022804f49940d9401d800a000c395801d004e124c1d38024804f00143958265070e083c0178981074e00943a5872b000a227c44183870752009c8468163005a421c09b827b00ea051c1c1402d85960a42013c045041a05c200ec00500061cac1d3801d0d9a00bc20480258036021a00ec3a7070e000c08a801d070e482436980e2803b00740e64015802a1cb401281a70e621ffc07693ec804b00540008191281a2154060401f8e5a102c33e8eb1120a01d200ac015044207b200ac6c9004a061c00a8245003d005601281870d92005400fc8e1051500560128177007a06742938187289218e4013801f0466046400a8195005a074c1af8145063236b466d8d98805b18e43648757018a08c41178241021a03840a2813500ea093c6af4027a89239546f24025a89218e4073401180220014091402382c60932010d3ad00e9002601080110246002402886cb008e00c40118001074e04ec2c781cd025202245304023800200840088123008e00c409d8129033205da010c3a7073200840118027031e027c0cf81b5004a1bfc0784027873200840008027036e06ac0d481a503c247e2013c3990042008c1948025031a08041cc802306520094396872b042e09e40018253016a01d2012c021000204ec0958167272e1cb43958229042e09e409f800302c6092c7da80ab0059008e1cc800100460ca4012818d02e2059c396872b0076019c00140258042000401281b703ea06a44869264804b0ca4000813b004a059c13681c4804b1cb4395803b0006009c9d0802e80470e640108001040a027c0cf81b503de008c396872b0076000c1438027012a126a011c001073206d4010819f013e07bc0c7820501b500860bb872d0042063c8a081b4804305dc3968001004245040d581f5033100860bb872d000205c460a8030803b172c030401b839e04ac0df40018b1a015c2c6800106c61634018858b003616247d181e90a7a00741dd8e5b04e203ba00ec58b0121006e2c680230b16008401281310ae216240058bb10bc2048c00d801c804b00fc011c9870b12162c011858d0ade00042a5853d03d200947f980530df201d401080cb018e084c0fc807880a716342c580250a7a07a46d68054804b163400083628047008c2b880d28047163401880210006008c2c48025023e1cac0564025826204cc01180210002029c2b88532804700841fe401b8002152c57780fd04310036737859f1ce900062c6806d001a152c000802300361624215841f084a09fc0f4801d02f218dc07b8247054208fc0d081fb035e08b47f4401b80361624000802300da152c01287410b1615cc054863700a50096036854b001a0004020865c804701b4006854b0082266a00dc00d0a960004020806d0a964b74098800b0a650006036854b0862022c036800100da10c40118bb10035008e1c980248037006c006811f00061cac0f1401b801a000c2c4806d0862008c018854b1f4615cc29e8741045e0984029863715de196c050935111a60d340af801a80a7000c3958284804b01b400680810b1200c4012805300be0164099820703ee027404b851902820d9c101807f1c2d025e0fb843101a6000c3958731103a025a012c08100da10c42c4854b0b163e8c96e820703ee0094074836705ba3f02012c06d010210c42a5858925ba07dc1038fa30b1600c429e80e91f92387c012827701a90206036854b019a162406f92dd125a02040ff856a81bf01b40668fa30b12027410381f701bd03a60fb82070062241c092821101e5037e018853d03d235ec7848125150a03ca066c06d0a96033408786f9020e0336036800d019a51244cd910d0e0d03361d3811f0b12000c395800d006202b690d8731033600f40e9881d08250276000806c8137099c55540979a8a026c0d4407983d214f4766401180220142030c22b00c201e40174061865208ac39680bb00c2025c0b381be812f0184205822b0e5a18047fd889f046a210c00c800309262fdc374928880c30ca4115872d0c0202ec3a2874100de05c403081cf1166044c7fd889f21fe21cc00c81f5044e08dc4218121000623f4317849324a60c5413d8401072e0b8203cc72d1ff6089c45988730e82009c0018079039e124c752809680f30ca42a08e97012d00660338027005e02ec00c822b0e5a1cc404e881d0ffe06fc0e781cb236201e40ce40198176011400c81eb14c1027605d88b31132217442a809d036e12440d5409d813a1cdc3a088e101c2069c24585d70482037c319819080cf009c01780bb0392019c0e885c90456075c0b8872d0a824daa033c1c901760634013802f0e82149c03381a5046a02ac056822f0e5a19f415d872100e902b605d81d702e2102c4ae932d2731019e013802f00ce1cbc10f81d280cf072405d818d004e00bc010933902e1009e05d80ad004e06340e481d100ce1cc46f280cd0ffe06940768e3d03a5) (ReplayFast.packedGroup 6 0x1b040f98f88803f190431b8118801f005c1a28f5d000e08f40238013002a003c01d808f000200e42bd834b001207cc07f40078032379400380b10d9a3d7416d83a71939001e00b8de500260e9c1a7801f14ee001a00fc0910525001e00a8001004e008c003909a803b005405c8139003a007c6ea82751df5006e00b801500560d3c1498345007e006c01987e680330bdc00c401f802a007a013c043004e00a45bb872b1825009e021810902522fe40b98026801b0d3c00b400980120032020c1dd04b201049da402f8bfa142c017404f80020f9c03184e103e64dca024c273000900ce3498032804301245928317004101361a580ae801b0034732827120d5001e00386f48093001c0ae4037800e00da023c0072465011600380d880072a0c0014041844a000a01fc0071c6500f600382ce8077001c71b403998e2000a01ac007072100ce0038a1080634fec001402fa746000a016c0070c1d00ae3a980028053001c0b84027800e2d52012c00706b9008e0038b4e8043001c5a9401f800e393c2cc401b871e042c0e180b3016e40fa00cc323000f000c3ad8025000e006c00c86c502aa1cb40a240198732000c01180010032023459d4019800600040118c69000e00943ad838d062200540228e1912161cc44218883044e203c00f8b6716ee4f542eb801900e62c7200cc0030046001c012875b071a0c440008b671392502c95f82310c560fe400c401f800600040118007004a1d6c1c683111216089c634801b04da007c5e2868713a233ba00fc001004631a400a801f0089006e0018017000e00943ad838d0622008c0008015008a0d6c5958c1100362fbc397801e8037001c012801500361b3473b401b8006008c0008017000e00943ad838d06220d6c595801b0d0e308a003c003011a000c01080250046000400a8045002e0d6c0038b2b155a49943fe88790b26026a010c0210005009601286930046000402640258006164c011800101ae2dca011c00300461cb439780250252009c08f81ad071a08c40bf80390379009e01180250e5e00041cc8a50804b1bfc37e924e8047000c51a812900430234021401f817e00a49ea401d8d2649c200dc003002e0d6c000804f0006005c1ad8048802f438c0014005802e016c00240179cd6399c2cf8e0a802b164400140138b26000a008c0630081003e3d98002801b09a41358e68801309cc137805b1cc100160068e0e800700040028003001203441cc9209073a0e84053893100d24fb2004c0030eaa001400780350011003e00781df000605dc018801102ee1cb40bd818b099a074a008c19102e22b44037400f80061d5401880050216004410a80050eaa042c00781770e5a004c0cd914103a5004e0948e0702ed0046009852e800700c40088129000a05cc51a80030e5a088a008c031008a04ec0d5801103be01bc002921b272e06440a78163074e06cc096872d024d00460028077005e001400881910e5e486c48588b3023e089c11a916f00d606aa009d2550301003e09e8012800b007c0008005005e1a4c00d807c800b0004002800f002e073a007c01d0002001439788b322de217400a86d325f6175c10b8d5504f64c04007800312f6075200ac0150a4e1b3400e8005244622441c583690de20c1c7ae8065193a38f416d401f800a000400f80170355007e0028001002e04ea00ec001000a1cbc06e801f000a1cbc1b48015113243c48c18227003a149c44f8843027606ac058802100062fdc24983f91eee029470081f08043007c002806503e1007e01180050e5e005444c90f12306089c19590ff003a149c44f8883108600840018065005e0fec00f87410e861b245d581f4804700143978015113243c48c18227003a149c44f8883108605c4011800300432fdc24983f908163a94010802e804705c4002872f002a22648789183003a0194017801f046a1b240d2401d800a007400b8170803b0014195872f002a1cc440e801d003601bc87f88cd00f5007610b80bb002a0014195872f0e62207444f884321fe047c00e816304aa122c7bb80a526ca06e200ec79f0009006e00280178e5e29f40184015802e0054001801d02ee006c01784090411006e3aa8005030a008c90d80010035008e0028003004601d43668e3d25f1008e0bb8493000a3a944418e18803b001400b890b044e03ac01786cd25f2050a00cc49318c62fda00bc015000a005c90d80010205005e0018c170009005600a8017000a1cbc459916f028600141b486c90db6507413d80c8802f1d5400a8017055e0004058801901c9005e00a875701ea00cc0ed4015802a00740028017100a1fd4011807527da278c8b78177000a373c05a4023802e05dc1b486db107218fc1ce862104f60594361401d8352071c4858004802b00ac0328005800a0024002819d030e0a2c0cd8187045a0c4c00a86db03da4c04041827b03a6056c37f9084802b061c0fe819b030e079439887ff279e1c0c189889f045a1fac15e8883000618dc00a84bd0a4e1a9c269803c802b07940cd8187045a0c4c00a83f90336061c11683131282227c39881e3003a062c3f5881d023e074c05d82bd09b6195405281e70e86070a00ec26d073a065200ac1e5000622e444f9085108a1dcc72184c2800b0054002801d002a00140b5818703da0524042401d813201d2002c3990002))) (q (ReplayFast.packedGroup 3 0xc6c987bf22d2001400a80b9003a0a0c0e0400780260054003802f0a75001e009800501220022002c017002600ac1f8834b0235000e00383af0026005401586510ca60404561801f074e096400180450a7a136426a81b9006a02ca001c017000e194400f800300c6003c0808ac3075e033c329800d0026023c01582590016001405e801102a6013c058858713020b7c016808501850016009804b0016023c2aa85770aea01c472a80050092024c13880212099007e00b82290099003e051803107d204bc11481188007004c00183a7006d0036003801300020d1402382ed007a08f47ae8071001a007c0078bb10c72) (q (ReplayFast.packedGroup 2 0x2001c351002d000600580070002004c0018b971b261efc2199169000a161c10b8041001a1c44082805d0e9e19e4004400d800a19dc00080070026000c6c9916900320a4c2f5400b800e00040098003172e364c3df843322d21c3c3898229032605b4020805d001300242e9801b0bd500260008013000e) (ReplayFast.packedGroup 0 0x2e009400b8003069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36137 : (runProg 6 (evenMask 217) (s36137,get4 s36137 0) p36137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h56 h64 h72 h76 h84 h90 h95 h107 h108 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7571,(R u1 Z4 1)⟩,⟨(R (R Z806 u72 72) u76 76),(R (R Z4733 u76 76) u84 84),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1718,Z5443,Z1718,Z1718⟩,⟨Z2454,Z6761,Z2454,Z2454⟩⟩,⟨⟨Z162,Z3782,Z162,Z162⟩,⟨Z1028,(R Z4860 u76 76),Z1028,Z1028⟩,⟨(R u108 Z1855 108),Z5587,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2670 52),Z6889,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5016,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u7 Z1996 7),Z5748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7071,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z638,Z4404,Z638,Z638⟩,⟨Z1490,(R Z5168 u84 84),Z1490,Z1490⟩,⟨(R u107 Z2226 107),(R Z6362 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3357,Z7325,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3632,Z7613,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4756 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z5467,Z1749,Z1749⟩,⟨(R u108 Z2497 108),Z6793,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R Z4896 u76 76),Z1064,Z1064⟩,⟨Z1902,Z5615,Z1902,Z1902⟩,⟨(R u52 Z2686 52),Z6926,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4132 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5066 u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2038 56),Z5819,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4490,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5233,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2313,Z6514,Z2313,Z2313⟩,⟨Z3422,Z7404,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7677,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4801 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1768,Z5501,Z1768,Z1768⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨Z1937,Z5659,Z1937,Z1937⟩,⟨(R Z2770 u125 125),(R Z6972 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R Z4176 u84 84),Z493,Z493⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5109 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7195,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z703,Z4565,Z703,Z703⟩,⟨(R u95 Z1634 95),Z5254,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,(R Z7448 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7754 u28 28),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z4832 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,Z5540,Z1819,Z1819⟩,⟨(R u52 Z2619 52),Z6856,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4000 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,Z4985,Z1127,Z1127⟩,⟨Z1969,Z5691,Z1969,Z1969⟩,⟨(R u127 Z2866 127),Z7042,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4327,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5133 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6130 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z7275,Z3318,Z3318⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4654,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6740,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3519,Z7496,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7581,(R u1 Z10 1)⟩,⟨Z811,(R Z4739 u76 76),Z811,Z811⟩,⟨Z1726,Z5448,Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6769 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z166,Z3808,Z166,Z166⟩,⟨Z1041,(R Z4864 u76 76),Z1041,Z1041⟩,⟨(R Z1867 u116 116),Z5592,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2674 52),Z6894,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4076,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z5030,Z1184,Z1184⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z7077,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z647,Z4424,Z647,Z647⟩,⟨(R u126 Z1536 126),(R Z5176 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6382,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3375,(R Z7333 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7622,(R u65 Z26 65)⟩,⟨(R u26 Z866 26),(R (R Z4761 u76 76) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨Z2504,Z6799,Z2504,Z2504⟩⟩,⟨⟨Z266,Z3861,Z266,Z266⟩,⟨Z1073,(R Z4908 u84 84),Z1073,Z1073⟩,⟨Z1909,Z5630,Z1909,Z1909⟩,⟨(R Z2741 u54 54),Z6938,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4142 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5090 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u56 Z2047 56),Z5826,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7132 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z683,Z4506,Z683,Z683⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5239,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2320 u46 46),(R Z6546 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,Z7416,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7706,(R u1 Z42 1)⟩,⟨Z917,(R Z4809 u76 76),Z917,Z917⟩,⟨(R Z1789 u43 43),Z5513,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2556,Z6823,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3966,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,Z4964,Z1112,Z1112⟩,⟨(R (R Z1950 u46 46) u54 54),Z5666,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z6994 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4208,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5115 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3245 127),(R Z7217 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4582,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1639 95),Z5264,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u126 Z2386 126),Z6723,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z7463,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z974 52),(R Z4839 u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1825,Z5547,Z1825,Z1825⟩,⟨Z2632,Z6864,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),(R Z4010 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z4992,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7048,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z609,Z4338,Z609,Z609⟩,⟨Z1447,(R Z5140 u84 84),Z1447,Z1447⟩,⟨(R u108 Z2164 108),Z6247,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z761,Z4666,Z761,Z761⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2430 127),Z6745,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3530,Z7507,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7590 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4745 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5454,Z1735,Z1735⟩,⟨(R u108 Z2485 108),Z6779,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3827,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1049,(R Z4878 u76 76),Z1049,Z1049⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6900,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1193,Z5040,Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,Z4450,Z652,Z652⟩,⟨(R Z1547 u90 90),(R Z5183 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6427,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3382,(R Z7356 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7646 u28 28),(R u65 Z30 65)⟩,⟨(R u26 Z879 26),(R (R Z4766 u76 76) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1758,Z5486,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1077,(R Z4914 u84 84),Z1077,Z1077⟩,⟨Z1920,Z5639,Z1920,Z1920⟩,⟨Z2755,(R Z6949 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z473,(R Z4150 u84 84),Z473,Z473⟩,⟨(R u121 Z1276 121),(R Z5096 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7153,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z692,Z4532,Z692,Z692⟩,⟨(R u95 Z1600 95),Z5243,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2334,Z6634,Z2334,Z2334⟩,⟨Z3439,Z7428,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7720,(R u65 Z62 65)⟩,⟨Z938,(R Z4816 u76 76),Z938,Z938⟩,⟨Z1794,Z5521,Z1794,Z1794⟩,⟨Z2596,Z6833,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3980 u76 76) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1116,Z4969,Z1116,Z1116⟩,⟨Z1957,Z5680,Z1957,Z1957⟩,⟨(R Z2821 u120 120),Z7009,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u107 Z535 107),Z4236,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1373 95),(R Z5121 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u121 Z2119 121),(R Z6063 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7242,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,Z5271,Z1644,Z1644⟩,⟨(R u126 Z2393 126),Z6731,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z7476,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z7824,(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z4844 u76 76),Z982,Z982⟩,⟨(R u52 Z1834 52),Z5561,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2658,Z6871,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),(R Z4022 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4997,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7056,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z621,Z4356,Z621,Z621⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5150 u84 84),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u108 Z2177 108),(R Z6311 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z7307,Z3333,Z3333⟩⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨(R u65 Z1701 65),Z5423,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2437 127),Z6751,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,(R Z7525 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z4751 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5460,Z1741,Z1741⟩,⟨Z2489,Z6785,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z4887 u76 76),Z1056,Z1056⟩,⟨Z1895,Z5609,Z1895,Z1895⟩,⟨(R u52 Z2682 52),Z6919,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4108,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1200 56),Z5052,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,Z4472,Z663,Z663⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5211,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u108 Z2285 108),(R Z6495 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3388,Z7377,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7667,(R u65 Z34 65)⟩,⟨Z887,(R Z4778 u76 76),Z887,Z887⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R u121 Z2538 121),Z6811,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4919 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z5653,Z1924,Z1924⟩,⟨Z2764,Z6960,Z2764,Z2764⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4168 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R Z5103 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5858,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z3203 126),Z7162,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z699,Z4548,Z699,Z699⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5250,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2344 u125 125),Z6714,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,Z7443,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨Z958,(R Z4824 u76 76),Z958,Z958⟩,⟨(R u107 Z1805 107),Z5526,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2610 u116 116),(R Z6842 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3992 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1123,Z4979,Z1123,Z1123⟩,⟨Z1963,Z5685,Z1963,Z1963⟩,⟨(R Z2851 u63 63),Z7024,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨(R Z1391 u123 123),(R Z5128 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z7266,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4643,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5286,Z1651,Z1651⟩,⟨Z2403,Z6735,Z2403,Z2403⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R Z991 u28 28),(R Z4851 u76 76),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨(R (R Z2664 u116 116) u123 123),Z6885,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4042 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z4392,Z629,Z629⟩,⟨Z1481,(R Z5155 u84 84),Z1481,Z1481⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6327,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨Z784,Z4701,Z784,Z784⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R u127 Z2441 127),Z6756,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3566,Z7546,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7572,(R u1 Z5 1)⟩,⟨(R Z808 u72 72),(R Z4736 u76 76),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1723,Z5444,Z1723,Z1723⟩,⟨Z2463,Z6764,Z2463,Z2463⟩⟩,⟨⟨Z163,Z3801,Z163,Z163⟩,⟨Z1030,(R Z4861 u76 76),Z1030,Z1030⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6890,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨Z387,Z4068,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5017,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z7072 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,Z4416,Z641,Z641⟩,⟨(R Z1498 u125 125),(R Z5170 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2230 107),(R Z6363 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,Z7326,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7617,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4757 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z5468,Z1750,Z1750⟩,⟨(R u108 Z2498 108),Z6794,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R Z4899 u76 76),Z1067,Z1067⟩,⟨Z1903,Z5625,Z1903,Z1903⟩,⟨Z2719,Z6927,Z2719,Z2719⟩⟩,⟨⟨(R u26 Z450 26),(R Z4136 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5067 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2041,Z5821,Z2041,Z2041⟩,⟨Z3071,(R Z7118 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z679,Z4494,Z679,Z679⟩,⟨(R u95 Z1590 95),Z5235,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2316 u46 46),Z6530,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,Z7405,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7691 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4802 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1771,Z5504,Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3931,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1107,Z4956,Z1107,Z1107⟩,⟨(R (R Z1945 u46 46) u54 54),Z5661,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6976,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z496,(R Z4182 u84 84),Z496,Z496⟩,⟨Z1341,(R Z5110 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2091 57),(R Z5990 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z7196,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z704,Z4570,Z704,Z704⟩,⟨(R u95 Z1635 95),Z5256,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u126 Z2380 126),Z6719,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z7450 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R Z7756 u28 28),(R u65 Z71 65)⟩,⟨Z969,(R Z4834 u76 76),Z969,Z969⟩,⟨(R u52 Z1821 52),Z5543,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2620 52),Z6857,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,Z4986,Z1128,Z1128⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨(R u127 Z2868 127),(R Z7043 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5134 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6131 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6741,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3521,Z7500,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z7582,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z4741 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6772,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3809,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1044,(R Z4866 u76 76),Z1044,Z1044⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u52 Z2675 52),Z6895,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4082,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1187,Z5031,Z1187,Z1187⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z7079,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z649,Z4432,Z649,Z649⟩,⟨(R u126 Z1541 126),(R Z5178 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3376,Z7336,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7633 u28 28),(R u65 Z27 65)⟩,⟨(R u26 Z869 26),(R (R Z4762 u76 76) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1755,Z5482,Z1755,Z1755⟩,⟨Z2507,Z6800,Z2507,Z2507⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨Z1074,(R Z4909 u84 84),Z1074,Z1074⟩,⟨Z1911,Z5632,Z1911,Z1911⟩,⟨(R Z2743 u54 54),Z6939,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4144 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5092 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2048,Z5830,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7146,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z684,Z4507,Z684,Z684⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5240,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2323,(R Z6547 u28 28),Z2323,Z2323⟩,⟨Z3430,Z7417,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7712,(R u1 Z43 1)⟩,⟨Z919,(R Z4811 u76 76),Z919,Z919⟩,⟨(R Z1790 u43 43),Z5514,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2560,Z6826,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),(R Z3974 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,Z4966,Z1113,Z1113⟩,⟨Z1951,Z5667,Z1951,Z1951⟩,⟨(R u126 Z2815 126),(R Z6995 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4216,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u95 Z1368 95),(R Z5117 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6030,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7221,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),Z5266,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2388 126),Z6724,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,Z7468,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z4841 u76 76),Z976,Z976⟩,⟨(R u52 Z1828 52),Z5549,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2651,Z6866,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),(R Z4012 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z4994,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z5703,Z1975,Z1975⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7053,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z615,Z4340,Z615,Z615⟩,⟨Z1464,(R Z5142 u84 84),Z1464,Z1464⟩,⟨(R u108 Z2166 108),Z6266,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3325,Z7300,Z3325,Z3325⟩⟩,⟨⟨Z770,Z4667,Z770,Z770⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6748,Z2431,Z2431⟩,⟨Z3531,(R Z7512 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4746 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z5456,Z1736,Z1736⟩,⟨(R u108 Z2486 108),Z6780,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1051,(R Z4879 u76 76),Z1051,Z1051⟩,⟨Z1879,Z5601,Z1879,Z1879⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6909,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1195 56),Z5042,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2021 71),Z5774,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7089,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4451,Z653,Z653⟩,⟨(R u95 Z1580 95),(R Z5185 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6470,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3384,(R Z7357 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7647 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z881 26),(R Z4772 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1759,Z5488,Z1759,Z1759⟩,⟨(R u57 Z2521 57),Z6807,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z271,Z3873,Z271,Z271⟩,⟨Z1079,(R Z4915 u84 84),Z1079,Z1079⟩,⟨Z1921,Z5641,Z1921,Z1921⟩,⟨Z2757,Z6951,Z2757,Z2757⟩⟩,⟨⟨Z484,(R Z4152 u84 84),Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5097 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,Z5845,Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7155,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z693,Z4535,Z693,Z693⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨Z3441,Z7437,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7722,(R u65 Z63 65)⟩,⟨Z940,(R Z4819 u76 76),Z940,Z940⟩,⟨(R u107 Z1796 107),Z5522,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2605,Z6834,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),(R Z3982 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z4971,Z1118,Z1118⟩,⟨Z1960,Z5681,Z1960,Z1960⟩,⟨Z2825,Z7010,Z2825,Z2825⟩⟩,⟨⟨(R u107 Z538 107),Z4248,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1375,(R Z5122 u84 84),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6074,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7251 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5273,Z1646,Z1646⟩,⟨(R u126 Z2394 126),Z6732,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7478,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z983 52),(R Z4845 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1837 52),Z5562,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6873,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4026 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z4998,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5725,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z7058 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z625,Z4362,Z625,Z625⟩,⟨(R Z1472 u30 30),(R Z5151 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2187,Z6322,Z2187,Z2187⟩,⟨Z3335,(R Z7310 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z779,Z4680,Z779,Z779⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2438 107),Z6752,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,(R Z7526 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7605,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z4753 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5462,Z1743,Z1743⟩,⟨(R u108 Z2491 108),Z6786,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z4889 u76 76),Z1058,Z1058⟩,⟨Z1897,Z5610,Z1897,Z1897⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6920,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1203,(R Z5061 u84 84),Z1203,Z1203⟩,⟨Z2032,Z5784,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7100,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4474,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1585 95),Z5218,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6506,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7672,Z35⟩,⟨Z897,(R Z4780 u76 76),Z897,Z897⟩,⟨Z1763,Z5495,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),Z4935,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,Z5656,Z1925,Z1925⟩,⟨(R Z2766 u125 125),(R Z6961 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4170 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5105 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5864,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3204 126),Z7181,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z700,Z4561,Z700,Z700⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5251,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2345 u125 125),Z6715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,(R Z7445 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z7748 u28 28),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z4826 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1808 107),Z5527,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2611,(R Z6843 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z324 71),(R Z3994 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,Z4981,Z1124,Z1124⟩,⟨Z1965,Z5687,Z1965,Z1965⟩,⟨(R u127 Z2862 127),Z7037,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z551,Z4323,Z551,Z551⟩,⟨Z1427,(R Z5130 u84 84),Z1427,Z1427⟩,⟨(R u121 Z2128 121),Z6111,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7267,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5288,Z1652,Z1652⟩,⟨Z2405,Z6736,Z2405,Z2405⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z155,Z3763,Z155,Z155⟩,⟨Z1023,(R Z4852 u76 76),Z1023,Z1023⟩,⟨(R u108 Z1849 108),Z5575,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2665 u123 123),Z6886,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4044 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5013,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z7068,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z631,Z4396,Z631,Z631⟩,⟨(R u95 Z1484 95),(R Z5165 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6331,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3352,Z7321,Z3352,Z3352⟩⟩,⟨⟨Z788,Z4703,Z788,Z788⟩,⟨Z1713,Z5437,Z1713,Z1713⟩,⟨(R u127 Z2443 127),Z6757,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3568,Z7552,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7577,(R u1 Z6 1)⟩,⟨(R (R Z809 u72 72) u76 76),(R Z4737 u76 76),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1724,Z5446,Z1724,Z1724⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6766,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z164,Z3805,Z164,Z164⟩,⟨Z1032,(R Z4862 u76 76),Z1032,Z1032⟩,⟨(R u108 Z1859 108),Z5590,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z6891 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4072,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5019,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,Z4421,Z644,Z644⟩,⟨(R u126 Z1530 126),(R Z5172 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2233 107),Z6370,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,Z7327,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,Z7618,(R u65 Z24 65)⟩,⟨Z859,(R (R Z4758 u76 76) u84 84),Z859,Z859⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u108 Z2499 108),Z6795,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1070,(R Z4906 u84 84),Z1070,Z1070⟩,⟨Z1905,Z5626,Z1905,Z1905⟩,⟨Z2735,Z6934,Z2735,Z2735⟩⟩,⟨⟨(R u26 Z452 26),(R Z4138 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5068 u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2042 56),Z5823,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7122,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4496,Z680,Z680⟩,⟨(R u95 Z1591 95),Z5236,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2318 u46 46),Z6531,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z7412,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7692 u28 28),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R Z4805 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1787 u43 43),Z5509,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2550 121),(R Z6819 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u72 72),Z3947,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1108,Z4958,Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),Z5664,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6986,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z499,(R Z4184 u84 84),Z499,Z499⟩,⟨Z1355,(R Z5111 u84 84),Z1355,Z1355⟩,⟨(R u57 Z2093 57),Z6002,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),Z7197,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,Z4571,Z705,Z705⟩,⟨(R u95 Z1637 95),Z5258,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2382 126),Z6720,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z7461,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,Z3739,(R Z7758 u28 28),Z87⟩,⟨Z971,(R Z4836 u76 76),Z971,Z971⟩,⟨Z1822,Z5544,Z1822,Z1822⟩,⟨(R u52 Z2623 52),Z6858,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4004 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z4989,Z1129,Z1129⟩,⟨Z1972,Z5694,Z1972,Z1972⟩,⟨(R u127 Z2869 127),Z7046,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z602,Z4330,Z602,Z602⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5136 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6146,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z7280,Z3321,Z3321⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4656,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1672 1),Z5299,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),Z6742,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3522,(R Z7502 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7583,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4743 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1730,Z5450,Z1730,Z1730⟩,⟨Z2482,Z6773,Z2482,Z2482⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3821,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1046,(R Z4876 u76 76),Z1046,Z1046⟩,⟨Z1873,Z5594,Z1873,Z1873⟩,⟨(R u52 Z2676 52),Z6896,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4084,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1189 56),Z5034,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z7082,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z650,Z4446,Z650,Z650⟩,⟨(R u126 Z1542 126),(R Z5179 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6411 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3378,Z7337,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7637,(R u65 Z28 65)⟩,⟨(R u26 Z875 26),(R (R Z4763 u76 76) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1756,Z5483,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3864,Z268,Z268⟩,⟨Z1075,(R Z4911 u84 84),Z1075,Z1075⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R Z2744 u54 54),Z6940,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4146 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 Z1248 57),(R Z5094 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5833,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7147,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z686,Z4508,Z686,Z686⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5241,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2328,(R Z6551 u28 28),Z2328,Z2328⟩,⟨Z3433,Z7418,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,Z7713,(R u1 Z44 1)⟩,⟨Z922,(R Z4813 u76 76),Z922,Z922⟩,⟨(R Z1791 u43 43),Z5515,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2576 52),(R Z6829 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3976 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z4967,Z1114,Z1114⟩,⟨Z1952,Z5668,Z1952,Z1952⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4232,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1370,(R Z5119 u84 84),Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7222,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1642 95),Z5269,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u126 Z2390 126),Z6725,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,Z7469,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,Z7803,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z977 52),(R Z4842 u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1830 52),Z5559,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2652,Z6868,Z2652,Z2652⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4018 u76 76),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1141 7),Z4995,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,Z5710,Z1976,Z1976⟩,⟨(R u56 Z2888 56),Z7054,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z618,Z4344,Z618,Z618⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5146 u84 84),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u108 Z2173 108),Z6270,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,Z7301,Z3326,Z3326⟩⟩,⟨⟨Z771,Z4668,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5419,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6749,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3534,Z7516,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7592 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4747 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,Z5457,Z1738,Z1738⟩,⟨(R u108 Z2487 108),Z6782,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z4881 u76 76),Z1053,Z1053⟩,⟨Z1893,Z5602,Z1893,Z1893⟩,⟨(R u52 Z2680 52),Z6911,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4103,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z5045,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5775,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7095,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z654,Z4452,Z654,Z654⟩,⟨(R u95 Z1581 95),(R Z5188 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u108 Z2279 108),Z6471,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3385,Z7370,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7651 u28 28),(R u65 Z32 65)⟩,⟨(R u26 Z882 26),(R Z4773 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨(R u57 Z2524 57),(R Z6808 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z272,Z3874,Z272,Z272⟩,⟨Z1082,(R Z4916 u84 84),Z1082,Z1082⟩,⟨Z1922,Z5645,Z1922,Z1922⟩,⟨Z2758,Z6953,Z2758,Z2758⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4160 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R Z5098 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u72 72),Z5848,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u126 Z3201 126),Z7158,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z695,Z4536,Z695,Z695⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5247,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2339,Z6686,Z2339,Z2339⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨Z942,(R Z4820 u76 76),Z942,Z942⟩,⟨Z1797,Z5524,Z1797,Z1797⟩,⟨(R Z2607 u116 116),(R Z6840 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3984 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,Z4972,Z1119,Z1119⟩,⟨Z1961,Z5682,Z1961,Z1961⟩,⟨(R u56 Z2826 56),Z7016,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z540 u76 76),Z4316,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1379 95),(R Z5123 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6078,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7252 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4641,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5275,Z1649,Z1649⟩,⟨Z2396,Z6733,Z2396,Z2396⟩,⟨Z3501,Z7482,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z986 52),(R Z4847 u76 76),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1845,Z5564,Z1845,Z1845⟩,⟨(R (R Z2661 u116 116) u123 123),Z6875,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4028 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5726,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,Z4364,Z626,Z626⟩,⟨(R u95 Z1475 95),(R Z5152 u84 84),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6323,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,Z7313,Z3337,Z3337⟩⟩,⟨⟨Z780,Z4688,Z780,Z780⟩,⟨(R u65 Z1704 65),Z5431,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6753,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3563,(R Z7530 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7606,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4754 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5465,Z1744,Z1744⟩,⟨(R u108 Z2493 108),Z6787,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R Z4890 u76 76),Z1060,Z1060⟩,⟨Z1899,Z5611,Z1899,Z1899⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6922 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,⟨Z1210,(R Z5063 u84 84),Z1210,Z1210⟩,⟨Z2035,Z5817,Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z7101,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4484,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5220,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,⟨Z3413,Z7398,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7673,(R u1 Z36 1)⟩,⟨Z909,(R Z4782 u76 76),Z909,Z909⟩,⟨Z1764,Z5497,Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z4952,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1928,Z5657,Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z6964,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4171 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5107 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5915 u28 28),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 Z3205 126),Z7182,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z701,Z4563,Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5252,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),Z6716,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R Z7446 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7749 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4828 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1814,Z5528,Z1814,Z1814⟩,⟨(R Z2612 u116 116),(R Z6845 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3996 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z4983,Z1125,Z1125⟩,⟨Z1966,Z5688,Z1966,Z1966⟩,⟨Z2864,Z7038,Z2864,Z2864⟩⟩,⟨⟨Z557,Z4324,Z557,Z557⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5131 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R u126 Z3306 126),Z7272,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4650,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1658,Z5290,Z1658,Z1658⟩,⟨(R Z2423 u43 43),Z6737,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,Z7494,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3778,Z158,Z158⟩,⟨Z1024,(R Z4853 u76 76),Z1024,Z1024⟩,⟨Z1851,Z5579,Z1851,Z1851⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6887,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4052 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5014,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z7069,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z632,Z4400,Z632,Z632⟩,⟨(R u95 Z1485 95),(R Z5166 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6358,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z800,Z4704,Z800,Z800⟩,⟨Z1714,Z5439,Z1714,Z1714⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6758,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3569,Z7567,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7578 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z810 u72 72) u76 76),(R Z4738 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1725,Z5447,Z1725,Z1725⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6767,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z165,Z3806,Z165,Z165⟩,⟨Z1038,(R Z4863 u76 76),Z1038,Z1038⟩,⟨(R u108 Z1862 108),Z5591,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6893,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4074,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5029,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5764,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7076,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z646,Z4422,Z646,Z646⟩,⟨(R u126 Z1535 126),(R Z5173 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6379,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3373,Z7331,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7620,(R u65 Z25 65)⟩,⟨Z864,(R (R Z4760 u76 76) u84 84),Z864,Z864⟩,⟨Z1753,Z5471,Z1753,Z1753⟩,⟨Z2500,(R Z6796 u28 28),Z2500,Z2500⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨Z1072,(R Z4907 u84 84),Z1072,Z1072⟩,⟨Z1908,Z5628,Z1908,Z1908⟩,⟨(R Z2740 u54 54),(R Z6936 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z453,(R Z4140 u84 84),Z453,Z453⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨(R u56 Z2044 56),Z5824,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u108 Z3116 108),(R Z7131 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z682,Z4505,Z682,Z682⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5237,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2319 u46 46),(R Z6538 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,(R Z7413 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4807 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z5511,Z1788,Z1788⟩,⟨(R u121 Z2551 121),Z6822,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z298,Z3955,Z298,Z298⟩,⟨Z1110,Z4960,Z1110,Z1110⟩,⟨(R (R Z1949 u46 46) u54 54),Z5665,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z6993 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z514,Z4196,Z514,Z514⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5113 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7209,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4581,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1638 95),Z5262,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2384 126),(R Z6721 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z7462,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7760 u28 28),Z88⟩,⟨Z973,(R Z4838 u76 76),Z973,Z973⟩,⟨(R u52 Z1824 52),Z5546,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2630,Z6863,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z330 71),(R Z4006 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z4991,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5696,Z1973,Z1973⟩,⟨(R Z2874 u120 120),Z7047,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z605,Z4332,Z605,Z605⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5138 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6210,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3322,Z7295,Z3322,Z3322⟩⟩,⟨⟨Z758,Z4665,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z6743,Z2429,Z2429⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4744 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1734,Z5452,Z1734,Z1734⟩,⟨Z2484,Z6774,Z2484,Z2484⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3823,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1047,(R Z4877 u76 76),Z1047,Z1047⟩,⟨Z1874,Z5596,Z1874,Z1874⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6898,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1191 56),Z5036,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2018 71),Z5770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7083,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,Z4448,Z651,Z651⟩,⟨(R u126 Z1546 126),(R Z5181 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6426,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7645 u28 28),(R u65 Z29 65)⟩,⟨Z877,(R (R Z4764 u76 76) u84 84),Z877,Z877⟩,⟨Z1757,Z5484,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6805,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨Z1076,(R Z4913 u84 84),Z1076,Z1076⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨Z2748,Z6941,Z2748,Z2748⟩⟩,⟨⟨Z462,(R Z4148 u84 84),Z462,Z462⟩,⟨(R u121 Z1274 121),(R Z5095 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z5839,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7152,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,Z4514,Z689,Z689⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5242,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2332,Z6606,Z2332,Z2332⟩,⟨Z3437,Z7427,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7718,(R u1 Z45 1)⟩,⟨Z926,(R Z4814 u76 76),Z926,Z926⟩,⟨(R u107 Z1793 107),Z5519,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6832,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3978 u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,Z4968,Z1115,Z1115⟩,⟨Z1954,Z5670,Z1954,Z1954⟩,⟨(R u126 Z2818 126),(R Z7000 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4235,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u95 Z1372 95),(R Z5120 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7232,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,Z5270,Z1643,Z1643⟩,⟨(R u126 Z2391 126),Z6726,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,Z7474,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,Z7822,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z980 52),(R Z4843 u76 76),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1831,Z5560,Z1831,Z1831⟩,⟨Z2655,Z6869,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),(R Z4020 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z4996,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7055,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z620,Z4351,Z620,Z620⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5149 u84 84),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u108 Z2175 108),Z6271,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3331,Z7302,Z3331,Z3331⟩⟩,⟨⟨Z774,Z4675,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5421,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2435 127),Z6750,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,(R Z7523 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R Z7594 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4749 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z5458,Z1740,Z1740⟩,⟨Z2488,(R Z6783 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z4883 u76 76),Z1054,Z1054⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R u52 Z2681 52),Z6912,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4104,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),Z5049,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7096,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨(R u95 Z1582 95),Z5210,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u108 Z2280 108),(R Z6494 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3386,Z7371,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,Z7661,(R u65 Z33 65)⟩,⟨(R u26 Z884 26),(R Z4776 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1088,(R Z4917 u84 84),Z1088,Z1088⟩,⟨Z1923,Z5648,Z1923,Z1923⟩,⟨Z2761,Z6959,Z2761,Z2761⟩⟩,⟨⟨(R Z488 u76 76),(R Z4162 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5100 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5855,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 Z3202 126),Z7160,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5248,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2342 u125 125),Z6713,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨Z943,(R Z4821 u76 76),Z943,Z943⟩,⟨(R u107 Z1799 107),Z5525,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2608 u116 116),(R Z6841 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3990 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨Z1962,Z5683,Z1962,Z1962⟩,⟨(R u56 Z2831 56),Z7022,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z547,Z4321,Z547,Z547⟩,⟨(R u95 Z1384 95),(R Z5125 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6079,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7265,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4642,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1650,Z5285,Z1650,Z1650⟩,⟨Z2401,Z6734,Z2401,Z2401⟩,⟨Z3503,Z7489,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z989 52),(R Z4849 u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u108 Z1846 108),Z5567,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6884,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5007,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u7 Z1987 7),Z5728,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,Z4376,Z628,Z628⟩,⟨(R u95 Z1476 95),(R Z5153 u84 84),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6326,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3341,Z7314,Z3341,Z3341⟩⟩,⟨⟨Z783,Z4695,Z783,Z783⟩,⟨Z1706,Z5432,Z1706,Z1706⟩,⟨(R u107 Z2440 107),(R Z6754 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3564,Z7540,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7612,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z4755 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5466,Z1746,Z1746⟩,⟨Z2495,Z6788,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R Z4892 u76 76),Z1062,Z1062⟩,⟨Z1900,Z5612,Z1900,Z1900⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6925,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨Z440,(R Z4124 u84 84),Z440,Z440⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5065 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u56 Z2036 56),Z5818,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),Z7107,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4486,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5223,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2310,Z6511,Z2310,Z2310⟩,⟨Z3417,(R Z7401 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7675,(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4800 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z6815,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3879,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1103,Z4953,Z1103,Z1103⟩,⟨Z1931,Z5658,Z1931,Z1931⟩,⟨(R Z2769 u125 125),Z6965,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4172 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5108 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7192 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z702,Z4564,Z702,Z702⟩,⟨(R u95 Z1633 95),Z5253,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2347 u125 125),Z6717,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,(R Z7447 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7753 u28 28),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z4830 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨Z2613,(R Z6847 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),(R Z3998 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,Z4984,Z1126,Z1126⟩,⟨Z1968,Z5689,Z1968,Z1968⟩,⟨(R u127 Z2865 127),Z7040,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4325,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5132 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2145,Z6119,Z2145,Z2145⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨(R Z2425 u63 63),(R Z6738 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3517,Z7495,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,⟨Z1025,(R Z4857 u76 76),Z1025,Z1025⟩,⟨(R u108 Z1853 108),Z5582,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2669 52),Z6888,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5015,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z7070,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z635,Z4403,Z635,Z635⟩,⟨(R u95 Z1487 95),(R Z5167 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6359,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3355,Z7324,Z3355,Z3355⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4716,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1717,Z5441,Z1717,Z1717⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6759,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36137 ok36137)
