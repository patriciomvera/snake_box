import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s41210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1071957877390688292) (lf 90117)) (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1116998268757803072) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 3391845) (lf 7969885249331675054128) (lf 1400971)) (node (lf 129204361732267) (lf 105557411659816) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 139653681234026) (lf 13893198023) (lf 13893198023)) (node (lf 16040943847) (lf 7674593213570546450452) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013707411) (lf 1008889888475185176) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 1103500666028621846) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 7231889371298733047830) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 12886040640) (lf 14698143899) (lf 14698143899)) (node (lf 12752076954) (lf 15301640244) (lf 12752076954) (lf 12752076954)) (node (lf 17114587295) (lf 134704134553680) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 7453340374375221149722) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3440961) (lf 828759099599880230) (lf 1138823)) (node (lf 29140078370853) (lf 8633895965198249279512) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 9150593972437638709312) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577847527) (lf 909828289194442764) (lf 16577847527) (lf 16577847527))) (node (node (lf 647179) (lf 3211631) (lf 909835988728627270) (lf 647179)) (node (lf 11068532859376786292772) (lf 1008911876090232872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329751184) (lf 8634103170363527299168) (lf 123159329751184) (lf 123159329751184)) (node (lf 1958065) (lf 972878684514615316) (lf 1958065) (lf 1958065))) (node (node (lf 30238650343447) (lf 105557411561483) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856932) (lf 1116987273641525292) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1103486373048336416) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397443676) (lf 999900282413105174) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 120957017735308) (lf 125353386082376) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114341567) (lf 1035953265466703924) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212121) (lf 1103503967784779846) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 7231871362397781671968) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 7969876236634862157862) (lf 1409392645)) (node (lf 125355869642884) (lf 126454038577176) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 1035947767908483144) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 6051207677487115059220) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 3449251) (lf 8191291221909447508030) (lf 1433759)) (node (lf 7449485359) (lf 1008926169741606952) (lf 7449485359) (lf 7449485359)) (node (lf 6241853461) (lf 1103472078054785036) (lf 6241853461) (lf 6241853461)) (node (lf 811059) (lf 6051225692985136201750) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 94561490010123) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1103496268921569316) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 7453205266386399789082) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 17046683659) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 981884780365283382) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 6124985642184786214924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178785) (lf 7674701306558673305632) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2751602693) (lf 3473755) (lf 7674737340853250474026) (lf 2751602693)) (node (lf 819750800901554310) (lf 9371972893730832941080) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 126458467762266) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 7453178241490100633620) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456909) (lf 3441023) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 16040583343) (lf 1117019159478976552) (lf 16040583343) (lf 16040583343)) (node (lf 16577667223) (lf 1103486372243030036) (lf 16577667223) (lf 16577667223)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 123154362794036) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 1035927976698888244) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913288357932668928030) (lf 1103489672254357546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516176400) (lf 1117018059967332363) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1153027620231053472) (lf 8412724203990356328502) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 106993846205060452603936802) (lf 7453160222693544607756) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3162411) (lf 7305658340891777351716) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 7305793448880598712356) (lf 155659)) (node (lf 11208532131) (lf 8633850929201975492632) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 126456722931776) (lf 6778560579) (lf 6778560579)) (node (lf 15369789605) (lf 6494019602851450667020) (lf 15369789605) (lf 15369789605))) (node (node (lf 1206973497100812292) (lf 3539301) (lf 882809992917844030) (lf 1206973497100812292)) (node (lf 11745452195) (lf 126450682724392) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 8634085152666482901082) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 828755799856988180) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1053925884748972056) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 8633895976193365557292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901657) (lf 1103472078994309146) (lf 8120901657) (lf 8120901657)) (node (lf 25233924184) (lf 8781415873493153955862) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805797013) (lf 1008911876090232843) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956087) (lf 17046683700) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690051105) (lf 1103489673596534846) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178765) (lf 8191264180520473935898) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3342661) (lf 855785095410728998) (lf 1204363)) (node (lf 29140078338053) (lf 8412580072309605793816) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468229558850879559) (lf 9371972915721065496640) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 16577781927) (lf 7969849200743446724620) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105864873607178) (lf 3309935) (lf 1071965575314260038) (lf 9961593105864873607178)) (node (lf 97318390292621) (lf 589864) (lf 97318390292621) (lf 97318390292621)) (node (lf 679955) (lf 9150639026026098540640) (lf 679955) (lf 679955)) (node (lf 2105521) (lf 7674728321559367811092) (lf 2105521) (lf 2105521))) (node (node (lf 1252030385236402194) (lf 123154362794024) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1499191) (lf 126455380754476) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 1103500666699710496) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17181868252) (lf 7674728322658879438870) (lf 17181868252) (lf 17181868252))) (node (node (lf 2214846491) (lf 139647037456456) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 1117019159478976564) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345490649) (lf 1103503968053215306) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227927) (lf 828755800662294560) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 7969930279830390702118) (lf 4630683653)) (node (lf 56628003282983) (lf 8265123213309972791320) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460473106039095364) (lf 1035951066443415624) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 58830516477995) (lf 828744804740546580) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 3187075) (lf 7969885260326791331908) (lf 1187857)) (node (lf 4228243495) (lf 1117012562409111592) (lf 4228243495) (lf 4228243495)) (node (lf 1531274456747098132) (lf 1103490769752735756) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 2007267) (lf 7969687076654419230742) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 11543085067) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669463) (lf 9150611975841031946284) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 1103475378334548006) (lf 15101305051) (lf 15101305051)) (node (lf 1153061708313116862) (lf 7453223280784909303834) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966579355) (lf 1053962166686400523) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 119858981978166) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397715736690848) (lf 7010429357724455305228) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326241) (lf 7674728328156437577760) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972293469110276) (lf 3211615) (lf 891813893100847152) (lf 1188972293469110276)) (node (lf 8486322024707295297670) (lf 94561490010152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 125359358771296) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 828750302298767380) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 83571943604235) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622125) (lf 1144050653250650152) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716423) (lf 1103496267847827476) (lf 16577716423) (lf 16577716423)) (node (lf 8523800679) (lf 7969732112650693017622) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302635278484) (lf 136347495333899) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105565532897432) (lf 981890277923356724) (lf 105565532897432) (lf 105565532897432)) (node (lf 140202833862875) (lf 1103512761998884906) (lf 140202833862875) (lf 140202833862875)) (node (lf 3252619) (lf 828759098794573850) (lf 3252619) (lf 3252619))) (node (node (lf 10805780625) (lf 1144042956669141003) (lf 10805780625) (lf 10805780625)) (node (lf 5033730115) (lf 8486529194683838267446) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 828755800930730020) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 8191246171619522560036) (lf 548883)) (node (lf 11476983971) (lf 10200973336) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 8265123235300205346880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365607) (lf 7969759128750899150860) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11610988677) (lf 3457383) (lf 999903583229689918) (lf 11610988677)) (node (lf 1417261) (lf 12214255656) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 8634103167064992415834) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 7305703368091958116372) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941843) (lf 94560953106443) (lf 3556941843) (lf 3556941843)) (node (lf 3691405347) (lf 8043645201829859950636) (lf 3691405347) (lf 3691405347)) (node (lf 16711950553) (lf 1103486372645683226) (lf 16711950553) (lf 16711950553)) (node (lf 16711884985) (lf 7674638250666331865110) (lf 16711884985) (lf 16711884985))) (node (node (lf 14832328853) (lf 1053947875249963072) (lf 14832328853) (lf 14832328853)) (node (lf 69823216672799) (lf 1053962166686400564) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332555800609) (lf 1103490773510832196) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326221) (lf 8781623041275036631066) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260743) (lf 936849888703545382) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1026904284635660312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 15033172040) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 7674755338759085572108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3391859) (lf 999917876880851032) (lf 1433745)) (node (lf 792728653582860428) (lf 136347495497768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 9150639028225121796196) (lf 1728659) (lf 1728659)) (node (lf 1007735) (lf 7969885233938512265236) (lf 1007735) (lf 1007735))) (node (node (lf 10671562903) (lf 125353654517800) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578662) (lf 8265123224305089069100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 1103475378200330276) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529118) (lf 7674755344256643710998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080595991) (lf 15033171979) (lf 2080595991) (lf 2080595991)) (node (lf 17114325175) (lf 1144050653250650164) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490593) (lf 1103512764549021776) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408153) (lf 7305703374689027883040) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 828759099868315690) (lf 13221601413)) (node (lf 56628540203047) (lf 9150566928849641881624) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1117018059967332424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 7674521155976508391444) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957261) (lf 3416479) (lf 7969930296323065118788) (lf 5435957261)) (node (lf 11879702695) (lf 1053965465221333032) (lf 11879702695) (lf 11879702695)) (node (lf 14967054547) (lf 1103503963892465676) (lf 14967054547) (lf 14967054547)) (node (lf 2023635) (lf 828750302432985110) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 1053936877918584843) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 9371999926323713490988) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 1103489671985922086) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067233) (lf 7231871359099246788634) (lf 17249067233) (lf 17249067233))) (node (node (lf 8191210140627843104918) (lf 1117012563684425818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 128655075131446) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8191246169420499304480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989886728962064) (lf 3375457) (lf 999900284157935664) (lf 1188989886728962064)) (node (lf 3288670245) (lf 11543085096) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 139653010145376) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 828752501322055700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 123154362793995) (lf 1812111379) (lf 1812111379)) (node (lf 35737416572945) (lf 11543150636) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568621060294) (lf 1103473178237517846) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2040055) (lf 7010510428015306260502) (lf 2040055) (lf 2040055))) (node (node (lf 972878685320454294) (lf 12214255627) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1116998273120780440) (lf 119852807815220) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 1103496269726875696) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 7969786158045244817434) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 83567715876888) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7674539165976971395084) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 7674638258362913259556) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 8191327236412815376420) (lf 1138821)) (node (lf 15235113123) (lf 819738699897421848) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 9150566950839874437184) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400238163494748198) (lf 7453277316283856453644) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 3441003) (lf 936856486981271620) (lf 385041)) (node (lf 59926403964941) (lf 1035927976698888232) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513262256791076880) (lf 9150639022727563657306) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140203773485231) (lf 855785094202769428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876947) (lf 9328558120) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007576) (lf 1103473178908606496) (lf 136354476007576) (lf 136354476007576)) (node (lf 1007707) (lf 882806692101259286) (lf 1007707) (lf 1007707))) (node (node (lf 14832377997) (lf 119855827861576) (lf 14832377997) (lf 14832377997)) (node (lf 11732696719070564040734) (lf 1035951066443415604) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944728738600517664) (lf 1103503967650562116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260687) (lf 7969732118148251156512) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3457353) (lf 7969849215037097885734) (lf 106501)) (node (lf 94569074278532) (lf 1143997876692123672) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 16643981384) (lf 4899528773) (lf 4899528773)) (node (lf 2040039) (lf 8191327223218675843084) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 3252619) (lf 7674737351848366751806) (lf 1695883)) (node (lf 1433647) (lf 15301640232) (lf 1433647) (lf 1433647)) (node (lf 6241804357) (lf 1103463281961631756) (lf 6241804357) (lf 6241804357)) (node (lf 1007715) (lf 8781559987581718446100) (lf 1007715) (lf 1007715))) (node (node (lf 12282224791) (lf 136348502523944) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 9150566939844758159404) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 1103486373316771876) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 141304358953151) (lf 8781587010278994346006) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375596055) (lf 15704342539) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 8412580088802280210486) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 5534689831825006821388) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244315) (lf 936849888300892192) (lf 3244315) (lf 3244315)))) (node (node (node (lf 882795696851353733) (lf 3539285) (lf 936849888971980842) (lf 882795696851353733)) (node (lf 10847144912193109418018) (lf 9150593950447406153752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981897982089117834) (lf 1144042956669141064) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411765419) (lf 6051225691885624573972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 3539325) (lf 7969930297422576746566) (lf 3288604689)) (node (lf 12819226795) (lf 1053967664244621352) (lf 12819226795) (lf 12819226795)) (node (lf 16577716441) (lf 1103472078591655956) (lf 16577716441) (lf 16577716441)) (node (lf 1728691) (lf 8191075027137100775446) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507029) (lf 9060286516) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 12214255668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451407) (lf 1103503965637296166) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249018049) (lf 8191102050933888303130) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625612834976808763408) (lf 1035951068658057312) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197630113) (lf 8412697182392592056374) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 6124994649384040972300) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 8191327234213792120864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 352267) (lf 3514795) (lf 7674728336952530599984) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1053936877918584872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 139653278580836) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 7969732111551181389844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570224147) (lf 819738704125280280) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681310224) (lf 1035922479140732972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568620961942) (lf 1103486372377247766) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114783927) (lf 7969741119849947774998) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270064574753816586) (lf 1026920777309929483) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819194011) (lf 136347495497780) (lf 12819194011) (lf 12819194011)) (node (lf 17114587355) (lf 134702926594110) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 1116976278524985368) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624729795) (lf 9372062982216054931510) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520101) (lf 7305631306099873546252) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 891813892295540772) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 7674701308757696561188) (lf 155653)) (node (lf 2886000675) (lf 8043555118842196099096) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 119859653066816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568224772871192612) (lf 7453223273088327909388) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1663115) (lf 3424613) (lf 7969930285327948841008) (lf 1663115)) (node (lf 11611234467) (lf 426024) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 139654620758136) (lf 14966972619) (lf 14966972619)) (node (lf 17114718443) (lf 7969741118750436147220) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 1008889885857349643) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 8043600165833586163756) (lf 12953460909) (lf 12953460909)) (node (lf 6510288921) (lf 1103503964563554326) (lf 6510288921) (lf 6510288921)) (node (lf 206716307161176) (lf 7453250300183650320406) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269907) (lf 981890277923356683) (lf 1269907) (lf 1269907)) (node (lf 11946770586) (lf 15435874356) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 134704671424600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260681) (lf 7305793443383040573466) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3522881) (lf 7305703377987562766374) (lf 1204359)) (node (lf 55528357437477) (lf 9371765728147973521432) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468216364308684866) (lf 8486529200181396406336) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16040911047) (lf 972878683977744396) (lf 16040911047) (lf 16040911047))) (node (node (lf 385055) (lf 3244399) (lf 936857586492899398) (lf 385055)) (node (lf 11068532857727317475340) (lf 1026926274868150312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 17248936113) (lf 999900282278887444) (lf 17248936113) (lf 17248936113))) (node (node (lf 10256632915856673923090) (lf 9060286504) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 169328347856916) (lf 119858310889516) (lf 169328347856916) (lf 169328347856916)) (node (lf 104576584825608357357961290) (lf 1103489671583268896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105589) (lf 1071957876451164182) (lf 2105589) (lf 2105589))) (node (node (lf 120956615032972) (lf 126452897726536) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691372719) (lf 1053967664244621364) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212113) (lf 1103512763877933126) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277077) (lf 7305658338692754096160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 8191237165519779430438) (lf 2483134469)) (node (lf 1368103) (lf 128653061865496) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1053962166686400584) (lf 5436416069) (lf 5436416069)) (node (lf 59930565173323) (lf 6124994653782087483412) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695903) (lf 3473785) (lf 8191327250706466537534) (lf 1695903)) (node (lf 3154468903) (lf 1026940568519524392) (lf 3154468903) (lf 3154468903)) (node (lf 5973254165) (lf 1103473177566429196) (lf 5973254165) (lf 5973254165)) (node (lf 679987) (lf 6272586621870053474326) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 819749699241558060) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505339063) (lf 9371954890327439704108) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 1103500666968145956) (lf 6510321755) (lf 6510321755)) (node (lf 1153061708850118878) (lf 8191075029336124031002) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966595743) (lf 17046790270) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 1008906378532159542) (lf 175926223028256) (lf 175926223028256)) (node (lf 8302034753247350751392) (lf 6272559594774731063308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211553) (lf 7969849211738563002400) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4899151889) (lf 3490139) (lf 7969885246033140170794) (lf 4899151889)) (node (lf 1035923583015338118) (lf 9150638986443679940632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 128657491050586) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 7674539170375017906196) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940557) (lf 3473791) (lf 8781623070961850581072) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 1144040757645852712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005383) (lf 1103489670777962516) (lf 14967005383) (lf 14967005383)) (node (lf 8523817079) (lf 828752501456273430) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394325) (lf 125353386082356) (lf 119307817394325) (lf 119307817394325)) (node (lf 136902151184567) (lf 1053942375476805684) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382577569822) (lf 1103490771766001706) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3187075) (lf 7674611231267590848538) (lf 3187075) (lf 3187075))) (node (node (lf 10805829785) (lf 1144039658134208523) (lf 10805829785) (lf 10805829785)) (node (lf 1153027619828400288) (lf 8634085132875273601078) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 7674521151578461880332) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 7674593222366639472676) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 7969876235535350530084) (lf 286731)) (node (lf 11476967587) (lf 9150359763266782461976) (lf 11476967587) (lf 11476967587)) (node (lf 6778593349) (lf 128655746220096) (lf 6778593349) (lf 6778593349)) (node (lf 15369543845) (lf 828755799320117260) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 891817192172601406) (lf 9887652990688889487364)) (node (lf 15772016811) (lf 128649974415400) (lf 15772016811) (lf 15772016811)) (node (lf 16040845519) (lf 9150593986731289870426) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7674611227969055965204) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1116976279532273688) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1103473178505953306) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 828759098526138390) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805797005) (lf 1026926274868150283) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956079) (lf 1008926169741606964) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018385) (lf 1103496270666399806) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 8191291202118238208026) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3162439) (lf 882806693175001126) (lf 1335435)) (node (lf 55528894341157) (lf 10201137176) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558850871362) (lf 8634112159970596012096) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15503777959) (lf 7305793435686459179020) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 3342703) (lf 972888582535184458) (lf 1187979)) (node (lf 95119232770189) (lf 119852807815208) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 9371999954911015813216) (lf 6107586627) (lf 6107586627)) (node (lf 1712305) (lf 7969876226739257507860) (lf 1712305) (lf 1712305))) (node (node (lf 100615582834835) (lf 123151745089547) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 128654404042796) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1103503965234642976) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 7674737329858134196246) (lf 2089087) (lf 2089087))) (node (node (lf 2214846487) (lf 139646433034251) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 1144040757645852724) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179297) (lf 1103512764146368586) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 7305676353091263610912) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 8191291208715307974694) (lf 4630814725)) (node (lf 56628540153895) (lf 8412697165899917639704) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1053965465221333064) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 7231799298206673846292) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139277) (lf 3219847) (lf 8191246189211708604484) (lf 139277)) (node (lf 7449468967) (lf 1144034160575987752) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257321074708) (lf 1103492968776024076) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007251) (lf 8191048005539336503318) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 11543863340) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841255) (lf 9371972904725949218860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810651) (lf 1103478676869480486) (lf 1810651) (lf 1810651)) (node (lf 1148553160883421374) (lf 7969732114849716273178) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095703) (lf 1053962168901124186) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746396616225063072) (lf 7231790286609372577804) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178789) (lf 8191237162221244547104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989885655154692) (lf 3277151) (lf 909828291610361904) (lf 1188989885655154692)) (node (lf 26940786663461) (lf 819749693805658152) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 126458870415456) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845490254913676) (lf 9060024331) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35737416622121) (lf 819749693805723692) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966907031) (lf 1103512760522489876) (lf 14966907031) (lf 14966907031)) (node (lf 8523800631) (lf 8781388851895389683734) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490711134356) (lf 139646432870411) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 136352328261814) (lf 1026926274868150324) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 134702523875376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260675) (lf 7231916395095520575514) (lf 3260675) (lf 3260675))) (node (node (lf 12953329817) (lf 1144050653250650123) (lf 12953329817) (lf 12953329817)) (node (lf 5033746499) (lf 8634103147273783115830) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 6493947545257412608012) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 828759099465662500) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 7969930278730879074340) (lf 548899)) (node (lf 12013854883) (lf 1026904284635496472) (lf 12013854883) (lf 12013854883)) (node (lf 15302435010) (lf 8412697187890150195264) (lf 15302435010) (lf 15302435010)) (node (lf 61029808136231) (lf 8191120057635816423436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774698310208405636) (lf 3539303) (lf 1071961177267748926) (lf 774698310208405636)) (node (lf 26941055131685) (lf 981884780365135912) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 9150612001129799385178) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485287) (lf 7674638249566820237332) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3556974613) (lf 94567328481320) (lf 3556974613) (lf 3556974613)) (node (lf 3691405331) (lf 8265006130714777223212) (lf 3691405331) (lf 3691405331)) (node (lf 15101272217) (lf 1103492969715548186) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812229816) (lf 7969786155846221561878) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832328845) (lf 1144019866924613643) (lf 14832328845) (lf 14832328845)) (node (lf 11732417495893667069982) (lf 1117012562409111604) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332555735073) (lf 1103492972534120516) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 828752502127362080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3293511) (lf 972878685722574886) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1035911484024619032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 15301640264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7969903243938975268876) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 3424627) (lf 1071975470918910040) (lf 1695889)) (node (lf 96768634470540) (lf 139646433034280) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 9371999957110039068772) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947))) (node (node (lf 12282175639) (lf 126452897726504) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578646) (lf 8412697176895033917484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1103478676735262756) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529086) (lf 7969903249436533407766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112411) (lf 15301640203) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 105565330604086) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1103503968992739416) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522841) (lf 855785095008075808) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 7969786166841337839658) (lf 11074183301)) (node (lf 10846928735012546469922) (lf 9371927857734559154200) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129206509461699) (lf 1144039658134208584) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176132714901618730) (lf 7969669061156398088212) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 270353) (lf 3441021) (lf 8191291225207982391364) (lf 270353)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 14564352199) (lf 1103512759985618956) (lf 14564352199) (lf 14564352199)) (node (lf 2023603) (lf 7010483406417541988374) (lf 2023603) (lf 2023603))) (node (node (lf 10330573015638421454868) (lf 1116987273641295883) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505322647) (lf 9372062976718496792620) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 882796794684669990) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067201) (lf 7453232287984164061210) (lf 17249067201) (lf 17249067201))) (node (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 136351656640566) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806339) (lf 7969660049559096819724) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 8781541979780278698016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3408225) (lf 1071957878195994672) (lf 1138699)) (node (lf 1333091880732508196) (lf 981879282806915112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 126459138850916) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291535) (lf 7010501419716539875348) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570207763) (lf 83571943735320) (lf 5570207763) (lf 5570207763)) (node (lf 91880723694654925561987088) (lf 981879282806980652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999917878626533526) (lf 1103475377260806166) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712130743) (lf 7305658333195195957270) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320454292) (lf 12214951990) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 136352328261784) (lf 123151745351732) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 1103500667773452336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3416479) (lf 8191147086930162090010) (lf 3416479) (lf 3416479))) (node (node (lf 15101075617) (lf 10200875032) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 8781343810401557757964) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 7969786163542802956324) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8781623046772594769956) (lf 1204357)) (node (lf 8338730055520019054755) (lf 100065759117336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357547602052) (lf 8412724209487914467392) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911075) (lf 855785093665898508) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 3457387) (lf 972885284000301124) (lf 647185)) (node (lf 26941055082509) (lf 1053942375476805672) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 9371999951612480929882) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372022478413690945710) (lf 882806691967041556) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268876933) (lf 100064618266664) (lf 10268876933) (lf 10268876933)) (node (lf 1466531) (lf 9371810775139363586092) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1103475377931894816) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 891813891356016662) (lf 1007725) (lf 1007725))) (node (node (lf 14832279693) (lf 119856096297032) (lf 14832279693) (lf 14832279693)) (node (lf 12953575607) (lf 1053965465221333044) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600452128) (lf 1103512763743715396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293455) (lf 8191093047033168429088) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3162443) (lf 8191210143922015158310) (lf 172037)) (node (lf 125355869642914) (lf 119856968712216) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 17046683720) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 8781623033578455236620) (lf 2040037) (lf 2040037))) (node (node (lf 1302663) (lf 3375481) (lf 7969885257028256448574) (lf 1302663)) (node (lf 3288719403) (lf 15704342568) (lf 3288719403) (lf 3288719403)) (node (lf 6241804309) (lf 1103464381473275916) (lf 6241804309) (lf 6241804309)) (node (lf 1007699) (lf 7969930269934786052116) (lf 1007699) (lf 1007699))) (node (node (lf 6715326495144419672198) (lf 136347495235595) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 9371927868729675431980) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 1103489671851704356) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141304358887615) (lf 8191327228716233981974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375858207) (lf 15704612970) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 8486367065097252634678) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709622460577) (lf 5682263784414951669772) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 972878685319921696) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3359067) (lf 972878685991010346) (lf 1237127)) (node (lf 127005338427555) (lf 8486529178191163850776) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053955576127045770) (lf 1144050653250650184) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 129207851638955) (lf 6125012668180596998164) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 3359103) (lf 8781587036667273412678) (lf 5436088337)) (node (lf 16040452267) (lf 1117018059967332392) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 1103473178103300116) (lf 14967054487) (lf 14967054487)) (node (lf 1108019663920054450) (lf 8781370837496880168982) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715631349911) (lf 425995) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 981884780365135924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451359) (lf 1103512761730449446) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105569) (lf 8781397861293667696666) (lf 2105569) (lf 2105569))) (node (node (lf 10625756950164884619280) (lf 1117015861950873696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 869299194036617376) (lf 8634058111277509328950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913024035) (lf 6272568601973985820684) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 8781623044573571514400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 614411) (lf 3539297) (lf 7969876242132420296752) (lf 614411)) (node (lf 10994736874783114616842) (lf 1116987273641295912) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14027448519) (lf 136354877866086) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538449985582) (lf 828753600833699860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5570256915) (lf 83571943997464) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 1053936877918650412) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568218308758) (lf 1103489670912180246) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023655) (lf 8191102048734865047574) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033136959498) (lf 1116992771199516683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013887643) (lf 139646433034292) (lf 12013887643) (lf 12013887643)) (node (lf 14967070879) (lf 134703329247300) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 909828290133966874) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624741008) (lf 1143997876691861528) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161600707) (lf 12885491776) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 7453205258689818394636) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 936849888569327652) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 7969849213937586257956) (lf 286725)) (node (lf 3422871587) (lf 8264916047727113371672) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1603340847750348836) (lf 828753600296828940) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 1155085) (lf 3457381) (lf 8191327243009885143088) (lf 1155085)) (node (lf 129204227498147) (lf 119852807651368) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8412724223781565628506) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 8781397857995132813332) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 1026904286984699928) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 8264961094718503436332) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 1103512760656707606) (lf 8120901705) (lf 8120901705)) (node (lf 25233924214) (lf 7674611229068567592982) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698111123) (lf 981890281211904064) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 15704342580) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 134705074077790) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 7969885237237047148570) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7674638259462424887334) (lf 1335431)) (node (lf 55528894308389) (lf 8043645190834743672856) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347394) (lf 8634103152771341254720) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16040911015) (lf 999900281742016524) (lf 16040911015) (lf 16040911015))) (node (node (lf 647199) (lf 3260783) (lf 972886383511928902) (lf 647199)) (node (lf 11068532859376786243596) (lf 1035933474257109032) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 745555) (lf 9371972933313251541088) (lf 745555) (lf 745555)) (node (lf 16040730801) (lf 1071957876316946452) (lf 16040730801) (lf 16040730801))) (node (node (lf 1252017190694215698) (lf 1105960) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1387137825643986964) (lf 123156845821996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 104576584825608357357961242) (lf 1103490771094913056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105565) (lf 7674701301061115166742) (lf 2105565) (lf 2105565))) (node (node (lf 120957017686156) (lf 128651921014856) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115691372703) (lf 1117018059967332404) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212065) (lf 1103496271471706186) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162391) (lf 7674593220167616217120) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 7674737338654227218470) (lf 4630618117)) (node (lf 30239321546787) (lf 136349643374616) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973286981) (lf 1117012562409111624) (lf 5973286981) (lf 5973286981)) (node (lf 61030076801099) (lf 6272568606372032331796) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695919) (lf 3506553) (lf 8781650082664010203198) (lf 1695919)) (node (lf 4228243499) (lf 1035947767908483112) (lf 4228243499) (lf 4228243499)) (node (lf 6241689621) (lf 134702523580428) (lf 6241689621) (lf 6241689621)) (node (lf 13651140118577370775602) (lf 6493947550754970746902) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 2214797335) (lf 864785690750451723) (lf 2214797335) (lf 2214797335)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 1103503965503078436) (lf 761947) (lf 761947)) (node (lf 1153061708850118846) (lf 6493992588950267789338) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 1035927976699035702) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 6493920523659648335884) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4899282961) (lf 3539291) (lf 855785096081817648) (lf 4899282961)) (node (lf 1035927981061849222) (lf 9371999915328597213208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 136354072559706) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 7969687075554907602964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1117021358502264872) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 1103490770289606676) (lf 14967005335) (lf 14967005335)) (node (lf 8121147495) (lf 7010501420816051503126) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007061) (lf 125353654517812) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 1144014369366392884) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321435) (lf 1103496269324222506) (lf 15101321435) (lf 15101321435)) (node (lf 3195139) (lf 7969759136447480545306) (lf 3195139) (lf 3195139))) (node (node (lf 12953329823) (lf 1117019160485757030) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 8781325796003048243212) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 7969741127546529169444) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 7674737337554715590692) (lf 548875)) (node (lf 12013838499) (lf 9371720692151699734552) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715013) (lf 136352327729216) (lf 55530236715013) (lf 55530236715013)) (node (lf 1099004218327990436) (lf 7453250294686092181516) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9731940485) (lf 3408231) (lf 936853188446388286) (lf 9731940485)) (node (lf 15771984035) (lf 136347495333928) (lf 15771984035) (lf 15771984035)) (node (lf 8781650092566125297862) (lf 9371954915616207143002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 8781415872393642328084) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1116976278524854283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 1103475377529241626) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018073) (lf 7231916392896497319958) (lf 17249018073) (lf 17249018073))) (node (node (lf 14832378011) (lf 1026926277485690944) (lf 14832378011) (lf 14832378011)) (node (lf 69823350956063) (lf 1026940568519524404) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 1103500668712976446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 8781587012478017601562) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3211591) (lf 891813892429758502) (lf 1597579)) (node (lf 55528894275589) (lf 981868287690866712) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893165251) (lf 9150639008433912496192) (lf 13893165251) (lf 13893165251)) (node (lf 127008828350631) (lf 7453367388276404027404) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3482023) (lf 972891881070067792) (lf 1187975)) (node (lf 97318390243469) (lf 123151745351720) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 9372063005305799114848) (lf 1794259) (lf 1794259)) (node (lf 17248690353) (lf 8191237155624174780436) (lf 17248690353) (lf 17248690353))) (node (node (lf 10268893331) (lf 125353386082344) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 1103512761327796256) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826975227999) (lf 7969885235038023893014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 4228128799) (lf 14630469643) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 1117021358502264884) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 1103500669920936016) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 828759099197227040) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 56628003266595) (lf 8486484142194890063896) (lf 56628003266595) (lf 56628003266595)) (node (lf 12175256455500754599946) (lf 1117015860944044104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609002) (lf 7305586274501646270484) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 3375485) (lf 8781541999571487998020) (lf 2214731789)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 1531274456344330260) (lf 1103496267310956556) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2007219) (lf 8781343815899115896854) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233365) (lf 981879285827190828) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 8634112148975479734316) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843421) (lf 134702523793446) (lf 1843421) (lf 1843421)) (node (lf 17249067257) (lf 6494001596149522546714) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966579351) (lf 1117012563415990362) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 125356540198966) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989886728896516) (lf 3318163) (lf 936849889374634032) (lf 1188989886728896516)) (node (lf 2751782949) (lf 864785690750451752) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 128657893703776) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 9060286475) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 864785690750517292) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716375) (lf 1103469879702585366) (lf 16577716375) (lf 16577716375)) (node (lf 7986798647) (lf 6272640665065582018582) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 864791188308672523) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116998273120780440) (lf 1035933474257109044) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321423) (lf 1103489672657010736) (lf 15101321423) (lf 15101321423)) (node (lf 3293443) (lf 7453277323980437848090) (lf 3293443) (lf 3293443))) (node (node (lf 15100813465) (lf 774702701744554008) (lf 15100813465) (lf 15100813465)) (node (lf 5570617411) (lf 9150611981338590085174) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 828747003226963980) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7231916400593078714404) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 9518817198302440800260) (lf 3244351) (lf 8191291207615796346916) (lf 9518817198302440800260)) (node (lf 15235080355) (lf 1053925882802372632) (lf 15235080355) (lf 15235080355)) (node (lf 13222035588) (lf 8486484164185122619456) (lf 13222035588) (lf 13222035588)) (node (lf 13208400242012121219142) (lf 8781415867995595816972) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 139275) (lf 3359083) (lf 891820490707484740) (lf 139275)) (node (lf 26941055131661) (lf 1008906378532012072) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 9371972930014716657754) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 7969786154746709934100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941829) (lf 9060122664) (lf 3556941829) (lf 3556941829)) (node (lf 1499315) (lf 8412580083304722071596) (lf 1499315) (lf 1499315)) (node (lf 16711884953) (lf 1103500666297057306) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 8191147084731138834454) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1105992) (lf 10805747853) (lf 10805747853)) (node (lf 11732696719620923834398) (lf 1144034160575987764) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332287299617) (lf 1103496271069052996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 7010501426313609642016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1053925882802536472) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 15435874376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 8191264172823892541452) (lf 1892581) (lf 1892581))) (node (node (lf 1302667) (lf 3506547) (lf 1071978769453793374) (lf 1302667)) (node (lf 95119165653132) (lf 14630469672) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 9372063007504822370404) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 7674755343157132083220) (lf 974931) (lf 974931))) (node (node (lf 100615985488019) (lf 126453166161960) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 8486484153190006341676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 134702523777060) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902398014) (lf 7969930271034297679894) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596059) (lf 15301959780) (lf 6375596059) (lf 6375596059)) (node (lf 17114325151) (lf 8043645207327418089526) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961569) (lf 1103512765085892696) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 882806692772347936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 882806693443436586) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 8412724187497681911832) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 129207314800843) (lf 1144040757645852744) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 8191029990041315360788) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 401425) (lf 3473789) (lf 8191327254005001420868) (lf 401425)) (node (lf 16040468655) (lf 1144037459110920232) (lf 16040468655) (lf 16040468655)) (node (lf 14564352151) (lf 675621316220600340) (lf 14564352151) (lf 14564352151)) (node (lf 1859795) (lf 7305631311597431685142) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929301) (lf 105557411659787) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 1103496269055787046) (lf 69825498701903) (lf 69825498701903)) (node (lf 2105593) (lf 7674593216869081333786) (lf 2105593) (lf 2105593))) (node (node (lf 53330676293657) (lf 1026943869403299936) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 139650191573046) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 8191020978444014092300) (lf 6778806307) (lf 6778806307)) (node (lf 3227943) (lf 8191291205416773091360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106507) (lf 3440993) (lf 7969849220534656024624) (lf 106507)) (node (lf 1400875) (lf 1008900880973791272) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 128658162139236) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 7305649324896429572116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 83565568262155) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 1008900880973856812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568621060246) (lf 1103478675795738646) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17114783975) (lf 7453232285785140805654) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 125351037042740) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 1103503966308384816) (lf 140202833862815) (lf 140202833862815)) (node (lf 3449251) (lf 8781442897289941483546) (lf 3449251) (lf 3449251))) (node (node (lf 106113677861009) (lf 981868287690604568) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 9150639002936354357302) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 6272613637970259607564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178801) (lf 855785095276511268) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8781650068370359042084) (lf 1335429)) (node (lf 1351717) (lf 8043600154838469885976) (lf 1351717) (lf 1351717)) (node (lf 15302434948) (lf 8486511185782886891584) (lf 15302434948) (lf 15302434948)) (node (lf 15504007367) (lf 882806691430170636) (lf 15504007367) (lf 15504007367))) (node (node (lf 253963) (lf 3506539) (lf 999906881764573252) (lf 253963)) (node (lf 59926672416805) (lf 12885426216) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 9372063002007264231514) (lf 15101206735) (lf 15101206735)) (node (lf 2105583) (lf 891813891221798932) (lf 2105583) (lf 2105583))) (node (node (lf 83572884127876) (lf 100059182333963) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466515) (lf 11543314476) (lf 1466515) (lf 1466515)) (node (lf 52233044189267) (lf 1103478676466827296) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007709) (lf 936849887629803542) (lf 1007709) (lf 1007709))) (node (node (lf 87971266199692) (lf 123154362794056) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953575599) (lf 1117015860944044084) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738332016672) (lf 1103496271203270726) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326223) (lf 8781388857392947822624) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3195211) (lf 7305793449980110340134) (lf 303109)) (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416071) (lf 1008926169741606984) (lf 5436416071) (lf 5436416071)) (node (lf 16644882660) (lf 5682272796012252938260) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433735) (lf 3408249) (lf 8191246185913173721150) (lf 1433735)) (node (lf 3288719399) (lf 16643981352) (lf 3288719399) (lf 3288719399)) (node (lf 5570600981) (lf 1103466580496564236) (lf 5570600981) (lf 5570600981)) (node (lf 1007667) (lf 8781587009179482718228) (lf 1007667) (lf 1007667))) (node (node (lf 1253401) (lf 136348770959400) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 1103490771363348516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204310388927) (lf 8781623039076013375510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 16643981323) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 8633941017687197483062) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 5903624713299868942348) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293467) (lf 999900283084193824) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3391835) (lf 999900283755282474) (lf 1368199)) (node (lf 127005875298467) (lf 8634103130781108699160) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173398212746) (lf 123159932829786) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 130857656139978) (lf 6272586620770541846548) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 3383707) (lf 8191327255104513048646) (lf 5436219409)) (node (lf 12819226791) (lf 1144039658134208552) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 1103475377126588436) (lf 16577667271) (lf 16577667271)) (node (lf 2040053) (lf 6125057705276382412822) (lf 2040053) (lf 2040053))) (node (node (lf 119307817394327) (lf 1138740) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 1008906378532012084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 1103478677137915946) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 2105537) (lf 6494019610548032061466) (lf 2105537) (lf 2105537))) (node (node (lf 10625756967207516225552) (lf 1117015860944044043) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1153027620231119024) (lf 9150566945342316298294) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459523) (lf 6493929530858903093260) (lf 7181459523) (lf 7181459523)) (node (lf 3457321) (lf 828753601907441700) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155211) (lf 3228003) (lf 8191237171017337569328) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1144008871808172072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966989007) (lf 139653412798566) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 7010510426915794632724) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 10200743947) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1116987273641361452) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1103490770423824406) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8781397859094644441110) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 105562176553024) (lf 10671579283) (lf 10671579283)) (node (lf 12752142506) (lf 14630469684) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 134703463465030) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 936849887898239002) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 774702702281457688) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 981890277923422272) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750594628) (lf 8191075021639542636556) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3375413) (lf 972878685588357156) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 8191210142822503530532) (lf 548869)) (node (lf 6644097059) (lf 8412490000317058220056) (lf 6644097059) (lf 6644097059)) (node (lf 4899512387) (lf 125357211287616) (lf 4899512387) (lf 4899512387)) (node (lf 15369789637) (lf 7674593209172499939340) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652990688889487364) (lf 3506533) (lf 8781623053369664536624) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 123151745187880) (lf 15772000427) (lf 15772000427)) (node (lf 14966972615) (lf 8486511200076538052698) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 6494019607249497178132) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 1035911486239457304) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 8412535047308448284716) (lf 12953460881) (lf 12953460881)) (node (lf 5973286937) (lf 1103469879971020826) (lf 5973286937) (lf 5973286937)) (node (lf 206716307161176) (lf 7969759134248457289750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1794203) (lf 1008911878707740736) (lf 1794203) (lf 1794203)) (node (lf 1564735) (lf 16643981364) (lf 1564735) (lf 1564735)) (node (lf 53332690051161) (lf 134706147819630) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326217) (lf 7674755346455666966554) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3227973) (lf 7969786164642314584102) (lf 1597575)) (node (lf 55528088969221) (lf 8265006119719660945432) (lf 55528088969221) (lf 55528088969221)) (node (lf 1468229558448218178) (lf 9150611986836148224064) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16577781959) (lf 7453340366678639755276) (lf 16577781959) (lf 16577781959))) (node (node (lf 647215) (lf 3285391) (lf 999907981276201030) (lf 647215)) (node (lf 97318390292645) (lf 1053947873035026472) (lf 97318390292645) (lf 97318390292645)) (node (lf 680003) (lf 9150621011627589025888) (lf 680003) (lf 680003)) (node (lf 2105553) (lf 7305793440084505690132) (lf 2105553) (lf 2105553))) (node (node (lf 1252030385236410391) (lf 327691) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 169328347742228) (lf 125355869110316) (lf 169328347742228) (lf 169328347742228)) (node (lf 104576584825608357357895706) (lf 1103496268653133856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007261) (lf 7305793441184017317910) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 136348502523976) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 1144039658134208564) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025179345) (lf 1103500669518282826) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 7969741125347505913888) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 7969885243834116915238) (lf 2483200005)) (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 1026943867054456904) (lf 5973352521) (lf 5973352521)) (node (lf 61030076604459) (lf 6493929535256949604372) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 7674737355146901635140) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1053962166686400552) (lf 7449468971) (lf 7449468971)) (node (lf 1531274456747098180) (lf 1103489670241091596) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 2023669) (lf 7453178242589612261398) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233367) (lf 94562832187403) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802102669479) (lf 8634103141776224976940) (lf 135802102669479) (lf 135802102669479)) (node (lf 794717) (lf 1103512761596231716) (lf 794717) (lf 794717)) (node (lf 1153061708849987774) (lf 828752501724708890) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12819095707) (lf 1026940568519524363) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1116992771199664182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005126304) (lf 828743704692031500) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4899282969) (lf 3162463) (lf 882806693846089776) (lf 4899282969)) (node (lf 1035927981531652230) (lf 9372062965723380514840) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 139652607492186) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 8191048004439824875540) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 26941189365801) (lf 1144042956669141032) (lf 26941189365801) (lf 26941189365801)) (node (lf 14161600663) (lf 1103492969312894996) (lf 14161600663) (lf 14161600663)) (node (lf 8121147447) (lf 7674584207470803320854) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428072601) (lf 128652189450292) (lf 119309428072601) (lf 119309428072601)) (node (lf 136902151184537) (lf 12885426228) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195727) (lf 1103500667370799146) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 8781415875692177211418) (lf 3227907) (lf 3227907))) (node (node (lf 15100813471) (lf 1117021358502264843) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 9371954895824997842998) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 8191102056431446442020) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 7969885242734605287460) (lf 286739)) (node (lf 15235063971) (lf 83567715975192) (lf 15235063971) (lf 15235063971)) (node (lf 6778560517) (lf 139650862661696) (lf 6778560517) (lf 6778560517)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3424615) (lf 972881985465417790) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 139646432870440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8486529214475047567450) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 828759098391920660) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 1143997877296545816) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 105564659515436) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 134702523695130) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018041) (lf 7453277321781414592534) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403094669) (lf 1053947873035026443) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 1035947767908483124) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 1103512763341062206) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 8191327230915257237530) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3227975) (lf 909828290939273254) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1008889885857742872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 14630469704) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7674737324360576057356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3359091) (lf 999913478834339920) (lf 1302673)) (node (lf 96768634470564) (lf 128649974579240) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 140753461969072) (lf 7674737328758622568468) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 100615985504407) (lf 125351036780555) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437260579116744491030) (lf 139649520484396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350171) (lf 1103473179177041956) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826438225983) (lf 8191246163922941165590) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 14630871130) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 1144042956669141044) (lf 12819292319) (lf 12819292319)) (node (lf 123710025113761) (lf 1103503968455868496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 7231916398394055458848) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 8781623047872106397734) (lf 11074117765)) (node (lf 56628540137507) (lf 8634058094784834912280) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328513094792527882) (lf 1144037459110920264) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261412394) (lf 7453160227091591118868) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473613) (lf 3391869) (lf 7674755369545411149892) (lf 3288473613)) (node (lf 11879702699) (lf 1035951066443415592) (lf 11879702699) (lf 11879702699)) (node (lf 1531274456746983444) (lf 1103500665357533196) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1008900880973791243) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 9150638997438796218412) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 101166210834470) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 828753601236353050) (lf 2105599) (lf 2105599))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 126456051843126) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 7969885240535582031904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989886728962052) (lf 3342687) (lf 972878686393663536) (lf 1188989886728962052)) (node (lf 3288670247) (lf 94562832187432) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 136354475212896) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 7969714097152671875092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 1105931) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 94562832252972) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577519767) (lf 1103472078725873686) (lf 16577519767) (lf 16577519767)) (node (lf 17114800375) (lf 828753600967917590) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878684850667668) (lf 100064618414134) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136351858475160) (lf 589876) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114603743) (lf 1103490772168654896) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 7674638252865355120666) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 83566373699608) (lf 12953329809) (lf 12953329809)) (node (lf 5570650179) (lf 9371972910223507357750) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 7305703376888051138596) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 8781587017975575740452) (lf 1106053)) (node (lf 12013887651) (lf 1116976278525083672) (lf 12013887651) (lf 12013887651)) (node (lf 125357547602052) (lf 8634058116775067467840) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400242012121219110) (lf 828759097855049740) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 3391851) (lf 909834889216999492) (lf 253969)) (node (lf 24741897609229) (lf 1026920777309929512) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 9150621008329054142554) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140203773485263) (lf 8781442893991406600212) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836929063844724740) (lf 3489988619) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 8486367059599694495788) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930329) (lf 1103472079396962336) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007723) (lf 8781442895090918227990) (lf 1007723) (lf 1007723))) (node (node (lf 14832378005) (lf 1138760) (lf 14832378005) (lf 14832378005)) (node (lf 96114251527134608588390430) (lf 1026943867054456884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517712) (lf 1103500669115629636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3408201) (lf 1071957877524906022) (lf 1089541)) (node (lf 125905692565637) (lf 1116976278525247512) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 15704342600) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999717) (lf 8781559983183671934988) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433739) (lf 3539315) (lf 7305793463174249873470) (lf 1433739)) (node (lf 96768634421388) (lf 15033172008) (lf 96768634421388) (lf 96768634421388)) (node (lf 5973368853) (lf 9372063010803357253738) (lf 5973368853) (lf 5973368853)) (node (lf 974899) (lf 7969903248337021779988) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 128652189450280) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 8634058105779951190060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410684874907) (lf 101166076616740) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544365527102) (lf 8191291199919214952470) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112407) (lf 15435874315) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 8265006136212335362102) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890896033) (lf 1103512765488545886) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 909828291207708714) (lf 13221798021)) (node (lf 10847144912193109426215) (lf 8634085116382599184408) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314768067) (lf 1117021358502264904) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 8781325800401094754324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 663569) (lf 3506557) (lf 8781623064364780814404) (lf 663569)) (node (lf 11745452199) (lf 1035953265466703912) (lf 11745452199) (lf 11745452199)) (node (lf 14967054535) (lf 1103469879568367636) (lf 14967054535) (lf 14967054535)) (node (lf 1859763) (lf 7969714098252183502870) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 105562444922932) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 100060390408244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 1103500667102363686) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018081) (lf 7969741122048971030554) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293649) (lf 1026943867054456843) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197695649) (lf 8265123229802647207990) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 8781587015776552484896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 221195) (lf 3490145) (lf 7305793455477668479024) (lf 221195)) (node (lf 10994466657705893576714) (lf 1035922479140667432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 136354743648356) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182190) (lf 7674584206371291693076) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3422740499) (lf 83571943833624) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 1026915279751774252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108004269683425430) (lf 134702523662358) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2089207) (lf 7674593214670058078230) (lf 2089207) (lf 2089207))) (node (node (lf 1270031589404983306) (lf 1008906381149601846) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819259547) (lf 126450682888244) (lf 12819259547) (lf 12819259547)) (node (lf 14967070927) (lf 1103512762401538096) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 882806692369694746) (lf 3514795) (lf 3514795))) (node (node (lf 123705863905425) (lf 1026904284635398168) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 9371999931821271629878) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 828750301761896460) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 882806693040783396) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 828755801064947750) (lf 1597573)) (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 8634085138372831739968) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 891813890684928012) (lf 15504007335) (lf 15504007335))) (node (node (lf 385035) (lf 3162479) (lf 1071964475802632260) (lf 385035)) (node (lf 11068262641749675245580) (lf 981890277923356712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 8486529217773582450784) (lf 15101206673) (lf 15101206673)) (node (lf 1958097) (lf 936849887495585812) (lf 1958097) (lf 1958097))) (node (node (lf 1237015) (lf 105562176487464) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 1008900880974020652) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905995) (lf 134702523744288) (lf 52232909905995) (lf 52232909905995)) (node (lf 893021) (lf 972878684648833046) (lf 893021) (lf 893021))) (node (node (lf 120957017735316) (lf 123151745351691) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953575583) (lf 1144037459110920244) (lf 12953575583) (lf 12953575583)) (node (lf 12986944727638820388896) (lf 1103500669249847366) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3244363) (lf 7674728331454972461094) (lf 565253)) (node (lf 125355399856260) (lf 125354526933016) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286983) (lf 1026940568519524424) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 5903633724897170210836) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 3424633) (lf 7969930293024530235454) (lf 1695879)) (node (lf 4228259887) (lf 17046683688) (lf 4228259887) (lf 4228259887)) (node (lf 6241853509) (lf 1103469879031496716) (lf 6241853509) (lf 6241853509)) (node (lf 811091) (lf 8191327227616722354196) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 139646432772107) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 8634085127377715462188) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 1103492970386636836) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204310257855) (lf 6051252716781923729434) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829783) (lf 16644137080) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 12214403126) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 6051198665889813790732) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326235) (lf 1071957877122252832) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3440987) (lf 7969849217236121141290) (lf 1630343)) (node (lf 127005875364007) (lf 9150611964845915668504) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 125358956118106) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 130857656139946) (lf 6493947549655459119124) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715085) (lf 3408255) (lf 8781623065464292442182) (lf 10805715085)) (node (lf 16040452263) (lf 1053968763756265512) (lf 16040452263) (lf 16040452263)) (node (lf 14564253847) (lf 134702523645972) (lf 14564253847) (lf 14564253847)) (node (lf 2007269) (lf 6272631657866327261206) (lf 2007269) (lf 2007269))) (node (node (lf 119309428007063) (lf 119856096297012) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 1026920777309929524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932669026334) (lf 134702523826218) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 17248821441) (lf 7231889373497756303386) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919787536) (lf 1053967664244621323) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620231119008) (lf 9371927874227233570870) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181459491) (lf 7010438364923710062604) (lf 7181459491) (lf 7181459491)) (node (lf 3522857) (lf 7231871364596804927524) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1269899) (lf 3375461) (lf 7674737344151785357360) (lf 1269899)) (node (lf 11745468587) (lf 100059182432296) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 136355146301546) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 7305658332095684329492) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403094675) (lf 981868290710913048) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1144008871808237612) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 1103496267982045206) (lf 6510288969) (lf 6510288969)) (node (lf 2023607) (lf 6494019608349008805910) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 12885426187) (lf 1302683) (lf 1302683)) (node (lf 12752142490) (lf 15033172020) (lf 12752142490) (lf 12752142490)) (node (lf 17114587343) (lf 134703731900490) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 972878684917268506) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 774702703623634968) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1008911876090298432) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847750594596) (lf 6272631652368769122316) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3391797) (lf 999900283352629284) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p41210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e196919ea4ef03d419691cca4cb499423052758072022a3cdc0a90f3649ce43688a90cf949c68f887e4a4df11941f5926d887a1092935c08f056d498e93180a8a4d323244228496a4cf10f42145265804e031a931c79724c347c4036479d8f3a02a292fc145024949762c7910aa4b747c442452598ee210a292bc7930151495631a823aa4a70a4417a4241848209521b6c71106d922c646888b10d894946136803d00d1493e8f887f8a49b0514069826f057a467a925c3bf05f149262c7849aa3b31cbc33e519fa3b221b43ec8253001e00148cf51d98f0a1eb48ec51d1a3a2095a923c145024d49163978396902f229c40b52438f521ee28d7c015015246bc3b247e790da1f9a413c8b9104d490611d823f247f082c159523d81fa47ea41ac81b106947268e480a8a477013c1559239841608e23cac795015146c605491b102ed442e054849b22161e4a91bc0e1061148d68f981d8a4670c0c15951bf841246fa918c16106e548be065808700d648b68f8878ca45703d4091518d80ba463213bc07904ed1f763ee88c2a4530bb41e452278f521f12912c05304120c0c11c5223909a206c3c852218fce21b43c7521f81c20ab4184521d917e20823b7c76f1099486e02781a2a43321b43b6521785a2098290ac70524271c8445e88d1119d1f7645687dd04e54846401920f915a1f728c8c0a9232201aa906c1eb07bd482e25285090a8a45e23bbc77710ad4636168918ca4131b8c382520791be2176468885ca40b153c27a48bf918222fa901c79b015121464688850a40304fc19147738ee61c8246dc8dd11b645ca8ffc47f018d47f62458582a3f7016c0e5834102751f8646487e0a3d71b9c8f551f9877a0be28fbc0d5239947d6101861304b11f5645c87d4a3e71f148f8c8b90f0147a613791e8a3df05140ec51ed81ce16ec0fd51eb8642475e8b887048f17475c3c547e38fc6475e8eb82f4a3d300ec034519391961e2a87dd19305e91dee362872121f622ba39ac77b0e69479e03c820323b609e43e991e591961f8a8e8d1d10fa947263c988c90f111f46067829b05e91dc641a876f81521dc43ce47638fa21f643b1876f0efa20cc8e451e38f2e02a23b4c0a90f261e5c3b187690efa20bc8e4d1c900d947861f380a9084a1e5c8efc8b9105d47763ec886d1065476e1018254a3b301a40018122a3af232c3fb51d5810611e406351d3a3a602a28e7d1cf01511ea645c87a8a3a71ea48e8c8b90f2d473e3cc91230245473605487970ed21ea409451cb81521e6c17b87fb8ede1fea8e4c0070849471e46487a4a38b00f40698145238701a48e0c0a9232346443be51bf85ba017419f82608f77229c3dd519ba3361f428dec1b1024546ee16e835aa37323243e847b791961eda8dbc8c9105546d6054879723671da44178422a3631edc8d7c8cb0f2946b63b191ab8f82076a8d4c0af0611469e07a91a581521e5c8d1c7690f5204928d0c0fd02751eae3d588a70fad467e0918069233b1e948cdc8c90ef91e7e465879ea3331dbc3ec519791be225e468889684831f64054876f0f3508ee11d801d048146561018252a32702a43fa919191921e4a8c7c05d05ba46361048260a317017416e820904c54626371916f0e65461e2a98596a30b007c8c1c0330471460637487330ef7236c3bd88cd919a1c828bfc41f09ed43b637190eca2fb1d3c344874490231bfc1b08133062e0d623bcc779102145ee10982150db545e6264870790ae1c1c3bbc777118945be46d877b22dd45de099835aa2eb1b9438151738dc645728b8c8bd0fff23443ff4775917e1dd441083c0a2df22ec381515f85ca0f022cdc7210b36457c467516d8de61b743ac83630e2545ae88c8034a2d3082c027823ca2cf1bac39a516583aa0f0a8b1c3c30666458640e880991ba20228afc8d110e5457638a8734900320041e187751041456e46d88dd0ff94566191911b8e42446c400515784960cc2459c8b30d89214e4608852a2ab1bbc3a25153909e216e46e885aa2a3216c46e88baa29f0394184514d83e6172a8a5c775101a0cca8a4c37f07020c6c1475147918220028a2c3e122870c1c17f80c6a28300bc01885f4a27f086416d828ea27b0b5c147513b8b2e44e645f88c110e944de3758389066144d600d8031082944ce106820b070544c61bf83830102082c16c828ea25f0e841bf512d89d6138c08644f987f213e2895c08309020fe42305129857e0bdc1ca87f510272324409512780be1bec21951259062448e45387aa8c4f10cc30e86270db5448605c80bf0069447e302911d8e42220c88dc8c111a54466106820f0db5445e388911582ce1462889c48b018d444636786d509e9443e0b1851890cf2324433510d8dba1bbc389510b9192211227cc08309021162279c4f90da213ca2dfc5bf0b6e1ca22d6c5ad0b461ca2880c08307e64402884c47b220f017c1f88432a20b070c2d7910388fa160a880c47908b143fe39083c1119e234440f477391a61dd440088cf0ee622f4862416d89ca13440b650fd8e42216c87dc8dd119943e638285ff21ef22f4440c8d1110143d615087210fe222b446a50f38e32156429584710e6143c631890e6a1df150c29250ed8e0a1ccc45d90eb91ba236a874c6e70e0d431638386b7064142f686290bd0c2640ea873c21105ae09a2872c24b04e5) (q (ReplayFast.packedGroup 6 0x9523d5c32d24561eac129536f90d615829b6c3d90e514dae0cc86aca6d311ec21953678d1e1d0a9b2c2d301ca0f441845363a26608fa9b0c1ff24a2466c129535f8442045a9aec75d07bd4d6e2348878a6b3016c0e580c6a6af16bc0fd53558dee1d442b78746a6a700e4221935180d64d3e9168088a69b111c035934b8f0e213424d5349839a04ea9a3c6a90e513cc63558f308d471a8c3945345a2c20f029a1c16b0a2a0daa9a0c6970e854cfe3418660a67b4cb41dd52a780b64a9a99dc2c723c54ce606284a0a66f039499ac5bf09414cce28d817aa663059c2dd932f8e221462996c31507054cae1cf80c68d5b1ab4394532985a6073c94c5113839e444a993c3e708454c9634280c6a647464c3e1532186a60d3436d511385c2444a98fc7ab04ad4c7601c80cb25954c6e0e9819ca6330c843ff881f07814c5e2ca81daa62b0494989d1230ed54c4623d84a0a61f18ec11d52d3a5a61df2986c32906d54c2e1f88414a61300cc20b530190f21e743be883526014c1e17681d8a60b1e0c3e381daa607111c0385301a50201b297fc58d03b6489e9138124a5fb44cc11c51ab90f246aa97dc1252487490c0bd52f990da19ea97bc02504714bd60cc92f38d4e1ca2978c1990e514bbe0cc83d387a61ca2976c5bd0e514bae06a844725354b3606a82bb05264b32974c76d0ff94b9e1f38424a5cb0f341b452e38dee1d0a970c1cb25bf03f409d52dd836203d409252db90461c8296cc041010d4b5e3a082e107754b560d881248e1f0f3c38752d3a38e2342968c0e301254b3e1f88418a59b080401e827924e201a2965c087244209e23f1c2bb04021f8c13c52c98e424b1e41183c287ef0fdc1fa86daa56306d443c52ab80d246748de470f8e1e0daa94dc46b092d1cee170873b077544363a6910ca52f1d4437b856f0e854a4e034877d238e049293dc8090ff949de0cb8728a4eb233c43b8596a4db039c25047d38fa6497e8c98086a4af1f5c8918128a49b1c3c394524b828a46f2924c6ff06bd0d7637f835686ab0d54369835ca45f477421251d988ee4762045c07501151cd638a87348c4f017c31351e781ba4a5a8e2c46d252546260d591c4a2cf035c93d50ef88d24922876c2bf24952376164927691b301d491748d78e2a43b246ac1ab2561234e02f929a91a306ac92f48cb83564932464c46724d9230603a927491730b0c8f348b780a608e2459c715231122b638a91668ca71c5c329464f8e2e193a328c7170ca1193638b864c8c971c5c325452b8e3214aa293c7190a4d148e38c852282ef01dc0bb427980f209e20bdc07702f5021e03a8086889f01ec227444d80f61132044c075011109f603c827c88a301ec22847318e2a1cc2294c7190a51149638c852491571c6487747338e2a1cca39bc7150e6d09ee03c827a82f301dc0bc48a982b64aaa453c8c11165223e460888e901b230440648839182220a44fc8d1116d1fb646887ec8bc322e42f0476791721d9a3d0c8b90f4121e646492568ec323243b0483b9192227a412c8c91075208e4128822900f209440347f3904a1fca3efc8250fbd1ece41287b290ef21e443b486390f2218a42bc87910ad226e456889a912322b44484839915a20e2442c8ad11091db646e876c912b237444a488b91ba222a40dc81b115521be40d886e909b206c4264829903620a2436c86d11511f3e43687ce90d7229c43547c7914e1f1a3b2c8cb0ec91f3646587cc8e43236439048cf91ae1c8245bc8cf0e4122d646a8720915f234c39046c5916e1b1243ec8b50d891db645786c48bc321f42f040158eda00523b5c76b00291d9e3b380148ecb1d9400a47618ec2005291ac0d324694b160d480d5029609bc01d9234a37b03d48de52c383524a7290bc05d242d44fe040913ea27b020489e445981061162049c07d012543c602e90f084c30174130445b8106116a22fc08308bd09a602e826884cb0174132426380ba098a133c05d04cd0a3e040828e8867017c219413b80b604ea306c6df0c191c4e36e8712a47b055c91e50e780ba439a960c05b037e056c09d5235a46a01a28d0c1bf00b605548d0529d80ee4a7295fc5f100691e063c088b90ff20be295ec8030fe322b43f851e981aa47a295dc69d0e514ae615f80d9077e0bca94ac0d9252948ae0d9832d24554ade2c192b5895a14fa959c6830e9e1d2240cc86d1031210e40d88428f6b23243da521980ea033c14d8043010d1f6600a92190fb14ac6077813f02454abe03f81c925314ab611290f8a55701740df834502754aa602e862504c54a9e0df80c6a54b082411f479982560432054c0a90f32229c435855ca5470b6c34d52a188fa1aba94fc79901514a760788176a53703a423d80c6a53303a48e4c47d018d022e8e4808a8f47229c3d15297887a125a94ac3bf03b120be07181a48f2f02a43cb88b9105e499a934d1b70ef91e4e05492690f254a4e03d877124dd4a463db882ca3a34744054519585864652947c15103b54a360749288a51720b441ec8cb10794a2604082cf018d1176041845ca50f02a43c988c90efa01b40028240a4b30c1406351ad8c2649623d2d1ad0f494a1605487930f2e232445c877d105e4a0e0359281800e108a230c08308c120ae41588c924ff211424d527d80ba0b44063527b8886125293cd1f303bd49de0d9807724ed) (ReplayFast.packedGroup 6 0xd207dc0690efe01e41018cd500d21df48dc91db0c1e1bb43088333101622c407d876507ca10ca0bcc3291bc605e21f7c03b04de47a4101877d0fc246e48ed86ed06661de413e80790c7e1c5c2eb912b1cca191c76686c501e20fbc3b04e659e6612dc362417982b61b640b386d309ea07041e692d701aa05e26ecc1c1079a4b5c36b83751cc905e618d831d06ee0dd436986d902ce056c27b805f09ea121c0b0813d0dae070473280b705720b741d98dd91d7200dc7458f091d863bb40788eb523d2160c3be851b0f6a05e275acf070b0a16bc782844708d64d2c75e4e8b8db21b4c27a84f71d7204f475a8e8a9d73017c243803507f23a4a745c6d30db213dc27a84870dae00dc0278eb90fca47c476f8e8b0b5e3af276fc65f1d0d3af68f4806b1dee111c77c4eb984fa50ac1018edc9d6b1b4c36c84f709ea121c31f8e871d2707b47454e8d8eca1dfa745c199256d3a1e24383f908b537666f28ddb1bb247a4101877d0fc209f431f86471bc244ac29681a29ccb07049d380c71bca381e6ed80830cca37846f8c6471375378e36c81670da6056c27a854f09ee058409e83cd03820ca405580b10192039c06f80e507761cac2bc874106ea0ddc18e831b1d0e37c47328db91bb6378c6f282bb1c0e11ac3be883b0cf618fc323912b1bc1399620f805f1c2a01047328f051e6a0aec14a88d9010e11143c48f290fc20fc4749803500ae3b9a732c04100be3954783844726a62364780829b07e23dd476f4e55852a01047b78e51a4be1dfa70ace551c8a394422382bb052a00e4035877d0fc209dc10182611c8537c61948df11eaa01d470a8e8b1cc63af415d8295036203d409291a50f4e11c48f290531d69385603a8e651cba3a340d880f505823852732c07505760a5475c8e65088e00e4035877d0f0e1f844268f6704c2396a75cc1b101ea04948d287a708d611948f28eb920a709ec31f912a9eab370c6eb8dbb1ba201e415d81b101ea385623591a49be30ca40778f551be238547078de9058211ac03b81b1234937c60778df10362049489187831c0f00ec8f48f6f04c2381a6f8c2bb1be237cc01d8f6f08d61df441d867b1eb718fc323912b1bdd3d561948f5b23223e347b18f5505820a5410191e924e209da7aac2611ea93d6e02080ef1ede1df43c287870fc2471c3fd884d024a028c0d890531ece09847ad4f67a5d63d9c14a820304ed3d6e9758f5aa0a73d9414a8e9305ea3d2c13791bf1ead3dbe8f4806b00d2111c221827104c23f948208e9780ae182c11f4e879d0e3a5c8438f1320a6420c7b8846b058e03bc03c81b123613a5e01d8f6f088e01ac3be87b51d2e3d7477f80f1036205da7b7cf111ede46460778f0d8362468c3dc81769d2f017c3f08e971e2e0b1c6ee8e931e223c3477083f11eeb015c01a4e979076471c3f080ef024a028c05281b11eea3a5c13e867f0406183c1348f4c9d2f18fc323912b1ed93a4e100829704ed3a1e74a8e471d26371474b8e871cbe111c03a803908d60b1c0d891909e1b37749a98f0ca8570aec100829304f11e2e14d878b010d503e240940e9cab394c72a84d71c99474e0d591d3024d21d62a388750b2d50a61c3827506f9509e3598730a84b0ddc99e542381c2024aa10d147104149de93b83dea83f0e6ca0ec31506f95066a0c83e2a83743ac3985419a652172aa0bc5cf0bfd5056445887ea8271d64394541185b20eeaa07c3f9086550364418898883b0c9436086028827104c00f841ca8171b743aa8728a81301441f98414a80f0c344038320a80b215c467540383a61712a00c7570dba1ca29ffc5530a8616629dcc66727714ff60c381a2a7f704cc9fcc6ff09f54fde37f8358a7eb0c341c483328ca322d444d8650a7e7153c8b953f190be22fc38253ef8dfe04cc1ac53ed850e0e0a9f5c75b0e514fa62f2865ca7cf07cc1ef53e5870e0dfa9f1c5530a4d4f8603b807b275a129442f885309914f7e25693cf8a964f3a9eec6e30e054f6e3ae872890eb21cc43a8851117e132435a8702a7b307542cf53d78bd2179c01a53d5830e12b429d525985fa49629e9c6df0e514f463658728a75b15149d653cf830e14ea9e6c6910d1e031c0f8849f0b8d4f2e34880c6a79348741e141f183e2079c06353c7870e0f0a9e2c2870cbd4f0e0b2819ea7831c843588702a77f0a1c1be53bd8d061d129ddc20b051d4ee603d807927614ede90987028e7f1cfc1bf53b590be22fc38153b388fa127c06353b18ba219429d7c75f0e514eb62528528a75720cc8ef919923c6002c12a53a980f611c443c53a780fa037c063532383b24c8c04353a580a608fa9d1c13d02ce01ac2238ec8a743464c416539f884a49a6934806ca393070c07391c8a73b0104066808711aa471c3c4539b8dbe08fa9ccc5eb0cb94e5e067804501154e562a681a4a72700fc21c8425272349a4035538fa0f642042229076a0f710e421f907aa6bf011c9af45c9895a14e22e1c5c90e4a170a9c6c3bf271706b491a5389836e0cb409153878586080c8f4877d0fc209f29c2c60b08354e0e25685490aca14e29c0c13b09b605ca965c2c304064b2a9bfc0d1008a021a3f1c2930fc54df60cb92eca6f706fc1e881faa6f300e404452bf8be64afa9bbc5f50db54dd62b785c087f70ff41fd86daa6e720d4211537180f20b148d8522ba336))) (q (ReplayFast.packedGroup 6 0x50b62ff9405910a200a9d1c30d06454b3603e807f25994e1e3738704a69721b49014931a69608841158930a69724641118964a66f17442ff52cd8a9a07cc0d052cb8a0649c625284c8a4d3132492fc3232467201c42c522180fa00a400c807f023a06728d8c1eb06dd464603e8081056946063a987468c37186c36d514b8a2a44163aa8f54a1074e6c15a505386ce3d527c6c2b51f0f0064015823e9ee301f404092329edf020c040933e9ecf1b9c7b34f6ba29623827b2cf6506653d9e19987031ecb1de44634f638ade17127afc5530a493d76041807f25693d6e01c806b245a23027abc07d00fe15340f681a09eab1bc43894f51914e23827a6c30307c53d16a0284c69e671a0c3574f318de214543ac87129e2f0b5c10882629e2346740914f0f85a23c02786c05101253c2638a86691e0f19bc8c04219842e086436d4f058db608641c14f0380f20aec9014f018412098a3b0c1ff0ec13bfe07283d506113bde23883eb0c2610aa77ac61308513bb603d846f10f13b9e0a481269dbf162c2b04ecd81c20aa40494ec98c7e0a3a762c6e90e653b0e0728ebd8382031a75cc0e51d6b070c0634e93a136110c8564e8b859e19741474e878786207c41087ff117e431246dc8db117539962e890f89cbb43dc3824de380b6378a72cc5d10c05395e6f980c700fe0e0a6f8cdf106e1395690990e89be31bc40e08df09c9f0fac236843f1c974e442114e159ba605246dc4df183f614443ab8deb86d21c4a6f1c05f09e5335624487429397039c06f8dd0866f119c21e926908510cbe19786b7066d26be15e82c11d0901be1e6832900de0da24c8c5210899252e029811c90cb1e2404342998406021c910827681f711c432382c701a202243c487e1104a113c009827c80df1b5c36986d902ce056c27b832903820f3427a92d7090e017c6f18df302c20ddc037808519aa377409e8039019626bc432829901f6252c4e58465132201ac2238f3d1e260b1c32382d301120eec3c4872b107619ea4e5c0391e1e3ccc16984471cb126463bf919301964de24a5c0cb00723c1c223935081f7032c01c86d30db20ca427a92d701f63c1c784844708d601ac1f7d25b092d03ee24780cb06521b6436984f525ae13dc243830b070e03ec16e821307dd03ee14a82bb019600e44a58e571c8609bc07d494b819600e47288ebc87df123c36c86d309ea13dc20f854f1caa385214cc3291bc601bc4d781c1079a1b640b386d302b613d427b848700be37cc0b08377010a33541f783bb018e15bc14c82e50566264414a894a9323121c2508f04853307046f186d902ce1b4c0ad84f509ee26bc02f84871be60a6477f86ab1e090a660e08de3079a1b640b386d302b613d419484f706ee01bc0b0808519aa26bc1f781a30a820c6c02f8487018e4b5c6f986d71bba199418581d3070e0a64197880d104226444e586471e1e485c77a49cb9e2e485c77e4991878e264214cc3cd070e0a6436986d909ee13d424389cb1e623c3a4e5c6cd0c8e3c5c99b8f388533032c01c92cb1396264414c871921fd0fbe36b832903820f3496b848700be37cc6ee815b02c2059c185838705720b7416983ef1e220ecc88243ef827a37c46f58e4f1e060fbc77a4df19e12395c1f78efc9bd711c40658039090e04f40f685830e5637ac3c6878923e220ec034826f1c0e3bb26f5c0cb0072121c04382951bd63c12432c6d30db2059c0ad84f709ea05841bb808519aa37c40ad81c1079a1b640b386d309ea0ddc76492d71d9a0214065803927461e1c432884d05a64bac76249af80de032c01c808502ce378c1bb813d1bce392c43282dd05a64d3c034806b088e3dc41378f5690cb0f340b086d902ce1b4c0ad84f503820ddc66a84f700be121c2a781d3070e031c0d18541130226bc25285250786208c4324e5986120a4446c4e4b865204f40b381610db21b4c0ad84f509ee378c0378de706ee021466a8df183820f3496b848700be37cc36b8ddd0cca07b42c183b3018e12847c38f631be23e32722c877119d37ae2d784a082f3035c23291a480df01bc6f581789c0f191c33d4df381020b640634deb827a379e07a8f0c9bbb197c895406f82f20ca41e686d902ce1b4c0ad84f51bc613dc0b0831b00de1c3e16e826080df0dd419481c106ee4b5c02f8487027a01bc66a8ddd05a61c3a66ac54b034501be18d831d06ea07041bb805f090e04f403e93a705a60ecc66a8eb9006e01440378487027a3a4c743863f1bd6379c72d4deb84de37cc9c38deb1ebd37ce72e92cd1cb137ae9c38dea80df017c24393a705723d747a68e5f1ee23dac7a28079040603bc222826d00de1df43f0876104fa0fa431f8e871ed937ae2618f649bcf3d5c2618f509bbb37a46f58dbb1be6379c7ad93868e1f0ca40e092d70dae031c1ba8377010619943878dd981de03d46dd470f81063c346f48df31be237ba0bcc32903820f3436c81670da6056c27a92d71bc613dc02f84870dae05e43878de51bba0b4c06383751c0d335602786cd0db21b4c88c807d03820c7475c470f86520664366870f0e5105e619486d902ce1b4c0ad84f51bc613dc02f848702c204f46ec80b705720b7416c81791c8636e4722826f01aa0ca40e083cd25ae395c02f84870da61b3418586d9070e062c71e80fb006e00f401f8e411c9644641f886c5863a) (q (ReplayFast.packedGroup 6 0x3bbc0a0811d1cf524b63be91b70845246e9d0808891f323e449688fb0c76268448d899900ba005c01294d3047e3ba4a728fe507aa09c48134ee984da09bc77483d51fe5268647c89229267044c267491b925a23e44cc891b11f602ec05681fb002e0094a72826d293e3ba248dc0bb015a07ec02d8023002e23cca668ed7028224ca47cc92d1332167482994d7134245b402f805d00b610f49748f2d208e0f3447c90bb00ce0cb448d49a1817602b402f805d002e00940fd843d204a411c4d088f2a5d3017c02e843d204a23e4823505380be10f486e502580be016c21e8f2d028a3f3a499c11d1cdd24b64cc859d1bc6535c1b289330c7624b4491805f004e005c2058419087a4322811d2510efa094443c493380be017400b8025126610f482389a18c7609b411f900e926718ec02e8017004a08fc4998fe512b208944d04999a95626643ac905329c126664cc94e10de602f405d805d00b60d94389835506b61d341ba94249fbf0c3498c4999933216742238932933b092c31c89a29333167402f805d004e005c2238999205a0da44ce85951f46058473f84c3207a18ec20c499988ce035c223805f00b625bca6e86f109ee12b4251863b12b201740138017004a08fc4d08419133208947ef8fe187ce4e4a4b1c05f00ba21ee7f0827120451676a6094b5297e16741b2896310f53f8e02f805b09ed275602e8fe304e240924b1c6f100be016c27b86f1123e52ac4b1863b0c724ba44bb89d513b14ba6378891f295618e44b1863b09fe25bc4d189d58af2128c00b8025047e017401380170832266427f896113aa08942058fde93331bb44ac89a113320c3411285cf0e324ba419054ab925213fc4914963926618e427f94da926718e4a55487ba96a16741b2813d297e5304a6c887a922b5014190487b80ba005c012863b047e21ec8248fe50d561a7c01e8963204e413c13880d50582537c034487b802e009431d823f0c7221ec136901304de245243dc05f123624cc128887b0d3e1aaca6a9081002e009411f805f01aa5354807896324a2537e92782f4a9ab248c01380170872184c20c90d690f702ec02f805b1e6a43641968613217e4b5c871459da9821674a6f887a923f02fc05d805f00b653542c1487b91e6005c012887b04da09bc48a949f2025245600b80250d5618ec11f8ff290f718eca73459d8c765364a5a8369017602b40fd86f12982005c012823f29c65374774805d00b609b4494891f122a53342ce8ed710e621ec0a087ff10460c8c1e1830b29d30e1c1af4ee980b63ba40a28f98a9c7005c01194e5023a538aa72c05d00b63be40a28fa6a9b352d4a60805d00b6008c00b836729b2539477c863b29ce050408e8e82a9cf23dc479805d002e009411f8905044a3f92a72c023002e0474a6f94e380ba016c0a4814f1c855366a5a836729b25386a6e94df920213fc47d54dd8a0e140c4ce54db92ee092c4ec54d9a96a0d8c1b394c100b6008c00b94b11e6a047475d814111f318e447c54bfa982378a47cc8f3297e23e2a6bc0bf0176017c02d8f550e9a160c37894d5895a13daa69c0bb015a016c09e94d502920544a698ed0a9ab04f405d80ad00b63c7c0a28fbb29a707ec734c7591ea93926734814502963922734ce6902823b4292bd25704b1534601180170239533e0a08f1ca99b24a40ea891ea837506c43854cb871222b4a64c3c1298f208c47354c58a96061c0cf54c3933a23ec0ea897ca9831c44a5a54bf8496241aa5ec2a7061152ee1d083e0a973152c39454b7862a0d7aa5ac05f00ba009c00b80250c76106411f94b1214640c484c8ffb087209b449154b380ba40841388fdca96302fca57c0ad094152b6137826d1fd552ae4b7824b134552a612094a7802610aaa52c05f04da3fe2a51c26f20d1528600b8025047d527e31d823ea93b017402d83a706a914c62988458a937191c13e54998f0620c421e9282a92f001c0355495a33a049aa49c2bd04811d8e3b18254a2c706c40d99162a9230c541bf548f87ce10dc211548d83fe522e1658254a9131254930d2611091521e8908432a90b122421954838c563c029b3c74f26cd520606180b302ba07eaa3fc3f308b151f637c8744a8f70b0406791e2a8f345ec1304841889e19e44368840a8ef14840bd54758372480aa39c4af08021b6aa38c53509f151be1618258a8db06dc094546b836203d409f92faa8cf0954a3387daa8d309e43f49467903619e29a5d34b0cf151960ea93c90e11518e36d9461890a1954200845aa8bf22d444d864a92c7517c496822112c5517e11582231229517602e82630056031aa2dc6890dea1d0a301c6ff0db51076205841d09961afc3618603280a0c8a20ec85510b22214403841ca8b3102ca2bc5d10bf949a635a86b724d151562a685c6a3031be41d39180a8a71adc3825451838237ca8cbc64b232e1cc225ec6bf097a180aa27c6ff09e151362a185530a450a96335822305da0a92a25c389078542a684f84392151512681584392059511e80f902f0c8e40daa22c8af2887451c190522ba45601b2a20c6ed0bae1dea8bec6f522f950fe11186049c8b39142cc543d8a223d520fcc1f907c521f643e943b90ae131aa1cc07d0052006403f811d034550de3368732a86b0c8ca19c807118e1c0aa18c07d00320204015823f056950be03e80810565) (ReplayFast.packedGroup 6 0x3ab480a49298046005c09e811c89230cac2ce89db092239d427e892913b21b9438188bd0ffe214421c84fd09961b0c191896092530cac10384911cea009c00b89290c6a1062494c439087a017c02e892900ce24040b2902520561aac7c14e75865616744ed8505092210f473a88f700ba3aca73ac439087a017486890410d563a0483d4491865616744ed820700be017473a85050922411c864844321b21aac74090808923167402f851902ca26842484e758656081c774848f0b3a017c01293191cea39da98cc05f00ba4c6481688f7294a24a2774c32b0b3a276c10385051dd24c642484ee980ba0094a608eb3a96624a2758c6b706453aae45e87ff274539d6a608eab1ce939de02f805d208e111c8224e75a01e111c80642078656081c02f8e771d5e3ac402f8ee900ba39fc47b8eab1ce93ac6103805f1cee3abc2238eb101ae3ba4759805b1c9a017473f832b0b5639b40d5814511ee39d4756d30524a139de02f82071d6639dc02f85a319ca4bca73bc32b040e017c02e8e7f0d563a0474842078656081ca588e769d0309bc4944e77887210f47548e8111ee39da740c05d1d023aae1368928840f10e421f843d004e005c10384151d59081e0138017040e10547544207804e005c2d384151d55081610382050ed924e6381876d11750cae2c2832a90eb20c48ef912323c6002409244d18ba2199c2ff44938daa1b3c27b432b89260cac2ce931909a10cae1eb94a1087e21d449c423383fe0af401e80d3028a232c034832b0efa1dfc19191b90f9a08cc12a94ab8b9e17f24f2c2c9233d24e6a50843f0872124c1eb859d00ba0094a5a89e5295652fc49c94c18c164e92a5fd0d10d3e435aa5ac05d004a18d49d28939927252cea59826d04e241243559026a9673f94809826f0d563fcaa55c43f017e02b402e861309424122a50c4ff07ae167402f805d21b2411c355908104de24e402f90d91b3e1c2446288770b2e1504979549f8ffe0c9a249c3d70b3a124c27f805f1d5e1aac748805d1cfe09bc49c8709118a21dc2a3859689270f5c21f843929623aa402e8e810b3a23dc73b826d09254b5601380170dbe1064671508d9b7a06ac6dc44d187ae02fc05684d109423a7a268c4d1211a058c96a508d87ae02fc05684ff21194b562ce851889a3167402d84d1027a143428c92d4a7ab3c640a28fb4a5ab3c7c0a28fba89a30f5c2ce80bf015a016c26881711216142c846c4a1215940968518e1f88724262268c4fd07ae017402d8027002e124421c8e1f1b0242bc8188f1d1f72426426c84d101a606ac20c88f70c0e3fec36d92510efa471c468812701ea0cb47be83772119387e21c805d1c3e1aac71588f71f0b40ac7c1c26f20cd38aea5694b29c3f0f5c2ce849390ea24e2248c05f2962428a1ebc59d00be017402d8027002e124c21e83d71afa40b478d90a7088e268485284911d3a14648878419027a13642688fb70c0e182c0d586db1ff249443be91c711a2049c07a832d1ef20ddc845449187ae017c21e89a100b63c6c249810f028203bc715877d0efe471c8c98f831c3e12440b4818b25aa3de2248c43d00be0f5c02d8f1b028212427c1c03b011138ae02f805b1e36050402e902d120f49447fc88f78c1652822c9d1c702450f5e2218447087a16742c9813d120e0f5c98c902487af167405d80ad03f6065c1eb93d311ed242685b88dd1f05241e2c9813d088e10f42ce805f00b6241c0a085191e59241e21e8593088e04f42ce805f0a323ac2482c05f00b63b540a08e6c91ef017c01380170a3210648644593887a124c2c984911f66110c223805f00ba016c00b802521923ba4793903d02ce03bc7e388d10f4e448c8c9878324a247a4804907704720a4415688c11c5512462218447087a1244249859d00be242c38488bd118622ec4628881112243ac43b85470b3223dc48285191f0a432247bc909120e23dc3368689121e418e371873092131b942e786190c0209b447948f780be017437d86330b9a17ac2fe86671211164e2218447087a1244249859d021e418c4858709117a22ec46287ff10a243ac43b85930b3215042a188ff11ee0c8c18593d5030e0dfc2bc838722e6243a2c9c10f0b26133aa4ec74f0e51418e02f8027002e05940b090c91f9e10647c2c05b00be3cb40d5805d208e182c807826d24a21df48e388d1024e002407a832d23123e1485d82c306f2418a3b8c771085550fe1e681faa633059428c51ad8a8e1c243349212a34f0fac22650538362469a7d9c027002e10524ccc8bd11f31ffc190470b817602b409e81fb133916762ce88f90e221c2c02f8027002e414a476c711017602b401180170a2a07ec480811d13391c2e47c931911f21c2c388805d00b623b418a835a91db02ec4cc80ad027a07ec47c87110b3a017c02e805b11da530c4b78fb71f3e3b447de8467065a035c0908fb325ae3efc16591aca743151c2cc5393802600149cf53198a2a23ea4ccc9990e2223e2974c66b287d266647c85151332167402f8027002e23ec829c43d088618ec20c909493331d6447c86dd017e02ec02f805d00b61c443858999293a0d6c36c84fb2972160a774c05f087a110c753499d80b639224ccc59d133218ec47c8711004e005c20c8ee912de26744914ee980be268621e84432129266647c871100ba04f402d8023002e)))) (q (q (ReplayFast.packedGroup 6 0x1aac47b8e2a91df23dc7fd40259f6600922cec1ab092303bc09243d783720492012c29908720174815843d21321e143fd877d107646e405e805f004a1a7c35590a920ce11d430982c104de0bd48ed867905223b2482a4299817e02b402f8299092223c41eb89a111de428a1ebc49100be0a6447883d70b7a16d474843d78922081c02d805f1e36050407783d7214e06e4092849100be081c14c805b1e36050447893d32146035c02e902d22461e0c48343d78922017c14c805b1e3623c49e990a309fa0174816854f0b3a0f5c4ed890112120e1c196835512ed242602f906903a6422c1e88987120b0f1c90e87089203017c248829911e24f4c851854f07ae0174740902c91e3017c248829920961d84a5844919f6612422d6ce7525e9124614c805f0b5a101c88b805f053216b420384910b6a4bb23b0c5af1bc516b602f87610b5923be2dd84a08ec34cc449445ad817e02b499a4407880e111c22290c6880f432422190d88533081c02f805d05323e8c2038fb10b5a1d841568f9704da24923b0c0ad002e024a2d6c05f007637e406585ad0f1a02222d6c05f1bf2032c02e8fa3021e24148f892511f2e23dc3558fc708863f32203c2070532017c02d8ed501de043c482805d1f4647a43be877f2326035401d8fb31f8e101c04488391bf23eac91d8f9711de1d82254c4151e6d0a6602f805b0b5a0a6425481ab1e56110c71744a9840e052c02f805d00b612a48228f2b20fe23b60778e4c8953081c0a580d30076017c02e84431212076c3e291f100d2258c25491e911ee40f2254c05f11ee41da14cc0d3040e00ec02f810f017a017402d8299121223b46be902d1e3624040d584a90a9a4e54a5293af243d23b614c8909088e110c103814b01a6017c01380171de606ac47883cb03b61f143d488d5065210541b4836b2192145c47649098b0a2422478c2070532110c2d68f271de603bc0d5814b01a6017c01380170d421aa420a8491216e433439482c9065a11ac2a691cf121223c2793c05f00ba009c00b841520793bce02f805b1c5f009c00b84151e4d0a662d6820700ba017c82286a121b60b2c02d805f1e560174822814b01a600ec00b80251d5e4944806823905220ab41538e2f05324182757c0ef25a5393696991e8920316b4103814b021e017c02d90a302d2242448045ad9c9a06ac02d805f035e3cbc67e85ad2961393605f80ad1c9a12824b1d07b00be258c753c26d1fdd39361038e4d0f8a47c40a5805f00ba016c7538ef31d5303bc8d14ea78296034c9288e771cff15349f54e7780be005c012939b1a7939b600b92f69c9b1614103814b01a6076a484c58f07ad20e603c82030ec916e602080cd011116ce33493b688930ca40934207a632017c02e8ea9040e40b473b8e7e840f112401f8ea92632081c02f8839121216cc2dd85b91cda06bc7268e919afa1ca2726c0d30b0a017c02d8e771c9a1aac748826f095139b602f8e6d1cee3eda484c0bf295e20e622484431d524c6402f90a31cee3aba3e6c32d119512a60a287cc88933aa47d99319040e017c84a8ea71b22112441c84a926fa3f1a254c05f212a431c2348ea702ca016c7938145095120e602f90c708d2035c0b2805b1e4e20e479b858f028a240241cc05f00ba40f402d8f27017602b40fd83cd03122422224c05f1f663aa484a93191d4e05949978fb31d52017c02d8f27263216ec7e38145091e4254753816509fa1124388883912164b564618708895306e427e85850a22242c38488bd10a2132c25484a5024a157443787ae9d5310f421c8fb3263202fc056805f1d5253440b2851309424092754d2d51d5252c4a61c6a70b661ca2a60c823078152fe437855ca96b07fc12947778eee1c22a50c05f00b61b5436784faa7a716eca58538f887e111484a53618eee131a98cc20721bb153c6f1508181aa09bc15e907d90f246943be800300d1412e825843f087a42b2825d0a5088e428a494cd9f088a3642248cd9d0467110c6c84207892224a4103843d087210fc1198fb321aa168c8684233840e12444948232906f080c12047cda60a01a2195c66b04560c9ca028604846710e421f93eb1cea365a103c92900be081c1198445088e3ecc863423380be43642218fb3219108be16191da840f24a402d805f20fa3cb4248904b0b5e3f3c0a280d300ba411c1958207219200fc117806904de1aac9c7422f80b6017c79685af1f9e06ac0a280d32609081e494805b00be41f47968491040e412c2d78fcf028a034c02e9047091e009420294c10892403c41b803d04da07fc92888810ffe1dfc3e686ab2102232c11993a3053a08ba865c26d26c141f622284911252412c0138017082a168c02f8d9125e541ee172826f12c5412e02f90dd088a3ecc8654fc991b648227c1c26b292539d601380170dbe10624ecc187292125862a292709253124410389290872110c202805f12c2169c73a496180be008c00b8961204924a624882070656017c01380171252169c2d085a91f0605944ec89a121313e0ea6882069e6f3f1c21e8fc8925324a4a68816502c63ef2774d0d30b763f2a73ace77214d24a602f8023002e24a4853896182ca0472494c929087a25842d985b91ce93ace355907c9ceb39d484e8e7782ca534273ac027002e27669e9841892c3034c02e805b21a63cdc82581ab11ee) (q (ReplayFast.packedGroup 6 0x3ac438254e182ea0dfaa6fd0fd299d53761358616a9b7451c19350a98cde42a2a6cc7fd0641535e8368fad0b1e41c2a6ac3ff00621b7437884fb28e60c5409d54d3a93e22f2a67c4a528994fc6252944d0dc64fc2a66c6f726cd530e01a831d298312c436d54af8dde4d9aa4cc4a529324eb2a52c4fd09e552668a984c6a91f530442c548b870e3f22a3dc13728ef12c4086546f8aa63f22a32cca90aa63262a2dc0dd0f2551662e892ac90e3216c438543d803e08faa09c75b0b8d4f8e18082b6a5b71b74a0943c5a5b60f129f0c053056d44e689c870891b7236c38153d38bae19bc32953c9841618329cdc707098d3aae75590e8a727238c3994ea5a79243a274cce991d4a1cbc751538d917e48229c2c3031c994e0644f88bd2411194638b865092b300944ac537b89fe14046285371899e48cc19353538dde1d1a997c7170cce4cba75dce6f1d76163c75f533589921b0c191532f8ba21942991c71526331b8c9db5213a4261c2297fd0e916c94bde1b58d82a5af13fc2808b78a5a7035ca44484188e22102965c50f28c94ae602b9384a51f07349c05285835e4bfa913c1b326e13abe06b8eae9c57121471547a581a61e928fac0d7293147a603a947aa3cf034c9474edf88d23b7a19bc0d7066d476e16283988f570b243d551c588d6479a8b7c0d723894556072937aa27f1514965513d836a51da877c66728b13bd623a8ef4a1db03440444ec385a63b0a7b1c7511ec543762a193e2a1b703449a950d3858a09da867c0db21dd432606c90eca18f0b1c8fa48d9807223622e4c54b0b913e0e1098f829d23015c7484de38392378a7a6c75d1e9939663338e58a16f0e24456507f839e4b5a83dc54527c141e606588c09f5f1d4c7d744418c3e110283bc757287941863a7945a9e630d9c79850558cae44fa825c74d22a940968128093003a007c14780c508b541163098762a087061c81fc53b0db20e0a812c0b101660a3c019845a9f9b122c16d80c69f9708ac1514fc783e651527d9c20904c13ec618a83569f5f0e9ca3e4fab844619aca0b4fa385a2099a7d0c02f003608fa7cbd285000200347254f838676099279dc20904c93cde43c8f35801a108a795c6d906b53ca68ce806a9be30f346f84f27829600ec9c64f1b85264ae23b1d3930ec53c4e24581cf0e82160a779c20328dd3ba607480e50b853b561c182a722613b2637f84eb06b53ace2058aa89bf300e46fc4eaf888e165424d4ea783fe0b241294e91854e3a063058e75841608f2045c0d108d6022a2f7c5ef006925de37189769c9b1d743574e2f8c465212715c65908b5385e108913c9bf3032c728806890f721ec1378ea68f4b06c40a287a52495378e24185350b05276e08291fa933b039473f81fa91e7007c08e48ed83960eea474c20904d11d8614382ae88831b3c36486d522f60b44131429988820344233948f23be21242818494849b0c343bd42078b9e1c1445e888111621c6c2fe42058c26522a012c0bf015a016c14c8025040a10fc21e8f350942016c102805d004a0a64103843f1df210f479a86ab1e2609bc08790dd1e7616bc0b58ed7029623ca102c24d004a0a6405f80ad004e005c2508415040912a61488086849b009414c824d0872530c02d8e7519f5093614c80251f66081602d8439087a3ca2012c29900be08147d98439087a12a4012824d1e6e16ac77481b9133909360128205053210e421e8fb309521d8402e903f040e05040d588ed133a41e486985a1268d009610280250e22093428c44a9840a4f4c1268205004a4cbc1268207028223a414c84391f66081402e85850b4e276c0d580d3133a410c47684a8933b16141038141053210e4126820509fa03bc23983d70f5e1444437890b0aba267438449db80ba3f2c7d081b908e61aac8408fae93ab151425284c6933b22f42a28987894a23c24bbd16f0e61258e0ff8f8292531dd43844925a3320952487c6cb0d8e13ea477c1ab11dd242611c860c920f1d3c3a1490183b606ac077922691ff033499148f78b4e1282254c1ab01de1e941eb8eb2849b093410285132961093614c843d0872081c01d8205004a059c09e805d0ec2093425480d311fe40fc7578069268e23dc4ea48ff81a610e421e876111da2404757925111fd240621c843d0ec203bc47b93471c9a41e247fd3471fe112a621c805f1f663cda126c299004a081421c8167027a017c013801709523ecc12648f190a2131a126c299087210f402e903f0356034c103803b01de02fc013854b08b2433c03d846d07d623448d287a70f5e1d9441a824d08551d8673a8d94840b0a6421e843f087223c4480820702820a6421c803b087e03bc087805d00b61d840b588e921ba241c2b78565121e23fc25287150a8a131c427885b0a46149423683eb036204943d387af0f6e1d9441a842b0dd208149618fa6920f0a6421f84391f6643523b0c76112030a6421f8439087a52c4478cfb321a123be06c91a48b5b06343944025840e00940a085ad0532016c21f8f1e8b5b081c0878025133a0a6402d843d27a6533a012c02501a603540658299087a10e4477906d20ce385c2d68fac91df1aac14c843d00be3ecc81247cf8f9e08c2012c299087a017c02e802511e24094818925111dd23c61038025053210e402e88f1205647a4355906691e3081c01d802500d2) (ReplayFast.packedGroup 6 0x4e142a685c109fa2e1c2c28b7d094a1b8c9ee88bd10a2217473284c9098e148c9d680f10092156c0bb87b90f7e477c3d0884d0856045c09e83732146268406b849aa9c74f7ca7195098a8a319aa71c64f27be538aa72c0570831538e3ad845d08f21214a9b938505ca50a664194290e2e227c40f88bd181e1c241e484fd03a6170aa6fd4290e2e5654467945f84ea218c9d68175267a0e02a14c66718f1507633488ce9ccb175c252871710ba225c45893ad2b224f4a65ac7171662556464345b3a7e214042d986e316222cd42eb866f0e0622f445d889721d6194ca82873304ea2c0c1c3941c927314142808c4e8c9f193c49c8cb51cca31bc9ef844b0c6a3194a67855310c6239463d93938cde1ba43984e65a8524f7c225863518ba129463593930cde3994a725429a7be112c28093f108be10041f986350c1a08749ee88bd112e3184a76866f27a6399646b830b285132d6ace89398c9e2e2449c8c82992b12947a2493998e24f7c28086df08be0ffc20083f30c1a0874a76830b061a1b6c37f8bd491430c3449c47bd844643e2396d56710aa131a327c8a127be112c3de864f192a12942a28717196a566433385d128be4cbc466827510b6148c9d6872d02ea563a65ac4a50a8a1c5c37193f11cca199c2e894e3115e4c8c3bd84c3110632d2732cb3d0cd2544499144bd897a1dea64ac44b192a1c7c2a38c8b16623214371822b1cc9325664a8b392b2e566264ac7170dc6325433385d129c622bc99184b71106229c2618cb5863e396264acb33190a19a4646c5012645193ead08c8d0c9e1c5c64a94df17393256252864f0e2e1b8c9f88b970ba21944466877b04ea216c1859508991b56843278717171654e45c947bd889655d4646959b0e2e1ef465a8b532a16199c1158275115e23348a3885b2abe4eb45fc817526591ef6252959b0e2e3254333945f265e538c45788cd058e044445f885b0a464eb423b81b502ee1ef443695650cf9325638b8b4b194a19a428088cd276e216c35986e7275a19445f7817504ea4cb2646d59b0e2e323464e8c9516761404333822b0ee555d6acd87170c9e2e9c5ca8bb1265e55d44668275062a216ca84558fab1e1deaa7cd53708b922869ef94f91141568e1c3830b06f953e6225959f29f231bca9e871729be3192a7cd59f29f254fca7554f98dc61404a7c8c5f0cce4c8aaced3df2b3956862a2854717155676225959d170d567e2a2854718b95676ace8b7e96e714145b9559d8dc61404a7c8b7c91434f7c4508b88ab3715142a38c8c9143112c22e8463190631c44508c78a18b044c93448a18522199c28085470e2e4cbc457945f228e22fc16391750cfa22848f2827704024312aa4d54908b9564613a9590ab331c5c6518b49192619a4a6f55978456549aa71c71729c556569978c78ab274cbc63b5509aa120e0aac8c1752b1f0c2c1c1558daaaa2e3ca678b98ab17497c2675589862a507c1cd86f306c6385c1ab4a7d844a29f2ac3c6f306c60d5a9e3c1d3278d56162e786e521f1560e18686ed0ed9193e333866915ed192e33486e30e0622f4463889710460f2417286af0cda192c32786c1052653b22d9c7150b655606a028326aaff0a741e0557d895a513aabdcbe52ac22d02abcc5d10e2e0c34375955f10061ff4442876d09723962abbc22b1333266487444c58e0622f444087ff1cb2131419345b38dc616ca9e8c18727a155d65b28b9f0dce53d62a394f4aae71bfc09984f4a9c7199ca71557183a60f22ab7c50521d155b65cf956b8cde2e62ab4c6ef0e85559e4429456aacb1b943825563891e19b435755618456557e1868320aabb130c72c50438a96410aaadc4a3289d556633488b511365552aa4c0b32a91555e1158326aa97199caa555478066007caa355558bae19bc32555538cd22bc2aa8c0e906114f469e8853aa80f501c390554f862a0e6c1bf554d98ea19ac595554b8cd22c9aaa4c755018a0c24a9b554788020fcc4845545882a1832aa1d40506494cd63338c06a4d349a499a55418cce2e02a9fc66718d154f63338c76aa7719bca2f55398dc653d2a9bc479090a1abaa9ac225282d44be369912eaa670ec437c8746aa630fe4240845a95172a245478a8b0cde3b12963d2c711cd45468a893acaa5f06f40e08380aa5b2f7c8748c9caa570c541d7837caa531294a7255278e2e17443339525a23a17fa4ccc30d1331517e38b85d10cce517aa91d4d30e055486155860caa3f030c1dd551d8d6a4572a8dc6f70db554663a69352935300944d449a7804a269a4bec02512f9545e1c48ea4934b00944d248f3806223caa8ac5010e115436186832494cb299408985092a19544e0898322aa231414623550f8226482aa86d26924154ec633393b0aa174cbc65a550982ea4eb2a83c3731a692b1e1128ac6aa0b1bac1c48732aa07078c06354fb876253eaa80c0e7034153fe43188e50e6153f637d8632a9cb1c5c2eb86e511625392a7dc6f90e9545c68b89208a9f34ed4a67538da71a2382a7bc5010a0a312aa70c12d00694e4e374866f27a6538444d83872725538625287170bae1ba49e98899113a229c431830b29c24eb2a7ac501276d4cd638188bd0ffe214499a54f38d861322a78c21d29df101430654ed93321c22a75c7152701539e36984f0a9cb22f438254e3913e22bc45e91471d63))) (q (ReplayFast.packedGroup 6 0x21744ca8c49196b318c3348b22989312947af499598da19a459248fb8aa62c42385c05b0e1600940b488fa9213514c19045b3862a581c2d985e90bce3f14320c025132916ce18a86350dbe24243069133043a05d4b0c83870dfe1b6c2518c492b3e1c24a7688bd0d7a1adc42e93b72bc63f244598cb50aa6318c32085b2996b32d43208c6c996b14a465a8c88ac3f15e49ef4c4d989a28dab0ec5010a0a1424517539b8d861adc9cd4c4d8a06141c626561b8df6160c271848b0c65586691c82392c2f0c6c1be561597ca13fc5e35613861a1b9c1984f09886253f2627c6d70bd2564a590cb4109fe2c82624d4f70a0214146248c3d163e313c2a28f08ac230bb41e052d7894a322a5b9cb7316f213fc5ce4b73a5ae2dca52cc505178528de52c84ff146d575605a95d4ac1f009447d402180fe0084afd560d991652662a29498ac171b141be560980fe02d405b83bb2bf5581e03f802b2b252fce37186e70dca2fcab02cbaf0aa62e42b01c45d2c03120c2429568abff1c6438b8b9090e3150c2cb88710a4d528605d8583294157f62a18b7cabf70dfc1c080810d8957e603f80810701430e0708f0ca18302ac05a81fb24413f1636280350306564a7e0cfc1218216547e24fc18b1a162c7e04fc39f8642fc2c790c28d8b0c6c36255f780fe01f40d1417980f605e2afacfc3218640e4af9c1af1d5957b61c0837f01021b4caf6512fa25e57a2af8c19f0346037c0fd55ef8e321c5c64c53c1918e4f02af6c753074245241c095eb85b61d12acec31507621be4ace835eabd31d4c1d08746abcf1b7ca4e55e587e6116aaf1cc810cd22cbaaf0cc7f0cd22cb2aefc1ef07c1577637f8fb0abb70c2c19055d9a9921ccaaebc2210641575606081cf2291574ea8283892991560613a9580a9b7536c3f755d18e2a1c6464d55cf821e074c0cf55cd862a0ec41bf55cb862a0ec41be55c98442557a64ac719192955a63a69568ab8f1b8c3738bf6ab8b4824ae1d0f9117a1b0447c55c18d6e2452adfd4d30e1156f62a18c62ab77231c87455b9870e1dd2adbcb510cd632caadac237046a00d2ad9d405282d56c633595a6ab5f527c46f55ad8a86317a53ac22b044a29d2ad5cb392ac22f72ad4cc650a8631baad3c22b280d569611595a3844a29eaacece1706f95666ac986d30c66279c70b82dd070156565ca8543173d564e1c1837f05b20a3a7e3c75d1f8d564672a8beeab1f30142a18c02ab1b08ac5394651870209d43285581870e0e02abac6d706f9559e87b8702aab3015420b5555821e4e8a56acb4304422b52aa4c1d502a555061108accaa77560472c459181b2258a2c3c3892a7616442c383c3298e22b2a9dc38921d2545c45d858921d622b2a91c3891f9154462a9885f11c24374a84d17302ea4f92a71c38921fd537e36e83150de61b6aa6ad1472abd4f269e4828ea99f117422f8479090a4e14aa3545f8cce517aa66c2e50eeb1dd43825459862a0e12a1dc3891fbd39763338e5d28ad47de335889ea23b1b7c3d0472d88161cb2732c40b21de50ec4434a6d84560894536464b87fe192a07bc0f727be533422e4ac78a8a317a532d11d28ad293e2e88717049a2c124f3c2610c6503de9ef80f70f6744ac22e845f01860ffc378864ba9aa145427840f79cca2c6407b4559822613221e2c1132a4503de9ef83c51cca1d6c3258a65149e12942a293df0c961d6c2258ac7175a279c2a694551f8e17040e981ed185a13f453181130992213c42c885b10461ecc403852307920f0c0a983230ab615641c5838901ee47da563d3df0dc62e14a87864b0eb651540f68a42949f1d6c5328b9119223264371854d28aa17040f684fd149e044c38188bd0ffe2b1c1934a6599362ebc65b854528aa07b453253c98bd24f223b9d42919362ebc5a88cb719561c64335822b0a021dcaa14c5450a8e3222732d3df078a112c6318c6d19024fc463f464f89fe102c26343c5878a1d549ef94290c76193c3258fc72a91193e225845d08be552cacf80c5006618e4147864f28b2565c5978b231cca2ca2a2cd45918f1399625287170bae19bc37495551cca226446f88a72b461ccaa14c3c50eaa1b749ef87290c7615343aa86dd0e521504225845d018a030c23c8485270a18e4a14945929be538ca67953b18d5538e333871721f9537ea9d8c60a8b3317c6348c730aa61ba473288df272550a6a6f8c668c9f55045c48b810c9e21fc8a8d0ef16dd193e42d88952b190f1632783c516331b7c73f47a18a9a1ca21e2d3df0c9e192c3d083c522a1192e23c845c878b1d6c225845d08be0314a9b803305ca0a3ca1483c50a821514a0985c1164631940e981f309fa192c60143c585ca1d6ca1494591f8e552c38b854d28aa1ca40e986cd06fa0e1c1e28c272b2e2c62a2cd54b0eb65562a14d5090eb651540f99428a2a31e8432793df0896117422f80b308f200c400f809317122df45c3875b0a9a51540f685c1023a13f40d193dd02ea45423d0c64f27be538ca2c87a0a8bf174411285fea8b3112c22e80c5018611e4242945f0e3e15146328ab518be1b8ca2c545fa70a5444632953d0e2e233ca2f9592aa231d6c37195112ab34c8c27e95398a9a1702a88c66718be5154a8781ed147d1e869ef87a12a1715145be47a1a9c6193c9ef875b2256112c22e845f08c611e424283e507e6) (q (ReplayFast.packedGroup 6 0x58c492f45b39652562482a82892c6224242d987350ef65534ade8f312b1222bc8a3885327265894510477b8ef6259e2a0940a8ef717443338f31119a22bc42d885312ce154c2529625189205d43bd8a1a92cf451c4b3822b1606280c50ac30d2a25259e8a39443064e0c340898a1c8e6b16cc82a963112120a245948f312b121d64afe8a23172258144b38b63142a55343758735070e233442d8c490a0605d472283812292074c8a24a238ba2199c2d990552c6224245949589119a216c511855314ca1294624840b02ea2d5c3bdc89f11be1bac456877b070e59ca511caf32a4e088c54245b3a0aa58c4484828916525624ac685b32b6e326c5a88bf70a86569a2d9c6671e62151c457914710a616cc511830d2886294e1158a7c9447589451145b39676294c11585b2ab1b2ebc57f9595151e088ca9354d5844a56329c9cbdb2ac22cda782c22b29a931ce0ba819e94fb29f457f4b29a0aa0a2478289092c962ca4ad68c5f18f2154c63a889f11be4e4c31c8c72a84f509c3264b298512592c82a8f05121259c4b2996770a86233442d8721100e1fcc5948b851656593418a966d157609d4b3a4b298aa6150c44f88df272659bc31c8b28acdf150cacb854316de1294b375677ace2150c82a8f0512120a24b2588b5110a2e246408b2f045639642058c3aaca70a24b38964b2ca559d611582ed0541576eaed837eace70c2c1bf56719e0a318c5918b7d2b3e565ab37c4ff08163d12b36c5530a860df41c1838702ea1cd435ac6b5115559ae2818113115e456442994f2a837506c2cc5669a16e456e8ad955ea9b7174432642a38456536c1514f05a0aa1b740c3854b0de23d749ef84ad0af615dc29f8f052a62116c18a831d003e58ac9e080b1023a024c28a81a122a7055427b4f059e0a564a532c71714c944fe8a9913e93df088c4f7566789fe599620589d4acc71c6438b8b36922b245499b56618e321c5c6485421a2ca5084191565f8496185ab2ec15702b6067a92fcb8124be317ab2dc22b288958deb1b93c8acb3088456c5655a85a0c82b28c80906652886504956114415936595956117a14156144965118ea5944b2586dd20aa1c5c2a38b81179a2c9cb2688aeaca3592c36e90550e9a5944b2a94b918c5595eb0f8c62acab1b7482a85472caa1c5c457888321dd595638b9654aca3151cb2887190a8e59564579147163a2efcab08b6eaca7151c5fd965189fe102c64a525f947e497c5e6564f88162dba396c4ff0e59593655c91472b91592eaa5954cac9313d427b84870b0558e600e802f2c714bf697e948707e21832b23c19f03425916026811ca4bf0c3492f564384424dc2a0ec7172839590606184a0aa3712bca8d563f89061172b1ec4af0db558ee42d8524ac7304749e0563790be214c4ea563580a2068a92fc11324be44fab19cb231792557c1108ab4ac63152ca05518380ae460c20a55cf8992573c72242898c760a22a08c38328220dfa9e1c167278541563a6831507625674ae5953320964154272951aac5f0bbc174929eac5b0bb4a6545b382260c9a144c2890b6557b61d095ecac570eec8a456298e2a1c5c65b4289830e152c9ef82890db214fcaa396278906116a144c28907055786af093c896c339545b05625822644fab11c30d22b15886099959cac332d3c18a837f070e457435b832104422b92862c5092189578e1b093eea9f7153c3a34be79caa4c8c5f3499583aa0f222d9c995170e26542d98b7f16e653eaaf0c54f2ba31bdcaf454fbabfa57fca7d55539caa2d5aa7dd4fb29e339545ac5145859e0f824cac5b3132932d60bf818d228926564ca959f196a57bc63284a52bc231fc5e9830d288218d463d4cb5ab3e1404a788cb518c62f2438b8e54a9e3140438c95d12aa61b9ca7855d18e32140444f8e55117a45d431a8bce8e0f1b9c3834995932a31ba56ac54f20c12656644899515a953c6252830d0e0622f43ff885111620c844ea85cd29e1554e5e8950b8cd22c02383c70713a944c60bb87bb0ed52b5656a8c4f8a0a30c256ad59f1caa2f2a4c3d13b0e0516ce2d989872b9a572c0ba8ad50a9e2dfc5be950b29f657fc87e93c8930f16cc5b98b7f2a1653ecaff8315119e218c5be94fb130e32540ba8405189e44c430654fbaaa62e124c3cc49171116ce2d995ef2b5257844c395cd2b9605d4467886318de2b542a78c65279312944554ad5a9f60b6cae84987ab52578418a8c6f15aa261c144d593003a00cc144841527914f060cf81a301be024a4c3d5ef119e218c4c353b58266492256ad5e12bde233c43183150706261e0ba8c651892320a2d9c5b32b3e553c9da93c115aa261aae8d3c9051e514e00e803308292b5628081752bc632d43718ad4930f4ed44c353c1a83e385c1cd831527822654acf93b5264631c29e0d3c124914ed6a0f86df276a56722d9c6df0b6656749da95ca99131c6438b8c88a78314142848133145d4ed637c83b1062a1d3ca99947d20aa3f1627286da930f2424acf889f117a53ac49c87088b6716cc202959f1212261caf18fc4930f567ca759209132a32d445e8501130d3f1644f8c71117a5452484c7172ba116ce18a85b3003a564c0ba89089ebf4f0440383210d7a1adc9db4ad5a76a3122484d59f1ebe578c64087170e42227c40388bd12121c242808ad49ebf567ca759209117a) (ReplayFast.packedGroup 6 0x28160c393df0af650423b9c6672b6d193606781170b66193448487730cce3062467c667116a22143908807113e22f497f8e5514122c32326c0cf022e0a242a385010c9a2d44adb8a0b175d193606785010a8e061c1c182750a961c5c33388af265e214c225853f0b92128c2a795ce8b3754c4acc40cf851216cc0678c76897b55e4a0340cf8b6631bc2d980cf1659113618686eb114d10260c39593030e00cc2a593df095a0f6e2bb845b0a7d033e08b80cf0616151c2d988cf2c52596c52b40cf940a151c2d988cf022e58a451183db019e32642a9889f119a237c42d8c4902ea553c1bf8bf5070e22b2067c5b3119e0f6cb148409283e09d40678b86881317442d988cf07b6151cb148a5704561c8446688b5100e216c44280cf04ea59b45ee830d0dd612f419240cf8456151c45a88851cb2103c204840b119a225442d8721100e1fcc2e8932f0c9a3f2c1508671019e02243c487910f6a2094426844d092e154c624859b25860c9a52bc5b3170d0f6e2a39629176232741158721115e1fcc40388532c4a299c0f5955f17f2507c1cd836104ea0f6c17282a09447061c1c195930a9658e40f581a1204a4ad2502c5b3165a16cc46781172c52151c466885b0e42201c44f88df1446281465b8bad193255842a98c4917ea05d4b0c4a519e12325a511c5b30a8e061c2a587350706288c13a8b4f265e112c95a47358a96061c08b86d90da60c5418e93cf0a7e3d742bb857b2c5602c439a845b2a62007c9e080930342058c8a94a238b66045cb1488cf0a8e1c843f98187070609d45028bad185a59d45724a058b66151c52849cd81ee14f24a0c7ed103d233e3358667169d148e2a385531892481c4564117822e0a242918b3d119e2e5c65086690e2e587c6428545094a1bdc4a08be107625734ae5962102ea09d452a89cd0d66543a4a0c28919421c5c59e86690a8a288a291c8cf022e0a242a3850112822d1c57b92690226281cb0f8b33094a295c502871721d2228445e85d70c8621745a28ad50a45295e5a387171caa2816b108b069283233c14481170a02151cb0f966112822e8c934811314ba2814b108bea940b14042a3964b1ca92506b3085012359233e08b85b30512328c5a48cb10a8e1c5c33488cf2bda05d40c38c9321fa5782467c2890b662d245d28cb10cd21c5c6518547119e215cb0f8c932c4a297cb108b491962151cb0f8c93094a250438b866917da0c34a20917d195d250661386690e2e0e1c87f82ed15b5045e4a0961f022e322452b8b3f15ea2cc433385d10a8a129444f88af117a451c7588113140a588458286e70499295e33581171282587c6448a63169a2e6ca14822b2b4e3d7c5f185092c42295a5a6cb4d0a8a568411584c50dca45f46434b4d8cd6227c45788bd228e220c504956522fa2e62531c66b2c3e045c64483b114c62e6ca1495a717c5298e1d8961f022e25046448a630a8a56845eb822b0dce1312531c3b10cd6227c45788bd228e220c504938716b92826335822b2aae55747af4941ac3e045c64486f70b66322c96b95a9128216cc6548b9d1682174433388af228e55ecae695cb02ea09d44e6d41d119a218c44a852524ca19324a0c1170b6632a4333961f2b5232241d88b9d223655ea08bd61f139a298c08b96630a02151c37b914924d2044c4a084a51832199c8be8a09169a58842e788a116112506501962112814526b3185010a8e2bcc57d84a50cce452457595cd2b9605d413a9393117a45d48be8af8a293174433386e721d222f4458830b06fe0df40ba82752725045eb3185010a8e0e1c1d083b1022e25042528c190cce2c2418688a10bf253b260cc5010a8e484a4a0d663166e2c0c3338e548f4712944504117acc614042a38af315f625045768aeb094a174437390e9117a2314463888110a222c443b882321de275426483110626102420787670ed621243d1811703aa0f1c2cc859f0aa22d8606e849694c7273428085470cd6298c505866b0a02151cb0f86f72bfe233c4318c1916c257340ba93c90a9e1d3c3a34b618cd614042a3889f117a45d48be8b60983319acaff889f117a45d48be8b8e94c719ac4e685010a8e587c1d889d11416140438c866b0a8e3254205955293a319ac4e88a0b84563d7a4e8d5ff1caa2d6a4e6c5472c3e16ccaf789cd15fa2d3c59c8667115e451c429962514165884ac48b0a939b55342d9961f2bde151c33589cd115e451c42989d114a3565c5c349d1975a5894ab08a632c422fd24e6c66b0b66587caf785471726273460c953b113e5884ace87b114a2047c08985032a912736b0f89d1139a1bdcaf68753229155362d9961f2bde151c1d8954d15fa2d3c5858667115e451cac4d5a32abd55361d885b32c3e57bc2a3866b2a7622bc8a3954d175a55845fa554d8cd6151c25295970e5a2de2a9dc66b1726446cad55513904a1e22a3ec74f0e894b5644292d4a8871d3ca3e539390ba225c29294db24cb153c336874aa4bf037416090faa29357a40bf87450afe2ca2450c6e71141131626284bf098254ea8a2ce5909860c9a87bc2750541415638190f7266d2ca6348914314fb577c0634a23861a22bc8a395d7159916ce2d9828918d216cc63696310b662c9438b86672b3e22d44428b7f04563964510c40b18611dee04192648e6b07ecb2345b38b660a245948f312b12))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6a648c0b3018607ea646c1e92a05322e0d08163034532262a58538990f12bc2014c2da2b65412613d40b0a9611625fbc24b226d2fd65c48be3170d2fae2a98c6497cf2b4c1258ca6975f023c0d04b7b896a14ea5b1c5e5050e197c5b18b7b030e152c81f838105c21d040e7933c96f72d8c2f282870cbe198c24280830dbe13e422c802707fe2ebc341869d0d421a1c39482b3011e064c1c183810da62dea5f1d38d20c52f6ea768b94975f009c14383152a560df41d68e570d422e7e04782b297230e244594b7ba22623b427d4b638dbe274414385e50cc6197c2428b4d010611640138b57070205fc34380c696af0e749954b518a9a4eba5a6c08f06020aca588d3cf0b9212cc22d4b0987862c4257dc38911ad27fe282850913fd2b5628285091469282e18f84cc919f12942a288ce941313dc9a484f092eb58fc07b494d830e14fa4a1c29b1bf11ef605880af07751e8e0a090ca8ee7100c362464d893a127c72b44c58a8a2f22204c4090d9a103e73f80ce8813193420784c508121dcc3d1854518c51e8eb2593228ee71dcc3d18b50898b103c326866708121ef4262854526462cba262c66716762bcc371932329aa13123dec64d081e199c38b87bd0a8a325445a8721081622144038a0926322dea3dec64d081e102433387170f7a1b8c56a9319169a2a123dec5d10cce2ebc5ca45f98a9e51522eac2d30775103e326840f17b61ef42ea87190a8a12944a18afb1612266445085f91ca9250e3358e5514162d8a2eac5d517211ef65ed8649081e581c06787170cce17443de8545094a2534a7888a112862e7a4a6c5450cce1c5c72a88af192a451c441840b14122d5a3dec0cf0f7a25345cf47bd8f7a25d45cf47bd8dce43a43de88bd0ffe55845424bdb9732033a5d7c22b14cd2e8e1d8917c973f15bc37b84c097330ec49aa4b51975e282c5a84b5d87120f025a7c51303da3d8a572c8e12a091936572864d18fd2cfe1d093548c9b033c5728b050c9a033c58295ef2c962cb44578883266e088c55e4b378ea24dd2582c56527bd2b960678a638a9a502a527c1ed1be125460bf95d4919f58ec46647a38a8a326a326c54518c919261da817f06fd19162058c388b670ecc34887448b37102c61744c18ea215349e68742897f0eccaf5837c881f033c144c7510a9a15a49e840cf881e0a240678c68822f103c14480cf19421c5c59e86690b66328c08b93811949033e20785b30512033c65885010a8e0a242d9840f019e32c408b8cb30dc612fc5f583150b36324425284c08b370c5420444bf851216cc20780cf19622d1c5d196591331033e2a38289097e552c18a830b019e103c08b859b0c9214043268553094a1912324c0cf0a020a2420780cf022e12fc18a859b27be153c37187030db2152c0c3853f11762314875887722ba16641c381d3070240940d046458dc61c5c38193f1117a22ec44b88b121d6192432294268e6b1d741f0464d8e2e2ccc334864c8b3714042cd464d9caa2f622cdc717169619a4ac844bf8a8e045c067840f0512102425f866916962ccc28084a50dc613062a98ae4897f1c5c2809319174e2d2c7af822115b9103e2d9864d06160c5420784bf173632a459f8be3045647aa25fc7350b36033c08b840f0c9a0c5425f84c12b361b8c5cc44c18cce2fd45828b310dce129452744bf8e6a166c326830b0f462fd425f84c1190d1e8e2a5864d0db2061c29f844b022e4f3c2a780cf081e2d0c61392088e6b033c207864d062a2bd45ae86e7169d166e0678117081e193418a859b119e174438b87a304561cd44cc854517ad1e8e58287a31661233e2cd80cf022e103c32683150db2061c2a593cf0a7e153c22588cf045626645e548cf960a2d0c3738c2c8e6b199c38b8be68b37033c3338717081e193418a8b5d0b36568472a459b819e103c326831516ba1b9c08b8b9f0ba2199c18d86d70db2061c2a593cf0a7e153c22591970cda166cab645d597b655dc59b440f819e14043268315019e233c08b95c71912151c39a890914c62cdc5a88951161212942a988a10e06174c2ea88bd1176214442e90eb13aa13246249173081e04446454a63921219acad38bf714c62f6a39ac64d0e6a1b344e8c54b27b51cd6644864d062a033c46781172b8e0c2c14487350e0624242a388bd276e1ffc4288773064227442fd89d4991706cc8984c89919e2e12643c22b2a863962616c703184f22f445d889721d64ec4ac0917297db11ac163929e919f19342a38117019e0c5428086670e2e4c6438b88ce94af57042ff45ef8df61b6c2f6c5ed0bdd193652b864d17da2cfc115866b019e045c65586e32b892fd63338717045622bc8a3888322892e662a28b9897db193452b8117019e10245f686670ba21b8c53a90f897db199c38b8b432b3622bc8a3888314112e665988b4d84561312513cc112a1e289a52bc64d1736193457a8a57169a1b8c5a7c7bd150d2d363268117173d295e32685b317391936067850114ae033c32685530dc6150c586870294c7150c5314b45909a1f22572cae50e052c362528ae5917a22ec42e90eb2a12149256ac667044641523dec5d10cce1ef246dc6e311b5299e96a85fe94c719ac9914a57819e19342048a570a0219ac2a3932294bb1b8c335822b2b8927464e88a57966e199c511c547191927462a3850113a1) (q (ReplayFast.packedGroup 6 0xb0423590fa96234cac7dd495980fa0dcc1b58bad021e046401a912112b2247c588959f24d12eb67de816b00b600d25d4c1d125862d8c04886df1cfe18d403e821d046a0aac30492ff0a32446c1b58f3b0e16043c0cd818f02b21ca41c183810d3a0c2c1c38a8b16cb320c5b2854f09ae2eac46f87ff064a2de45d490a917592eae8ae88ad17e12d9607b85c9181a2e1c19287fd0ffe43ac40f8f6b07823c84a32866f18f52a2e3848bf3117a22ec3ff90eb10120c945458b9b16ca455c5d54b9b91ae3f242a780f70b923a645cd470b8e1645240b4803509be4a3c26a80f70805446e18a911b0dfe0df436d8387095e00d44d489a5004a269c46b89a38cde268a97fc2ab26464bfc7dd8e93265705cc750814b14554c8e15682ab031e4c8c1c18709062a0dac79d8e9320de40cc1378ab0a64722ec87588bd0ffe0ab4155821d021e063c1c1838106160c541c3832506d63cec5459319a0de09bc81952ff86e60dac0b5831506820df2961c6df1cfe033c2f2860d009e08e491d91330cbe064c95d527b82663da49fb926585ba098a8d6d40f2c4e13c2849c2e10d352ce6243843296170d7c1b5417d82fa424c0cf452396162d042918b38a12706fc08650918ffa201c40488c724125854589c6eb27e923ee550822111f62c4a838d09106e53d9654782ed15fd2ede5da8553176d3c9e89094a100690f6e2a583da991313f403e89a7189a00d409690af023251da1edc4b5030a0f6c2a58c890a76116c0c291209d9b557c93d93f4973755ac5cd4181830214ea751c7250a9653e274cd6050aa619bc5c74c9b8dbe2f1e95d93e895d30c7493286c495cf00d4491c0251d62248a0e8c63503a12b465e18501178d2b2e46f88e110a222fc9ee91ac953725dc569963715910cde45f885313aa54b20e8c6df1cfe074406785e52812198c9f4866d0d0a014491d86a12576441c049854b033606640c98415015e0fd42c18acb066e2a6ca0843379e2e0c2c369831506ea2b4475884fb023e0cdc55f4acb87ea0dcc1b5831518020fdc1a4816a95373004a274337952a326c55041d180a210545b1808f0dbe39fc305833725e61a7c35584a121fa152c0cd819903260abc06181d107ea0fc45738f171d620c2c369831506ea539c5658e9909fa13ec08f8a9b15a22a543978ae3211640a43098ae095c71b8c7b293dc95a33a8c8384a9ba0e6424c7938fbe83a30fd41f8837306d60c54600949107ee0d4c0b5412f82fe0ebc0f1812f03a125360cd819902e50cde028841507ea0fc489a8e7f15c60cdc17e8ecd268e066c0cc819307060e04369831511da0dac0b4851914110cde028841507ea0fc4013808f281239fc202807d055e1abc13f8f170e4a253456883f715d24b0c75886ff066e2ffc62d92d702fe42bc0638c4d091a153c54d52d786fe504447691ea866f40cc85290b3215a3ff4309803d066d4b0e1b9836b06864ed2574d59f011e01f427e85190dfe13641b5848d195e3ac4063817f03c60dfc0cf8387021e2ba454a92c327ba2b4c96ac55315914b0e45e88bb0ffe43ac9d18a8a95d32ba49cd8aca95a3253478b830b0da60c541bd837506d63ac45658ad11ebe2ffc278854f15362ac427f8ad295373f245f18389153219bc54d4ad1ab3e101427e8ad1033e043c55e8e59a7ba22f442884ce95a3146427e959f03a6057427d854f157a4f744bb88c510ee1664567866f15a12b8e028841507ea0fc40198e7f0cda1a8495d90b5055e152c0cd8199032609fc95180c309162b8ca738ae787ee1bfca084ae389fa1464600813d06d650441dd8e591d620c2c7518acb152a2a845c88abc95432a842a98a9e95972ba45718acb2a522b9a95ad5af0e65499689080bd0d35492601d806a9083191c42050558a3204b408c90550219482e07781ab2349481e4ea8b949d633ac4a568fdc84e7088413951eb839e13ca8d6c9d51591465e37f83f6a2ef4ed428c511b8dfe530258fc501163d0c5e18b911aa10f01449684f91867a1b6a79ed01b210e3e4479e803d01aa09c495551738dfe04ccb2484f7018610ca8adc4e122a7135436d509186d63ef6095816a9d473ffc7518fbd21223ac47935149825a05a28a2c0b101661a6a898d01b210e413c87180dd21953ac61388eb0a2370c6401a50fd88fa128285ac2df04c528be2848501145d42be0c5818f02d605cc099836a995f40d48538caf2169423e09d84f2a0db0dcc4fd903304da3ff27afd0ad215640cc84790a521663dfc1658613036645ba60fd4cb17a5307662d8f5e977b307c3378c1c97772ef43378bbaa0d71364276816a995f184c6574f219e4240d47de90b7119541560c5810502d127ee5748ae315962a3c4fd81130dca482a54aca930aa62a5262dc93918b540fe099957309e612bc2194fad9e26160c0e6924897eb2e745c9855317e93dae39b8ec5192e329e2a98ca69ed31bfc8bb4f5f9ebe1c246414f5f917a21444ea8c6686ab04cc1aa4cad9bf2388a610c6ff0db20d5a600d3fb0a312ffe5ff8c0109fe30825ffc5050a022ffa62dcc5b09fe32b25f8c6e917e13c26847906f077e3eea758d4ad204139668108f691f5a41b47f5906529ae06cc06d8eac996f41ac2908f689963015408e4caf9ffe40d485390af007a52b419b4ca197c6303264dc6eb2a0a0e247b54c93901a2382081c1010206) (ReplayFast.packedGroup 6 0x379479c8eeb1db63bf4588c0d11d592b263718703117a21447e48ac9037227547358dc91ce639f4573c0cd1d592b266ef8ed31de23b9479280d12be527560dc84910f5e21bc4ea855c953704f41de8ae7165a2b846008bf5159240741108a9a959306ec2a98bad16222b24248964298031cbc574887310ba149c6324ae197d6401c81d90bd04da2b82573c13d077a1b8c38188c5117e21dca888ae715d22f8c0dd8b11175a049c248832d1d092eb679c858f1db52c463d491230f8a397c7eb91f51fa52ba6166872f0b32165c0d680db03b21f143e087c70f522ba4092800910f12ba68fa8f2e95cf1b8c38188bb10122b9c5428b8f16b64e6c8ab4ae78dc61c0c45e87ff2c652b462a081170a96296414685e50c1a44d431a81d106f2067402a923d02ca551497e954727d23c4c2794a598bca197c3318685135f551c22c479f86060ada291c14102963b5a0e8c1d10eba1b7c9ed81990a463d341f190c32585148e52c863503a21b7c9ed81932a9e0664574839d04ce0e7c1c3819b0a9639fc1de83cb135e17945b1860d1e1a421c2028051281210540598e4d0cc60fc41fa85830cda0dd436d86e10a46316c5b994a511ae047cb0a830d06661de447387328a471b841b7813d183a235c291815f0f3e2c42291c8d70a462b443cfc79f16592b465688e408f3f235c3998bf504422b2a291cde70a461e7c7338f731e863d647c48f8b01de06ac15e81788f3f06e43cf8e631cc2119472d479f837203bc09287a70f521e7c3e28e7915ce4d7c96a49af83a21b7c9ed81932a9e0dbc09e819914b22ba41e58635073a099c1c3819b0a96150473f807d019e533c0478091055e0dd45d68405082a009c1fb8b570dc241ac4d784fd02be307423180cf05220ef46448ca71c7a300478a8ecb1df64b1476c4e3d9c86391c71e8e3f01a60af403b81a92395329e2318de718023d0c7ac8f891ee606ac6534c89819e553c1de88d71f922e6c9ee866d117a23149c2885110ee123c64481b91bce396c07781250f5e1ea443787c513aa157472f859e9cf33cfc72fc0d303b1396e7308e5b1cbe329e03d908099134f7445d8809117a21447e484cf15a20c7c1998bf10aa62f225f8c9d517ad2b4676e8ec11dc24b1476749afaa9e41ac370816b023e26bc62d8b7315a2585418683330ef2239c8ae8ba9a8ca31bc2a987330cde325a4d7d54f08c61b840678291077a2c445f88ba9135e320c38188bd10a2481c18f8f6717a926be23189af18012946336866f194e2942600cbeb18dd2fc67418e6f1d2a3adc75f82bd17e126be0678291077a235c7e48b9b0cda4e1424789af063e2b8ca598a94935f39bc74a8eb7135e2fc60d780d900f6472a5d6c1d10dbe4f6c0cc819314b22ba41e58e7f019e0abc1ba82830122553c1b7819b0a9601f430686d50bce2eb40af810d1e4d2eb6aa7836f02d6016ca704ba9a10a3e3c7ec92c520992c4673c8ff31fca3e649628f4a95d31d741bf83e10dae0c0c0708f0d0c1929660e886df27b6064c2a58e7f00fa013c91d913307060e0411c86d90dae023c5b194cf0c6a182c52c8027080610b45ab4a59863a2ba48908a5895cf2d04569822117392b4662d8bf32412142c45d830d2ca12ace323827894b312849c2495987fe1162285ca590a162b423b9cc0d07122f4a0e8c1d125862d8c04886df1cfe18d403e877317fe2dcc559821d046a0aac30489592a5e446c0e9818b28220e04185838710012ace36f8e7f0ee6316c27e81d125862d8c048863500fa183436a86d70d9e179c2f48b11235a322413f8ab306fe061c0c18f2695670e1c7e4854f0b924444793813711d925665b98bff18b613f45b1809100fa1b7c10e82350556182488d836b12b205fc0c1818f215e313409d92091c9222f43ff955f1435256627e838307020c2c1c383211002201c84888c7023e051c9048171146d1dce0e886df1cfe18d43b9818b12b2146488b81e31566183436b85e924f65042559c1d125861dcc36f8e7f0316074c5b18635043a0aac1c1838106160e1c5598c0d170e2006400832095672acc5c48e87181d2ace38488bd0ffe0c845cd4a2d8aa6300a4acc1d125861b7c0cc87290d3a1aa4979818b032a0a4473f863512b2426c8568e9320de42cc7bf803f01ae11ac1608077145a18347fe86d704e20dfc55990fb15622ab41c385571f9128b60ca8ea103163dfc07880770332024403e823505560e0c1c0952f20b60c7418a94252be2463c05e813d206600d4035820307ca3a324accb63012201f41b9836b2cba04f4194831507060aac141860d1e7a1b542f3810d006a26a44d2802513451dce0e892c30122023c36f8e7f00fa256425090fd26224bcc05f80c308f2064c5168ae728221b6436b877295cf0c5460083830daa5482516c19303361724573909b1f76253485290ab1d423dfc85884390a42052c5164ae786e60dac0b5831506820dfa4acc1d125862d8c04886df1cfe18d403e8ba90c1a1b5436b86cf0bce17a44ac8b1105523c5c5d6905515cd2eb628c86d70daa0dac0b2815f22ee0de49e1810d0a963c9a588c2af07061aa40c9872892b3024403e8959134e00d40c1838305523c5c5888e931d622ac2588c373023241c24acc091052239fc4ac8fbb215a3a4c0698b110336063c39483831efe1aa434e8f1700ee06a483790b31d62))) (q (ReplayFast.packedGroup 6 0x1c9429385410a9a045c5ca854b03a229644d7828b27d21a7c37087250a4e15042a681170c6a152c5ca89af0bca183489a93e90d3e010c18a8a591e2e0a345d681d12bba0de40ce805524f60472021c5410a9a045c2a58a5905161c942938b9503a2010c370cb9317be014c0bf819c80870d242a0854b0a9a1c9429381170c6a2e544d793e90cda2b2c52c8f17175a17940e886df0c1a1b8428c8ffd1c463eec819906f0086033413582bd0f152b2e5ff8c5b16e62bec38a8773164258547b5830d11be239c3ff889f104655fc19046e1a26a10144b78f170a82153408b828d0102152c5ee838706f20dd40ce811b006a0fdc75886e1157e2b2c3994bdd880a3c5c2a6854b17ba3ac455f4bdd97ba1dcc5968beba0ca386c14d8ff497bb25dc2a793dd12ee22f44288bdd17222a545f894d70aa60bb45814bdd96ce2edc47d8998975b15042a681170a961c942938b95135e4fa434f87250a4e15042a681170c6a152c52c8f1705160d241b98bad062a2e540e886af1f5a04bc5ee8bdf94b202045c9801701d6031a5eecbad062a15042a681170a9618d452c8f1706920dcc2f281d10dbe18349da834306f20fdc0ce811b2a892eb61a4836a90e331bc632855310e12bee57d850a92df26a44be89a7004a235c1c4896e975303048d44b93a4722962293c3490a9615042a681170a4e2964167830901662e4c91c4b3ba75a2cea5c9c01f08b21a849f445278bca183435093e90cbe0fcc1678459078b02cc18443498dbe39fc1a44045808a43b21a4c75d0dbe1ca41a483c503d606342a5875d03a2553c2938b9305222d8c18194f907ba18d41c3918f159214645d48baba6322af25d4c519175227ee819906f04de27ea5d4c8b31efe40cc711906f21563f24065826f00ee06d4165846f21f52e4e1e281eb031a0d2489981e503de152c2a0875d022e08e452c8019002e2e4c14580c7172b1a14a9b93e89727553c28c83d106fe1b64369831d027659225c5ce9318712c460e2810502752b9e350865e878b152c1a4821d0eba074436f83c51ee22d8c11b8303046a3d3415983e1070e46fc1cd837506f20dbc0ce813d021e04640ab816515ce316c5b98b112c2a269c375830d006a0c942f384af0ffa1b6c87586fb175222b2588c50b061a45c41924ae787360e1c1a48b63043a2b9c6418a9b8a8218d45f98703117a214454d4ae783a20e6c1cf83870a962d8c1a48541043a2b4431a860b18de2b9c789869f15d32fac71c90d521b64382573c303270a2ba4573858295d32af45748553209a09bc8424ae99932325c5ee866f0496413a573c47b08fa13ca568d3dd117a214431a8a9ba9e62a2a1e2c34903a20f1462d8a9b159358746264a9b89fa150408b85e50a9608743ae8b7314b248e41058053033a05ac0ba837902660f843508e8b0896248cb0a830d06421ff46328c6f10b64372491c50115910f164918541022e17942a58349043a1d740e8922114b248e4105801700ae014c0ce817506f20dec1ef83e1196a0dbc35586a11d16112c2408de3078a320c38488bd10ba14a69d68c66878b14641e28c6f17d63aec8708e3921aa3f640a590da878b1b8c9ee88bd10ba2a6c1e2955b0a510f165c583c514912a6e9ee88bf1d7654445be81131475248e2a081170bca152c1a4821d0eba074452c80812472082c00b80530c6a06740ba837906f60f7c1f08cb506c21aac35084631d16112c2408de31246320c5f98703117a21749d68b9513322f7a491c361027a0ef44918c6f18ca154c86e887117a6218c42e88e510e62eac2cc839101b607643e1919315363aec2dc8e38953731bc09e815f18ca154c86e8bd310c6217437588e510e61cc45748baa92470d849ee88bd117e1ffc42e892313ab27549d68b8a93ab4eb4b194923aa2258cc5be43498eba1b7c1a4872891e30fcc01a434983a21e7c2a0854b069207ac0f7818d0a4e079431a81172a9e179452c860d01023c5c1459135027623c428c93e909f2551c22c848309e523c634286a11246031a293d54f06dd148e1f9860c869307443cf875d06920f7c1f1854b0a82045c2f28a590c1a0a341bc86a11d160674aa380552a890e3e00e80332a890d262a5854103a21e7c31a875d077a1b7c08b85e50c1a101452c8f17071e14641b7954f073605d40c883e10d561a849f4844b09f2551c6f18415006e0d2462d8c4d289e482428084a3117a21742948c5c86930dbc28c8c1d062a2754293852306921b6c25188f1117a4824b0645238a4639bc0a28e528a4f0c5475d852306921b6c25185272932044c5c94527a6c248221c7c63503a21e7c2a58541022e296478b85e50c1a10143ae83bd027a0d8456883e10d561a849f4844b09f2551c20a8459006e01542318483033a05d41bd85271536316c5b9838f18de2b2690488bd10ba14149d68c3c871f3f0456485012c2a2c841c8838f15ce37f47e88fd501a210fc7cb4ae78b2a4054110923495931634397858b1fad2a6e60e89d593aa2a6c56481bb035a3f62564cac90e5e38e480c8fd9209a2c448704ac9a0363f6c8278ae71c752a6e7149005217e0344afa49d59f86275480c8fd9209a09b49c549d58aae1cbc80d8fdb209e09b491a452786c213f40af8c1d027a2a6cb0686e30e0622f4428885d17e22b244ea852718b927561c8872f175a0cb44ea8e84975b) (q (ReplayFast.packedGroup 6 0x248c45044c98dae1b540c18119072304b408640178c1624141a4854d0086074415a82b71e2e0b945de8bf3002e0cde5ff8c5b0a160e243ba40178692153400b85e7120a010c0e882b5056e09fc1f98027005a10145b1854b0a820a4460e813d1e2e2eec5de8bf30e0a22f442886a10d560b9420286df066e23fc08784ce8117380401c808a866f3c5c5de8bf30e0a22f44288337021e132219bc13d1e2e1a845de8a59080a0e440238e58802f101448283490a9a152c09e80430522074436f8415046e046c15a82b71e2e0b9400b8c5b181e2eec5de833710420f240e9819d02d20dec27084d50c0e1b6a00bc1d10086105411b82b705ca0ad478b890506921534371801717fe1dd45de8be38712142a00bc04303a2105411b82b51e2e09fc15b811b006e005c00c8b630a96117c48283490a9a1504148860707232ef417286df0d561a841c84bbd862a3da25ddcbbb1ff90e46202813d0722022c47f8bbb995a09b481948ffa7ba231443b88bb21d622f442888ff216e2fc42cc81d3033a05a41bd915a91ff231c411854f17d623fc36d837b2ae2067247fc4d309aa2f8a045cfdd1c023fec80082cb0116069c1c683bb1fe90e4689a8bf527ba231443b813d12ee3f245de8bbb072216640e988ff02d24a3c7124bf5945a30125f5c4e109ba2f8e0b4848d191929667ee8e01200237e45dd824b181124161a4836b0dbe0c545f5834914b226a41b58905008607445c9879894b30d241b583150dbe2fac52c86e300860d241b5890503a22fd45c9c043046a08dc5b1834906d60c54570854d0e4a074436f8c010daa12c45c99121223602b495184a117c5300609986ff062a15342a586db22e63c9c0b2818302192fd618a82b5056e18343cc8f1705ca1b3c02d94e90ee92966021834906d60c5448281d10dbe25f452c8b9317d7179c5ef4be3854e1aba5efc6ff2c792e4e18a8ae12b6a1e6252cc3150306046409594768f330c5457082b50c1a0a0c36a86e1006a060c08c8798920b29641a4836b0a9a010c0e886df17ba10545c982370236316c15a82b71e2e0b9418a93b5070e0de40ce81d312092f761b58315232d2e4e0218a59082a08dc0e88043056e0b9415a8f170dc60d241b583152b724ed252cc3490a9a2ffc60793dd069215345ff840506d6150436f831526c2465c251804306920dac0e88415046e046c15a8f17062a15342a59173276a059c4d7c379033913262648923894a300a021c63500851e2e343878b0d5d14a6343865e8a47153ca0183c280871b7c73f85290086074449181870a46316a491c0cf0bca068c491860d226622da491c0cf00aa326caa384148a47033c2f280430dbe1ca4294834903a2296478b89230a4618345ff8b73189a1a7410e8b9327d2014ca0789af0346120c1bd8379294a4ed408f96152122557a291c1d10692010c2948923019e29642f286df0e52149c8c18c4d16421a749f4940f135e148c24181a3034a52941bc813302b61dcc5f54923819e179436f872917ba183434e8b9327d2014c225892297bb033c2f286df0e52460c34e93e90896148c491c1a302ea248a5e3c51306e514a658c852896131a0432f4ae98df65302570c07f01020e0a294c529019d21c62a38c6e8dc3046c02c45298a52320c02185270c6a1794294834903a21b7c39492f30d3a197c9f4954710e21b84291c60d00aa148a438d40f08963c5c0d181a502ea378c0c3837b06f211646378c91165a04f4570918315d245dc88b877310e2422486d8e1a95c33034570877307120e2c8bb8b0922612eb62a38c7096131cbc58448f1810623c25cac5831bc62cee0e7837e8a47148caa245298a52033a584d0191c720a6c8424a95834248c40d149d58a8e167a294c0430a52551c64d452980861b7c2948bc68dc3014c91c45298a5226bc2f2804303a21b7c95d865f0dc248e402993fc8dc3010c0e8860d2a8a01549fe45298c6a503c22583490e1222f442e85e50086074405980c30d0a115424184790cbe3c5c3708c0f13aa2e4c02981a302ea14a24eac8c7104622f442e860d2a8a015455f81a50346074c0ba922916751b862f2865f06921b8402181d1152a2e4c02981a503460dec0e981fb02ea0de49da8709118e208c45e885d0ffe22fc4ea9511172a2c24b199517245229fa584cb0307122c225cad63316cd2a56306954500aa06940d1837b03a607ec1bc93b506d63ac46578a952a2e2a825bdc0ab016e0c2257dc357276a0dca565c18516f5180e256860291f74adc29e43c5818a0f123c5c2cf05aa197a370c0430a4f1b7c9a340438a9a149c62d8349008606342a587250f16033c5ff81d3172a18d493686af0cda1a1c3708c4d134e07a40f188fb018e0e1cafc46e189fa2f8c57d854f207e5872293c6e1008606341a4854d0a961c9429380cf03a62e5431a8c8324da1abc3368c0d11f60e1ca48877291f74b1c7b5478ba29e0b3c16983808dc315340678043031a15342a5872506922964145914f172a26bc9f4866d0c6a1c24463882303a63c5c370878b043a23ec1e483c31eca0e1cb3994ec91f71c24463882317c62e44459838706fe0c2c18a94ed152a48a4575478b8e12231c41181d30f162afc9148b2e8f172f8c5c888b3070e0dfc18a836b1d622a52370c709117a1ffc6078ca116ce22cc47d83872bb5045e05796408087) (ReplayFast.packedGroup 6 0x2ecea0a861897570c549df4b9b9542087413a82ae97271a0c9f44b8ba78a0a1caba4b658c6242d23ecc1ff0fb23a9a568c46723e92b2e0d991da8b3b04fc2ce45b38e9e16ca550c66729b52a6e3339456952b033496c49778e9a25da545c54b1595050e0a191a294a30b348ec4a2d8352458a513c6131dee477412b49fb8c2648bc10249a9888600fc03549a78fae1e0c034800504a926960a291f5087a448c46880110006392a4d1c07720a525f618082fb018d25de377874305c24d4a4b7c5131ec5248e28b8712882b015420a491f81ce47fa482c68f279523fe16a8eb88f330eac1d480c68eeb1594a7b47738aa622b2353c08f27c51a6e09b835a8a4f0d0c36d450b8db24fda010c07f010202d405b933d00410e4636280350232060c2588390878f1514601438f8a8a32521a4c7b70efd0c962a5879883a307cc9ca408b8a8e30c2021c50b2c29005e31a808b0692005c021829103a21b7c3948e7f16c60c9411b82350d520acc78b838f030e068c4a5803107b50e3e1b983c70a320dcc353860b071e149a045c0170a9a14641a4854b06e6010c14881d101160acc78b83c7071e31345d543c78a32316c4fd438f8a320dcc90488bd10a2587498c8cad15062ad4b128ab68117005c021808b046e08d45b1854b12ea0d242a690c10a320dcc14881d1054e3c3c35083c7189a0e3a1e3cf0f05ca087436f86a10c120e3c5b98bff2236142ca1d8c5a871f416c85590331c4642cc16182030c8e4c72045c38f00862d8c00b854d0a32152c1a483730522074415a82b70c1a3c5c17286ab0dae0f1c0458527989a2e2a045c527070e0dfc0c8808a8a4f1b8c2a5854d1f922e6c3ba8a2d144d0e3e0218b63002e0d240e886df0c1644d4658854b12ea153428c837305220ad415b8f1704fe0f1c1c78c4d148a40cc7fe8ea1022609b4546438f9e2e1534045819d133a324408b869b071d0f1e28c8c5b20d90e3e78b854d0a32022c0ce899d192207040df81c3220e52947af408b8a9a14640c6837b06f20d745888e4917760f1c5f18bfe802f010c0e8808b056609fc47f8f17002e0d241c78bbd1246320c3b98527157923fe0e8804301160adc2a6872516c6182c30480170a96320c4ba82b304fe08dc1058f17134e0d2447f8bbd15421dcc3578abd022e0eec293d06504de40a2045c08b0a4d1e667ae83db0069022e3cc86090d420d2402182a716c6152c4ba854d002e320c7878235046e087404582fd060a269c0e888ff177a1dcc482802d095e100c21680c7191a05fc098819d070605c4087830b16c92416b048a9a91ff0d2436f836b17260c545ef4799869215342a5808b00860b9400b89a703a218342f38c0d0f32320c6378c650aa6307a045c60b008607440458324878f3fd470d84c91bf1022e0218b6303a2005c1a486df0d561a8430382b50a82320c6068f17080a0bf418282e505220f1c087819100aa10541f88bdd177a022c3b98abd291e1324267837509fa4b5a1e3c54d0a96320c6068f17078e0dac3b9808b157a13241bc83bb0e1707040ce44c984da40a21e3c9a7062a4ed41c383af06f237cc0ce81d3078e20748758f6b09922944a3244c9a2ba1ba463d438f86d62a5418a84c8864b149c15b401780861b7c73f80170e520d240e8870b0d520acc040827f1e2e2ef4192818727be281464581a10aee1b4c48f8c8c864b010c5b18975002e0e3c38581d106921b7c3948237046a241435482b31e2e2ef45f9827f043a39fc3048705117a1ffc4bb8f17177a248c0408325135223fc60743259e2e2ef45f987051212248c4b7832492470de41dd81c103410c96040832511ff29642578403085a32340d08f0906f6137436d4325917a1ffc040897d16ce29642578403085a32340d2810f064a1b0447f49058c160e3a385c0430dbe1ca41a481d106d60c5454a86a905663c5c264c37927690e3e00b86df00861ca40e886a9056d0cde2f4838e802f152c0218b6312ea005c48283490a9a07444918237046a1c2c15982e51e1e2ef45f984c9066e010c0e882b3046a08dc5b18349134626a454544c98a9a152c36b85e709922b8479349a3808607441598235046e2d8c1a48609151625be012896f13462692545ca8b005a5822545c2fd043a2a6c2578403085a323492c817f070606741c0830b021e0e1c5454a9b8d8a00d40c18ed48e17248c10e89050a9a3c5c5de8bf30e0a22f43ff870b12ef2dccaaf850a8e170d242a6804316c61c9449182a7120a3c5c5de8bf30e0a231443b86091d4609fc0408235046e087400b854b0a8225dc4d48c0f18e22a84357848f022e167c2cb83bb03a63c24385810f03222a6c1bf83bf061632dc5ed4aa181024a8c24480c307762a824bbc9230a9a010c5b18725054e182475189051e2e2ef413f8081046a08dc10e80170692150436f897717661abc08b83bb296229642578403085a323478484dd0e161b6c087830b15a253b41c48b589767020433692a3091222cc4b783871543321c52c49778a9a1c9478b8bbd17e61c144628877117a1ffc751854b0a822d9c4bb86af091e30148c38c0294b300d40c195fa92ef25f478b8bbd010208742a6854b0cda4a8c244897711662edc5508387061a4c64192810f0e16063464395fa9247005c021854d0a96074415a860d01020a0c2f384c90dc23c9a47fcb671766)))) (q (q (ReplayFast.packedGroup 6 0x71c1be4fd181c643f27e1c6d70cae0e0a7e0c6db06ea198a47dc58311f6031a7deca8114da2a8a296c52d1ce534ce7b88ae1019e1b5c6994ba5974a42da47dc0b9016a020c03f88fa9f5b0b148e74021805a00640104f99a74a06727a8c78d1e87477c6454f3f810201fc9964f278f7605ea760c08100fe0ec4a2c4d33810602043314cad8c1e10aa5cbd29122792cf611294d324112c2e38f8ed2961315e49714af58e4e1c8c28985ca95a70b8432f4a87887a34f253ec4f5090e13da51bca7519fa33ec06b8fe09467220447cc8f90d8218024ffc3cd20fd079e06b80d51ae107864ff8a3303c2079c27e810f0d8e1b2c7908f3909ee13d42438a3714fa1b7436f87230c7a18ac31186af09fa039c36e8f3f195a1b340f5836b075a4ed253ec72701ca57dc36386cd0dba3b0c1ea927d161529d667f86ab19e9297e6a086ab1a6528de27e810f02dd27fe0f381e102b628cc36f86dd098628dc52f850516e6328c4ff8ad294bf1b745b98aad13fe3d0a51bc15b0dbe1b7427f850116e64dec55889ff844a27fa519c1e103da079a517c6e723ae557a2e0ca87172e088c57a41e189fa079c087816b02e61c9c3918f250b820782507c26f1a31078636e8b73098613f40f3810f02d605cc09e87270dbe1b7408a8a2f06d63c941de81a5141e28cc0f0808f012228dc27592cf0dbe34ec6cc8d23055a08fc0d78d6d041248d41378d50946f016c27e86df0d8e1c8c36584f1146a34ec6918d9124760ab411f80d31ac20f846b68209087e0aec8898d511216366a51ac6df0825078636f823b1a2e34ec069908700a2350496785951a7a07843e38ad0946713f474a8727034a1b740b9836b0e4628d41f08a330d9a0aa41be4a35843a1b741b583cb14660de41574a338dbe28c42808f50946329d4aa08b3c941f3c9436e836b00b61c9c39185cb0b8a283c071856d16ad28be0f3810f09fa285e099816a941f1c8c36e836b07c204c4792805b0e4e17142b6914293f31b0419045c18b96171427585c0921709bc74545c1839a016c36f86c90d8e1c8c36e863d27661aac34f8633068a0b741f0836a83cf053c0f34207830e553a0f3c2070dba13f479384c3146e1b7450b86df14be27e4112890b0e4e1c8c2e081e71eb9170639387230dba17044ff8ec106de450c0f985cb0b8a0f841d193b293ff1b7c6bd8d3512fb015c984823e840f081c48fc505141d12de4be8a7c840f141425b84c3145e3c9c364891f0dc6081c52e8e5d146627fc51a8287161128be36f85051461247e27e8f21145e247c51c4a578cd6295a48fc72726aa4a5c59b8f6305c23ce448f4f8f83e617127c5c287283d0c7e20f84f0840f173c3728705040e22f418f88810c013e2622284471b293dfe16582bd1aed3dce00982549ed7034448dc91b19153d9e0db84909ecb035c4d44f5f841632d278fc02d1e3d3d762b885c48b831c9c391856d093a1702294c6c90a5129963338a649eb315fc9b34cad9e723c8436386cb195a031a7a8c6dd16e61b7c590822b1e974dec6514f438dbe1b74623d37b188d3cfe05580b909413cf636f92ce9e731b1c36581c3037e13d2797c6c70d9604c427a81c302d53c9e08787272bed3c963668ae09e431b1c3658fe29e3f1b7c00c841a9e2b1c9c64680c701c20692784c43109e53bf637e835e9df717ac32f4ef78dda597a778d21104e53bae0e181bd225d3b9611184d09dc30b74a3c43ff87fe14cc2304edd84320a3a52bc22b14ad0d2e36d863322f60d2a76dc28307053b6621f900c9daf0074984434b85ba0d2c1304ed3844a295a47fc48b11fd3b3e37b85810e8d3b36245848327312cee0e48b3a9d9712b44ac4ec1a8020dca0eec58f03b93afe26a947885e7399c13882f29d771bfc09984f69d6f55a4994904a9d5b154c83147078a021c1a751d0ef0a0a559a750c5eb16113a6634093989d2b1c9c0cf4e8d8592095a745c47520893a1e065806c8d6b154c875885b0d6a1cc25d2d4c728952a3656d8a8d045629ea583c22104462e92575caeb16be08845834aeb844a088c5754e67807a399a742c03d00d539f60a881451e3d39e613789a69ce7120ca3f4e6f84224aa2179d24f05e539ae30f86da9ccf09c40344e63807201aa72fc4792bc9396e03c80771bd13966235829b24bd394e0ff8254905320a43c84e4b839a440a723c0db262d390e10882d704c1328665082670212030409d4e41a756109471fc00d0026090271ec6690cf138ee23b846b0b2d386e9898e1a9c730b7c1334171826605c252bce390d66295a71cd5c30e0938a6232849688031b5429d853f0802589a70dc331066a06dc0924e019ea245726fec6f70e8615e46f3c48308b121a62ae817b0f6e21a2342d5370d0a19726f2c4570a71377e25884f697371744442889b173617fa65bc3030e6932d602b88f0995f1bac7664cada39211ec278476b851609fc067404b87d2012c3b54ca78cb203da650d17b04c9326e3159106993300ec07880d302f60d240354c978372124264ac08105ae031a645c46d07d6108a644c0f1035205ea643c44526a131362c681af23cd04a60dc8128983f179432f4c1d8d06197a600c38729f52fd606a806c97e317ac9e24beb8db20dfa39fc6d30da2061c39f93ce97c711ac0eb879297bb03741e44bdb830e0dfa5ddc44b0cb92edea828c93226d) (q (ReplayFast.packedGroup 6 0x1a8451b863c81eb04b406b802710821b7c7c380f505fa0c0c1198ab1027a29f466389a90f0e213424b846308d2119c6688e771d7129f60138841025a08cc1818ab1027a035c36f8057047e082466186a119a611ac96784971992212430991df23e2525c4644233825a210436f8f8701ea012c18282fd06060a4411947918dba29f2119c0d70dba3d6c83c813d0f220dcc4a5901b109a050424b8cf708c64a9a096c12d10820a9c01386df0dba18f435586a10c1e3a8451b8d651b6210e416382331b3904b60138ae70606012c07a8841025a2de614888d8825b1b7409e83731296406c6c0814f0282360c0968cf695cf1aac6664ab18dba0dcc6624a7d86e635ea420c02706060a446608a7d10812a1e36e950694fb1b7c1728a5f0f57110c53e4027855a2a1c01387ab08863cf469d47ab804e2a1c3d582ad05521b7c04886a1259e34ec69886c90cbe351ca98846b1a7e12361f48ae6804f1a8451a802688372ac424b40bf80a21b7c20d4027855a0aa46988d47058e1b2432f8a871a7a10f4233848f0f5601e403e80f505fa0c0c69d803f07ce2b9c69f848d004e02fc22d448d891a120c75c4ae79c52191c558c847107a113a246cd45156234e476180f709192ac636e81bb10f21df45584a87855a0b9452f47ab855a0b9406b8a5e81eb0bf418180f501a6032c68b921f197d03d636f86dd0d5603d43d586a10c7a2b9c1568d3b1a823cf45434ae78dbe28dc53ec4131a7528de3648291054e28d432f8d951ac2366c21e82c71b223f6431595310f1235446c987e104062aca3d5c0f500960c0c14887ab14fa2b9c6918a37198d2b9e1538fe30dbe539253eccc1108329f446c441b87e6106a3d5c0f5055a28d469d40f58d560bf41818291007e1eac42082ad1a82110c53e806b23e21e1c42480f51c5234fa07ac303055a29f46a082a9009621348678d45090603d43648ae708b903d628d853501ea342253ec6dd14f903d60d4806b19321df43c18cd90f6a1f1c026811d1c8e05ec6a180f502b233ba420c29106060bf435587ab007e012c3938b79199a330422182a710823f8c0358787109a433c6688c87091638a466584590a6a0682643d29b19a52de602586df0dba0c0c1488b79088610e431e86a11a8236c46ce860f054e359475082c7046754c41198da496f300fc36e8a371a824dfc3c691f1156301ac53ec13d2a0d28de46c8841827a052c4a5901a8f5700fc36e8d171a4e487c2218cbf26fe1e348f8806b027a0dcc68f43ef807e321a119c3e9108104ae36f830524b24a2403e8f8c80971b74181812b009604641b9417d85ca1a8453a8d0508d63aba025c12b0096034c0658d1f032a3312025c0230052012c92c812b01fe1b7c7d08d35007a1c9c366830506060a440be81a105520e0a0bec0310036046423186df032a07ec6628585093a021c6c08791109a126c22184191af5012e36f8fa11a6a00f409580fd19ee008c014802f0d8e1b3417e82910186012c0a28d1f1d8606541ac8d79198a098406580871a9a1e34136832d0faa3a9a025c0c3025603f467b80ff1a1e06c436f8fa11a6a03b4018801b004600a401787270d960bf40be81cf1d86361429d8d0f00ee1c9c36f81a10552357c20d8459040235ec6bf804b0a423c9a0beccf70d8e1b341ac8d7904c2353413681ff0f5504ae01180290e4e1b34365830505fa04ac0be80c682571b3436583ef021a28dc18186dd02560dcc36f8fa11a6a29f43558d8101ae03b4018801b005e0bf411943ef820a3a540df80230052496423183030dba04ac1b98d0f14fa360c3558d8101ae03b439386c7060a0bf41f781fa946f0c0c36e812b06e6406c53e8d830d56360406b80ed004600a439386c7060a0bf40a0814b19ee347c08292a7037e343c2318c9107df16ac26081a30552357c99e92271af104b60df91ec825704ac36686cb0e4e05f2095c12d0dbe3e8409582fd004600a492c8f2f207604f4018801b146e350423186df083234ec22183ef135128de36686cb021a03b436f812b05fa008c01492591e5e40ec09e8a7d0062006c017903f0467106423186df0dba0b94350863d146e08cc3be8e8524a226a421e8d510c563642119c6dd0dbe18f43078463238e20ec6c790450862183c36486c713ce0ca409180a3037206dc33e88db156210f41194ab18dbe1b746288ab1044a2de2822c60f1b36356c7f0862b1b45363e8dc91c704da4e24a46822f1b1e0de46b44a378c1e341467d8a37135218ac3be8cf1237209b4a46503f82560bf4011802924b23cbc81d813d0062006c67f903f0efa118c36f86dd08323654350863d1b62183c7f08d9d0902121c3158da51b5e35540dc82cb1dd940fe018801b0dbe1b7474292511aaa106431e862b1b2a10e46ce503b81ae034c69381671b013cbe01180290d8e1b2c4699299025a13ea095c13d14fa1b7c7d080ed0606350c01e8f2f065204ac0b78d012076048c8918783207e01ac06b86ab1b5940fe018801b0dbe10643558d97088636b281dc3290146025c0db90cb1b1a0cfc6ab4f2f8dba4bda53ec02300521b1c365830309fa078480d8f2f025a29f492c501b8dba0dcc66f501981ae4d3280ad223092d403678b8f0f05693f8e019801f21053f6e2dd85189e7b014479e4fd9a0f2331a703c2c71c0d3f5e8d288751fab00442114fd38706) (ReplayFast.packedGroup 6 0x2fb616084671ce6589c29a863f1b764ae40d981b11b7e37246dc8bed1b82184c135946697db0b0406e846706a22de63fc8dc695cf09c46df483989b620e2527cdc713f7057c41cc43f1ba51fe63fc8dbd2582056c0188107020a293c6dd8dc5036a06cc6ea8dc9225a136c1e68df11b9a374c83f80b313961ef421d8dd70af211646e78c8b23be21248e247f9835206bc0d68dbb1baa3724588813d02be13ac6e98dcd087e1fe48ef91f125051fe627284ed19721fe441c8ee11b8120e627583791b863734588815f1ba610fc09e88391bae41fc1de83cb1b8a09bc17c483980c23bd4003939080c311d4309820300f20b2c02d8cb913f61094137826d105a20cc8ef88351b8a36fc8cc8787218e0ca403091e3149e04f40ad8fe100d636f46e58037035206bc0d68dbb1baa372403f810509da139488c837707ee00d2030c0d300c236f441c80ed2581293e5888dbb035206cc6de8dc901ca293c8aa4621859a11ac21984eb09be183c6ea8dd30e5e06ec33e8edf10d6229213bc29304ed186e310861a95631d3c063890525424d9a53ec439087a434253ac58f1f51285e3358b2e91ab137426986da8fa7138c274917a8f4b3eec0a48ed08f2343a45f747658b9e18622bdc57b02d509e606991ee84bb11a480c418189de1b6a0bec31727ed05ae2a58180825b1d3c767412b81ae498471440f58af613e205fc6df2549012e0f08d82804f1b74181802701ea0aa4095837306d604f4194804b067e0d0405f80d30d561a8409690cb05860b2c6b4412d81a63524678812d1aaa356c03c81ab22462fb2096ccf111aa492c66d818f1a1502fe09583030dba0dac025833f0f220ca41b9813d01ea0aa40138d1b1a320b0c86580d70259012e3c8812b0dba0c0c1b9816b02be012c676816519ae03bc69081b702fa0dac194813d0d561a84693903b1a5a11ac51b404b82fa01e409586dd06060dcc0b5815f027a03d4013803d05ca034c0258cf9035a0b143508a751a0a11ac8f191f100d626a421e8cfb1e7a33f2025c0d3004e05f410083030dba04ac1b9816b02ca04f407a82910356012c67082c500f21aac3508ce919d611ac3ca91e323ca47c413c89a90c8e338c05f8ce6809706ac069802702fa080403c86cd0d8e0c0c36e812b06d60dcc0b5815f06be0174194813d01ea01f401e804b0dbe03bc46a87a722461d943c183e500d618f435586a104ba18ac01a80510f4a362c6d88d9d08ea28da3d2c9a9087a36420bec6cd0d8e0c0c36e812b06d60dcc0b5815f06be05943c88329027a03d41548027007a1b7c6798cdd1a36235406991230f0601ac31e86ab0c56359421e8d6282d71e4418186dd02560dac194837301ea0aa40138a1714fa05ac0c7817d1a1a33cc6b38d1b0f4a16543558d6482fb03d436e830302560dcc3c8802705520dac50b8a7d02d6063c194813d052208040be8d2119da1f4c683417d81ea1b74181812b06e61e4401382a906d6285c53e816b031e0ca40be8cf91a2236343d285950d56362a0bec027040203d436e830302560dcc3c8816b031e0dac194813d052205f46808d150fa71f4c8de417d804e08041488ab121a61fa4426817c956306b4013820106061b74095836b06520a443e98ee694fb0ca409e8157068a335c66e8ce119b6034c16290ca942f1e4418186dd02560dac1b9810f142d28de03c8fac8fa71e9c8f290d28f231e4407a412b81ea04ac3c8c2a90d9a062c1c1412b8f2216143e9813d1a3e1aac09580d31b0233dc0d581db23e628da095c05b0f221c9c3e9813d01ea0aa401387231abe347c10080d30d5636042e381cd0256118c24584871b0e35f453e843d0efa3a123e9c79101ea012c393872305fa0c0cb228d1f2036052c74a87d30b961714b0792ae8fa7012c07a96450606347c80d80271d2a1e442c287270e461aac2e381c909b633dc0d587d3004a15b409547d38296034c9828e848f2303d402586dd06061e44b22901b03c214646c147919a3e034c01380f50552357c100813d0f2209b46a686ab0d4201746c08d8708d629f43be8e85135210f43e98d7a94fb0b1c03c82910fc221e413c81a7035e191c0958d85090635fa51bc6df135221062098d7a8f23009c01e813d1a3e034c0348787109a28d43c88d7a8fa73cf46be47918d561a846c08d8708864a6a096c6ab1a4d03d6013803d060603d409680d70f2201ac3be91c71082331455886dd06d61f4c1948cb9146e059c0af8cbf11aa32ea51bc7d31972078466747d38dba0dac1948ab102ae48c465d87d3197d210607a879116f11f4e0d581268f2304b406b80f5004e00f436e8303052204f41b98ab1010e1e348ef91f100da09b46a686a1201a18ac6c3860f1afa11ac214412d8dba0c0c096813d06e61aac6c0412d81ea0a44096423388ee21e2096c8d915cd03d601386df0dba0a4435586a10c7a183c07a8ccd1b6204b46aa862b1b3a10e42098d94825b032c01e826d0fa6523207ac6dd0dbe18f4350802700960c0c14880d70886111c21e80f5025a08cc09e83730f22360c6be8cb12036137c0a08cf684671b7436f863d24a208cc31584131b2108ce36e8d4d1aae0dcc1b5816502be059c1948cdb19e24e7468c412d85221dfc8c9907881eb183c5588cd3199204f43158cc304da49448cd948c804f1b7c36e8027108204b424780f50886))) (q (ReplayFast.packedGroup 6 0x9841048cdb159641ac6eb4125824a071c6ec4d4988ea375a66dc1a70182336c78082631e2e099c6df906b1b860ca41388d491bae01e41638dc51b72371c19f86ab209e37446de8ea701ae06f46ec91ce99b7069c30786250c56375c6e6847519b636e40e581c5039a06fc6e48dbb1baa36f4166872f00ee034c3cd4cdb8c4a375c3158dcd08ea336c0608261041236fc6e390850c720daa842cdc704e237141ea83cb209e36f266dcdcd1bae183c0d38329024e1ebc41a8429085601940068011239e0b341638cdb1b91420e06092a8a0e3072c8f5506f834e08246df803d20d641bc6e481c10396071c6de8db91bb2034c949506f8422084c1c3906f1b7a06f41c2506f8422370c104906b1b7e00f406980690f0a1fec836cf1b0c5941ae6df82710c5941563d7883508512b2e5658f739ba638540a881bf1b792b2e7b98acb1b793dce0608cb9028a36e46e38f731b820d1413382610c5213548bd4f73a0d605146dc84df1b9a034c0d381cb1b920b340e28dbb00ee478c3ea91df20aa3bd421580671ee541563099054959741ac0df81bd038236e46dd8dc91596370482988dca0d711dc8318dd5039a3852831c47508ee373482dc4d71ba9415626f8dcc959705146de8acb20a7035406b8d671b892b2e0e08dc9059a070c6ea872f08ee06f46dd8077034e030494f879d102e206c33e860f04ce3c5c1948acb1b853eee1948e431b860b1c03c80c104c208246df8267231211d47dd504f81a637240d380c1209e0ca47d98e4304ce36fc6e1862b0c4a09c46e68dd71b8a11d46b091f11d0a10f46b3504f81a637240608cb9208a36fc1388dc50d42375c166904f1b9a18ac1318f171b861f4c03c8dd508ee474a827c1a7059a11d443a91d300f200346e1842b0c1e3c5a822c0d301820824a418f011b9a183c3128dd708ea3f8474b8dcaa07f492c6dd503b9cce36fa80dce4300f2370a7f1c6a51b893f6606b92629f7718ac6e64e95858e375c15d8dc50c4a3a5266dccdb1b853eb615f82cd1b8a375c074847f24f93ea630792669df7390c6e14ee185a23c3c1338d491b7d377607292a6889f11941f4844e99930af43164ca98d3e374245cd31f024d19c61fd84328c5b1a846e246219bae11ac06e860f057203143108db9036e1f5c6e082d70c5a370c781886d0cf219f4323872f1b9e37546ee84d70ce11f5e0db832d0eea478c8e687d5001e09623bac0090016495a310c42f0c411a5603c820304de524a338c4eb0aca36e429a8dbb0362376428d8dd30c722b2409e92fa8217375c23a847708e237346ea8dcf09ae374c750912b0aca15e431c8c5b0ce21dd462b84ff195102f66dc81b91baa06c46dd860f0406374c3eb8dc905a637141708dd70df6031405e80b7197213dc21786951992373c32388b91b7e446401a810b0c4d1f5e15c81b7065a09643eb91231dcd1a5613a86951df5394e3078dd30572015c6df8e1501ae111c742877d23723b846e182d71b8209b47294ee19b7e183c13a8ee11b820b446e28f8d85620a4c1388a6e9eeb39dc0ef4f5b877e21e43e0834504f236e279ec1ab035a3cbe6dc83511b913c9e15d829305e93b8610082c304da0952767c0e91ba2119c2348cbb1b993a560728dbd01d2374406480b11d2a37047678ea704c53b468ce92469d9f03240748dd101ca36f474a8dc101623b446e68ecf04c53b460728dbd01d2374406489a49d9f00cc05984329d4f32e423384691b9a1f4c6ea4e9580f205140d582c304da432c8c489e5065211a42358dc71b9237546eb83cb20fd39de09e81451cdf04ec6dc4277857609da703c46924b936c66e391bf1b7d369626b8dd29b1f003c12a4d7f8d5637126b3c6ab1ba1359621e843f1ba2169c6e94d63835a0afc43c4d6180f20b148f14d5f857a0b0c6e2928d1b8535261368d459b8e0d146e04d3f87ee3dd269ec05d1972399c0348dbf006e082401f803507ee372a696c1b71a4f371c1a28db89a431a846eb4d1b85720aec15e82c11b8637047378dd69a2b10f46e280dd04e200f4036877d236e34546e08ccd1a41345621e8dc501ba09c401e806d0f0a1fec3be91b71a2a183c68d8d219bae12146458dce9a37371413880dd05823c5c17a8d198526370a68ad26f1b9e12146768dd69a23272c21e8271007a33f2687c3cb1b8d342e1bc8dc29a0f07044ce4d058e5e3b7a67ec0d700d933e606e849a99e733346e0820901ba228c8ef886d08ea33b43078f171e02370c16e8f031b9206dc6dc826519e30d146e34ced887a33ae23a84288fd3191c15d807928560a4c3f491e510361fdc3ca8e07071a0bda673cfb31b7d3386163946899bb0b3c18483ff850e03dc24183fe99b7390c66cc33f1b8d335e15383c4906f01e441b4cd39b860de46dd4cd189b636e2667c61308ea477c3ea842500260812666c0dd059609bc665c43d1d1522e613582931171332629a912a998b18fc33c4cc3857a090490190fb03fa080c43682911b8619e41bc863f06ea564a660c1bb0366375429a8dba997f36e465dc4eb1ba9321e000800b24552fb66dc8e15233d07d623381f51146477c21283e500260f9c5f68dca83eb120c041805d034e0b0406e84670cf219f431f872b190e10948ef884909361614b138de3006236ec0d981a9036237246de8db905ba0d4406388ed03ea04ea643c3e52c4d) (q (ReplayFast.packedGroup 6 0x11423dfccb90df639aa228c02f04c1043608682b9005e11441304657a27a373a228c10d08a2375c166904488a3043415c802f2551043615c8023005200bc05d8dc1057a0b0c6e28dc308a2043492c828e821b37041618dc3059237241bc80310052008c00d86c50596375c0178cb90cae1efc6ea84b1298613b408647bf9b820b0c6e182cb1bae19646e782c91b920de46dd82bd1b8a00a422880231d8636f46af8dd1014e028c076858f0a4244f4a5f87be88a337041658dd7090a373c2448dcd07d6122c6ea80230586370c15e8dc505923724053809f01da00c400d80290d8a0de46dd8521227a1ee43df884308a218fc76a8dbf03fe00f43b34d5f8596375c05d847f1abd2e5e3a186cf0cb923b62a78cb913b647ec6dd80ed020e12c426f84e11b9a1b6c21e88ed1b9e2e5c64548eda3f600c41a082b9210637141e588ed210a55a41b85085890a195632a845aa1070b0415d8dd71c56370a81dc0a303761fe41a08dc89f53213467c4c59a4b633e212ec58b04b9312e65c87d31baa084c10a88d51ba6084401984331bae370c163807901ae12046e786650c8e1dbe2c5846b088e312c94b938318b2310c24d855b0edd3ca60d78e06902b11ac23a84711ba237346e7808311a50e5e3958dbd03560ca406480ab1b8a0b7c05d814501d6371c19f8dc91f5a0efc1cb88150c4a47c4780903a9dc305140d5800324693b460db91f101ae35846e1877d001221e41648dc10c4a3c5a75fc1b7028a33247688cd181ae32e4035843d088e37346e9844111a933260db80d70002001c001803d024636fc3d787a91e1e20d430788c91b9a18c46eb8bf588d60b348f14acb9b9206dc6dc87f9067a0df2559c26f17e9279623380d71fc2051466849a389f2146c2ae4437886e3afc6e04437807e0f9c23a84370c1e109441a878723be13f43558dc501aa09c4160806b1b7e38548df83451b92390c3fc8d611b8520ae069815100d51e5e0ae91ec825310f423a8129037606e40d78dc91b7236f468787970c1e20aa3cbc43d08ea1e5c415c0d7017632e44ce815d1ba6162c41547978c2637041a88fa2825310f406b8475058e01e494f88790f3a448c3be883513461e5c3098dc11e1e3e8c6df8329007a01b47708db91faa04a23cbc079058e11d406b87969347035c3ce88351f51237621a91e090eb0b1c55941259e2e370207ac875084502ee07a89e51ba2035c46e8dcd0176370406184470886374c6e5910709ae183c31184df1baa375c6dc903f15960b2c3eb89a31b92071c6dd40f593ca374409284691baa23746e6846501ea373a3d6c2c90fad04963d68dbd13ca374406b80bb1b82049403b8001001236ec0e281c71b7237240a28f292711049605d8dc12106375c66490831bae27946e880d7024a02ec6e081a7250e18b6137862ca10727946e880d7024a23746e680bb1b82069c56582cb23c64a1c8f8826d135201ac6df8dcb006e336e30592ce8f5b27946e880d7024a02ec6e081a7037e06f40e08db91b7637646e4807705920cb494391cf04de2b2c124cd211b89049630788dd1b9a27946e881a7024a503c6e7807b0f25049605d8dc1059209441248dc90f5a336c092506fa20e372a46ec0bb1b8223746dc81cb1b920b240d381c51b7601dc4f28dd1037e36f406d81cd1baa10f4703506d886a4c9a415c82b085123764f28dd111ba36f4835c46701b6269246ec9e51ba2119c05d8dc1037a07046dd8dc901ae237281fc47320d637324f2c9e51b9207040e581c71b7a36e46ec903f209f448c468503f93ca37240e78dd5038e07046de80d3207e37348358dbb00ee069c827929ea0d711dc23790559bae3eec6e7504f8176370415e8d7ea07f27946e481c71b7601dc0e78dd5039636e43d680bb1b82069c23990811afd27964f28d7e9f770fe471749e593ca36e40df8dbd01a607146dd8077039a375405d8dc104de02ec6e082c9034e1a7c8648dd704661fd24f2c9e515963dce34f8dd693cb02ec6e089e51d7f09bc6bf49e5817637040d389e501aa35fa66dd19d00e1294626f8db88f5b07040e58dbd028a36e2317c2c105f104d606a8e66824b07040e581c71b7a40fc6dc40bb824a030465c80bb15963dcc6eb8dc7068a099c3178ebe817702ec09281bf1b7a034c0e68dd50396372466d81a7018201a43c291f10ff604d41308e430412370c6df8f1b1ac2371423b84691bae1a946e8413599e2049205dc125018202ec05a8cb9007a00fc6df8dcb0412098c13086fd069e04d469f412599b636e45288dd7024a2b2c7dd87aca08b33646e44ee78c56098a092ca511bae36e466d81a701822b2c3d680d3024a374c77391230f0601c4034843f007a3734a418dbe94a3420c8228db9028a41ba3d6cdbd038237240e18dd5037a36ec060904504c60984841860f0652375c8de87ad10da2942822cdbd038206f410982110709049666d80d3028a41146eb9083041208446df8dc3007a01a43be8785238e1fec092906d1b9104960d38124a08b0514831904f007a41146df504f828a336c7dd80d3034e413c03480091e21413e5658cdb034e034c7dd92ab238636ec16681c71b91336e66d904f1b7203045658dd71b8e41ac1a28fb2a09f0304827832919b62b2c0a280671bae36f483581bd038608247808dd91baa2d943078dcd025211cc82a504f8182) (ReplayFast.packedGroup 6 0x3a416880bb08c6205493e80191bad23c6162827500f22fb479e80d300ba008c1728cad04e2371c6df83451eb608246dc84631976333c0358cc31b96015c4784ccf88c601740118037007e372c478c8f11936373c2368dcc99770efc65d4cc38872111481f8dcd20b6374a65dc7830f8e09e2656cbed1e7a0ca46e280d5004633646e483bf195a371c1a28347067636e469e8ee11e2132b603f945897db0514693490b9f4603946de80e91ba211266e3839786520d1419f833b1b723afc6e4426981623c046df87850ff61df43f08023121637241cb8db9068a22a413481ad1b790e5e3be87e1121637240588f011b7e1e143fd91c7036e1124134c0c901620e5c13490e71d4e370c4e58f1b1b79242e0588f011b7e0cfc13490e703fa09dc6e148e9807a0324415806d1b7a09c40728dc491a713f4011813d1c2a47ec6e3484384de0af406a8023017647c43ea8071040a04f470a8839865204ea3e6cdcb007e111c137812b0f7f503c6e7467f9b7206dc5f6412588ea374c16080d5087e04946e180790cae242c6e046579ba610fc8df8f3b1b920d146dc8e15036e3f5a092c2c101aa049478b826f1b811956a07936907fa197230dc43f088a37348848dca8ac717943064125887e3a2c09244e182be04ec26a84e11f2114be1f88e2e872f439c4748dc31b7e01e4162803d23850bce168861a83a31f8433680bb05ba0bcc6e1864703a2373431594831b7e50ac6e282630056312c4698dd085e711c478b91b70c1e18ac2b18dcc83a311c41f591b7195a191c16e87e104c607f413e409b835e3bb2012cdbd013600947f1409b803202ec17982d525310066011802b003200b40418dcf08da37343119486804b051404d80a5004602ec02e805f1b82373446587cd04de11b401283291b92373c038907f0e821e0c1de81d10f8e37646dd8f750b0a195a179cdbd1b8a195423180bb018e14bc6e0867f05e60e5c9d983291b7a195405284630176160c3df851b1bb236ec92192468fef0cec6e342f39b920efc32a81450136029c7d98dbf0c4a0bcc8738d188f7f32e43fb467f9b7a14bc6e0865519721d0433f87bf0fef378c6e7846d1b9a18c43e982628f7f376432b8dba8cff02ec9d9452f8caa02ec46587cd1b8e0ca46e4907f079e14bc6ec8dbb2766195e0528f130a36490c468452f817632e49d98f130a5e1ca20e8c1d11bc5195616f82e11b821f346e440238046060c6dd462d8c2609bc04bd3ab1c7e10aa011c0290046025c0ba803100361b14a3b461b99b209822b1c3eb085511866e48df31b850e1601f812b28e2373a1a9c0d51352326c6e54181830201b2102c26f156606060028252821b121c2408dd50a42373a084c1fb1b79025e0c080971bae0b6c08282e10211025e0c080971b8a041416982cf0213041c1c24097812e37046e38107021200bc1a287bf04c9025e13780d506a6375423b8097020a36ec03b810d23c6477c901919908c2373430994a7040911860c080c50212041c0188cb90c4d114694392630c1e00fc83743539086035404b81051b7601dc08691e309d6373441c8cce812f060406280b1020a36ec08680230052025c0da81a9036637546de8dc922263b0c16e8dd71b8a370413784eb1b9a20e47454181820a36ec30d8dcd030206d465d41818052008c05d8657018e06046de89cb06a6375c6ee8dc508d618b40648d5f1b9211446e081051b7601dc2308cc283030d4c6eb88430301118630d8dcd0cae00c42304181820a36ec0d486570c363734018818108c3183c219418188a237040828dbb00ee043401480230176195c06380c9253e1eec30d8dcd0ac6373c3168109020e03b40188cb9106e370c0bd851b08c2196c0c0461b86a6375c3168029004602ec32b80c7019211446e081051b7601dc086861308ea186c6de81a9275652a230dc0c91996272a2b1c3531bae11c401480230176195c06380c9020a36ec03b8107021a03b42b18dcd225a19546ea456386a6375c2288dc10c2619fa1a9c1050212041c65c861b06a63f0c36d43538ac6195c05d8105020e357c6e4861b1c82373c31680290046031c0648dbb021a03b41a983bb077a450c6e282f90fee1edc89e84ed1ba9390632c83828c37158c32b8d5f1b9204240838cb90c36424a33fc62d0052008c05d8657018e03242288dc1020a36ec08680ed08da19fc6ea8e41035236f44e5843d0ec5390641c8e408cff01dc32ac1b5253e1eec89e45638052008c05d8657018e03246af8dc9020a36ec03b8109020e04340188cb90e561cf43a086db1baa06d432a8dcf08de148494f886b0ac518b632b8109020e00c465c862d0c4e3732316c029004602ec32b80c70192357c6e484511b8204146dd8077021a03b4018862d1bae184c13784751b8a3b0c0748dbd1ba206a46e3929f240645bc1a083cb0f7621b46e787bd02f61cac28d867f0c7e1182316c4510c5a370276ac3411b8d39ae2418dce8caf414c2318d5f1b92043432b8dc70ff30d043fc465788c611446e081051b7601dc086929f24061eec43686571bae39ac24084831b9a184c66280f69cd704146dd8077021a118c2288dc1253e1eec32b8dd723c6477c0768dcf227a3754243847d1b9a3744309926e8caf03b424584850cae37526afc105070e041c1bf4843820e041423b84751baa44b46e6445199e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9ca15412b82120b5c6e182df1bae049423a82dd1b92018406a812b0fd236fa095c2091d2d04966e584390256042416b8dc300c20b940928f3b1f1a36fa092cdcb087200fc095810905be375c23a82d71b8601e416e8dc9057201844788dbd04b609c46df8dc72662049216ac5bb2229096e06a8d2d24c504ae08482df1bae11d416b8dc300f20b746e482b900c20354307861f04b60b546e783951b9600fc1f3843902564e7a1cacea11cbd0b566eb8dc300f20b94225864707d619940958aaf0872372c74b8dbf05620a4e1498a788257183c23a80d5004602ec65c82711b7e371c74b8dcb087210dc2128dd323be13848f181b71b71042602e806101aa02ec0848dd123aa373c03d82d51b9a04ac23683eb04e21a7c6df8dc71bae3c048df8fb3068a0b043078dc91b7206dc3b842d58212374402e80bb08f6031c016862b26d104ae0848dd100ba02ec225812b1baa11f464a80c71b861a7c6eb86470d3e198449b412b821237440308023017604ac21f869f1ba6375c16a8cad035e06e46de8db902ba04ea16ac2c107d611b403d80d523c6477c21582c101aa4ea43fa877d004602ec3078f011b7e399c09e81d11b7a2fb473b41d1858247e48f6412b88da01ec0848dd100c2035434f8dd7058204ac3b492630c1e00f47808dbe8257008c05d8cad037606e46e48db903a204ec3be813d00e104a60958dc68213018405d8cb90212373423381290c1e1894314861f1bae0b0416a839504e236fc6e38cf3237e3ecc1a2867d0cf2372419d8db90c7e1cbc36d81b71baa45bc6e784830a661dea1cac0d50ede00dc003803f007a23246e58dbf1066182c10487fb24a608f216ac77d236e33b2094c1091b9a018405d826319765172084c62b189618ac05d848928b901866e280611afe37440848dc105a218ac3e941099afe37446e2806100be02ec1cb810908d611946eb8dcf05aa020c06341099b8a34846e283950212370c1618d7f1ba2035c296807923c61f5477983290f3a21bc1cb8dc700c2017c01180bb0252373c04180c705a637241968db90276057c2758dd31a0a3752094cdc5072a04246e182c31afe374406b81290a5b0e5c0848dc304060b0c6e38d7f1ba2035c6e2806100be0e5405d80a515960b4c1e580c70d420c240418dd70522373c3238ce0872f04246e182c31b8e35fc6e880d71b8a01841ca8463090e12042448dd51b9e375c094812ba07606e46dc41298c8e01e49a541098212371c1368dbf1afe374406b8dc500c2017c05d92890fee3a44243848109120f541e58dcb1baa373c6eb8dbd1b92110c03d82cb035a381a084cd7f1ba2035c6e2806100be0e5405d8dc702524a240848463090e12042448dbf1baa373c6eb81ff00f652341659199072e0902094cdc71afe374406b8dc500c2017c1ca80bb1b8601e4161822f0faa46640958129018e118c24392031baa0e5e81d94751b7104a66e18083126a04a46e7412b9b8601e406b82d505a6375c6e4846b15962fd2094c61d0c4619946eb8647126d04266bf8dd11b8a018402f80bb25123a442408dcb1b9e00fc221812a80c31aac6e683951ba2035c21e846700c2373c93791df1092125a030c3970176020c93e8dc11ba237343508dd70596332c1368dbf00c20c0c736914280c31a846eb8dd10d5232e439482cb199609b46df87f71b8604a46ea8dc708ce10f406b8395017614b46e583e71fc2018409e8e150b42279408447f7859e52f21cbcdcd072a32e41cb8d5f0d421aac6eb8dd110ea3704220900d1a4e18a46b38dcf090637540948dc319ba1fdc36d4d67887a035c93791df109238a243ac29108c60b2c665826d1b7e0a9c6e18129040621d2665c0d71995357e18183969a4f390c8c682b494a311246de4397872a1a846eb86ab1ba210f406b83c508c6008c05d8d271b8229446df8dc707aa0f2c6de8dc9072e06b47218e771b863a148f88d609a4f10f423182cb1b8e0f541e58dbd1b9206b48b78dcf09063754867872f24e6212a528d2551e1d21d66708dd50c8e39aa3b7c43d19f90e566b383950d42375c6938dc10c263734307940f1b9e11c403d805f0596008c05d8cb901ae1dbc16792890612121c15386a91baa36fc394826d03fe00f443a8dd314a2478c8e187d5027a094c4ce83291a1f39dc6de4a51835e06e46de8db90b6a520243ac4470b1652223b7c0d7072a1a846eb8d271b82184c6e6860f281e373c238807b0596370c1018647091a372c1f8910716720f146ea82910cc221d43b787e71ba651d4528448d88e2110c24643959a4e370430786a10d560bfc6eb8dd10596184c6e680d7017620541de8d3d281e121c6e78dd500f6343c6e4872f03764a7c40b83949a7b017c063802d0865349e30780bb05a25174693900d0789349e7d18f17283d346609e813a9a2b45ec1314ccf8582478a41cc467086a4b9a0c0cdcd1b820af406b8463199a375c242848b1b9e375403d83eb087a46d401180bb037236e46458833106a46643c38071030204f441c4cc3835e36f265dc2e5041234546df4cad837206ec79747d38fa61224625cc4b1dcd1f4e48580bb28b90d4e05d848706a60b44485945c86a7135c2438cb91b8a13ac3e98db91c2a0d4c3be91c704ca098c19482dd024e06dc6e448f19b8e23c46e282c500f22fb40698329068a0e5c6dc8dd123a6) (q (ReplayFast.packedGroup 6 0x51e202fc133027a371400c80c90162017c3be8e6719cd017e099813d1b8a006406480b1236e371c4fd8fb31b7e09c473382690c1e10a423a86251bad016e23991b700320324214842b087a00344e58cc310f1006603080d500b6373400c810d00be121c0948dd480bf042c6e8805b1b9a017c03081091b8209bc06a80bb025637246f98dc303a2183c11791b90efa02f426f8dd311a64c0a05ec06102123704137810b1ba202ec02d8dcd00be04ac6e48df31b860744307822f23721df40c08dcb021a36e40d881b91b76375403f84e309ae031c72980bc83a304340858dd100b6373403081091b8207446dc81b91baa135c6e991070f9907460858dd10032016c6e681091b82018426f84eb1ba63754223858b1086212467c412b821a016c0958dcc821b042c6e8801900b6373403081091b820af413780d5021a372c01f844324c6321c03d860f0f7d04360e88dc30102042c6e8801900b6373402f80610212370415e80d501760fc408691e300f6373c2408df3018e372416d862100b6373403d8dcf0902441a086c1d11b8602040858dd100b6373402f8061017604342198df3018e372416d8620821b1f5403080d5003204246e082bd00b637342408dcf00f61e543db826f090e375477687f505f20ef406281d11b8602ec1018dc904321cac1dd832906f2094c6dd800f021a05ea10cc0610212370415e80d50032016c6e684811b9e01ec3ce881b10de09bc0858dd10912375c87d8291090e375406281d11b8632e476f867b1ba618fc26984dd1db9080e03081091b820af406a801900b637342408dcf00f61e74437826f090e375477687f5021637442448dd705f20ef439790c91dbe15846e38dbd1ba616140b38c9083a3042c6e8801900b6373403081091b820af413780d500f2080c41b8f0323c6183c3f391f10302372c1f8940f290a373ca4d8dd6830300fc2218cfc82171a7c02d8dcd021632e498881811baa06bc2df8dbc830313ac2d7908c8217042c6e7807b00b6373423d801900be01840848dc1057a09bc06a80bb03a220dc0c0846083a301840848dc1057a03540858dcf00f600646eb93a90fea016c6e6847b04de114405d860f2212186c6e58dd3007e137c8e18db9027a05140e88dbc8303006403081091b820af413780d5004602ec12091d1000a0ca419691c31a3236e2095c1b7037632fa085c05b1b9a503c30781090176016c6e6805f23aa01841728dd702160b8c6e483f9010611ec00c8dc1057a03540118cb9224e1f5c6dc84e709d608643a58035006e042c6e4805b1b9a006403080d50212370415e87d71b7213ac6ea872f0376139c1fc847b04de32e43138125127e470a092c023017604f409d833d1b8d042e02d8dcd08f6006402f80610212370413780d5017637cc6e1940f0c1e0e5411786951b9646e401f877d156611146e984df09ae36e40dc8dd48033016c6e680190216375c23887be821702ec02d8dcd00be006423180610212370415e80d504de0494095867f1b9237cc08540198302375403081091b820af406a826f024a04ac33f8dc900b6373402f80192225060603081091b820af406a826f024a04ac33f8dc900b6373402f80bb08d211dc2378dd11bae373c17091d48257016c6e6805f0176418c6eb812b1baa11a42378dd11b9e4754346940e8257016c26b8dcc824b016c6e684eb207e375202dc1810212370402d8dd103ea018415e826f01aa008c05d8763087e374c0958257065204946dc813b09b605746618dd4824b04ac12b81251b9201840848dc104de0af402d8dd103ea03543b1843f1ba602ec0dc81ab1baa36f46e38d6502ce50fa090c329004602ec09e81211cdd095e02d8dd100c203540848dc1057a09bc0fa869f1bae1d8c21c8dcb04ae1f6c40d8a271b9e331472f41f58c263dca0c0c4731baa016c6e8847d03023594250418180b6374403081091b820af413780d51d163dca095c0610212370415e80d50256375c23a862c825732a402dc41f00c204246e082bd04de035405d8ccd030210f42338dd70256370c04082db018e016c6dc825b11d64c02095c1091b82018413782bd08ce035421e87630c1e33346eb841f0302080c0958dc905c207d412d8db926b201fc6dd81b51baa1d0426d9093108618fc3f2827c84b732e40d881ab1b7636f434e85ac83eb04246e0807908ce10f403082bd04de0354980412b82123704101807908ce10f403082bd04de03549808467087a01840848dc1057a09bc09282530fb646e43be8ab3000e4dca092c1b71b7201840848dc1057a03541948b788213018406a810905720b7c16b82dd1bae370c6e48079024a3744235825b1b9a10f40958dbf041233cc149860f0cfa19e439786471baa373c74b81f511ba372a149c06101aa042415c82df1bae0b5c6e182dd1b9204946e8825b1b9a10f40958dbf05ca11ac03c80bb1e7623c46de8dc70cae059c72686af0b7a07ea12dc1251ba2042416b8dc305be375c062806101aa326c3158dcb281e12346e7412b807a09c403687850ff63c9a092c10905ae370c16f8dd700c232e40928dcd0c564da4a0783fd1b9e1994323812b1e762f7c7c18dc68257370c1728dbf056209c4149412582120b5c6e1807905ba372416f8dd70572018406a8475024a04ac6e78e5f07e6440431f8c1f082e330402b92031b7e) (ReplayFast.packedGroup 6 0x37320fac05b002636e4095805f003203248dc806110f204840d8919519a504ae02f8019019204946e281f5077a1e0402f8019019201a40388001025507d60928dc500be016c0098db90032018409581b1037206ac6dd8dd51b7a272c038877d237207d46e68ccd1bae41fc19491951a1507d600c80131b7206ac6de89cb037237540d88dbb00be02b405580231972138c0e881f5070a372a0fac05707e200d4274911883a300640098db9035636f44e581b91baa111c6d240718032004c6dc81ab1b7a272c0dc8dd5019201c421e84471b4a3732095c1251b8a004c8408db8824b017c02d80610247004c6dc801901ca36f40d580c920f9017e02d80131b720064064826f04da37146df80e901ca37446de81450356018443c877d00be000c8d2406180f201dc669405f803203244d4806b1b9610f43058057259e373202dc0131b72006406480b31b9206dc0308dc501d203946e88dbd028a016c6e0832d2196017c6df405b80c2371402d8dc9021346346df803d0032004c6dc80e51b7a05140748dd1036e032490b8e430426370c6b091f119a1018602d806104e209bc0918dbf04123702030c0190192004c6dc8dc9036e01848f187d50f5204246e0832d024a003ca36410980b6042401e8dbf0253082400c80b104c1042602d80131b7237240db80190192018443c877d021a372c05880230176470c73b8dbd1f6604246df410d807e0432030c05b1b92004c6dc8019016202b4011807900f600040058dc31b9e01846df820b196a372c091810d0efa46e40928fb31b810496196825282470064058826f04c23702086c0190192008c05d818100d2272c687406180b6004c6dc8dc904e201846e0832d1239018680d805b9b92016c0308dc0821300640598108817b048c8ce8e6680c3018403b8dbb00f6373c03c8dc3003202cc65c8f171b8e187c37e833b0db614dc4ac4061802636e40db8019019202c443c91e30efa1f048ef810d00c202f46e28dcb030209c46df94831e0237343078838821b004c6dc81b7003237444e580e91b7a37141df8278817b004c6dc81b70032032443c877d016602b405580231972123c0308dc501d6371c19d8347017a36fc084cd111936373205ec2091a7d018600c80e514a1017e02f887923c6473c3be87d50006003c4d4806b04b2372c21e860f220e373202fc01901d237440098db9019201e40048dc302463a448918dcb0f0626a202dc01304861bfca5b40138032032401180bb002603a40728dd11b7a01848db805f00b639dc0a88bed1b8e374c6e0834109be37246e681ad059210f479b405b8212370405e805f00c2006400980e51b7a03246e383411b9206b4164887900f2016c6e1405f80323b3c009405b8212370402d826d1b7e006400980e51b7a03a46e880c9016202ec7488dcb13521a843c38dd7109a205402f8eaf1ba5016e0848dc1017a04cc19480612372204c00c801301ca36f40748dd10192016c47a919523e2370c76a8dc9035a3a341648bf50732183c43c8dd70e56451423286591b9d042e2c78560821333c405ec013003204246e0890b0df602f2084c019002603946de81091b9a13ac6ea81af01d2374423484df1ba616542238ee900c203245568bc3133e091c43c410980c246dc00c801301d2374421e8ef51a4102f603091b70032004c0748dd1016232e4485860f28f2139c6e68ecf24cd018600c8013197201846e0890b0df602f46e984d522f6485c0308d44817b006400980611b82242c37d877d01ca36f40748dd1019202b405580231972111c0a888e9135236fc6e5918d04120d3c69f4061908a1df400c801301ca36f40748dd10192016c1368dbf1b8e017c6e9844702a220ac4d480371b963a443058dc3259e0b0c6e684671f2e1fe4565405f8032004c0728dbd01d2374426f84db1b9a375421e90ce80b7006400980e51b7a03a46e880c900b6374c26f84db1b9a375421e8467035e01c4030813d0592371c4768dc880b7111c0a880708027371402f8dc104de004c6e684df09ce13bc2758dd31baa016c3be8845017a374423484470b1633e205ec019019202b405580231972039c6de815100e2399c034861b1b7e00dc217916a80b7004c6e684df1ba6371402f8dc1057a09bc00c80c9017a111c6e889cb00b636f430d87c702a2183c4d340bd802637342758dd509be374c6e2805f1b82006406488430f8a212402d8dd108d2162c24d405b90ce004c6e684eb1baa137c6e98dc500be370415e80190192039c6de8151035e163404d81df1b9e371c1de83bf1b920d043de872b0ac2157c23b851b1bae503c349912a8027371402f8dc1057a09bc05e877d236e46e402d810903ea09540098426821302f43be91b700b6371402f8dc1057a006413791b90046374407584670846004c12983292582371a02dc0bd0efa371402f8dc1057a10f421f8dd11ba607d426d805b1ba902f66e2805f1b8209bc00c80c9004602ec05e813b027a293c03840bd9b8a017c6e0826f0032032405680ab004632e419486ff017a375427284db1ba610fc474806d00e236fc01f8125223234fc6e540bd857a09bc00c847300c206bc6de89cb087a1dbc102800726e61f6a030c0190192025c0fa8dd1087a018202fc0230176017c678813a80c34c04000876e80bf00640588cb90266017c6e684e709de))) (q (ReplayFast.packedGroup 6 0x2ca225ec71509791dd6256961a828703bc0a1477189062e523b4c66712291d8e3aa8dea8e5b151c396474b8e323062325c3f90c950f6e00d83da8e73587c50247358cd63f2a151c66b05451c4e2a28c488e17152c9e840f78c7e03da359c05322d51aa614a88c08d3b06dc9014695859a4912349c2db0cb24eea346c147250919fe3688f2a8cfb06ec397879a880f101c21f8a7c8cef2684851465785ba099a323d241056d18c640683308c5f1a247d7462d874232da314c57d26cd188618192410f3d186e04780ea8b973c5c1be45bda98e4572092c75f0a9a506409245ad8a9a4532292c4a524e214940878c728b4315347c745938b9e3bda2afc47f006d14de3ad953882471d74091452d9f7e051479144ef8df613da270c1af035a236a24bc6dd0de23b2c36d448d81ca07ea10dc28d0435122637983650a2a1d5438944618a9a172a228c46b28b50d661ac835b05ba3452224cf9f028a3bba220d161066110de1cd831527dd109e3739214884b0e8416bc2d72bd10f3e112836c879b223c77b439790a2282c458439588ce125a1b6c8b50e422214403836c870b19ac11588810ffe0db64fc85fe86a7173435994370cbd0d3e2a3966a868f0d9428a8f548687450c39a433ba57e198a196c33b0342061c78981a5065a39fc790851329a10cf60d581da865b0b840e7833b0342061c789832d00fe4ecc35080ea8677152c2a68f12865b1d040e782e10916444c6f9807f267a0684966854b23f90bce0a68e4685c7052c64c42df8f3204b448242d78ea60f7c1ee88ff0e890b0e7598ab885630154479841885270d84906427d8d063eba13cc47908b109de2228c4d23e620aa134c46f132109863b784671259096e0d0804d033d0966029921a84af09bc15e91c284ab4a8c849837c84a71a0c124c6f728f909062a9941a845f15ac0b54219844a07f41934213839e45f2108c287056908163338c6284071a045f842018d0e4c920fed4050c0107d6315940e83a3020c2418eb4838f3c740a08e9e825728f42808a44825342d432f41258ebe4f9a091c30307b9048636e86f30eb245b4ac3835907ba11048a9410d9cfa1e92084d61f002d02ee14f92bd064102b606c90fa814f0e24b084071850e198a037c343079e1ce41dd40618e32233a02dc469037621e201bc2e11d79009606c8cce80471c940d24019838e1c2a009c0db26b50016012832900b637040098db9000a0064011918d1b7e3a5477d40238046001401b8018804b008c0028019004a00de6e280eb05823dca012c05b1b8200140098db9003201846e480251b863a546df820905e500960308dc900b6370401280131b72008c6de81450032032410883791b764aac01b803d1b7e0a9c11c4061803203a46e8805b1b8200940098db9004636f40a28005014e028c06482cd1992375c034877d1da2164a02fd34306d1016e02d8004804b00140128dc100b70af41658248804b008c6de8005014e006405580bb004a372415f8fad1b8a37442248108804b001405380608047001400c80e51a363712002c01300320324002805b1b9a01c40118025139611a4235806f1baa375c6e084d70cfe371c4ff8dc8804702b46e2826f00463702012c005015a006407580251b9e36f402d8dcd002636e402f8dc1021a1df48e391b9281e183c6c788d0804b004c6dc847108de0092086cdbd00be37040098db9028a02b400c80eb1b8a01c4002805b1b9a0324034810d0006372c884860f209e39e202fc071003202c467380131b7205140568dc500320324733877d0fc2048402f8dc282431e143fd877d107602b46e28071000a016c6e680190192439c878860f1bae18bc17a90c9077a0a446e487bd1c2e1cac31f8676804702b46e2800500462b9a056c005003202c405d88151a4101c6002805b1b9a0ca40388dc1015a11ac2329054815b004c6dc80191ba2272c0748dbd11963712038c329014a004c6dc80190192008c6df806f1ba2272c0748dbd1b8a0514a4a8e6680df016c6e6846908d637546eb863106a5016e0098db90032119c23a84731ba2272c012cdd7004a3752011c209003202c413194830c4a35246e6400580b600146e0802300c333640098db9003203240588267231e36fc1388dc501d203943158dd11b7a26946e64023800a370402d80131b72008c09e81451b8e36f419f92e48047008c038877d0fc2004c6dc81b11b76016c0028dc100c2048c6e283791b8636c402fc20104ed008e02d80051b8201840098db9003203248e18003007a473c6df8329025100160028dbf03fe0064064805b00be008c3be91b904a601bc3f081251b8a09dc6e18255002636e40308379204606c46dd406f800a36fc0ff805f00461df48dc825300b60064064812100c221e2011c0051b7e07fc01e805f00b6004c6dc8019019202cc65c806900da38540a28dc71b7a272c07281810ede37146e58dcd03a20fc488384d30c1e189ca49806f0ee9001602f80131b7200640568023025605146de89cb03ea1df40c08dcb000a1f6c8cc883503fa01e403d8dc31ebe373a0fec019002636e40a28dbd1396385406494751baa135c6e6843d25021dba002c05f0032004c6dc812b028a36f44e581f50efa06046e58057000a016c6e383cd1c2a04f4129832906d900160c08dcb003202b4055802303fa001401a876f07e2) (q (ReplayFast.packedGroup 6 0xe84afc81f7060e02320fbc3a12bf21d4caef808d8f360922045c1f7045e0e3c27e808b18661e6c20986ef0b661b74b0f89e50d063dbc3f289972ad20ec41da823b149e1d8c0638375051a30041c8808d0dc10e3e0fb822f0f36022c37785b30dba1d3c2b9961f186627943418f6f0fca265cab483b517da153c52780c7071e22bc722927506ea0de4441885303a6123c60086af184e038432e819d0b9a043c2fe89610b3527962b984c116de0f3c55449978d060a1c5279568845f07dc4cb822e8c8319044f24a538c82294a212c641084920e632088388d67190435949378c8224da332c6410cc9149e320852682fb19040be455f8c82157a092c64102490b5e32082d68677190419d41d18c8207422f6c6410bd917be32085ee868719041a142018c820802124c641049132b632091d49953190469f4c9b8c8232d201bc641006d2ac63208ab0896f190425b4c998c824f5a47dc64111f5325632094c2991b190478a4c878c823ada639c6412c152416320890491ff190447f43258c820c9252cc64114b10e46320839098a319046464b578c822d5a326c6410c990c5e32083168ef719043bd46c58c821b12625c6412bf531263209450988b190475c4c438c8237ca620c6411cad30fe3208ec2987b190492c4c378c824e9a0f8c64103e1306632091c8978b19048894b4f8c82450a063c641018d00d63208034932f30e42808c30845f30e40fb808b18661bdc3a7961f045e13042e18bec845f15cc45788bf21d245d4117854f177e0ec4ae6917d02ea0184620438f94420e3a2e1c683050e2d3a117c74f20c254cc5e241f7845e15bc60c86410a2e55a4a8c869f076a170c0fb899712093066377874f0ade1444a998762969f293c3a1422f845e15345a7422f8a9a50e41178a2b18722ff460c422f8c8208ba60cd0c516dd0e3e1c78c3c980317c4a8d4bfd8a8a30ba5f6c66b163915a6341874f25661d0c36886cf0a760de460e44c18cce30da117c569095a1bdc11784c0978308942e7830d2b0653622fdc5fb29d92ebe74c863c972f1a0c94b4aab81c20682527d33f183230724acc5eb1d323b3427c84590066279a299c6d112b214cc9a0499b850e55d403848338cb60e0a2b9c5730e2a30ea38ec74f106519163228c508d6319045278de500691a6632092be8ae7587c38c87171886094c32087190e2e310c3a78699189220844cd82e50d5e123c2b98c3d18022ff438e86b107660ed45558c450a022ebc4c3810f0a9e1d0c5cb86cf23aa197c0718bec95571c641d88bc1076618ec31c8c3f1556099c62084130b36092c6a94c498e321a6435e86b1117e20343828c45209618e41c383b1155631048ab8bc093371c6438b8c4318022ff4468c8d107811a6638c87170d06310a2b9c6f70ea21c6438b8c430d32266c2b993408d330ecc34c87449337190438c8c49188a1d446008bfd0e2e310c4cd86bd0d621a0c3f2863915560e1c1d883b518822f04063824b13fe0cc41729344989319043a8871918022ff438b8c4313361ac434187e5070e0ed406394cd13fd30662f88de698031bdc38c85790e2e310c1d087e48af315e4ae84bf18c82410c9e78283149d2fb61c3837926360f0a05ec0d501792f0e1e88d06975f1ac435d9178972b153c2d04b799f263ffc2c78ffa96c344e42cc45258a8e154c29245498a924faa59bc46708452ca628d8458964307bc5d74b1f851a0e0a57fc0552c691cee14393ed07021b3436b8315039e1ca439d93c495cf0dec36d4425874257e42124acb9e2e3ec2559cfeb0e223fca3ccc71f26e10ee637c8ab285bf0ee4096424985be1e641244ab3819e2abe1d887e48b8328c42e04aad8e460f8a4d3c9a7164103d67eb800d01e92a3e03a807b1bdd14ce299848312b1026e2c7809a94fb119424a9223010d29e603c807500f63832529c6db149f12d45274a5183da15340cf4a4f896600d251bc46b0935289e0db8a3690731d4441c4a0b80e212149e24a05809e08fa4ffc49f0d5d0d266448349123927ee2f982850cbd27e614382b293cb02047e649cb80ee4ac204dc46501b6026c93f49a98b9e08943004493892644424d3c505163d26965298a8f0446089457f4527862e149a332c0b908aa14f429f91130daa19924cfc6d50cb926460e581bf26ba2ea249bc74511fe1d1a48ec03b01a6052c034491580f20aec8f147f78fee4a2c645490b8ea652ea47acc770cd62cb2478c6e90aa64572220c441078523b6919896091d71bdc1f88815086523a6282870891bb1734a7748d390e6207c0ea88d322c91dde3bb864e91a730042cc48d1870e094a467c21d0c19232e2428458918309bc16148758786487490444939672124a421c4f912b213da16ec50b05ba19fa0bec0b7062e05f241dc05719b505f637f91bb02f920e63a38b370abe3d8a41bc6d706b11da6112876885930b24618850314550b2627f850714790b1616482c5203d20ce3418b08902b15fc66a455f81ce157a34ac1bb0d290b8e0d482e284ef00fc13b464f8a8e193a409c1c326ad1fe62358b6087b700bc1ed44098bee1022226c71508991fde23691a68b431d7c2d047e988ce41b23f2c74f27791f6e15591688faf168c7e84797837e1e5a3e9d2cd1a651f360658e628f7f0c0c15747a580723a1a02ec05d19291e6e37b8f588f0301d472d477b8eba) (ReplayFast.packedGroup 6 0x1a22add0410872411a0efc0d303bd144e33b89a11c3d1316262909a899b019c16144c588724292213cffb04da40c21bdc8b5110a102c2fe86bf1e8907c60f8825a86e309c48e1410986e204245e84371884e10141b88109084e0dec28981ed098a15042b2875b0b890dee1b88109084e15347ab837b0e2e53ac90984fd10722f52213c1091a0a042426683710212109c38b87012426542c4b98b5924d2043c46744278212341421344cd8a022f2a213c10906f61c5c380804324250dee3338bcc8213109c58c810906f62e143738705117a1ffc56c8a571655109e08480ce878f1afc266410986e20dec21386e70e0a22f43ff891f118e208c45d90eb10ba04f40848a510b0a07b42a681751372061c631896f190212941c49505216e43cc2ad8b5d0786036416091aa82130dec3738705117a1ffc48f87010b3231b42808547170a28bc2c0821d0e360f1c0848c628b0326ec3738e550b021c64b2b459986f61b9c38288bd0ffe247c2ee8b8518da151c28089bb18ea1b9c38288c510ee0c342fd87070b3117761bd8c6d0a021b9c38288bd0ffe247c2ee44018a96061c20045dd98da151c4dd86e70e0a231443b874b0b33166463145818e0a231443b93b729d624242cc8caa884f0dec60543c78a0222821bdc427078e0dec1b8875b0dce1c1445d90eb117a220428981ed0a9a3d5c41c85c50a9e42dc63c90ef18750f1e1e3842786f61016380854d19e10f1e1bd8371266a1c5c2a681ed0a261d6c2e28565078e109a1bdc37b189e14041bdc0cf06e2101487488bd10a21ffc3808cf1002e152c2c0895d16fa2584087837a8b0328bc9d1821d021e46441bd4405880a43a445e87ff0b02199ca9f8b81061a28bc9d18047021e044433389b3136a1c7c87488c510ee22f442e88bb0e2e1b9c2cc8c5f094a1db42ee85df0c861d9c9d687b9145a05da2c0c7170dce109ca7a8d070b0231a2202c40513ca1b9c38b94f518091016373870306e2237438081092b1e260420288cf802e0dee3cd812d0dee16cc2678237046a1b7c61e8c51018e0e4404785e72a3606741bd82b2899f464461e926b018d101645e88510ffe0dc4380810f0232046c2678961080a04245b489852a1a326446748dd9882301a270c4e10b210dc646e8ad506e1247eaaa8b8491bb237448f83710a0a286248fc371123e0dc446e86e70e0a22f43ff93a3160a28fc36f8e7f156d2c162618e5c956f1c0409548dd8a120dc61b88bd106e22adc52148a1894a1c1c46e88a095b32b64ae48b46956f0dc43738703117a1ffc50a8b8494370894aaf437186e2286c55b83710e022c148628b58960b15046784ab786e22a4455b8b5f17c243145828cdc956f2d642e88667044a299a1b8cd3f163234fc3808371184e08745178519156e18d479d860b20664c6412586ab1d262dda613c70106e234fc31a833704ca14647fe903304da2ade55b8a83184e27ca6a2c24b16d910be217863c9a7f34fc5c08d3f0dce1c0c45e87ff142a28fa69fc5810dce34ce7518b6e9883174433386e7153a4ab45b34a6d94da3ef41118aec97c32d7c50f8c2717c127963348b0e8b03199c87488bb0e2e1b9c1868c41276d15fe2c0857e87df032c1f743af875e279241cc6f7107127fe3ad89fe946f037451b46a981961aa2085c4690215077606d81dc8b5b1d7c2d64c538a964ff240ac6f71029204e073881287b700c41ed4a8f8116314a1b1c077151d04861b181209a5b1c5470044bd8cce12f212bc0d504ad09062a1824088a30b042284869836a21a23bac6d50ee9098621e826098e703646b14013835e004a085c1af021507760d781dc8e5b199c396464b8de2192a5fed5f918e51ce639c8bfc9883174472e84b90ed92fc61da83b3188116662a594c527fa074c04885990a9e2fc2156c2ad2845349e5308a1f071228a2690c3bf2251346e029819c9a3316049714d118dce1b945f44d0f987a0a9c7e9412d876a04b2685c54718d133462848cd09a0f151c5bf4d058a8e2f2a67cc031095e2822679c1e520e20f8233ec4770cf907de18181f699e3579c00b4ced81c60aca673c7fd101244da056d0e9118e208c5c884772a2e2d740d780ac99c31b9c18681130a1250d266ec54517b1336e78b8cda834b013c02981a4876f0edc3489442864b1b7c30185e9064932d69c195311969336e13182d1055d04a678b812899b31c0400b4cd5821e32ea669c66d288532ee65d89d899a3140452a45cb862a172c9da423d8066007c11e457b895a15ea667c547156d3336a6a8a84999702bc05985829993059c0ae835a998b0eb41d780c69987051478e4a05855e28141594cc1893a031a5d4c027175113062608c32923f142448f49878dc6150c2a98986997f073c0634cbba78e531265cd18109163eba41cc56f107132d62b2957c90731d4441c4cb38762276225bc48b096d0b5e1d382d6984f151c8624c018e2a1c5c6594b9b895e17ba5cac66717352dd63af81f307c107e63af81f8824b07cc96681250b412a865ca8fc894df0acc88c8a0493cb0c540e4837e8c4f0fec31349978d4255a22e1c6f70e9e170a4a8c38725950b5e37c836105ad225643f8895154120e641c87428aff15fc063477b8442088c5ba46e18a421fda2cdcf0b04e23b8a1c7c1cb09f5092614d8a6e845f0e84afc877b03ca32dc4a8408b8116)))) (q (q (ReplayFast.packedGroup 6 0x67a25fc1d115d112de3a983a10c9212fcaf484b70e8908be1178d9e8ecf00cca1e4621969a2d5a302cab714b11686588813b063a0dfa123d23d13b6067a024c5f7009209160fb8b2680931d743808b2b0606299c09583dd043a0e1c31080490b422e22024c6e32412235c7e488bd117611dc44087ff1012134455d8b8517a22a3c18696132a1a561487c86050666091c122804901de174c33c88a313721d9a310c70116560c0c3ae83dd025617dca18854d03e60694310808f167e12745ab4b3fa70a2f147e34a678bee1c040958a670c792cae2fb8b27847604aa582c66b160908561328f1704292c36335822b21e92b1e14389a0956f0a345fe42938f7e0a4c3cf4a719d5a2eeca264a679d420a1c11d4a558e9e3cca10dc31b043514ce36a85329403092c5d04959811630ea41bc38729991dde307863c8183030416c8ab68e9315fcae846b1881628aa347c5cf165519f62fb8a18843717cc10d46778a8a2c32332c68112b11736166867c8757036c79443a9906e1ac21d2c5010eed0e8e0598664845f10e46cb412b82560e8c65c8faf04fa08bc8c043a3880a04ac3a9870107460c0c7b886a707ba0eac1d48ab10dea18f21d1c3a3019e309c09543a3967e04aa149c753074209fc65b8eeb186e1a3c3a4938482570a4c500812b074a0e8c2d0cabf044a31c464085010ba2199c53343a38256101463c42938526101438092cd03e61efc1d18f4d196e0de42a68b2127862d5c2d6847d0b4104ae52a82930f7e1a9c1d28a7106061d7490488bb21d622f444086e3080a1c0465587610506173433b8ac71542143c0954ac798c6517c55a4677947a543c62e45cd8eba0c0c90488bd0ffe2204371870103d61a5c65b8677151e0e1c46b866d0d5e4c4431e8ac70b9a53f2563d2ad058617f252ac2930f3e024435383a514e21efc181875d241222ec875840519560a0c5638cd114aa2a8462f4a558dc63214a878a54958f1d747b883030e0207ac34b8cb70cee0e1c5ab88d70cda0e44018842d0c6618f2038c07114161162547c6671576286c5e843a5951e2e221d1c1f30ebe0c0c7a68cb706de0e8c1d284cf0c7a1a2c24e86ae951f2a3c3718a011a662e12550cead2ac6261a500ca01052529c63df830314e22dd41c382d9074a3f24267854f093a3f1a547c405170129c62a681f30e021efc65b8f4d070e0de41b793c315412806181876085270a4c6238ac685272a3c563840519ba29745938a7114ba32743ae90c507360a4c5004b27958e2a3c2028cdd14ba2c9c2a68b0b044a4f6c8628d3506c2280266ecaf1164e482445e866b04463372563c40518f22a3c2028d3f29d6081c5634d3f8e3e1d745c090c5147e0e6c1494a8f951e101455f8b27957229c452e8a82951f2c9c2028a8f188f2cbc52b8b88951f2e9c5f78b4b188e14145474cdd91020e14b278604993310e47fc4b27880a482445e8881164e326452e964f25d1326690488bd0ffe3372593d209117a1ffc5938c991da62bc266ecb812b922f321eec3e123620f72655c1870e1652e42a786cd27ca3f2210ac2150cbd32766858b0b1a0d32663358bed14362bc263ac40b18d12f86380863c92132f8455c483780fe020c29e45e792122802202c6350bce33642028701106e0dcc5654aaf8df22aba53ec0d114f92eee3368bba95971be41d88acb2b9520de1d885ca8a6714cc32e469786c207ac1f1462d8daa20da202c5e719b210143508fae886f0d8421b44058e02101415b86df0eba18b400b4405880a1a5c06741f986c207e20b8c1eb06c205c2610c6ff1f8a4fda2f3c5e718420424627c1f719b1179e2f38405019d179e66c86970bce158a316d2f10c59308638085e50ac6005c3a78c4e8d2f1c042f285630dbe1d7400b94b90d06308432e93852a8e1a5a627c6830cba0fcc6fe469787421a5a623c6e728665722613c3a104a5179e341874f1612309a192c6df0c06179c1924c418186423a284c5050a1228e2613d3e918421abc1e2947e98431a7c88093e897db19ac5804be18cd629c2264c4c91fe92b56047950086bf1be46108ad506bd03ae35080ea9767008c0ce83790e892e6e0af84fa96ef503ca4286608e9311fc23e874881d71a7c075890492830a844a09610912b22542684b47a2324dda156c04f05592cae376824b17663eaa582c2232a49191648f864495d312143a14ad98cbe19842f8845895ab12c427291fb0e8d1dbe01e876e8d2f11647398696956f080432f4a51942e31e2516c66b16492866a9e8c7e93cb1c5438c8c9c937719ac58749b583960dfa4d0c37d1fa60eea46ac8d51f6926160c3854b0966115c29f46d1818a547a201c6d10d9e100a4c0d1fd09e518c637587330c6223824b7cc470a0a3d2a4aecbed1865247e2058c76921319ac51f48d588723eda296c72f0a591a5e34b8748871f1b4c36c81cf071d18ce37d85ed0c651eb606d87ac8adb15c42b68b4e8c3b187446a48dd95d22e6c01a441980621062467c19907c122862f4860c8e97462c78783dc8e1f40cc0a48eee898b4e3c26247079d42307c31e4703a05a10f48184677a42e1c3c1f046438c8609b41378ff28c87409c1388fe48bf7404c21e900e8bbf52cc13684432015177620984068b33104c28942f9857a0be22c0cff9087a3fea14bcfdd1c0a0a5c80f42f981aa09bc034c2f9249e) (q (ReplayFast.packedGroup 6 0x21b481486790c7e0dd422d9446952b03b42219030945f135c438c0ed0e051e56222843f205610a6297902c882f13ac81643ef8d26407a076c0ed0d3e40da11eccb1289103b60718e050072039c064823d07de40cc07690350852512420b806b0953136c2244417885240b423a80ed206a03a481082c101c6381403a80e71f3e03243be841710f206a47a7442987de40cc07684d7206903b61f79033047a03a481082c10cda038c702803900ea039c7cf80c908ee06bc8f4879510f2477c8f891930f8210a4a248871238603b473d9307152903b60738f9f035e038c702807508ee0324074902105820fbc819823d205647a48f8866d23be10a4a248871095202ac6a6805309be3bbc26984dd11de44640768035272e0a448c2487181ce137c22444298f9a112426f842920590fbe0718e0501ce3e7c11e902b02a20fba20bc77f23261df4074902101c6381403a80e71f3e105c63990290d520de480f441788ea11c48169471205d08f607490210582038c702803900ea039c7cf80c91a9a21c48168475047a40cc21f882b0efa1dfc8db8c7310f2464c81481af035206ac81a8f4f1dde105c08280e7015628bc94786ff069a32e46544a2f820a02ac27684e508460f9435944a980ea1e548c99021082f48647ee423d81ce3e7c11e81af035640d426d8eee847b21c4816847501d2408416080e31c0a00e403a80e71f3e032405791e90f2a47c48c9823d2386247409e84490a8e39ec09b8cb0847b038c702803901d20324758860b00ae105c254823c90e303a481082c101c6381401c807501ce3e7c06480b3015635341f8912710e2135c26f84d3206a3bbc2248477035e470c4778eb101da4464574487187e2442407490210582038c702803900ea039c7cf8d4d2066054443884eb1dde28bc238902f2202279428d8f4f28d618d4aac8e7a945f06ac1f880c90156470c4778eb101da32ac574487181ce3e7c819815101d2408416080e31c0a01d406490350b1a11dc0d791aa902340c43818443220e40aa2a3cf9f0892052c96f8e7a87ff2114757420787fe333c10382211a0d081e68383ff040e151c667959f0e3e20446828315030e27641c1838704ea2502408c3ff040e151c66782ed2b3e1c7cae48fdf10060e1c3f8818721ee0e021ffc3ff040f1504a0588712b3e081c0248d051a16101410e8a2f1a0d0ffe4b3881110e2567c5958cb313b22eb41c38fc90a9e4f3c1ff85c89657567c4b3887110221504084873b830e1cea2a3c54718090d7615b82af01222caa18bc31706b91cee39d93de983b1b5c129837518390ffe1ff9042997f1534678863c994709fc15943c790ae0f1a649c6df16a12fe638a94e28f33034c8d5441d82261e6420e4b9d8c16104a2eec5dd01152c3631d808a960f1bb43748bf895c318ec2094adb807640624f2c5351bcd09a61f482692a260222452c0c310d339fc250481788fa32fa34ac7111e5919ee03c933a865b2f1403e832c88534c9c214909f0c2640aa1c9c0f10a4221a21a1d41f160e196432d8f8b15b608ec13e875d05160a3413a831515c2553c1cd81210c7e0ef4194820702fe0d0c23186850902120c23c82e502563f1c4f28a8d2b52324c34a8393203a405c33d8f9c8d2b3e5480390030cf7163c5ce8b41161a328a1c9c2cd0cf6229440b83930d2a06b47cd467b859a19ec33c872f0c1e40442f486131fcd324e77f818d1a6a4f6a1a1c343169307bc0634b079d322b6c090863c95b709f40908016951b2a3456d8b072b4a2bf256dcadb160e2d22491c757124522b63758331192622b26b3c30d071250826b2c24b2b920bb477848d38a8e044c28188d30ab31ffc42883230d861562298c28706061efc4fc8a051f421d9c027820f22660cec50585309ac71d9c0384d5f870e533450245fb8bf6354e2238ed89a933fbc21f8ff29a7f18ec00b4d3380f611b48f14cdd81fa0fdc3594ccb8b820754536ca6d1f7a2dac1108b14975f13dc27984ad19951826024810888b34c3c66e80cf1a662ebc00b860919e21d3c34183a10cba152c8c2827908b20f147994baf9a660de466e80cf261e39d400f8053009e0964629819d0e4a34fc13c8bae9a7f34fc9b286ae9a7f1a0431e4d3399ba033c987823b04a6005a66ec54d261e33c411d4cd1945a31a2666cb5706fd33060c394b90d9a0e0a65cc4e509da4462655c4e909c64462538c8bd117621748758a70886b11948b34395886a0e5264ed1c7236e11cc7ea83d6993300fc0358f6501a63e924a0c2ed1281321e8c88b7a98bb3244936441980361062623d47308b130ee058933897fb195c71c904a97771a946434b6599323fda34dd02d08e640d2306d265216a412a2f4cf1724ca0df20bec1370d3605f413142358bd208d4306469b8dfe1a6a18cc31928f52ba602b803495972dac0ea8a12951f082454749fd97462b2a4f6c2252a4d1aee66694d504462bca1d3c3a713da08944fe469b86321a6a285c1390386142c9fc4121862a0e6c09045fd8d7617f24f7c5f109251aee35d8ae9110d20462a38b24874f08ac4f7435582663ebc1d3881106aa142c5b28eba967f03a46604a6d8bee29b2595c28507512ba642b864e956f0a0cb0b4a8fa16a3c3c35741858d9a39fa08cc01b030a04649e049db8e0217dc31e475383060e0a1d4c54b15160ea2324c1830232) (ReplayFast.packedGroup 6 0x41c0f49348800f18740769031016602c40559029000e38140528f9f188a408415f8105206606040d981b71e9e3bbc275902d05321f343be91b7166e322c1f289e5205d0a660a781891cf5060601c80750006187406492631d62083474b4105a05202ac05980b1014a3e7c6229021057e001c702803900ea000c30e80c909ae136c8168eef036e03d43ce9263028220d47588e7b191608340808c9b205d029681481ad000e381430e80ed206200e400990330b2a20ac3c187c723cd001e30e80ed2062032407080df20423e7c1df81ad002640cc00380010209004e26b841b2059001e2ca815124f220aa001c0ed2062004c0018d4d08d6119c2329037205a40bc27184e928c5000e0c08e0507d240cc06f8f9f02a203b481885952032029481581811c0a037c7cf801301da40c40558d4d007600f473d8fdd000640dc003902d20d63bbc27684e519b9001e05288708007000c003800107d240cc0c08e0501be3e7c0a880ed206216540709021002618741608a3711de212477791df09d6108c816410598e60ffa052c3e92066060470280df1f3e054407690310b2a038481080130c3a0fbc64c87830f0e1f1c4268a37206e041405281df077a0efc81487411d921ef20c0c3e92066004c0769031030240ac173870f0532105a173c181205602ac0598013016210d47cf8c4520420fa4819861d01da40c43e688d90efa1e1c148829b052a20944268fdd203e4bac9dd90370c7e1964227902e830302ac0598013016210d47cf8c45204218740c082e711b1060605580b3002602c421a8f9f188a0fa481980ed20623534387814f1cf603f427684eb09ca0fdc3598181205910d601c83e920661874415877f232610d224dc4eb1ddd10d6064808887d310d470280ed20620fa481680130c3a02cc05780b10156126c7cf85ab188a06041ca902b09ba182c817808b0b06146c3fb439581da40c406483951092477c3f44181a0423f740c0922d243113761f992b8893703b420d9030886b03b4818801307d240b406f8f9f0837136c8358eee87f3182c75843efa05a1874064803f00d61df40769031236e1fa21f4c4d7002703b481880b31a9a40d4009858b206601b481683ab89ba134c313406d80da40d2173c29105360a547ee901f00ae3a02036c06d205e02bc05880b301da40c42c78f9f186e381403a80e5204211a430e82e705220a6c14a8fdd203e1a4c9dd90370c7e0b0422891c50aae4be442542e7815e02c405980ed2062163c7cf8c371c0a11a430e80c9202a41e2036c0ed2062163c7cf80e5204202bc05880b3186e3814234861d07d601b47a8907880db03b4818861d019202c4148829b052a3f7480f93bb0c7e106a009c0ed206240d4234861d00da40b40098e0507563e7c07290210072042c817886d14fa0b9c969410b80720394810810b01da40c4234861d0192125496988471d62464c83c8291052a0fba1d5c0ed206211a430e80c90756212424a43ab83a61874076903123be47c43e6813d0892052c73d80fd0fd20956658902a821740dc12a902101ca3e7c30e80ed20620eac8678849108a0fa4433867502150fa630e91df19d50eae7cf807501da40c430e83aa84ab03b4818861d019228dc051c8470137464c9bc401380da40b481a861d01da40c407080df20423e7c009902f00f6026c81b82c10755026e81783eb01be3e7c070902101da40c481a861d0cda026c051902a813711a401f843525a62124423809b04e2209c41e82bb0822225422740a3a05e0fac06f8f9f035e038481080ed206211a430e80c90146407c8d989148147014481780e101da40c4051818105563a020c0ceb10ede3f72051c3eb01da40c4234861d1259004e076903108d21874064849b01be3e7c076903108d21874424884523be028c79a80128147038481080ed206202cc6a682bf05820aec8149037203e196422d83e528e6232439e860f04a901b681a806d030240bc1fc80a31c0a03841f440a3a06a028c03643e987d24082051c181205e139c81080e50145139e1fc83e985820aec81b8e2b203d028e0c0902f014603b4818846907d21df443389a287d33e7c01c861d07d10606076903108d218740828849108e47c4413883d0302408407080e51c0a3e7c01c83e98f9a20ac480418185820aec81b861d01da40c4297902b007e06041f4844f082209c444a406d81da40c481a846900da381406f81051f3e03b4818861d0192139c0a889018892204626f903289cf212442291f10026000403541058c3a03b481880c9093501b60769031206a11a430e80c900ea01b477781b9221501b60769031206a11a430e80c9016602c405588111f3e3774810803910da40bc1fc890113963d3c0828c5900d9041601c861d019202ac7589351020a353409e8b110dfe137c27390330d66053c73d49018c3a03b481880c924fd21c6297902a90db00e4810807501da40c4234861d019229f424a8295108a407c4e5805b1e9e0de48144811a06a06bc03a80ed206211a430e80c92215187607690310c3a111c819461d90e203b4059861d0c46204230ec87101da40c406480b31a9a28bc81a8a952056441c1f8860f0c3a137c77781b910da40840728f9f0892163c4808e7b00aa02ac362486d815621b470280510d8921b60769031206e0b0481a846b019202cc03a94750b9a))) (q (ReplayFast.packedGroup 6 0x21c3c4878f0ff60bdc1de91ed1026069c119903480af0a4414a829b203e11647ee4029800e3e7c0cc800f20623534979400f805240b4233800f091e001c7cf813d000635340ca818b033239ec7a780f10e06035c0a0814f00763bbc81981bf00ae07ec05280a320560f9c26d903525de40a42118077105a477c3db91e317ea05ec15c90370a4230dc242902e814b06d426d90348147035c03b8d4d07a64db48149021244e0afc80f8fd91d62182c3ed4057801e001c7cf81951cf6053c81981991a9a4bb2014c00f000e3e7c01481951cf500a60a0814f10223bba007c13d1a9a003c81580291dde015c06181411cf6028c1f89559224e10cc2f181031961028e007902b00523bbc0a08e7b000e3e7c02b81bd1e9e070c81a848f205a1c0c370902f07e6105202bc0290e1e028c0148eef000e3e7c09e8d4d028239ec02b937d0919015e05180071f3e0f640148eef1a9a04f40a08e7b178649da014c0071f3e06fc09e805725be39ec01484df029e40ca014ce05000e3e7c0df813d00ae4b7c73d80410146123c8168029016640ba014c0071f3e06fc09e80030b4206fc09d802905a60f4461f91550da21bdc3a884be80af3814007902b0146029473d804101a201d424780071f3e04f46a6814f2066137c26d902d0e0640d434d8f6b205e020c1f980c9178640a418b81bb058a015c43c829710c9032637f80c906f23ec2064c0071f3e04f40d1854d22aa3ec2052c0071f3e028c007902b1c0a04f46a680c9014a0204041901f205e00e4068848f26f203ec3c6903723be14bc81687031915032601c848f07e60fc4817902d01671c0c7b540a580aa2f0c18b40a3827a0294819814f1cf623cc007902b014a40cc0a78e7b088e028caac40a5891e029477780b309be1c0a059ce05007240840598fdd1d6248649168cfc8167003c81580b309ba40ba059ce050072119402240a5801e40ac0038f9f028239ec0c48f4f0362381424780a50e06028c20940a5a04201d4297883b206e3f747588e5881474084702860b1fba3ac415b824880db03f4658404581a24054044400f888638140038f9f027a3534036800f178657e2007c0071f3e003c0689015008901b68108e0500da1e3441f884920f248643fc8291052a3f7481b901f04161a4c16d828f205e18fc227406da04201d409e91df23e21e94758806d1cf6014c08e8e7b006203f407f8eef1e9e06c422890371c5e1fa4816406d829e05048198eef0fd2137c816400f88d611a481b88ff2069001e0e98151089240cc26f800703a6112405189b50146074c0a890330952052c73d844901fa04f400796451c09003e7a7869b205a40d40d780d3007203f403b80031962003c815932704d220b48ef806d205d028e0e98151206612a434d9035035e052c73d844901a604f40c78e05205a00e4051902f001e246a051c075038a03f40018cb1001e40ac993882d23be01b68c991e3008a0ae46569030800f0c54003400f81fa32c426f9448800f001c70281d302a240cc2549035035e052c73d844901fa034c09e92e11622137c816869b047a09547a79029007201d481a8269264e40bc8ef8d6123c6407c1668ca7206d001e0e98151206612a481a81af029639ec22480fd01a6001c0e581c51e9e137c34d902d00ee40a4026807d1a9a066c0078217006a0f94036842323be478c15f82cd20421a8c81b406d800635344528702801f40b403b901f058a489c6b092030022003c8ef87e721a6108c1488703210e5122003c13d062a151a001c0a31c0a03848108007206a01b47cf80ed2062163c234861d00063ea43e440038146381408280e12042001c81a806d1f3e06bc07690310b1e000c06480af03ba076c1df813d20520d342a340a3800e40d40368f9f01da40c42c784690c3a0324051849480db001c81a80b3015e02c461b80e51c0a40840808e7b00da1ee408580a51e9e06d494e410b80da1e3405780b1016630dc083d0791c0901b60808e7b015e02c40598c371c0a001c81a861d23be47c43e68141029e3bbc81984df205a01b46458106820302bc05880b3186e381401c80030da61b6430e80ed206202ac6a681010216060410686b307ca08fc11c85f70c160a44815937f105210420c0c0af016202cc61b8e0500720394810861d01923ac47ee87a505363942085c0e5204202bc05880b3186e381430e80ed2062014c02a8eb11fba40ac3d2829b245a4dfa083c10b205d04160769031000e40d406f8f9f0b1e0384810861d019202cc7778449067a1f143e087c923e232744268c99205a28dc81591070c4640da052c0030dae1b4c36c8d4d052a0292003c0ed2062001c81581051eca1df43c191b7238e1f1c3f4902d09ae13ac8198eef03024b748148f4f1ece06dc73d810703123e7a083c59523cd0416003902b020a0e54816410589ae13ac387400781da40c4003846b08ce10a481b40a595ce407a003c00301da40c400380a52066135c26d902d1dde04145689123020d041609e8003028239ec0808cb0814b001c00184fd014a0544387814f1f3e0d348d08e7a814b001c00180ed206202947cf82991dde13ac8168ad10f8e391c0d48104853303b481880a51f3e06043d7884d1d5d06060838002814b000c30e80b3015e02c461b8e050f9a1df48e380a51dde041e96e810586ee3d3a052c003069a) (q (ReplayFast.packedGroup 6 0x1e6203ec07f00060ae4063847f206e0b04076405781a6028c73d8011205e00e423781af00f6001c290834919121eec3da929f0f820764020c2eb01d900e6008902f014639ec81a8057206600e42368471205a40dc020803b10561df48e384eb020901063ca90328073015c8198041206e1e54020903700fa40a40d68057206640d4008902f00f6028c73d80030076034c41580cb0f060afc16287c72042190401c80a51c0a165415490310986421c8154039835a001c02292950071010603e9029035a015c8198011205e01ec0518e7b059a02147028041019a032c0518e7b010a3814066807d20520b340d68057206640d4008902f00f610fc8f1902d0286126a042c0852056015c81980f100a2000c223843f206240b4044931081e301f481482cd035a015c8198011205e01ec0518e7b0076034c065d1c11055021602b811c80fb015c81980a31cf6032c81a81cf0006021423e8c43203e015c8198011205e01ec0518e7b000e034c03e843f0f2a40b481b84eb058e482c777407d814639ec01d9035039e000c042847d1886407c02b903310561dfc8c9807d1c0a1aa4076c6ab204101f63be87e1039e000c23e8c43203e004403e9087178a205c1489447057209ea042c0572066028c73d80072062165456d4057a06a135c02b80850e0503468648c730fe9021681a800308fa23da02bd03509ae40b4008902f014639ec26d8c8b00ae3bba008c1010021015e892859c802340c4008902b000e015c3be8f6480af00448158085236e471c3f480572059004604294090022381204dc4c32065021681980a31cf6021470284c3281240aa042c0a30006021404d80d1008a40d40768f4f039232b429a847908ba0a2c9ca8a4f1bc503b604d8f9f014639ec022903301e206a426180ff20561f0c88087b72665026e8198083014639ec003810b205a10fc3e6814f1e9e130c04d804501da40aa0a7d03301a240d40518e7b0a6a011488080ca821740cc0518e7b0986042c815411da066028c2618e7a81a340cc0518e7b0076001c068825d2061034602d80c9a066028c0658e7a80d7028c73d803b000e11e423d902f1c9e40b202dcb9d1fba001c00186ab0d3e4084758903701aa0b0409a87850ff61f4417a8e0505223c3202bc4d7006e40d2022c0a31cf6015c81980cb00ae40cc81880a31cf6010402d902f08ca111c022405b8216015c8199031014639ec020902d0876119c0224057814639ec020800700ae40c4068870309ae40d49bc878d0f5200de0518e7b000e137c06440299fba001c8108eb1128500460858011020240c2008c0d1023a40b423380a31cf601041f9800715a201ac3dd877d236e108c008814f1dde136c81a80291f3e00dc7a781b502ed00de1f9902d023a034400380a31cf6010403584670efa46dc2118011029e3bbc0e284db206a135403a8083000605745888163090a031c01b82b900b640a20b1d02d08ce001c0518e7b00820344035877d00ea40dc0b19029059a016a0b1c007014639ec02080d100d61e1c42691f11a9a2f0c99090210c0e28dc8f4808b0aae28e20a7c00715a2448c96e83d71e9e279481a411d891e1c0a085d40f0c6a104a04dc0a31cf603c43be877f0f6a464c0bd8003036a06cc81a90290906312461f809a820b1674777410188f2000c6a6886881ff40cc0518e7b03520bcc81880ff189a130c81a902b09d64404816851b087e0b8a07fc1a9014639ec0788eef0286130c3dc902b02f603b628d91008197130c81540c9992e3bba052c007039a070c777833d1f3d028e6a68e7f0025026e80f86a9204102262a6907719e24b3a043d0370582408202bc7cd01964d3a021c2b9018d00a606d80070f9a026c3bf4013800e00a4815804300ae3e7c00990311eca1df48db91c70fd240b426f80a31ddd004e052804300ae3e7c0b180292056000c0098007011240b4043877d236e4c9c23184a0810f001c043408993e218e431d86ab1d621d9c9b44057802600a4815800700ae40c404490db1c09015e00980d300ae02260cd940a80af00a4815803f000e000c70280890f1a47c43e693112891004e02180292056001c6a68519221e05647cf8eef01a600fc052806b0efa1e1c8e3884d25ba004c7a790310322063c3568e052042015c46c40a5805240ac001844328924c4481840138026433c81a4043a0664414014902b088a02940458c5b021e03245ff80ed00862dcc07dc30d19ce4e8a076d10520662ef456440c9805240ac81980a5220a25bc564817100921912052d10520662dcc0878029220a40ac81984451a9e029406489a70cd2005c07685630d06116438340eda9ee315a064c029205640cc222910515920a440038cf111b2253470240a59592081c8ac962306163da40214029814a40b40018029082603240b1851502b23e7c777906b206212843cd8016819344d465840b38c7a1aac1fc4029a0660294816843f000e000c20a83f3205e00a46458e05106206540c787c71f3e3d3c62681a9206a391c87e9030814b015498540a3a5ba06247a740878f9a06547024029887e003e1f5846d125a1f32003c003027a001c7cf802920661c3c0a781bf1cf6468400781fb22da2b22007c0071f3e003c8188d4d0b7d00e63529020805300a47028039019601d40079031000e3e7c09e869f0d5640dc81082c100ae) (ReplayFast.packedGroup 6 0x231c411880911862244752808516ba074c0ea82e50582069463089ad21f6092c3b280f5065d06962a5835d034a0ea21aacb2f16020e2428088db0a9e154c9ef8b22869b2f2c1c489b118d655947e488d7118e11dc33a8823078221d406c81af235633845bf43498e3a170a13ec20704fa19ac52b94eb171109f652b8207069a19ac909871916fa09f45b3866b06920d3438492130e2e2e142a588c71046231443b85690a9e165c2478a5505ca23421a6c501069109f6024834914ae09f45c28717069a1c2445e820723ed0d3627e850f14220d841aa434994ae2dfa19ec5191592360a19bca6f055d0a3e3cd828e866b48fc15b431786d631ec55e806b17a50a1601985f30509083e11f820f050b0a141734309806a1b1476d42f784c634fa173c65f1196198a147cc3d056d098e13182df076e1e6c30584cf04c60b9c1db860b066e0a3cae542f387621d12173c79b0e3a51fc5c942638c763b041db863504c61be455786df062a0ec420784b715f5098e1318f0111410b8e392825885b7456c9fb42cd8d5633b2162cab7019d0ae62e78b048537337c3944299a80a52aa14bc303047500b631c802d28150a5618686ed1012222cac183350c32128c08f917e805b00b4734836722da1b7414a840f052e38bc9b48433281e3934061865d0796168424942978dba0a54207854d032a1f4c2a5802d0de239a43ac8297005e006c0c184b11bbe312c64a84f107963f0c72586ae852f15342a587590de239a41b3916d14121b5414b865d0d4233cc09d8980852f1bc450486d90daa125c3b88c40852b1f4c2a6854b005a1d64378863b1cd20d9c8b686dd060607dc298828b19e60a5409d84f3175e47f487e9384852b00bc00d914119290a2e7179369270900b63ac86f10c7639a41b3916d0dba00b4018801f095e33e4216876707fa0feca05828b081e0c0c3df879f06ea233a145d40f0eb21b7419d865d1f820a2c35083e12bbe079469e427fa1b2438c309904884f7156c222843f207909a613490df0872435a134c445087e4332009c01304da3ffa052c5b70149097644289a884ab30fc49b4249aa7e31b211ec14b002108e648280c70e8a0b4c357423384e23fe210bc8150ce10836388856f252e1a7c29b420b8e9a02c44bb82fd0d221abc2d190fc83bb0c34b348389299609ac45641db8e223ac20ecc40b083907362688b84839718ac79d41c9868237c20e2c207116906fe2a68838837b173c50d8225285906d62a9867683631e6c377874d0d061d0c68c8c3d0d5e1f5c4fc41ad844a0c9c10c83c7100906a629892da834f199c9c041a39102089447c4195984e033a0c0c8ed274505ee0e0850a82f317ac4f7416f8d9e05ba060c0b7018100ee073803a82ef2e6c28c41718486177a01ec03d06e105be364862c82c714442d6854d0dba4bca0accb191865053e18d8a048287042408ece7f02170a1c3668529158d041e5f38be4820b07dc69f4101860a15fa07fc2fd194503c63ff8a1a81db1d34a6f83b101b70c541af40d796ae331408440cd8dd25762065d05104e23fa2064d07304e24002059c3c50d0902962da85a50a6d028e5758a7f14d608ac54b409b934a2b745a58221174d01b60ac806c80230e9c0084099830e152ca4e95cd0e7e1d3c36680270c521c2c5ed8bf120fe2b5435740898aee4f7a043c2b306f20682042c1d717ba275203fc27f073a0e0203ec4a514e101ae125800280b709d4ae5405781220aca022c26f20e5010e8738fa3055d01062a5873a807318e45fe4037a82e222440383210d7a0db2014c445088e3fb48848ff08023281c509822113ed003e73882711d1d001e3728b068007003c008902f00f6028c73d8007000640ac014903508de00dc2228443206640c426f8eef01de06e402086ab234a03548104037805240d4001902b014639ec00780391f3e001c6a68043006e448c3c18f6524921f3481880d500ae3812021c003019100a6001902b001e028c73d84d70135000e0518e7b001e00e47cf8011205e01ec00380030a5e40dc238805b2062035c01484d709be40d4777803701de06e43d387a902f22fd433d919305720b04814901f20420f4418482910552041a014c02900b640c48198447008640d42c58c308087016c8189033088e003c051800709d605bc515402980b600a40228e048053028c2c28011205e003c297903708e200e47cf8e7b1a9a4bc40c585b11e9e0e4c81a400f9a9a00e47cf8043001e512497a8e050d562e74014400f814639ec0218011205e40b401c8f9f000e35340078c8b1c0a20d43c3924901aa015e9b5902080871c0c81880d7002240bc8168c8b106a1e1c0518e7b000e492201dc5af21f900e601d80392062163c06d8011205e11bc0d7800709322d140ed403b8076010c816944900ad010e0218041002240bc01c846f035e01ec01b912301a64a7a02bc041007206bc008902f01a63d0c699404380760322020c6ab0d3e021a01dc039035e028c73d800700763bbc2ce87a922461f143c1804301320764020891c808700e401d8eef014639ec0778011205e11bc0d7807b000e034c8d2403b802240bc01c846f035e01ec0518e7b000e00ec06980571e9e01fc0e280432066137c81683eb00fa470c69991df0856183c57080b28087034c008902f007211bc0d7807b000e000c2c6806b0086))))) (q (q (q (ReplayFast.packedGroup 6 0x160048001017a006403d8075001a0014710836500a237ec03fc18d2815014603d807508b218ec11e8e02801b01fc000c0bd00120c541948095013e01dc03d837f000239841b18f7b067e0d0491d8f531d8e1e8c7a44001817a0c5437996310dba01dc03a80011bda06741b28c91188d000606186dd062a1bcca3996310032033c004828d00e600d41bf8051009e13e413c856300020d0404e4001801a000403b8f471ef2144c7be82610ef6251a061c0bd03060c6205ec019019e002414680bd018622dc1b2876b0de61b74110810f00ee01ec0c79645246e3db47a4810304e217940a640c380ee01ec03a8f7b031e388205ec019019e002414683150de61b74039807700ea51cc32d8103006a013402a80bd1bda38741bc818918420b6c6fb8e2504ee388a05ec019019e002414680730dba0c5437994730cb6040c01a811b017a47ec1bf8191249902f618a86f32c62027636e947309f2379c38884f280130c54b188019012a002403a80790706572c1be80c3068202740c7818914f2376c6fa87711c261a343888e10813b0064b1880cf013a461411d85e505cd027618a837d003258c4061834106ca54ac1c186f30652033c36e8009013a01d403c807f000a376c6ff8163091a38240a080bc82c729e403a800500f237d4623813f090a307c00840c3862a0e0c0c195cb0de6033c36e807b00ea01e482b8e0b28e61dc40c7818b20ba058c7f482a300a209e42b180c313ae253c1158b7e854701e47f480751c164b44061894f069a2dfa0b1c0791d121b7418a86f300f6415ca3980751c1601cc02792d1006a030c1048b7f177a044c481414d80ea01e44888917054624ba061ca7520b102863aa86af0f1648da00cc1630142006403a836328160644002807b00ea145431d8e330826130c71640a1ac620284143963f0f65028600c963102c61e040bf814d01860b5cb1f80a081870ddc06196010da1053603a807906ca382a061c6dd08ba311c4fc86f30dde175200cd63102c61b740a680190dde5804b018c47050e0b5c1bb878080330534061963102c61b7403a807905520bec00c83010f02384c1bb832d08ba311c4fc86f30ba90cb60b18075000a01e423c8c911c1e37d42c7890302262dfa180c379050e0674648845c85f7058cb18814d05521ecc16bc21116c62e2ca308d62855301dc03a80792c7e378c1438de8829b058c03a80c3000a01ec03c8e0d06c60de471382a905ae32446fd89c105f6053471a42fb80f601d43978e3708fe38c42c789b085af058c03a807b06c601e470683791c4e05fcb1880730b0638d4a058c3d1382063470c8dfb077e260c2a9898885530d8c36e807b00ea1d34a8c8729031a37ec0a6c8fd00f601d409f814d1bc2136c71940c382c6030c110c3630322502a061d63102c608840618483014208445b1845300a6083a110c45d04220a145b193a482c701fc0b1874d0dde1cac04782910dba025404e807300ee01ec03c80992816082c2e1960325e23d847a082a91eda2ac41da8d211f01058e03f807700f658c44e0863b136626c44bf89ad21ba154c4308863113623949dc90b7137225c418a93ec8143192c22f407f8326502a005c00b02c601fa043c2870c4101fe050807f001615340f9875f073e0e749d783030d9a021c326808f28aa0cb472640a1814224ea05dc7351e0a1fba050c9530016324c4f0807f0a9a1d7c111807700f21ca411d8d3106f2342203fc969001607cc65b800b16ea0b940f9875f00e601dc03d807500f2254c49d8221053e02ec3f586c30616216c1bf837d17b605fc16789cf167e17e4295400b80e601dc03d807f06aa0d744e7835f121a4eb442f914700160b5c4b4897b03d6242c49d95c912a60c0417d8748801701fc1aa835d12d201ec03b807f06aa0d744e793ad10c623944f5836706be243421b897b0dd61cc43b9838710be129422681eb06da32dc03a807700f64eb443087f1001a002c03c8953019e1cd4050863f0bc2228a050c0a1013e01dc71e806086db01fc1aa835d00ee01ec4e793ad13d60d7c486843712f6217c252844d0b9e005c4f0436780fe0d541ae89cf0a9e154cae889ea86bf0d5403f835d139e25a4089850320f50d7679889ad12b601ec03b93ad10be214cb1288fc86ab01fc4ee89c5005a13f47988b7f1206044c83d407f86aa152c2bc807700f6033c0c3807f16424f6c4e686cd1a262cec24188fa86ab2614070c1870a9601cc03b807b00ea01e43ae93db0e161b346868d13197a120c6668e2b01c2038c726434d844224aa144c98313260a244c441a583aa4ffa07ac60904fa081c0d280f514422f2c59289b1186255bc28288bd1176231c44088511012208c1a484c718e21afc361834d2a462e44a8b8b5d0c0244dc307847709c103d60d282070c1209f42fb83550116256458e820301e90d561d281a5094a1824024827d06aa0d740208bc886bb0e942808709117a12943048049036603c41ae435596461c741aa435d80822ad20d9caf100822df20d2c27d034a18240248b0f17f60e942528041180506960248c0480fb0104601855300fa1b5c33b40f58c12012428093dd117a22ec462885d21d621dc07a8bcf12e201045e48ead0e26261c9ff88f10cea06cc5f140f597e618242808b910cda27ec9ee88bb21d642dc2ab854f118a21dc71d83890ee6) (q (ReplayFast.packedGroup 6 0x56fa02dc9db043a1d6c2fb805b1d423a64340876704760a0415386af13fe09e465685490ad61b2c0b5405b827a17dc0458051117a4824284870880a322040e68113293d00e61c383dc805317dc01c823b0c721aec0288ac500720144539866b0052017c17285cf012a505c54988890fe6016c1504051805201cc01c8b7b177630bc028858117761c442fd4051805200e403983c5185e01443a688eb086600cc306806b0e2205c47f2406ba21a135c4cb405f80520b9401c8c2f0e9a2e3c579866b282e22243ef8a8521ca2d6c03383471421014601482e500e600e4617874d0dde17dc27e910d0c721a84355823b16f60f14825956904aa354c219940f09d6027c1fe83390cba01dc02f8889021e1f7c4038327171e2a148728b5a805301cc01c8c2f0bee18e40288b6915e608ec35d80291509014604e85cf185e00e435d806b0cd6505c443885700a202848a59655041a1b0c186864f17ad028602880390d760274035866b282e222440385f7047601cc1b495611fd62ed41768a9280a3028427e910d06ca30bc31c80390d760274035866b282e222440383210616027c2fb823b00e6083402880b305da3522059c9f50a1a2b02028c051185d028601c8aaf081101ae01c806b014202cc38880bb2296280a05dc0390d76076461740b38072028435d8c2f221a0d940ec8a02814330bc27e910d06ca280c286820d166101ae01c8a730d7617dc11d809d0b9e30bc31c8bfd160603c403586ed049622343888619087e3f9204fc74d0dde1b7410b409d8c722e3c0398039185e17dc60a8b35045608ec562802985da3fac3888ab30052352204ac66b045650b4aaf407b84264182039c6ef00e6109203cc7110a2500e601c820d00f100e603d874d0dde17dc3cd94312816082c01c8c51025a08e461e861a80731cac3cd809505be00e204ac72b0bee50c431c874d0dde08e461e84cf011e29545478767066a17d4076803880f7025439585f700fe045c03d80ab0c72038c14780e918761d3437786dd13f200e478083b1062a1d9c06d8b46812b15bc04a407f80fe045c2ba80958d3e55a203fc07f00f6038c07380e901560a3c34f82cd066a412c1bc8f9880ff1bbc106892280f7128487e94ae80f31cac3a686ef221a01e434f95690b4e1454179803880f344343958c2f0bee104c3cd85150a2200e488686dd0a260c541d54077840a505c63040738e2200b201ccc2f0816081c63386ef00ea13f401c895f16fe01cc1bd8a650cd62e1457981b1281500e661780390816081c63386ef00ea13f449981d910b208944038a15152500e663386ef00ea287431c87110072293403589f280eb00b43b1407388161ae438d85fc80a3289428381d880470b1452c401982261562006c7890b7100162be8c448003000400288bd0e0a1b944db8635001a0064045400d8002001445e800c8033000400288bd11d1003603f88e91355002e0c18698800b003403d807710ba4eb40058005077a01044d6400d803200344a4821d0fda001403a8079053e0bb4493401993661fb4002807500f2252439a82a5122d002e4dc80190046000400c93b9113200141de8109117e1c2427e9209113a218c03b807b001632d404f402380f601e4103932e8033008c00c8d3f13bd008e00c80010046226445f92090e0a278c37280a08047006401189b70c6a26ca011c07b00f24f4c4e040198032000400283bd04c6042200cc023136e006445e8897000200141de810900f601e44ef85d70762334c3294023800200141de8ba3021100660008005077a042438286e5174626da005c0010e1213f403981be800b000400c8051000a02ec04a4005800202cc04e8019000a01240059209004627a2059c0050002299c0288019000202cc90489e28167309c002409d80a20004002809d003200140009209017602cc011896a8177000400c920900a200144f180238c5e008a059c21d044a08ac00080192412001449f82931221014600c80510001028631a89b680ff0004371807e813f4eb44e9409d8092006404ac9790dce01fe382800080a318d4011d565136d0066002801900461d74000807300ee01ec03a80790a96061c9ed8cbd0e1603843668d131a1a120c4c28bdb204a035c15586a6804722f444b885d000201dc03d80232772299c9d689c8804701dc03d93ad138d006600c8c4f0001006600080098e022c640ca8016800b00040028b1913162554004810912da008c4a28019172e264a011c07500f202ea00cc0010e5600140a1800992aa001458c898b0eb615340008073001200644c98a5d128a1ca40c286c9004e1a144fc93bf011e331200ccaaf0013001458c898b0b0a000403b807b131e4ee444c889d117e218c90493ad051100160048019131600144aa4019843a0036202800080132624004898f0016262c00688bd10ba0004084807700f6033c18a8405275a08dc1928982801b5454000400b89a250349dc400993120004004898b01ea09f44a28315155e01049df899313060e1ca37400992aa00044c487010a0226644b68aaf002d00161128920800326f40058a632c6226b4000895b12e2006403b807b275a217c8a389492b92249a000c6dd062a1bcc00294732c62006406780090cb6196413c80a10032033c00480050cb61b7418a86f32c6202f40008c47004602ca000c07f0001) (ReplayFast.packedGroup 6 0xca41de86df0d9a1b740d581270f521f140ef858506061464546809b2916578a013c11d0176183c17286df0d921b7401382ff060e08ec792808d0d421aac02780e907960f541b78af5035253f421880c7026206f454680490a0a026c36f86dd151a482445e857b0ffe214442e81b6837b345c52f8cef1a72351c697846b0f5906de39386df0146170429286df15862e34ae48b32835304741e586cd1c860df2074c04f0d561a8479286df004e08ec36e8d351b0e360454685051b0603a408e86df004e08ec69a8307011a026c05d843109ae36143978b571af1047608e802717521b741b586df047634d45468a6d014600142ea809b071235e208ecba90d8e1b3436e811d05a60b4457d411d804e55448a7811d026606a402786df047655440db87ab1a8106de365804f2aa22dec1e286df0d8e1b745468505191a046c0b28dad09ee110c9678d968353013c36f8d810886210208ec6df04761c9c36e8373150e347c536811d0021056639387231e723d720a9c1451a3d04c636e813102720dbc4c8411d828a05440ea8cf71b06170426d941280ab0154967410b9b0203a621e8d7c81831b7c1a2835109b634d46c38d791b0a1cbc04d40bb8dbe1b7431e40518aa608f2027c0510c72013a042c89f0e42237c074404f986a013c028863b18662aa4085857316de13041e7404f83f22564028863b009e087c7b881a8809f02140278bfa810b2aa4042821f0c1e2fec028802d06061efc78b81da810b01443aa86dd15521e845b780510c7630cc08585730eaa30c41058bbf068e28ac16481d50032044c3d8881f10e6054c8b280852742167c0db838b0aaa02ea027caa900a218ec619821d0ece013c1de83290c1e3cec125800306d204f40de83890eaa087c0ac8515041e047485b88ad11c20c2c406832f277e2b1c08f87bd0926030208ec0510de20ca410f81590a9e13c42568b710aa604745bf420fa6d238bc2198b7719ae1aba0dec24b287630b40de81dd195e03ec17582f10ce603cc083404f977e014431d8767043e298cb188c31185e083c0278bab13f20e1c17294c911e108f62528d2c843f014431d810b0ae630cc55482b915de042c6198573155225741e7420b844a1ba40de824b061a0e2410f8caf287603ec1058440843f0e2418686e90b9e3b1461688df11c2239c116821f0ffe22c4406888f104618549d180f316260f0c1f6813f035606fa11cc721100e227c46f880b0dd2173c126950527460e2458992c917f2082e07986750ce604fc07041f98c7601420accb0d00a1042e4b380508017023c0488bab062a33149f6800b1415014661c8051021607e40ac85730bee182406888bd0982227a0fccc3900a2082c619860901a222f444081f922a22e120fccc39041607e4619420b9632042e0858c33047a30e40288c330416005a085cc3900a2182406888bd0bee15cc260808b840e227a028c2451866022c61c8051009208e4366810b009215cc5df8b1d16de1ce4ad841f996162aa2028cc39048a014412a80d1117643ac6198b1d12b230c45338bab040601041c38c3511e230ba028c255186601445158b1d1cfe1b2401381f90ec201046b1425581a222f4619838516dd09161028016810f021c2f58a0a847b098c00b42399866088673f80f480d706e4035421386362c7a002c6f70e9e088410586830e861f940e78f6f0b66084c2a581870c52031c0028a551832038c0d040058a960014555421384421bdc2d98009042603d410582050dee1d3c34187430a9e1f941c382070cca344438288c510ee31a42808597091e29541728929180d08de02085c2846b30f411b4221846a088211bcb9f156108d61d8917d0b950886004870106e627f2109cb990425085e2ed85d90f9e0052109cb97041700240844205808608120decbc10e3606f2004c009020a0912004c0090489066689d8708820f06e405e40438c762d8c69f8263008618d479d81050415016e1098a8080870bdc31d810506d618d402184050c7618d402d8107127a005c15b874f0d4234641474107800631ec1258bd280b7085c202863b0c6a2c640018107002e023c67891350332066c02d928f04421e6c250422196f209b455e4217846a18d413284050c76041418b40e9aa0a42dc23b8389061a208c403877907820f0caaf913701b206bc07442139a8a2d52105c109062d08165c995470d061d3c6fe412f81a222f444f94eb0e32319a039c399103201ca068c0d1040a1c24904820b0a120834109849f093a3cfc0638571025d084e38480d12412081428484fd0eb607b4230420d862a0eb412f93b484171c1437287092412141462a420581a21c24904893881a31c2413185050115000600080d0837f000498a41b180021e6201ec001007902b600080ac832300048d5418f800216420c4c0010b990616000869c82d7000412b4025800200920b1c001238502a600080a8829b000470d414380021f62078c001235d03b6000962e81d300044b140e1800223ba06dc0012101035e0009474818700048e940bd8002469205dc0010f2502ce000879c8143000494f409d800221e203bc00123c501ce0009202802b000400a406b8002473202fc00121f5016e7248169148901460288aa9044a2dba028cb6f00b615343ad813d00be482445e80510e520d0c543405f827a17dc04585090226))) (q (ReplayFast.packedGroup 6 0x10c62f404d98be19ac591404b903602ca01fc30d07121b9c22088ad2c2616343bc95ba804f03640d7805e801b003401f84eb004d00fe025804f088a00fa013c04b009e111436f804d004e104c67d800d0b5e348c0d580bb0d3e366c160814901aa121c27e86c70aca210c6c9847101b6030c01e8d510652072c69d4027804e1c8c02a404d8096013c21f84fd001a009c36387230d9601a427b804d00ab1abc2978f88809b1b1c02584fd0dba1b2c006804f087e01a427b81e10dbe25bc5b9844508264c4467180e30656269c026805480d3078436e8ac909d633940ab8d7c80ab009c36f8646809b009c02693e080971b7c025805500d2104c6cb406989ae003202ac04b001a009c02a84d71ae50156025804f0886015400684d71b5901560278443001a012c243854f0d8e00ec26b8d290d3e13ac6da8d01058205140d580550b0a15944218da708e206c202ac6df0dba015448f404b809e00342a786df0dba104c025803f088610e448f8d9d0b4e0156103819918e900fe02786df0826012c00680270dba05546b68d910076169c34f8d230a32366c26d813d058211d467d80e11af603bc0b28ce2801b1b1c365800d007e13c2025c22f088a10fc6c8403f80d2003402a804f0096025c39386df0e4600fc2c2849f0b8a104c04684450e461c9c2e286c70d9a1b7436584f502b207840ad8ce3039203f496f88a903e62bea046c69f01aa1b1c3658db5058211dc27a815b039236340dd872f26de028201fc069012e003451a869f0096015423d803f0dbe1b74217403f809e1b1c36e86cb086613d4307862b007e111456481e102ae338a01fc0d50dba365c6ab8db5007e06246c6834106de0dac09e83bd05f101a6006804f004e1b7c6b984130175003636f8413012e012c0608055001a01a4046804f004e347421c8d250dbe1b7431e82c30c56283a046c04f08721b7c36e891f01d21a7c26681af009e161421c808d1b460b0423b81b0811b1b7c01f808d08ee11bc6d581f51182356a046c1af02d6023416082bb1ab602fc6b4408d835e034c2c286dd011903a60d780d30b0a13f401386dd1ade1a7c26f8d7719ea11dc0a280e901421f1c0938cbf1252183c0c440e9804e35dc7bf82c71a96357405fc62b1e2d01a604b804b01821c9c36386dd0d9605dc28c8165105e4c42006c0c11a461b1c36e86cb00d205dc28c84df2622059467d80e319c6331c2ce91c7001901a62c28069017e11dc2378d9b1f76364a05fc0c11a46161403480bf0d3e366a05fc4df19f605142c281af004e35b406a86dd0582023604e87c1024e0ef45e340698182348c0d780271ada03546c8869f08e6366c01282c10f5202cc437806919f602fc0a281650922338a034cd23035e1c9c0af85610e5e091c6c44055809e012c04b86df00aa340c0348db309be04e46d04069809e1b7c222811c80ab1b1c365811f09ea047c0138d750dbe1b7402a826f0c7a3564315890e80ab030469581450356009c6ba869f1b6e0b0406a804f0dba28d46cc803f0872058c0348da108e20ef46d4940f03ea183c6ac930d1171012e046804b009e1b7c26f8d7d08722102025c04f00961c9c36f87230dba360c2e28445087e0cf46bd8d7d00aa05ca025c097011a012c36f87971b06013c22288408097009c55686df0dba013c025833d0b76104c0858d828097009c55687270e4604c40ae804b053501a606a8068811b1b1c36584f5012e361401386dd19ee35ac0dc869f1b0e0b0423b808d027a3f6c074408d804e35ac06a809d0efa028489187270e4604d424880db1a6a0a6c0468002827310e408ec4131b31042e2228d7a812f054c09c80270e461abc36f81710216025c0278443082606a204bcdad09be36740278daf08e636040138d7103ce1c9c36f87230dba10e428c8d950b8e106445491fb1aaa362c13782bd03761ddc04b410b804e1c8c357815302e204e40858dad09be057c08e410b809e009c39186af02a605c409c86c70d96110c0d4852f09e2057c08541a99b2e137c0aa417199fe243c027852f088633ea0aacd91087a36520a9c11f004e1c8c35786df0dba243c311863c82731b1c36584fd0272047c27a4139824a33fc09c81e119d104e607e813902ae360209cc0270dbe1b744a596451b02350415b837302562a32098c02702ae05545564127835e077a092c447009d0476085804e81831b7416a40bf8dba14642d3890e8177009c2228d6c811b014c05f402781761b2404680c1024e023405d86c9024a047401386cd011a1b1c098835707aa030409c813301761c9c36f87230dba10c4275804f0606171411d8b4f1592350c49889131e3e05c46ab4131804e0e6c08e412789be049635094fc81830234013811d01761b1c366835b07963bf2046c0bb0c560234060813d01761b2c277890f023a1c9c36e94390ada1462074c15319ed0306013811d0dbe0d1406082971a6903060138345011a04f408e80bb0c4a3ebc36e821d06060cf40608124811b009c121811d05ca1b7c36e808d026603a4093408d8d9a0474013813104860b9436e808d024e0d840b492251a69049e52289f30fba0342046c6cd023a009c098808d024d04c61ea83d127ed049e013811d0dbe049c68f408d804e047436f808d19ee049e1b080e986060042046c0bb0c56243c2a786cb09de009c08e86251f5e) (q (ReplayFast.packedGroup 6 0x43c5bf8b85036a06ca087c0d1117a02fc51940f581a6001410380f529d6043c7698abe821f00145c440f580ba001406880dd232203d408786670a360a44095812f023206cc5c2412f80ba01f6602807d181504ae0208aba82330344463882319aa2cf2087c6670082320207ac05d232200a4085866700ba034400285f7062a038c12481b519010376027812b043a299c06888bd110207342058a3280bb17dc593805c80e714e4014405d81a6081c069827d164a043c08c802901a603d40ab831501a209f402e8073155e06d45064073821e046401480d301ea03444638823118a21dc19489bb0a1e4f64965899503aa069406e82bf16c206ec2a880728233034c07a805d0bee276451689bb12a2179a087c0d301ea034445e827d00ba53ac44f8719005232cc4ec8a0d1686254458d405d80ba15342a5810f005101760af8005004217dc067810f0052061c08c8985042600d402e825a821f03d418a80d1040e001428d812f142e06d4516410b800a00a42a2812e8113013c26b803b0a25017600480d1117a214408580890052013c282966500b9042e00281eb021600841068c50821707ac00281e90042042a02ec1ed03ae2dfc0e981e303d207ac06888c7104604cc00282071836329418a92690786043c1c38cbb0b960df49f78efd0052059c02e86770a9e3c220ebc1d303da07ac06888c71046231443b8329000a081c2cf8b6108d207640eb8c2907920f0c06e81da83af074c0f680d1118a21dc1038b610a9e075a0edc2bf037601ca0ecc1ed040e074c5b0854f27be034445e88510052599c02741d7a7be4ffc01441cb8a2a01fc2ee41c9935e0aca0dec31500824fb4005802902ea27e48af881f103a2174875951d115501060c3854b050e01041c08b4d07462d5a0dbd09d212e14847bb41b1a01210fc80541a9880e013a0d3c9d90051003600683368333003468a4189801a52720bbc00d11b905ce00694b882e30034529416b801a149a0b2c00d06b1058e00685ee82bf00349f5415d801a0d2a0adc00d1941056600692f082af00342074155801a2f7a0a9c00d0c05040e0068102827300344ce4135801a0fea098c00d0d59049e00692f28243003488c411d801a1b6a085ccc50b950056492801480130024056c0d301e900fe34189068013002402780ad180e04f4002803f16be2e9c1c485052ade3a9446d88b3118e153c0d7847710462d7406c82c10322154c9ef8028807f04f40028505007e231c5e6800518f23aac18688232a2e2e441c488db15c62d7423b82c1035e0364754807680bf036402f40ad8012013c2828b81000a042c0908291023a00fc46388231176202487588bd0ffe287c6938a29216e557cb098b5d057a09ac0564121800a042c3718715007e22f43ff88c7104622ec875811d143e349c5038a29216e557c1e088b31d4a06bc14e82ef05d211dca7a8190823b001401f88bd0ffe28545e6410b800a2fbc6708a6081d300349ed4049801a274201fd3dd0f2100265938049007e0022046c187005100260048c78807f013c282804d27ba22ec8758049007e31a2026c00d16a100fe006875d06062a84a5c8029807e18ec046804d18262a7c0148a250143019c0274029809e01340468a9f007e00a4633871501422ed420586f10a2a18e460a8b690b9e092c4d4829510fd02ee289804e811b00fc31d8c5f16fa00b427e804f1e6228ec0468ab4814300fc090803f009a2a7c02780a1144a2da4283808d01750286244803e812f002c4fc404d809a2df2034c28706fa268436882e115b10136034803f0052319c02680970e2a082c55a4097807e18e463040858e2a0212026c03f009a12245e44069807e18ec62f4055801a1ca2026c04d1476025c050806900aa03a40278ac10a0e023202ac05517b103a651d804f156a143404640e38016084206dc30d07122002050ca63007d025e01f80970eae447204bc5f7009a01a402a80a1007d0136006803f18ce1d343778029147601343d088d3190901a60348a3b0226359a034c3891492285408987fd0ffe03ec875881f2a0a42dc1e083c3059606bc23b80d901510156026804f007e2b0c3aa834700ce292a026c63b007f00fc633800518c900fe006805500d21cac632804d0212005c73f803f191e3a8434093990bd61bec3b5828d09f2279a01fc00d0e56319406d8291002e01a473f8c85012e1cac6328055009a005c0348c1317b200fc128830d0712161c670850124d22b8ca8b8b9111b604440eb8477020d036e006806918ca01540268109164639fc06d80e318262f646428389007e080c647824b04a2140405688da81c7010c59140db964601a46328055009a04245b18b8c80d300346328221009b003406d804d0522038a026c04d01b6010c074866700d103a60068e7f01d232145118c6481d3036c6328715040e069a026c00d0099038e31f840e81b7003406d804d98ca034445e872b0e2a39fc1038017009a227a06dc00d18ca034402a8e7f01b6305c03e8c1081b7010c631828518ca1b8c1438d5f1755015606d8c6514ce015206dcc6500aa012406888bd110204ac10e84d118c501566328009002e319402a8b2681a7003473f40c187121ff43ff90eb103e148c85b40bf8816013a05dc63b1825028631d8bd8810b08e4042409795e609f45c6408d844a0762034cb2300ab) (ReplayFast.packedGroup 6 0x20402786ef0c7600e41de804101a601ec2d98413006250c400f83690f3604b426782350ece3e844a582ab0866144c34f8c5d1765007e03d8031010218eca1886ef0b6601fc00f9569295e019c3508c510c35007e03d801f00620204377863b286216cc047857e803f01ec040863b0062010401f801f1672072a01fc07b010218ec01894310dde16cc08086468063020437785b300822ff431d8039077a034c3a7823b019e1a0c7b78253007e30740c4821b2c6214cc08e8a4f0be20de4028807514aa48dc8a7803080eb020437785b30fae3064018c03107210146020808101a6033c60e809f0dde00fc31d841317fa013c01c83bd06d201d403c86ab00a101ee03d80810c7650c4a05874f2b9a0ec4a9983af031a064c075904a810300e41de80d30e9e1bdc040804302e6002c11b800502a61d14038819d0cda1a845ca81c48103034c02081b5019e01ec10280050b9e020408c40398072043c0698049032900e601c81f70e9e00e40b98029009e010406980970816170c2528099180a1294b33872d10aa30ac12e8aa681332dfc3968b84807300e403dc0d3077100e631d823b009e01040698039032a033c60e8a6d0d06104c04f807b1811025e087863b180d025669b95248103046c04a812a80f72d943888269036209ec3098445201d01ae7db87111f9d019e3a787430e8e0ed448240518476204c46a8eb116ca332c4f94041a2fa0e8431a917d008218e4005404180a218e40d9823b008245f4830868900d200ec02786f5015a3ac4033861f0c5606ec0ae8b6507ea55640b64069809e18e42c080ad0c563ac2028c63922fa0ec41b540418d121d3c584879b008218d431c80d3026645f4014871905ca0e1c03d8c3d169e057c03540418c7204ba005c05106920144005919100820204028800b055e0bf415a9191009202940718091067626842ea84f9071d0146024808100160abc17280d3040e0e1c0388043033a1c5c035400b8102002c1da83b3008650c437b879b0469002e04080d3070e002c02180491d4206d400294310b9e043c08580dd0dd2010401480510aa60c2c0de80688017034c10e820701020e1c038804302aa067400581b5012e05d40c3802902160374466866f0d69025e0aa8071040e0e0c1858f07288a0342005c0430102002c0c38cc122660b8c11f400b810201241c380d3008605540ce80a5040e002c1bb809700ae0b94035400b8102002c1c180990122346a052c31d0ea50266021831b047d025e0408043286217b40bb8209012e02646628d0f173d026634584310c65025e0408fd3008650c40b180d30bda05dc104877500920e0c03889750052081c4d0836b01fe064c09381da8103025c01483790016152c04081a0812f0a1c02180d30a3604cc0028071039a0462040c28700860dd4141837905b202040698049080202642a583db011e02444e6830902e2104c0e788fb0906121c2014087855608fc02981c8801701240e0800b010e175417e8305008650c43cd80c6810f070400582fd060a3cfc06383b1009204e4172838701a6021c18a8f3f050e080475089fb27da282c07186610bd2060c36784791936120466481a8810f010c002804900e20554333820700d743fc087400b80d601241b9806b0016021c4fc8071008600140b08c530052013c0be81d88017025c043942f0086002c0388207000a05f4532409780920dac035c105010e0704024806b037607ec06f89f900e21c5c02180050cce04641a7810a80d750bc0e0804903d2314405286d1012e021c035942f03d2010c6288071040e03dc0eb85c90052076e002804f02fa104c84c9097213a111c28f8e6483af121c0c5c599009d03de0e880f6820b010c082406b808601ac082c2d901fe0abc02b818b26c501ae0e0808701ce01240528043285e157c40b80c70776118c19480e72622013c0be841320ce427c84e84c505821e5c88780d51e323a6c077806a814b50bc1d986f71561021e3ad80a500a90126026875d0606075c34b83dd020a05f40248029009e00147b8863d03b2021c03841d99536221c42b96670215075e0dd804f00ce02b20e9c173005107364f680ac800b001463b41bb800a29120dac00518f506ce0028a8c833b001450c417d800a19120b3c0050cf9057e00288f482ab0014b144153800a57ba099c0052b5104be00289be825700145e9411b800a2cb208cc005170d043e0028c0c821700146374109800a2d0207ac00516a503760028c8281a300145d840ad800a2af2045c00515f901f60028a7a80e3001463f405d951600a2004c3150239001600280088073390c13286572c2d002666c8be1007218d40044039862a00e42f581530dfa047425180d300ba18d4002802901a200e42f5810b19a229c4528405d807217ac0a98155007217ac03840318236067200dc02f003600c40be4039800a34fc069800500ba033c03e808b021203a43ae83030a9600a463c81090e0200e4a37408b800a01f40688315117643ac04581b5005227642a58187070e4fcc4e6408b80ba31e203ec005049201746529209117a3004045405d815a034c06888bd110203d410e84d101ba001402e810f00fa303a087c0f5043a034445e8881000a13443ff805d021e270c5c48c8106421adc0058bab106e27e2087c0dd01ea087402e80d1117a22042688291062a)))) (q (q (ReplayFast.packedGroup 6 0x30ec08b93690202040c00b9095212e11b40c2401d823a00ea009c083006200cc001811d00261d9c7d0803f29ca008c00e803b81765214357401d80a200c4a728f87003e020c61d811726d2040434f8103008a007452c805300b200ec0c6804c80b305a47248a40804700c4a7286ab00d2001c05d940f09ae5214219800b0266252c724807e802700c42098083006200cc75886ab000e01a4350815f003e02ec02e813902a61324216800b0266008c03480bb09ae503c00380030106024402c807f00ea14b4009405d80d2135ca07843307fa023c32e8157187a05fc02e403384ce09940628c3b00663b5c03e40458006011430994a2812b08cc834402b812a04940154095a172037c85f402b81c642ea00ec0330056007404a402f805e00ac00e8699051a197a03cc2b10c0e01e204bc01f157d00b6016809682c700b4665405b805a016a0b0c02d0ba9001634a800482bf00b4643415d805a2b2a0aac02d158d054e01686d082a300b43cb4149805a29b20a1c02d102504e601683c4826700b46484131805a47b2097c02d12ad04b61b280048257145c00241278de60012091c6f1000904763aa8004823700b46124119805a2a8a087c02d131904360168c0a821700b454e4109805a2d9a082c02d1811040e01683ba81ff00b451440f5805a2db2074c02d1501039e0168b6a81cb00b461140dd805a2ee2068c02d06d1033e0168aa4818f1c4400240b9805a2bb205bc02d162902d60168b16816300b458740af805a30a2055ca0116bd026e0028051281501b618a837f02ea01b204ac605058901b6389808c8087026401c40238c0a008a005c5150009001e002914b001600140038b9d1ff6010c20994530c6e27cc66d84268087001431d80070021002e84c8005000e18ec08d4007800a010c7dc8007038e002c0cb870d00a9001e003809f2159001e26f806f000d010e0a8814b198642b474f806d008501ae00284fd0e2201ac0758fb481271444002403fa8160012016c005005a1c4401f408b8c720012044c0bf0359020e83b800481033fe40758ff680ff01940688fb5212e3c6484f909d08e206ac165858f032101f621980ba8087137c05d403f800a18e431d802d0eb2104c03e807f011607940f78089010608ec3b381590606048c01f828b031a0acc02180bb05b232b404081b68107104c041408b800a18ec2098f4d0476020e0408ff680ff001403e813d0c76104c00f802d0eb2087403f809b01160f7c1f1922105a60c1c02180930106154c2e0854d02623f1a049c4d7102e02ea045c0050c76007c03e821d00fe026c209802d0eb207cc04485c10106154c0e9408388264274040c0a1058501fe0028759010101f6002863b08261d6403e811b13e601fc7fb801101033d340ac879e80ff001431c863b0eb208ec3a583031f0901f679880048083154c0204073800a1bc42a7855309f60144a078072809b01340db407b811a0dfa03cc103196101d663e824b17a901c67fa827120c901be5708004809b03ac0264069a20a0012033c30f02850186125863080bb03440db404da14e3de429090a08093041474d4029811a00a2010c30d0dd6110200bd08901d6422a005cf1d029242b2003d09901d6428a002c01f002e034c103800b0e32001c01080050cd602fc0d9911e8043034c010404380a203a2010c0070212007c010807d002e001407a800b0a861c541e7808a8043001c00b815e8017023400f80510016020c05580b5016e02e4010808f009a23ea005c05100aa007c024804d00160174109804300c21b64033837f070600d416c81f080c3014403080430426001c01485a90b6206840cf825b0126296401a87bd01fa19240b5810d0375018636a86d71066020202ec05100ba0104040405d809201340288055003e001c02e80290b62068412d9025023a02c4049405d8092002c03a845a8017014403c800a8093014402a801f000e033c02e804900fe023c040848b133d01763b5838307021b5c569404980a2001c0678043042601240cf825b14b21b1401a838300ba019c07e8649039e02040dd865b02061364037810c80930144024808f03864ada024c007019e012462880510086084c03080af01ca039c0348a59006a1ef499e80670cb60022034c207000e033c57f82590ac600140af8069036a173c1b981b3012901a61b981b300d1018606381d103822fac014404983ca2d22021c07500f60202003c01f01a6001a005c0410051001e0218005009201c42e8800700a202340b3800b06fe1b64103808108961942024c007011a0182003c00700920186143800b0701012607f800701ba010c00281670092002ca488119021e0214095400782ea037402180050216154c003816700c1001e2a9800b0406266c5c58bab036a112c336800729fe437208ec3830702073ca12408f811a0144047411b8d6228fa082c0eb1d39040623c8b2881ff150c08540f790f6037c32140098dfe0022027c421009d03ae21c804e81c710f402740df887e013a068c443009d018e031804e80cb019402740ad888a013a052c40d009d027e283804e813313fc02740298a7600a2047c53d0051020629f802880ff1154014407b88ae00a203cc567005101d6259802880cf12d401440518a9600a2020c4ad005100fe96d8048807b035401e403981a62dfa018cd3f003f) (q (ReplayFast.packedGroup 6 0x9400080310036004c008823b015a037c20990088027027c000c0250042007400b860f0cda000401880110476004c807801b862a000a009c0170c1e19b430980291fc90006050866d0042009430783150002000e08e81230caa04d43578139086500060318025006208ec00e8123002e001433786730cea1ba400080270036004c001861301d63be4820814100f23a0a001c23b201e411c0018149296a05148cc83c301ae16f2000c0210cda00bc01280310476005c00286730cea183c3978001201e05241c680770faa52d401190468003007400b860f0cda184c0718029209a09fc3558143204e00047d34029805e008a013c0170c1e00ac85d90050d56184c83a90390fc63c5c82f4023804605e409440258cda008400b860f17564f1400989ee804319bc55d801d0142290a002c021000a19bc5c2866d0062039c09783290c1e1cac074805b004a003405c402580620ca430782910d1e088c11d80eb01be005c7f2900b1dae0992010c005004219cc33a8329001e04f41c48a832c5a029c1258821101a2fdc19780650626041a010c0050cde19b401083290e562e140188965001a2bda010c0050cde19b401085f706521cac5c28919001a29a2010c02104960e24013832f0b9e0094189824b071219cc33a86e90052186444688931122214441188e307820f0c85b82f1035e0384059813f028e075443789610ab900a608f8017083e13cc2a78ba52996051407040278b9e008401283130622092c1c486730cea1ba4405880f0ef22034440889111ce20843b290b707820f0c17881af009e03c411380a50c01009637487151162202c5fb40218246005c1c486730cea1ba425186c30042092c5fb88ad101e153c448831f0ec9008636183890dd2008401383328043128c0918017023e481401a40058ce619d43748715061a00842e78025002e048c0148389000a092c0138b13023e00d4019854f103e22c425184f48053048c00b80250042173c33787150cda00a4309829510fe02fc4d4810a8053173c18686e900821864449877906620e1c01440418496042a01ec71f097612e414c8322807707f4aaf4029821a2e2c058402580425584335822b2b650086337866d00760084018811b023a0a4418683290c1e005c11d814902320c841258803241e09cc17286af005e195413280f6804300ec18686730cea1ba438a80210c22093c01e8b130082451c453955f04520094a658a15037203e425381be804b00ec37486750ce6008402091472abe1844127803d16261c5418688a709464e8c1c4829d004a2e94964854f0a821474014402583564804754802480831ba433a867300761844127803d16260e241868715104223841e183c1216e06bc1778041115e0a7419087fd0eda03e405e9165094a02a2020c1af061a162402093a30ffa1db428e80a8808304fc0c8403d87120c3438a880b0ef220343ff88b111ce2084aaf93a301e642dc1e183c1045206bc177829d01da03c444f886b095616242ae402187120c341948715226e0084456880b101a06bc3ff88212abe0f04177829d113e1624007813d032100ee18683290cde19cc33a866d0076092c007813d00820e240ee8bf70042202c40681af0ffe2084aaf803d0781010601883290e56043c08d80b7001b2e2c9e282870082054c36a86d70d9e343c00640418ec22e2c9e2828702c21b5c7e9403b807600c408c403b87120c3433986750dd2009c89b8b13049e00d40dc8033103e1ffc191955f008e08c43e591c7013a018c2484033878600cc1e04035974a532c019c1ab00bd009e3bc880d11ce20848ae83c3004e0f02002c30d07121ba40108331115a06bc405880d0ffe208450d805f0781000e002800280470d14001401d825a000a00dc33f0005005e063800280270d04001400f81a2000a005c12b0181002600180c70351000e0418002800f02fc63c4003811601a400580170142002400380e30062010405d897d1dae3fe4136801119b6000a004c013002e006c034812700621aac004815109aa003c11d87671f0e048401a8a051e2e008a007c06909aa004c0938eb118760662004c6ab0d3e00c4034800b008a00ec0048095001e03ac158803301010026009816f003a0022007c0650142004c194806901923ac42cd800f1e2e03bc06582c7012a11d451380c300e201ac76b9264808b004c0b7806909a6002200bc017008301a400984df09a6049c18a8164802f01a40058013008203ac0718007002e01140a2814b00de3c640248137129659147fb80310d560adc0b14045807601a4037806a802f005c03440418062104c1619094807701a4005801302f604c2019c27120cd008e11d8013024e015c0438fb0803b004c16e8f010cfd004e034800b00d2004c00e80930046045c09d4023803a048c355801300d2022c0ad815109be00c407e8fa108323ac4024806b029627ca00ec0690026137c018818a8027022c0094017801627ca009c083003e00c40098abf0e2a005c00e890900de081c161889f1fee237c2e080a3029242dc0208072803b00c408e8291007e104c161801d032e066c9ea8df91c39007678c8e9b028227cc6fc816902b2387200bc013010600c4019800304761d9c7d08291007e539416180511e32005c1568e1d1bf204f40a0894b1d35005e00f9067057a035417a87fb003a) (ReplayFast.packedGroup 5 0x3c0188ab8801f00c400a800d179a005c0108113001d008600e801b801a28fa007c021002e003400e8025070e027c0078327100a215c00d400f8042005c006801d004a0e1c00780d31461009600086e9019a1ccc17688df11c2281c3ff888f02260c8c19386c129b9008600a80010dd2003400b8021070e00c40a480dd003a03fc08992b4804300c400680170292005406e801d01fe044c193880510ae027c00dc961034d0056000800d002e0c341258bb700590046186838900c1003600b8027003e0034089801d148e003400e8017004e044c00d85f7002a179ca9a88830022008200ac00d002e009c089801b044a034c103831500020074a938a3d14862eac9f683870029003600f80170036089401285f712e6034c10380372a4e2fb45e88287001a1a1c0aa86a1029d009e00b801b0b9e02fc10c401b802e009c4f98113013e00a438f80bf2956221c42b801b0d86132a014c017004e27cc00f8abf004a044c00086e90b9e02fc04f893310aa213c442889121d6180430a8617045a013cac580670e65009e012801d1521009600b80bf004a1c54376830d0b9e009c45884a50135009e000802711be54140854027834622342c94025817e173c00f8abf044a00ea011c001089a2b92010c715115d006e05f84cb007a562a00bca830036005c018808b1741006e01c80310212183c00b801f174e1ba40008021003a2d7c05583890035008600b801f174e010c0ae82410135006ea82863111c21b041e64017803e2e2400b85f7000604240458b592a0a238444785931705005e00e80a1142100560ba808d0e26154c43188e50e6d004e1c493a301f61ff43ff90eb1012207ca8290b716260f041e1800108ee0b040dc80d9031e012c25e8678801f0c5403d913f00d9002e0ff8014801308940058c2c8007022c001800100122e8401f8ad701ca0774028855301a6327a004c11d00060004336800900262a24067801715be199c0078084802f24d4395800c8027000408280030002002c5c14011823a003e2a0805480130004001800f023a002400880f5016a286c4018885017e4ba2008c0010712002c57c866b014e088c4a0881f103a09d444090eb1dca2e141a985fe80170004186822503ba036ca1d8477035e0b0406c804b0ed219e2004ca89019e29dc335822b2ac2021406d96690a8216240058ace800b022c5f440038002022c5e74001806219bc002800117a200140008a9100021cac33680110cda183c0008003042a005c07b86ab08260022008c23b1f0e0032001c60f0cda19bc002800117a2503c08e872b0caa197433086af0dae0b3c0aa80028003183c336801d0042))) (q (ReplayFast.packedGroup 3 0x45408882bd11be026c0058545094a174c1cb400580020012003c00101160412000c00d005a00c40698015003a005c007800d000e00040088bcc800f0034003801f1949001e04c800d040e005400e813d002e003c00f809b17de060418681150222001c12586ed094a1c64263887d109e17642ed88090299005600780a10062006a007c00f001a005c04b8031002a2a5c00e89f3013e00c408c809b0a8a006443980d3034a2b3200ac031023200041489505185a237c3ff93a3008e044404d8217094a008a007c00d001e025c00a801d003e00c40508a60802b003c04b800d002e00c400f8b4b015e35945f7400f801a) (q (ReplayFast.packedGroup 2 0x7c00080031482026c00b8113013e001400380010a8a022400c8abf10e6034c0d28ace800b000c0008a5b01422b5a001c00118fa007400b80070002000c0048ad7000a0c34ae98c2d04d62eda004c01d0006005c00380bf001600240008bce80171c5400e801700022a6418680130dd6574ca828c2d176e) (ReplayFast.packedGroup 0 0x310116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41210 : (runProg 6 (evenMask 217) (s41210,get4 s41210 0) p41210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h38 h42 h64 h78 h84 h90 h93 h100 h102 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7530 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z4773 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5596 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7714,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R (R Z5075 u84 84) u90 90),Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R (R Z5749 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2852 120),Z7102,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4022,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R (R Z5211 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u42 Z2254 42),Z6218,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3071,Z7230,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4428 u38 38) u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5367 u38 38) u90 90) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2446 107),(R Z6550 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7578 u28 28),(R u65 Z24 65)⟩,⟨Z875,Z4809,Z875,Z875⟩,⟨Z1768,Z5636,Z1768,Z1768⟩,⟨(R u116 Z2644 116),(R Z6995 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3820,(R Z7748 u28 28),(R u7 Z310 7)⟩,⟨(R Z1098 u30 30),(R Z5120 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5839,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7133 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z499,(R Z4139 u84 84),Z499,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5256 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6314,Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7254 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4490 u100 100),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u93 Z1583 93),(R Z5403 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2481,Z6642,Z2481,Z2481⟩,⟨Z3415,Z7415,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7608,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4854 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,(R Z5682 u100 100),Z1829,Z1829⟩,⟨Z2722,Z7039,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),Z3861,Z7788,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5165 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u42 Z2149 42),Z6046,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2946 57),Z7174,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4191 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2348,Z6382,Z2348,Z2348⟩,⟨Z3257,Z7301,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4551 u38 38) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6888,Z2501,Z2501⟩,⟨Z3469,Z7456,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,Z7668,(R u4 Z153 4)⟩,⟨(R Z964 u84 84),Z4893,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R (R Z5727 u38 38) u102 102),Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),Z7062,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3883,Z7843,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5185 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2225 107),Z6134,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩,⟨⟨Z584,(R Z4286 u90 90),Z584,Z584⟩,⟨Z1426,(R Z5322 u90 90),Z1426,Z1426⟩,⟨(R Z2426 u43 43),Z6462,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R Z784 u14 14),Z4687,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1656 u94 94),Z5488,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2530,Z6911,Z2530,Z2530⟩,⟨Z3517,Z7494,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7539,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4780,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1720 42),(R (R Z5603 u38 38) u102 102),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2590 116),Z6971,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3783,(R Z7733 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R u93 Z1060 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2022 71),Z5819,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2856 120),(R Z7108 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),Z5218,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u42 Z2258 42),Z6238,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7237,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4443,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1560,(R (R (R Z5372 u38 38) u90 90) u102 102),Z1560,Z1560⟩,⟨Z2458,Z6570,Z2458,Z2458⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z881,Z4832,Z881,Z881⟩,⟨(R (R Z1790 u3 3) u43 43),Z5642,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u116 Z2648 116),Z7005,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3824,(R Z7753 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1105,(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),Z1105,Z1105⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5848,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7147,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4162 u84 84),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1341,(R (R Z5263 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2320,Z6334,Z2320,Z2320⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7267,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4510 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,(R Z5410 u90 90),Z1588,Z1588⟩,⟨Z2486,Z6662,Z2486,Z2486⟩,⟨Z3425,(R Z7424 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7623,(R u1 Z44 1)⟩,⟨Z924,Z4876,Z924,Z924⟩,⟨(R Z1839 u52 52),(R Z5688 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2738,(R Z7043 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z334,Z3866,Z7799,Z334⟩,⟨(R u7 Z1146 7),(R Z5170 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6074,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z2951 121),Z7184,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4211 u38 38) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1377,Z5301,Z1377,Z1377⟩,⟨(R u126 Z2377 126),Z6402,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3261 u125 125),Z7314,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),Z4635,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5456 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2505,Z6892,Z2505,Z2505⟩,⟨Z3475,Z7463,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3752,(R Z7690 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨Z969,(R (R Z5057 u84 84) u90 90),Z969,Z969⟩,⟨(R u7 Z1986 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z7072 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),Z3895,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1184,(R Z5192 u84 84),Z1184,Z1184⟩,⟨(R u107 Z2232 107),Z6150,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3029 57),Z7211,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4307 u90 90),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5344 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2430,Z6490,Z2430,Z2430⟩,⟨Z3322,(R Z7343 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z795 78),Z4719,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1666 1),Z5494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,(R Z7502 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7549,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4788 u38 38) u90 90) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u38 38),Z5625,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,Z6978,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z290 78),Z3789,(R Z7738 u28 28),(R u78 Z290 78)⟩,⟨Z1076,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1076,Z1076⟩,⟨Z2035,Z5824,Z2035,Z2035⟩,⟨(R u120 Z2860 120),Z7121,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4123 u84 84),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1250 57),Z5239,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2274 107),Z6258,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u116 Z3117 116),Z7243,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z685 78),Z4456,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1572,(R Z5393 u90 90),Z1572,Z1572⟩,⟨Z2467,Z6602,Z2467,Z2467⟩,⟨Z3380,Z7394,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨Z887,(R Z4843 u100 100),Z887,Z887⟩,⟨(R u107 Z1808 107),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z7022,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R Z7763 u28 28),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R (R Z5136 u84 84) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5858,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2938 57),Z7154,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4168 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1363 u28 28),Z5285,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,Z6354,Z2330,Z2330⟩,⟨(R Z3232 u64 64),Z7278,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4527 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1592 93),(R Z5417 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2490,Z6686,Z2490,Z2490⟩,⟨Z3433,Z7437,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7633 u28 28),(R u65 Z68 65)⟩,⟨Z935,Z4881,Z935,Z935⟩,⟨Z1897,(R Z5696 u100 100),Z1897,Z1897⟩,⟨Z2744,Z7048,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z338 7),Z3875,Z7808,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5174 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2216 107),Z6090,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2956 121),(R Z7192 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4239,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1384,Z5309,Z1384,Z1384⟩,⟨Z2403,Z6418,Z2403,Z2403⟩,⟨(R u126 Z3293 126),Z7324,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z754,Z4644,Z754,Z754⟩,⟨Z1640,(R (R Z5460 u38 38) u102 102),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7471,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3758,(R Z7694 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1993 7),(R (R Z5737 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,(R Z7085 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1199,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1199,Z1199⟩,⟨(R u107 Z2236 107),Z6182,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7218,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z597 u68 68),(R (R Z4327 u38 38) u102 102),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R Z1445 u84 84),(R (R Z5355 u90 90) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2434 107),Z6514,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3328,Z7349,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4756 u84 84) u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6927,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7517,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,Z7561,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4801 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5630,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2637 u52 52),Z6986,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3805,(R Z7743 u28 28),(R u7 Z305 7)⟩,⟨Z1086,(R Z5097 u84 84),Z1086,Z1086⟩,⟨(R (R Z2054 u38 38) u56 56),Z5833,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2866,(R Z7128 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4128 u84 84) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6298,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7249 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4482 u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1579 u29 29),(R Z5398 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2477 u64 64),Z6618,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3386,Z7407,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3656,Z7601,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4848 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1822 4),(R (R (R Z5661 u38 38) u100 100) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7031,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z3854,Z7777,(R u71 Z326 71)⟩,⟨Z1129,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨(R u42 Z2141 42),Z6030,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2942 57),Z7162,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4182 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1368,Z5290,Z1368,Z1368⟩,⟨(R Z2342 u125 125),Z6366,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3244,Z7286,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4539 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,Z5437,Z1598,Z1598⟩,⟨Z2497,Z6884,Z2497,Z2497⟩,⟨Z3445,(R Z7448 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3715,(R Z7647 u28 28),(R Z87 u68 68)⟩,⟨(R Z943 u3 3),Z4887,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1919 u102 102),(R Z5704 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,Z7054,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z3879,Z7823,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5179 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2221 107),Z6114,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2963 121),Z7199,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z576,(R (R Z4266 u90 90) u100 100),Z576,Z576⟩,⟨Z1390,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1390,Z1390⟩,⟨Z2415,Z6438,Z2415,Z2415⟩,⟨(R u126 Z3303 126),Z7329,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4654,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1652,Z5482,Z1652,Z1652⟩,⟨(R u57 Z2521 57),Z6904,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,Z7483,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,Z7707,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5069 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5742 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2848 u56 56),Z7091,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z402 1),Z3990,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u56 56),(R Z5203 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2240 107),Z6198,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z3057 121),Z7223,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4347,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u93 Z1487 93),(R (R Z5361 u90 90) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2439 107),(R Z6534 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z803,(R Z4766 u84 84),Z803,Z803⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2567,Z6939,Z2567,Z2567⟩,⟨Z3547,(R Z7524 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7534,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4776,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5600 u38 38) u102 102),Z1706,Z1706⟩,⟨(R Z2585 u58 58),Z6953,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,Z7723,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),(R (R Z5752 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2853 120),Z7103,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4023,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),Z5214,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u42 Z2255 42),Z6222,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7232,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4439,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5368 u38 38) u90 90) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2451,(R Z6554 u28 28),Z2451,Z2451⟩,⟨Z3355,Z7370,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,Z7581,(R u65 Z25 65)⟩,⟨Z877,Z4812,Z877,Z877⟩,⟨(R (R Z1787 u3 3) u43 43),Z5638,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u116 Z2645 116),(R Z6997 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R Z7749 u28 28),(R u7 Z314 7)⟩,⟨(R Z1101 u30 30),(R Z5121 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨(R u120 Z2913 120),(R Z7134 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4142 u84 84) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5260 u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2316,Z6318,Z2316,Z2316⟩,⟨(R u126 Z3200 126),(R Z7256 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4494 u100 100),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1584,(R Z5404 u90 90),Z1584,Z1584⟩,⟨Z2482,Z6650,Z2482,Z2482⟩,⟨Z3417,Z7416,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7609,(R u1 Z41 1)⟩,⟨Z917,(R (R Z4855 u38 38) u102 102),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z5683 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2725,Z7040,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z331 71),Z3862,Z7791,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5166 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2151 42),Z6050,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2947 57),Z7176,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,Z4194,Z550,Z550⟩,⟨Z1374,Z5297,Z1374,Z1374⟩,⟨(R u62 Z2351 62),Z6386,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3258 u125 125),Z7304,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4552 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5447 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6889,Z2502,Z2502⟩,⟨Z3470,Z7457,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3739,Z7669,(R u4 Z159 4)⟩,⟨(R Z966 u84 84),Z4899,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5728 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),Z7063,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3884,Z7845,(R u71 Z364 71)⟩,⟨Z1177,(R Z5186 u84 84),Z1177,Z1177⟩,⟨(R u107 Z2226 107),Z6138,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3019 57),(R Z7205 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z585,(R Z4290 u90 90),Z585,Z585⟩,⟨Z1427,(R Z5323 u90 90),Z1427,Z1427⟩,⟨(R Z2427 u43 43),Z6466,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z785 78),Z4691,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1658 u94 94),Z5490,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),Z6912,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7496,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7542,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1726 42),(R (R Z5604 u38 38) u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 Z2602 116),(R Z6972 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3784,(R Z7734 u28 28),(R Z270 u38 38)⟩,⟨(R u93 Z1064 93),(R (R Z5084 u84 84) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2023 71),Z5821,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2857 120),Z7113,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4042,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨Z2259,Z6242,Z2259,Z2259⟩,⟨(R u116 Z3105 116),(R Z7238 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u78 Z680 78),Z4447,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1562,(R Z5390 u90 90),Z1562,Z1562⟩,⟨Z2459,Z6582,Z2459,Z2459⟩,⟨Z3373,Z7389,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z4838 u38 38) u100 100) u102 102),Z882,Z882⟩,⟨(R (R Z1791 u3 3) u43 43),Z5643,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u116 Z2649 116),Z7009,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R Z7755 u28 28),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5130 u84 84) u100 100),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z5849,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7148,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z522,(R Z4163 u84 84),Z522,Z522⟩,⟨Z1355,(R (R Z5264 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2321,Z6338,Z2321,Z2321⟩,⟨Z3211,Z7273,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z710 7),(R Z4511 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,(R Z5411 u90 90),Z1589,Z1589⟩,⟨Z2487,Z6670,Z2487,Z2487⟩,⟨Z3427,Z7427,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,Z7624,(R u1 Z45 1)⟩,⟨Z926,Z4877,Z926,Z926⟩,⟨Z1871,(R Z5689 u100 100),Z1871,Z1871⟩,⟨Z2740,Z7045,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3868,Z7800,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1148 7),(R Z5171 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6078,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2952 121),Z7185,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4212 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1378,Z5302,Z1378,Z1378⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6406,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R Z3263 u125 125),Z7316,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4636,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R (R Z5457 u38 38) u102 102),Z1637,Z1637⟩,⟨Z2506,Z6893,Z2506,Z2506⟩,⟨Z3488,Z7465,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3754,(R Z7691 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨Z971,(R Z5058 u84 84),Z971,Z971⟩,⟨(R u7 Z1987 7),(R (R Z5733 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z7073,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z3903 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1187,(R Z5193 u90 90),Z1187,Z1187⟩,⟨(R u107 Z2233 107),Z6166,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3031 57),Z7214,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z594 u68 68),(R Z4311 u90 90),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2431,(R Z6494 u28 28),Z2431,Z2431⟩,⟨Z3323,Z7345,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z796 78),Z4731,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1672 1),Z5495,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6921,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,(R Z7512 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,Z7557,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4793 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5626,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2632,Z6979,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u102 102),Z3792,(R Z7740 u28 28),(R Z296 u102 102)⟩,⟨Z1077,(R Z5094 u84 84),Z1077,Z1077⟩,⟨Z2048,Z5826,Z2048,Z2048⟩,⟨Z2862,Z7123,Z2862,Z2862⟩⟩,⟨⟨(R u42 Z456 42),(R Z4124 u84 84),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1251 57),Z5240,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2275 107),Z6270,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3120,Z7244,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z687 78),Z4467,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1574 u29 29),(R Z5395 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2469,Z6606,Z2469,Z2469⟩,⟨Z3382,(R Z7401 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7593 u28 28),(R u65 Z33 65)⟩,⟨Z888,(R Z4844 u100 100),Z888,Z888⟩,⟨(R Z1814 u100 100),(R (R (R Z5657 u38 38) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z7023,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R Z7765 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5137 u84 84) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z5859,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4170 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1364 u28 28),Z5286,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6358,Z2332,Z2332⟩,⟨(R Z3233 u64 64),Z7279,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4531 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1594 93),(R (R Z5432 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2491,Z6690,Z2491,Z2491⟩,⟨Z3439,(R Z7444 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7639,(R u65 Z69 65)⟩,⟨(R Z938 u3 3),Z4882,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1909,(R Z5697 u100 100),Z1909,Z1909⟩,⟨Z2745,Z7049,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3876,Z7809,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2217 107),Z6098,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2957 121),Z7193,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4247,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1386,Z5312,Z1386,Z1386⟩,⟨Z2404,Z6419,Z2404,Z2404⟩,⟨(R u126 Z3294 126),Z7326,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1642,(R (R Z5462 u38 38) u102 102),Z1642,Z1642⟩,⟨(R u57 Z2515 57),Z6897,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,Z7473,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3759,(R Z7696 u28 28),Z194⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5065 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z5738 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2842,Z7086,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z396 1),(R Z3978 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1203,(R Z5200 u90 90),Z1203,Z1203⟩,⟨(R u107 Z2237 107),Z6186,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3048 121),Z7220,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z598 u68 68),(R (R Z4328 u38 38) u102 102),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,⟨Z3331,Z7350,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R Z4757 u38 38) u84 84) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6931,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,Z7518,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7563,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4802 u38 38) u102 102),Z859,Z859⟩,⟨(R (R Z1763 u102 102) u106 106),Z5632,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2640 116),(R Z6992 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3806,(R Z7744 u28 28),(R u7 Z306 7)⟩,⟨Z1088,(R Z5098 u84 84),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z5834,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2877,(R Z7129 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z477 78),(R Z4130 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5246,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R Z7250 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4484 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u93 Z1580 93),(R Z5399 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2478 u64 64),Z6626,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3388,Z7408,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3661,Z7602,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4851 u38 38) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,(R (R (R Z5662 u38 38) u100 100) u102 102),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7033,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3858,Z7778,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u42 Z2143 42),Z6034,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2943 57),Z7163,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z540,(R Z4183 u84 84),Z540,Z540⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨(R Z2344 u125 125),Z6370,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3246,Z7287,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4540 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,Z5438,Z1604,Z1604⟩,⟨Z2498,Z6885,Z2498,Z2498⟩,⟨Z3446,(R Z7449 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R Z7648 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z4889,Z956,Z956⟩,⟨(R Z1920 u102 102),(R Z5707 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2764,Z7055,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z3880,Z7826,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5181 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),Z6118,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7201,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z578,(R (R (R Z4271 u38 38) u90 90) u102 102),Z578,Z578⟩,⟨Z1391,(R Z5319 u90 90),Z1391,Z1391⟩,⟨Z2417,Z6446,Z2417,Z2417⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7331,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z780 u14 14),Z4666,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1653 u94 94),Z5484,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2522 57),Z6905,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,Z7485,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,Z7708,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5071 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2010 71),(R (R Z5745 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2849 u56 56),(R Z7097 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4002 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,(R Z5204 u90 90),Z1210,Z1210⟩,⟨(R u107 Z2241 107),Z6202,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7224,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4363,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1490 93),(R (R Z5362 u90 90) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2440 107),(R Z6538 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3341,(R Z7356 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z809,(R Z4767 u84 84),Z809,Z809⟩,⟨(R u65 Z1700 65),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z6940,Z2579,Z2579⟩,⟨Z3550,(R Z7526 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7535,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z4777,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R (R Z5601 u38 38) u102 102),Z1712,Z1712⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6961 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z247,Z3780,Z7727,Z247⟩,⟨Z1056,(R (R Z5080 u84 84) u90 90),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2854 120),Z7106,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4026,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),Z5215,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u42 Z2256 42),Z6230,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7233,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4440,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5369 u38 38) u90 90) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,(R Z6558 u28 28),Z2454,Z2454⟩,⟨Z3357,Z7379,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z7583,(R u65 Z26 65)⟩,⟨Z879,Z4830,Z879,Z879⟩,⟨(R Z1788 u3 3),Z5639,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2646 116),(R Z6998 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3822,(R Z7750 u28 28),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),(R Z5122 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5842,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u120 Z2914 120),(R Z7136 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5261 u38 38) u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2318,Z6322,Z2318,Z2318⟩,⟨(R u126 Z3202 126),Z7260,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4498 u100 100),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1585,(R Z5406 u90 90),Z1585,Z1585⟩,⟨Z2484,Z6654,Z2484,Z2484⟩,⟨Z3422,Z7418,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7613,(R u1 Z42 1)⟩,⟨Z919,(R (R Z4857 u38 38) u102 102),Z919,Z919⟩,⟨(R u4 Z1833 4),(R Z5685 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2731,Z7041,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z332 71),Z3863,Z7795,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5167 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u42 Z2154 42),(R Z6062 u28 28),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7177,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u4 Z551 4),Z4203,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6390,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨(R Z3259 u125 125),Z7309,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5449 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2503,Z6890,Z2503,Z2503⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3741,(R Z7688 u28 28),(R u4 Z160 4)⟩,⟨(R Z967 u84 84),Z4900,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5730 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),Z7064,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5188 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2228 107),Z6142,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3020 57),Z7206,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z588,(R Z4292 u90 90),Z588,Z588⟩,⟨Z1430,(R Z5326 u90 90),Z1430,Z1430⟩,⟨(R u107 Z2428 107),Z6474,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3319,Z7339,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z787 78),Z4702,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6916,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7497,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,Z7547,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4783,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1728,(R (R Z5606 u38 38) u102 102),Z1728,Z1728⟩,⟨(R Z2611 u118 118),Z6976,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z284 78),Z3786,(R Z7736 u28 28),(R u78 Z284 78)⟩,⟨(R u93 Z1067 93),(R (R Z5086 u84 84) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2024,Z5822,Z2024,Z2024⟩,⟨(R u120 Z2858 120),Z7117,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z436,Z4043,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5221,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2260,Z6246,Z2260,Z2260⟩,⟨(R u116 Z3114 116),Z7240,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u78 Z682 78),Z4448,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1563,(R Z5391 u90 90),Z1563,Z1563⟩,⟨Z2461,Z6586,Z2461,Z2461⟩,⟨Z3375,Z7391,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨Z884,(R Z4841 u100 100),Z884,Z884⟩,⟨(R u107 Z1802 107),Z5648,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2655,Z7010,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R Z7759 u28 28),(R u71 Z319 71)⟩,⟨Z1114,(R (R Z5131 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5852,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u120 Z2924 120),Z7149,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4166 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R (R Z5266 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2323,Z6346,Z2323,Z2323⟩,⟨Z3228,Z7274,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4523 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1590 93),(R Z5413 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2488,Z6674,Z2488,Z2488⟩,⟨Z3428,(R Z7434 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7627,(R u65 Z66 65)⟩,⟨Z930,Z4878,Z930,Z930⟩,⟨(R Z1893 u38 38),(R Z5691 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2741,Z7046,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),Z3873,Z7802,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6082,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2953 121),Z7187,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z559,Z4222,Z559,Z559⟩,⟨Z1379,Z5303,Z1379,Z1379⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6410 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u126 Z3291 126),Z7321,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4642,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R (R Z5458 u38 38) u102 102),Z1638,Z1638⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3489,Z7469,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3756,(R Z7692 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z973 4),(R Z5060 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1990 7),(R (R Z5734 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z3927 u100 100),Z387,Z387⟩,⟨Z1193,(R Z5195 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2234 107),Z6174,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z3033 57),Z7215,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z595,Z4319,Z595,Z595⟩,⟨(R Z1443 u90 90),(R Z5347 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2432 107),Z6502,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z797 78),(R Z4751 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1674 1),Z5497,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R Z6922 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7514,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3609,Z7558,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z853 65),(R Z4795 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5627,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2634 u52 52),Z6981,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3801,(R Z7741 u28 28),(R u7 Z302 7)⟩,⟨Z1079,(R Z5095 u84 84),Z1079,Z1079⟩,⟨(R Z2052 u38 38),Z5827,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2864,Z7124,Z2864,Z2864⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4126 u84 84) u90 90),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5241,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2278 107),Z6278,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7245,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4470 u38 38) u100 100) u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1577 u29 29),(R Z5396 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2472,Z6610,Z2472,Z2472⟩,⟨Z3384,Z7402,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z897,(R Z4845 u100 100),Z897,Z897⟩,⟨Z1819,(R (R (R Z5658 u38 38) u100 100) u102 102),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7024,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R Z7767 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5140 u38 38) u84 84) u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5862,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z7158,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z531,(R Z4172 u84 84),Z531,Z531⟩,⟨(R Z1365 u28 28),Z5287,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R Z6362 u28 28),Z2336,Z2336⟩,⟨(R Z3234 u64 64),Z7283,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4532 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1595 93),Z5435,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2493,Z6698,Z2493,Z2493⟩,⟨Z3441,(R Z7445 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z7644 u28 28),(R u65 Z70 65)⟩,⟨(R Z940 u3 3),Z4883,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1911,(R Z5701 u100 100),Z1911,Z1911⟩,⟨Z2757,Z7050,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3877,Z7812,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1165 71),(R Z5177 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2219 107),Z6103,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2961 121),Z7195,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z573,(R Z4263 u90 90),Z573,Z573⟩,⟨Z1388,(R Z5314 u90 90),Z1388,Z1388⟩,⟨Z2409,Z6430,Z2409,Z2409⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7327,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z777,Z4650,Z777,Z777⟩,⟨Z1649,(R (R Z5463 u38 38) u102 102),Z1649,Z1649⟩,⟨(R u57 Z2516 57),Z6898,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3501,Z7480,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,Z7701,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5066 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z5739 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2843,Z7088,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z398 1),(R Z3979 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5201 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2238 107),Z6190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3055 121),Z7221,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,Z4338,Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z5357 u90 90) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,Z6522,Z2437,Z2437⟩,⟨Z3333,Z7352,Z3333,Z3333⟩⟩,⟨⟨Z801,(R Z4760 u84 84),Z801,Z801⟩,⟨(R u65 Z1694 65),Z5504,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6934,Z2556,Z2556⟩,⟨Z3545,(R Z7522 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7565,(R u65 Z22 65)⟩,⟨Z864,Z4805,Z864,Z864⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z5633,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2642 116),(R Z6993 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3808,(R Z7745 u28 28),(R u7 Z308 7)⟩,⟨Z1089,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨(R u120 Z2064 120),Z5837,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4131 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5247 u38 38) u100 100) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2296,Z6306,Z2296,Z2296⟩,⟨(R u62 Z3182 62),(R Z7252 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4486 u100 100),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u93 Z1581 93),(R Z5401 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2479 u64 64),Z6634,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3390,Z7410,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3663,Z7605,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z913 u84 84),(R (R Z4852 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5680 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7037,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3859,Z7779,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u42 Z2145 42),Z6038,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2944 57),Z7166,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z546,(R Z4184 u84 84),Z546,Z546⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R Z2345 u125 125),Z6374,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3255,Z7289,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4547 u38 38) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨Z2499,Z6886,Z2499,Z2499⟩,⟨Z3447,(R Z7450 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R Z7649 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4890,Z958,Z958⟩,⟨(R Z1921 u102 102),(R (R Z5725 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7056,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,Z7827,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5182 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),Z6122,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7202,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z579,(R (R (R Z4272 u38 38) u90 90) u102 102),Z579,Z579⟩,⟨Z1392,(R Z5320 u90 90),Z1392,Z1392⟩,⟨(R Z2423 u43 43),Z6450,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7332,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z782 u14 14),Z4667,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1654 u94 94),Z5486,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2524 57),Z6906,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3512,(R Z7491 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3769,Z7709,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5072 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2012 71),(R (R Z5746 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),Z7098,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4007 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R Z5206 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7226,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4422 u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5365 u38 38) u90 90) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,(R Z6542 u28 28),Z2441,Z2441⟩,⟨Z3351,(R Z7357 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z811,(R Z4768 u90 90),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5590 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6943,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3563,(R Z7527 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7536,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z4778,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u42 Z1714 42),(R (R Z5602 u38 38) u102 102),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2589 116),Z6966,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3782,Z7729,(R Z268 u14 14)⟩,⟨(R u93 Z1058 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2021 71),Z5818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2855 120),Z7107,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4030,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1228 120),Z5216,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u42 Z2257 42),Z6234,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7234,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4442,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1553,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1553,Z1553⟩,⟨Z2455,(R Z6566 u28 28),Z2455,Z2455⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7584,(R u65 Z27 65)⟩,⟨Z880,Z4831,Z880,Z880⟩,⟨(R (R Z1789 u3 3) u43 43),Z5641,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u116 Z2647 116),Z7003,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R Z7751 u28 28),(R u7 Z316 7)⟩,⟨Z1103,(R Z5123 u84 84),Z1103,Z1103⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5845,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7145,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5262 u38 38) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2319,Z6330,Z2319,Z2319⟩,⟨(R u126 Z3205 126),Z7265,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,(R Z4506 u100 100),Z705,Z705⟩,⟨Z1586,(R Z5407 u90 90),Z1586,Z1586⟩,⟨Z2485,Z6658,Z2485,Z2485⟩,⟨Z3424,Z7419,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7614,(R u1 Z43 1)⟩,⟨Z922,(R (R Z4858 u38 38) u102 102),Z922,Z922⟩,⟨(R u4 Z1836 4),(R Z5687 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2735,Z7042,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z3864,Z7798,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5168 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6070,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2949 121),Z7182,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z553,(R Z4207 u100 100),Z553,Z553⟩,⟨Z1376,Z5299,Z1376,Z1376⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6398,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R Z3260 u125 125),(R Z7310 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4627,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5452 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2504,(R Z6891 u28 28),Z2504,Z2504⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3750,(R Z7689 u28 28),(R u4 Z161 4)⟩,⟨(R Z968 u84 84),Z4903,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5731 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),Z7065,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1183,(R Z5189 u84 84),Z1183,Z1183⟩,⟨(R u107 Z2230 107),Z6146,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3022 57),Z7210,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z591,(R Z4300 u90 90),Z591,Z591⟩,⟨Z1439,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1439,Z1439⟩,⟨Z2429,Z6478,Z2429,Z2429⟩,⟨Z3321,Z7342,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z788 78),Z4715,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1663 1),Z5493,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z7498,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,Z7548,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4787 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u42 Z1732 42),(R (R Z5607 u38 38) u102 102),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2613,Z6977,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z287 78),Z3787,(R Z7737 u28 28),(R u78 Z287 78)⟩,⟨Z1072,(R (R Z5087 u84 84) u90 90),Z1072,Z1072⟩,⟨Z2030,Z5823,Z2030,Z2030⟩,⟨(R u120 Z2859 120),(R Z7118 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z440,Z4046,Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5236 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,(R Z6254 u28 28),Z2261,Z2261⟩,⟨(R u116 Z3115 116),Z7242,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4455,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,(R Z5392 u90 90),Z1571,Z1571⟩,⟨Z2463,Z6598,Z2463,Z2463⟩,⟨Z3378,Z7392,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z885,(R Z4842 u100 100),Z885,Z885⟩,⟨(R u107 Z1805 107),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,Z7017,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5134 u84 84) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5855,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7153,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z525,(R Z4167 u84 84),Z525,Z525⟩,⟨(R Z1362 u28 28),(R (R Z5267 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨Z3231,Z7275,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4524 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1591 93),(R Z5414 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2489,Z6678,Z2489,Z2489⟩,⟨Z3430,Z7436,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7629,(R u65 Z67 65)⟩,⟨Z932,Z4879,Z932,Z932⟩,⟨(R Z1894 u38 38),(R Z5692 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2743,Z7047,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z337 7),Z3874,Z7803,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5173 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6086,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2955 121),Z7188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4227,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1381,Z5308,Z1381,Z1381⟩,⟨Z2401,(R Z6411 u28 28),Z2401,Z2401⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R (R Z5459 u38 38) u102 102),Z1639,Z1639⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z7470,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3757,(R Z7693 u28 28),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u4 Z976 4),(R (R Z5061 u84 84) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1992 7),(R (R Z5736 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z7078,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3931 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R (R Z5196 u90 90) u100 100),Z1196,Z1196⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z3045 121),(R Z7217 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z596 u68 68),(R Z4322 u100 100),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),Z6506,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3326,Z7348,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4752 u84 84) u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1677 1),Z5498,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7515,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,Z7560,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4797 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5628,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2635 u52 52),(R Z6982 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R Z7742 u28 28),(R u7 Z304 7)⟩,⟨Z1082,(R Z5096 u84 84),Z1082,Z1082⟩,⟨(R (R Z2053 u38 38) u56 56),Z5830,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2865,Z7127,Z2865,Z2865⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4127 u84 84) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),Z5242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2287,Z6294,Z2287,Z2287⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7247,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4472 u38 38) u100 100) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1578,(R Z5397 u90 90),Z1578,Z1578⟩,⟨(R Z2475 u64 64),Z6614,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3385,Z7404,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3653,(R Z7596 u28 28),Z35⟩,⟨Z909,(R Z4847 u100 100),Z909,Z909⟩,⟨Z1820,(R (R (R Z5659 u38 38) u100 100) u102 102),Z1820,Z1820⟩,⟨(R u116 Z2694 116),Z7026,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3841,Z7769,(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5141 u38 38) u84 84) u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u42 Z2140 42),Z5871,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2941 57),Z7159,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4176 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1366 u28 28),Z5288,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2339,(R Z6363 u28 28),Z2339,Z2339⟩,⟨(R Z3235 u64 64),Z7284,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4535 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,Z5436,Z1597,Z1597⟩,⟨Z2495,Z6706,Z2495,Z2495⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R Z7646 u28 28),(R u65 Z71 65)⟩,⟨(R Z942 u3 3),Z4885,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1914,(R Z5703 u100 100),Z1914,Z1914⟩,⟨Z2758,Z7052,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3878,Z7814,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1167 71),(R Z5178 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2220 107),Z6110,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2962 121),Z7198,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,(R Z4264 u90 90),Z575,Z575⟩,⟨Z1389,(R (R Z5315 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2411,Z6434,Z2411,Z2411⟩,⟨(R u126 Z3302 126),Z7328,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z778,Z4651,Z778,Z778⟩,⟨Z1651,Z5481,Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7482,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,Z7705,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5068 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),(R (R Z5741 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2847 u56 56),Z7090,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3986 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1206 u56 56),(R Z5202 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2239 107),(R Z6194 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7222,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4342,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1485 93),(R (R Z5358 u90 90) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2438 107),Z6530,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3337,(R Z7354 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z802,(R Z4762 u84 84),Z802,Z802⟩,⟨(R u65 Z1695 65),Z5505,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6936 u28 28),Z2560,Z2560⟩,⟨Z3546,(R Z7523 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨Z873,Z4807,Z873,Z873⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨(R u116 Z2643 116),(R Z6994 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R Z7747 u28 28),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),(R Z5119 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2076 120),Z5838,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7132 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z493,(R Z4138 u84 84),Z493,Z493⟩,⟨Z1296,(R Z5251 u100 100),Z1296,Z1296⟩,⟨Z2306,(R Z6310 u28 28),Z2306,Z2306⟩,⟨(R u62 Z3191 62),(R Z7253 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4487 u100 100),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u93 Z1582 93),(R Z5402 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2480 u64 64),Z6638,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3665,Z7607,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4853 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u4 Z1827 4),(R Z5681 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2719,Z7038,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3860,Z7787,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u42 Z2147 42),Z6042,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2945 57),Z7167,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,(R Z4187 u84 84),Z547,Z547⟩,⟨Z1372,Z5294,Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z6378,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3256,Z7293,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4548 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R (R (R Z5443 u38 38) u100 100) u102 102),Z1614,Z1614⟩,⟨Z2500,Z6887,Z2500,Z2500⟩,⟨Z3449,(R Z7452 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,Z7656,(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z4892,Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R Z5726 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7057,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,Z7829,(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5183 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2224 107),(R Z6130 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7203,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z582,(R Z4284 u90 90),Z582,Z582⟩,⟨Z1393,(R Z5321 u90 90),Z1393,Z1393⟩,⟨(R Z2424 u43 43),(R Z6454 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨(R u126 Z3306 126),Z7335,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z783,Z4679,Z783,Z783⟩,⟨(R Z1655 u94 94),Z5487,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2525 57),Z6908,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3515,Z7493,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5073 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2013 71),(R (R Z5748 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z7100,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z418 65),Z4018,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1217 120),(R Z5207 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u42 Z2253 42),Z6214,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7227,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4427 u38 38) u102 102),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2444 107),(R Z6546 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3352,(R Z7358 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4772 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5591 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6947,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3564,(R Z7528 u28 28),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41210 ok41210)
