import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1053952271081603096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 8486457146985404858440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 936857584882286662) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 9060220968) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 8486403079600620503068) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 5682263782215928414216) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 936856481612562500) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 125351036977163) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028272) (lf 1026937269984591912) (lf 175926223028272) (lf 175926223028272)) (node (lf 12765570287955624935450) (lf 6493920523659648335884) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162395)) (node (node (lf 10478164998020038606868) (lf 1117018059967332363) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 1035927976698970166) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604255219359170628) (lf 909808495569223700) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391821))) (node (node (node (lf 1204359) (lf 100064618266635) (lf 1204359) (lf 1204359)) (node (lf 1333122667058085896) (lf 1117012562409111576) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8707800064226900869260) (lf 8634031101774372962380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 8191147093527231856678) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 136348770959400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 8634058096983858167836) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 765699906710355976) (lf 121510330671253) (lf 121510330671253)) (lf 136905708208312)) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 55530505150531) (lf 7527091331768779194412) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241869853) (lf 828747003226963980) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 990879889489084556) (lf 954848888546885656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 8486457137089800208438) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941383) (lf 828759098526138390) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 119852807421963) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1053928081825529884) (lf 15772016811) (lf 15772016811)) (node (lf 14027448519) (lf 8486529211176512684116) (lf 14027448519) (lf 14027448519)) (node (lf 15906513073) (lf 8191327237512327004198) (lf 15906513073) (lf 15906513073))) (node (node (lf 385035) (lf 1026915282369413164) (lf 385035) (lf 385035)) (node (lf 135802102669463) (lf 1053936877918584872) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967005335) (lf 747672311913824264) (lf 14967005335) (lf 14967005335)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377215173) (lf 7822320301741961707564) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 909804097522712588) (lf 778319) (lf 778319)) (lf 3326257)) (node (node (lf 14966579355) (lf 136347495235608) (lf 14966579355) (lf 14966579355)) (node (lf 936859236700815496) (lf 1035937872303685696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738633) (lf 101166211137574) (lf 66527500738633) (lf 66527500738633)) (lf 3457381))) (node (node (node (lf 1237127) (lf 900805692213133323) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 8043600157037493141532) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 630578722474393608) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 936857586492899398) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1035927976698888203) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 126450682822696) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865737) (lf 7969876220142187741192) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 1269787) (lf 1026940568519524359) (lf 1269787) (lf 1269787)) (node (lf 12027736542807803314182) (lf 9150539918246993887276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7181492323) (lf 7453232284685629177876) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 11476983971) (lf 1026920777309929496) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 1053962166686400576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164155175485482) (lf 107764488863812) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342701)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1026932871938015256) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 8486484168583169130568) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 936859783905542218) (lf 15906726117) (lf 15906726117))) (node (node (lf 614411) (lf 112155286634507) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7969930297422576746566) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 128649974513675) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 1026940568519524392) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745223) (lf 7822320307239519846454) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1071938082557460500) (lf 15906676933) (lf 15906676933)) (lf 3539277))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 1053968763756265496) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 8634058123372137234508) (lf 1695823) (lf 1695823)) (node (lf 16040943847) (lf 891813892429758502) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552868493) (lf 94562295316491) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507476) (lf 9150611967044938924060) (lf 1507476) (lf 1507476)) (node (lf 990909030104334484) (lf 891800696276959240) (lf 990909030104334484) (lf 990909030104334484)) (lf 761917)) (node (node (lf 46731190542357) (lf 1117002667811340360) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042086981) (lf 8486322023603420708908) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 909815095054909452) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 2080595991) (lf 1053928081825431576) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 8486484158687564480566) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720846534) (lf 7674728322658879438870) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 128651921014808) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 7379472334386467536924) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (node (lf 130857723101360) (lf 909820590197129258) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 81605370723245044590002182) (lf 1116987274648551468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974287311014) (lf 918834384642424872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716375) (lf 7969786148149640167432) (lf 16577716375) (lf 16577716375)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 1117004865827602443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 8633977040986658373676) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610177917086) (lf 792721505279934484) (lf 122610177917086) (lf 122610177917086)) (lf 3309887)) (node (node (lf 8191210140627843104918) (lf 918828887084204056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 981896874993221696) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 972868789715271718) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 954848892238331932) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 900805692213428252) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 87971265945626) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 114361558171728) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 109960223064128) (lf 1187857) (lf 1187857)) (node (lf 4362592311) (lf 981894675969933352) (lf 4362592311) (lf 4362592311)) (node (lf 5973286937) (lf 891787499989942280) (lf 5973286937) (lf 5973286937)) (lf 3260687)) (node (node (lf 10671595675) (lf 1053962168632688730) (lf 10671595675) (lf 10671595675)) (node (lf 13490512067) (lf 9150566939844758159404) (lf 13490512067) (lf 13490512067)) (node (lf 15772459235) (lf 792714905257377812) (lf 15772459235) (lf 15772459235)) (lf 3293511)) (node (node (lf 15369347235) (lf 112155286831128) (lf 15369347235) (lf 15369347235)) (node (lf 8634058124478159274122) (lf 1117018059967332416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 118759605141592) (lf 131407411765419) (lf 131407411765419)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 981901273039798296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 8634103157169387765832) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 1071971071261786192) (lf 1941709) (lf 1941709))) (node (node (lf 1663115) (lf 119856096297000) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9150503880653881835548) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 666607518621007880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583272) (lf 1071965570348154950) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 918844284206678088) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 1035953265466703912) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490077)) (node (node (lf 121506572230805) (lf 1117021358502264843) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874309) (lf 8633977046484216512566) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 882793497961725974) (lf 61029942616103) (lf 61029942616103)) (lf 3293521))) (node (node (node (lf 1597603) (lf 9060220952) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616842) (lf 819740897712603164) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 918828891043889196) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 819749693805658152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 999887087334047752) (lf 14564352151) (lf 14564352151)) (lf 1941725)) (node (node (lf 14295408787) (lf 954875276826345483) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853827) (lf 918828887084367916) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853197) (lf 7969741114352389636108) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 6375596055) (lf 4295295000) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 8634103147273783115830) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 972859989864153110) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 8412490002516081475612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 974965) (lf 7969930285327948841008) (lf 974965) (lf 974965))) (node (node (lf 1433745) (lf 100059853537291) (lf 1433745) (lf 1433745)) (node (lf 16711622839) (lf 1035927976698888232) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621060246) (lf 909828288926007304) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211529)) (node (node (lf 819742003734659206) (lf 1026937269984591883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7822338331541218279556) (lf 8412634126500250615852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585318752055656528) (lf 891800697082265620) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3440961)) (node (node (lf 88521290514576) (lf 1035922479140667416) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385788735498) (lf 1117004865827602496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 891806195445710890) (lf 1925227) (lf 1925227)) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 1026906486276390940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 1026906483658850332) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 101166210785318) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 882809987549134910) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 112159246352448) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893667069982) (lf 1117002666804314152) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711885013) (lf 936823496263729160) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 10671579283) (lf 1117012563415990362) (lf 10671579283) (lf 10671579283)) (node (lf 15503794375) (lf 8634112148975479734316) (lf 15503794375) (lf 15503794375)) (node (lf 15504007363) (lf 7453367392674450538516) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 15369347205) (lf 126450682822680) (lf 15369347205) (lf 15369347205)) (node (lf 42336231399437) (lf 7822338331533634011208) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 882809991307231294) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1117009263874179096) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301325) (lf 9150639012831959007304) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 122056528953438) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143932933) (lf 126450682626059) (lf 42333143932933) (lf 42333143932933)) (node (lf 11215841098488869093392) (lf 8634031075386093895708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 828744803935240200) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 972891875701358672) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094675) (lf 1026930672914726919) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 1117019159478976552) (lf 14161633475) (lf 14161633475)) (node (lf 1810525) (lf 7231799293808627335180) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 121506840682637) (lf 819740897712504856) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 8486421108292781178934) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 87970997403670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 112159246352408) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 954848888546983964) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 8412697198885266473044) (lf 6375989319) (lf 6375989319)) (node (lf 16040960177) (lf 891803992664358950) (lf 16040960177) (lf 16040960177))) (node (node (lf 7527046286980775231620) (lf 981879282806915079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 954857684640038952) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667271) (lf 7231871349203642138632) (lf 16577667271) (lf 16577667271)) (lf 210014640652350)) (node (node (lf 14295408773) (lf 1026932871938015243) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 1035922479140831276) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832738461) (lf 101164465848332) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 12819112095) (lf 119852807553048) (lf 12819112095) (lf 12819112095)) (node (lf 119310502109321) (lf 918844280247222336) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498665) (lf 101165405372442) (lf 57731273498665) (lf 57731273498665)) (lf 3539297))) (node (node (node (lf 188423) (lf 774704900767711243) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 819740898383806492) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448785) (lf 8634112179761805312100) (lf 5436448785) (lf 5436448785)) (node (lf 974947) (lf 891820490707484740) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 954863182198259723) (lf 1695883) (lf 1695883)) (node (lf 1556634) (lf 112155286831144) (lf 1556634) (lf 1556634)) (node (lf 1777753) (lf 101164197412872) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 48929945329673) (lf 1053958868151468043) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172896167501956) (lf 8043735273822407524396) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 193520221225040) (lf 87970863185940) (lf 193520221225040) (lf 193520221225040)) (lf 3547567)) (node (node (lf 2886000675) (lf 900819985864507416) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 1053958868151468096) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355938164705535475786) (lf 891809493980594224) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441003))) (node (node (node (lf 79174032212100) (lf 1116978478555529244) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 7527172387765978988572) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 828739306377019400) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 8191246189211708604484) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 116557561364544) (lf 10805715085) (lf 10805715085)) (node (lf 35738356260913) (lf 1035940071326973992) (lf 35738356260913) (lf 35738356260913)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 1286173) (lf 1035953265466703883) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 918834384642506806) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 7674737328758622568468) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)) (node (node (lf 30239724216359) (lf 954873077803057176) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 8633995070778330677320) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742821) (lf 104464342908990) (lf 7315742821) (lf 7315742821)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1117002666804314136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 8634031099575349706824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 972886381901316166) (lf 7315497005) (lf 7315497005))) (node (node (lf 106507) (lf 4295294987) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8633977032190565351452) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 720657313366704136) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 972885278631592004) (lf 2040055) (lf 2040055))) (node (node (lf 14026940553) (lf 126452897726528) (lf 14026940553) (lf 14026940553)) (node (lf 175926223011888) (lf 1035944469373550632) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765561280206010400794) (lf 828743704692031500) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195163)) (node (node (lf 10478164998020038606860) (lf 1117018061242564708) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852103) (lf 1053942375476887606) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382426180) (lf 936830093333495828) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440973))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331929608) (lf 1035953265466703896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 8781442903887011250214) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787525) (lf 819749693805658119) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318457409680) (lf 9150566931048665137180) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573217476) (lf 792721504474628104) (lf 990910679573217476) (lf 990910679573217476)) (lf 140754200232120)) (node (node (lf 945840594210685075) (lf 1035937872303685643) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 761941) (lf 7453178237092054122508) (lf 761941) (lf 761941)) (lf 3457321)) (node (node (lf 990878240020267148) (lf 981870486713761816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99135754527527676485877828) (lf 8634031089679745056822) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941351) (lf 7969786155846221561878) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 125353386082328) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 1116978477548240924) (lf 15771984035) (lf 15771984035)) (node (lf 14966989007) (lf 8634103163766457532500) (lf 14966989007) (lf 14966989007)) (node (lf 17248690353) (lf 972868785957175334) (lf 17248690353) (lf 17248690353))) (node (node (lf 647179) (lf 1035922479140667403) (lf 647179) (lf 647179)) (node (lf 105015642742935) (lf 1116987273641295912) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 6494019600652427411464) (lf 14161600663) (lf 14161600663)) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 1053954470104891403) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111478853765) (lf 8043681230626878980140) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 972854492306014220) (lf 778271) (lf 778271)) (lf 3359031)) (node (node (lf 12819095703) (lf 819749693805658136) (lf 12819095703) (lf 12819095703)) (node (lf 972888033719779464) (lf 1053952271081603136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500738601) (lf 891803996422455334) (lf 66527500738601) (lf 66527500738601)) (lf 3506533))) (node (node (node (lf 1368199) (lf 918820090991050763) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 8412535038512355262492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448521) (lf 666609718516678668) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 108864000032838) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 1053942377691824182) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 136347495432232) (lf 4362575901) (lf 4362575901)) (node (lf 48933972287513) (lf 882780300735184904) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)) (node (node (lf 50029859676187) (lf 1026940570868416602) (lf 50029859676187) (lf 50029859676187)) (node (lf 12027736546106405347334) (lf 8412697176895033917484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6913024067) (lf 7969741118750436147220) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 15235080355) (lf 1053942375476805656) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 1117012562409111616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 108864000491590) (lf 130307900137643) (lf 130307900137643)) (lf 3162479)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 1035940071326973976) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 8634058121173113978952) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 972888580924571722) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 7305577260705321746440) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 936857581124190278) (lf 2023607) (lf 2023607))) (node (node (lf 7674638256168252833928) (lf 128652189450304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13356277955) (lf 1035947767908483112) (lf 13356277955) (lf 13356277955)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3391773)) (node (node (lf 88521223397517) (lf 1117019159478976523) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 8043681236124437119030) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741859012) (lf 747685509140365334) (lf 129757741859012) (lf 129757741859012)) (lf 3178833))) (node (node (node (lf 1597579) (lf 9328459800) (lf 1597579) (lf 1597579)) (node (lf 58826892337187) (lf 1117019159478976536) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 909828290939273254) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 900814492534374444) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 8634112140179386712092) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 909815094786473992) (lf 990910679573102740) (lf 990910679573102740)) (lf 1711431637323710524)) (node (node (lf 10182981044251920580612) (lf 1117002668079775816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505150469) (lf 8633895976193365557292) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820701) (lf 972865489838211084) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 4228112411) (lf 1116978477548142616) (lf 4228112411) (lf 4228112411)) (node (lf 119310502125765) (lf 8634058111277509328950) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846502) (lf 7969876227838769135638) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291))) (node (node (node (lf 1155205) (lf 128649974185995) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 7527046286976412385308) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714443) (lf 9150639019429028773972) (lf 16040714443) (lf 16040714443)) (node (lf 1153052362329948336) (lf 855785096081817648) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 1187979) (lf 1187979)) (node (lf 1107989974287310998) (lf 954863182198259752) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16577519767) (lf 8191147077034557440008) (lf 16577519767) (lf 16577519767)) (lf 3514795)) (node (node (lf 10671546515) (lf 981901276059746388) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311429) (lf 9150485875051465343020) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376104025) (lf 101165808386068) (lf 6376104025) (lf 6376104025)) (lf 3350935)) (node (node (lf 88521290514576) (lf 954857684640038936) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829979623499) (lf 1026932871938015296) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282128667113555558440) (lf 999890387479543846) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 981870486713761803) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 918820090991345692) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 12349341813) (lf 14027399313) (lf 14027399313)) (node (lf 16510632146) (lf 999917876880851032) (lf 16510632146) (lf 16510632146))) (node (node (lf 1140957193) (lf 109955995140107) (lf 1140957193) (lf 1140957193)) (node (lf 4362592303) (lf 1026930672914726952) (lf 4362592303) (lf 4362592303)) (node (lf 8120901657) (lf 7674755336560062316552) (lf 8120901657) (lf 8120901657)) (lf 3293455)) (node (node (lf 10537361555) (lf 1053962166686400523) (lf 10537361555) (lf 10537361555)) (node (lf 127007083520195) (lf 8486529189186280128556) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789635) (lf 891813891221798932) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 1876131) (lf 116553870213144) (lf 1876131) (lf 1876131)) (node (lf 1679437) (lf 1053968763756265536) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 122058140024926) (lf 129207851638955) (lf 129207851638955)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1026937269984591896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301381) (lf 9150611991234194735176) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 999917875270238296) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 125353386082344) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 8043735265026314502172) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 720658412878348296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 8191291228506517274698) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 1053967664244621352) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253801626) (lf 666609717644263436) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522845)) (node (node (lf 121506572230797) (lf 1117021359777448042) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 891800697216483350) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 4295163915) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 85766202261532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 8634112166567665778764) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 101166210678822) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6346382602072256233604) (lf 918828887084204043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 94562295316520) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967054535) (lf 87970057879560) (lf 14967054535) (lf 14967054535)) (lf 17181802716)) (node (node (lf 10537312389) (lf 981896874993221643) (lf 10537312389) (lf 10537312389)) (node (lf 125907571876035) (lf 954857684640202796) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853149) (lf 828755799320117260) (lf 14832853149) (lf 14832853149)) (lf 3440941)) (node (node (lf 6375858207) (lf 109955994943512) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125705) (lf 9150611981338590085174) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 87971265839130) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993))) (node (node (node (lf 1613957) (lf 136347495104523) (lf 1613957) (lf 1613957)) (node (lf 11068532865973856059404) (lf 8486276978811053899804) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 8634112174264247173210) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 972874283515314224) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 16644513974) (lf 1053942375476805672) (lf 16644513974) (lf 16644513974)) (node (lf 1108004269683425430) (lf 936849886690279432) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227913)) (node (node (lf 13745439023113) (lf 1035944471588290644) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 8486421102795223040044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520355475544) (lf 936836693356052500) (lf 193520355475544) (lf 193520355475544)) (lf 3473729)) (node (node (lf 10805821584) (lf 1053936877918584856) (lf 10805821584) (lf 10805821584)) (node (lf 120410416455883) (lf 981901273039798336) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084363) (lf 936842191719497770) (lf 61030211084363) (lf 61030211084363)) (lf 3342697))) (node (node (node (lf 79791760605869319544422404) (lf 1035913685262712860) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468971) (lf 1035913683047809052) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 91267317694502) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 972881980096708670) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 112155286831115) (lf 5435957257) (lf 5435957257)) (node (lf 12819292335) (lf 954875276826345512) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 8191327221019652587528) (lf 16711885001) (lf 16711885001)) (lf 3211543)) (node (node (lf 14698143899) (lf 1117012562409111563) (lf 14698143899) (lf 14698143899)) (node (lf 15503777987) (lf 9150620983040286703660) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 7674728321559367811092) (lf 15504007331) (lf 15504007331)) (lf 3490121)) (node (node (lf 1876101) (lf 128649974513688) (lf 1876101) (lf 1876101)) (node (lf 59928820162629) (lf 8043699260418551283784) (lf 59928820162629) (lf 59928820162629)) (node (lf 1062978719843958954) (lf 936853186835775550) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1026940568519524376) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 8043735291414593568844) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 136347495235591) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 9150539909450900865052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237829) (lf 675614717875765256) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200477912) (lf 999917871512141912) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161191059) (lf 1026930675263766600) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 1117021358502264872) (lf 15235375299) (lf 15235375299)) (node (lf 761947) (lf 7453160222693544607756) (lf 761947) (lf 761947)) (lf 3260711)) (node (node (lf 121506572181645) (lf 85766202163224) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333810761) (lf 9150503894947532996662) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526599) (lf 828753600967917590) (lf 131407143526599) (lf 131407143526599)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 112159514787864) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 981870486713860124) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8486484175180238897236) (lf 7449731143) (lf 7449731143)) (node (lf 17248936145) (lf 909818391173873702) (lf 17248936145) (lf 17248936145))) (node (node (lf 139275) (lf 981879285827190828) (lf 139275) (lf 139275)) (node (lf 135802505339063) (lf 981879282806915112) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564253847) (lf 7305658325498614562824) (lf 14564253847) (lf 14564253847)) (lf 210014640521278)) (node (node (lf 954848892909928580) (lf 1026932874555457612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747322053) (lf 1053936877918748716) (lf 117111747322053) (lf 117111747322053)) (node (lf 995415378645057692) (lf 7969849200743446724620) (lf 995415378645057692) (lf 995415378645057692)) (lf 3178801)) (node (node (lf 14966595743) (lf 125351036780568) (lf 14966595743) (lf 14966595743)) (node (lf 119311039013001) (lf 954873077803057216) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500755017) (lf 7969876230037792391194) (lf 66527500755017) (lf 66527500755017)) (lf 3375461))) (node (node (node (lf 319495) (lf 819740897712504843) (lf 319495) (lf 319495)) (node (lf 11611234445) (lf 7379517370382741323804) (lf 11611234445) (lf 11611234445)) (node (lf 5436416017) (lf 9150621013826612281444) (lf 5436416017) (lf 5436416017)) (node (lf 974931) (lf 936856486981271620) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 981884783385329718) (lf 1302663) (lf 1302663)) (node (lf 12752076954) (lf 116553870213160) (lf 12752076954) (lf 12752076954)) (node (lf 5973385289) (lf 7305793433487435923464) (lf 5973385289) (lf 5973385289)) (lf 3178765)) (node (node (lf 1261056275853262868) (lf 1117009263874179079) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1630279) (lf 8412670155297269645356) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 6494001592850987663380) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 1368227) (lf 918834384642424856) (lf 1368227) (lf 1368227)) (node (lf 129207314784459) (lf 1117009263874179136) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355938164705535475754) (lf 972874287273410608) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457387))) (node (node (node (lf 900799099506311300) (lf 1116978477548142603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 7822320292945868685340) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 7231754255613330292744) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 891820485338775620) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 119855827861568) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047702576) (lf 1053954470104891432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909840411) (lf 720657313635139596) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 15944730714125) (lf 1053967666190827620) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 954863182198341686) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 891794097059708948) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 56628003282983) (lf 981894675969933336) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947140) (lf 9150503904843137646664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 891820489096872004) (lf 7315742797) (lf 7315742797)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 954875276826345496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 9150539933640156676168) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 999907979665588294) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 221195) (lf 109960223064104) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150485866255372320796) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 909835983359918150) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 126450682822667) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 1053958868151468072) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350171) (lf 7010429357724455305228) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)) (node (node (lf 85837127663780156267462668) (lf 1053968763756265483) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874311) (lf 1116992771199598646) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604257418583777348) (lf 972858890352525332) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3457357))) (node (node (node (lf 1597575) (lf 136348502523915) (lf 1597575) (lf 1597575)) (node (lf 1333122667527872520) (lf 1053967664244621336) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 8707854107422429315212) (lf 8412697194487219961932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 855785095410728998) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 819749693805658123) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 8486529180390187106332) (lf 3691405331) (lf 3691405331)) (node (lf 990910679573217428) (lf 101165808287752) (lf 990910679573217428) (lf 990910679573217428)) (lf 893021)) (node (node (lf 1220629) (lf 1053952273028038728) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 8043600165833586163756) (lf 55530505183301) (lf 55530505183301)) (node (lf 761933) (lf 101165808320524) (lf 761933) (lf 761933)) (lf 3522857)) (node (node (lf 990879889489035404) (lf 1026906483658555416) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99135164195684672269221896) (lf 9150539923744552026166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407143297191) (lf 101165136936982) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1122437) (lf 126452897726488) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 6715389547731715719196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (node (lf 140753462198480) (lf 101166479114282) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 647199) (lf 1053936877918584843) (lf 647199) (lf 647199)) (node (lf 135802505322647) (lf 100059853537320) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716423) (lf 828755799051681800) (lf 16577716423) (lf 16577716423)) (lf 3252619)) (node (node (lf 10256632912558071889926) (lf 1053954472319729740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907571875973) (lf 8412616112101741101100) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070927) (lf 720658413683654676) (lf 14967070927) (lf 14967070927)) (lf 3424567)) (node (node (lf 14966579351) (lf 94562295316504) (lf 14966579351) (lf 14966579351)) (node (lf 972891882211819656) (lf 1117002666804314176) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 57731139051561) (lf 909818394931970086) (lf 57731139051561) (lf 57731139051561)) (lf 3539301))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8633895967397272535068) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 87970326421516) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 918844280247222312) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865689) (lf 7674737322161552801800) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 10404368998033136959498) (lf 1026940568519524363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106338197510) (lf 8486484153190006341676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024035) (lf 747678908983590932) (lf 6913024035) (lf 6913024035)) (lf 3227975)) (node (node (lf 15235113123) (lf 1116992771199516696) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 1035953265466703936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 111063023747146) (lf 131407411962059) (lf 131407411962059)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 1053954470104891416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 9150566955237920948296) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 111061412675658) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 116553870016523) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8486421093999130017820) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 7453151213295266594824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 8191327255104513048646) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 136348502523968) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1053962166686400552) (lf 13624713411) (lf 13624713411)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 121506840682651) (lf 1117019160754192486) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729259986953) (lf 8412616117599299239990) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 792721505414152214) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1117021358502264856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 8486529206778466173004) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 936849888703545382) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 900814488306286603) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 9150620974244193681436) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 936836692550746120) (lf 14967054547) (lf 14967054547)) (lf 2105581)) (node (node (lf 10537312403) (lf 954875276826345479) (lf 10537312403) (lf 10537312403)) (node (lf 97926090784102505085681668) (lf 9150404810258172526636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 87970326315020) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 6375596059) (lf 94560953106456) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 9150566945342316298294) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 891795196571336726) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 128652189450264) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672508940) (lf 7822194192156302082076) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972615) (lf 8486529214475047567450) (lf 14966972615) (lf 14966972615)) (node (lf 140753461969072) (lf 101166881767472) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 1107986675685179542) (lf 981884780365135912) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568621060294) (lf 882806691161735176) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3383707)) (node (node (lf 12282159251) (lf 981901273039798283) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 7822338316140471222316) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376071249) (lf 855771900063236116) (lf 6376071249) (lf 6376071249)) (lf 3375425)) (node (node (lf 88521290514576) (lf 981879282806915096) (lf 88521290514576) (lf 88521290514576)) (node (lf 99739700883462732043010058) (lf 1035940071326974016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 91270203375654) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 1026906486007955484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485359) (lf 954848888547180572) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 111061412782154) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991349) (lf 118759604682840) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 109960491499584) (lf 3288473613) (lf 3288473613)) (node (lf 4362592287) (lf 1035937872303685672) (lf 4362592287) (lf 4362592287)) (node (lf 66526426767385) (lf 7969903241739952013320) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 120407060603027) (lf 1053962168901124186) (lf 120407060603027) (lf 120407060603027)) (node (lf 13893181639) (lf 8634103141776224976940) (lf 13893181639) (lf 13893181639)) (node (lf 15369789603) (lf 101165002719252) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 1417349) (lf 119852807749656) (lf 1417349) (lf 1417349)) (node (lf 44535388921925) (lf 1117019159478976576) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 12349341800) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1035944469373550616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 8634112164368642523208) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 118757994070104) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944059559941) (lf 125351036780555) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416605737) (lf 8412670146501176623132) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 6124994647185017716744) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988130267224) (lf 972888577166475338) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570224147) (lf 981894678989979720) (lf 5570224147) (lf 5570224147)) (node (lf 14161600707) (lf 1117018059967332392) (lf 14161600707) (lf 14161600707)) (node (lf 990912328639266970) (lf 8781316788803793485836) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)) (node (node (lf 88521223348365) (lf 85764591550488) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 7822338321638029361206) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 972865490509299734) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 900805692213231644) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 9150621000632472748108) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1071957877524906022) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503480342) (lf 900814488306286632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716441) (lf 1071944681372106760) (lf 16577716441) (lf 16577716441)) (lf 7449862207)) (node (node (lf 117108525670533) (lf 981896878281670732) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 981879282807078956) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832804045) (lf 7453250294686092181516) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 10805829787) (lf 112155286634520) (lf 10805829787) (lf 10805829787)) (node (lf 119311039013061) (lf 9150620988537844842550) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755045) (lf 828753601236353050) (lf 66527500755045) (lf 66527500755045)) (lf 3490145))) (node (node (node (lf 1105927) (lf 136348770959384) (lf 1105927) (lf 1105927)) (node (lf 11068532865974057410572) (lf 8633850931400998748188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465229) (lf 9150621008329054142554) (lf 5436465229) (lf 5436465229)) (node (lf 958547) (lf 891817192172601406) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 900819990360948790) (lf 1302667) (lf 1302667)) (node (lf 12819194011) (lf 1116992771199516712) (lf 12819194011) (lf 12819194011)) (node (lf 1108007568620961942) (lf 972878683709308936) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3260681)) (node (node (lf 48929945346069) (lf 1035944469373550603) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670170696942895236) (lf 8633995055385167888428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520355475536) (lf 972865490375082004) (lf 193520355475536) (lf 193520355475536)) (lf 3506497)) (node (node (lf 10805805200) (lf 1116987273641295896) (lf 10805805200) (lf 10805805200)) (node (lf 129206509478091) (lf 1026937269984591936) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801099) (lf 972870988738527274) (lf 61030076801099) (lf 61030076801099)) (lf 3359083))) (node (node (node (lf 79791760605869320014209030) (lf 1035913683047514123) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 1053928081825726492) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 5460866824533992112136) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 7674737355146901635140) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 116557292929088) (lf 5436219409) (lf 5436219409)) (node (lf 12819292319) (lf 981896874993221672) (lf 12819292319) (lf 12819292319)) (node (lf 136903762026697) (lf 972852293282758664) (lf 136903762026697) (lf 136903762026697)) (lf 3227927)) (node (node (lf 14698111123) (lf 1117012563684425818) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 9150638997438796218412) (lf 15503843527) (lf 15503843527)) (node (lf 15772442819) (lf 7969876226739257507860) (lf 15772442819) (lf 15772442819)) (lf 3162443)) (node (node (lf 125355869618308) (lf 136347495432216) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535388872717) (lf 8412634141893413404744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 972881983854805054) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 1035947767908483096) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132676) (lf 8412670172889455689804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 828759099599880230) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681310224) (lf 8412697168098940895260) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237781) (lf 828747002958528520) (lf 121510599237781) (lf 121510599237781)) (node (lf 140754200477880) (lf 1071975465952804952) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403111059) (lf 1026930672914726923) (lf 10403111059) (lf 10403111059)) (node (lf 8338874188302428700867) (lf 819749694476828716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869909) (lf 7674521151578461880332) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 720662262378037388) (lf 900805692213133336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852041) (lf 8043735279319965663286) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 7453232285785140805654) (lf 131407143526567) (lf 131407143526567)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 116557292929048) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 1026906483658653724) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 8634058127770183745620) (lf 7449862223) (lf 7449862223)) (node (lf 17248936113) (lf 8781559997477323096102) (lf 17248936113) (lf 17248936113))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577667223) (lf 7969741112153366380552) (lf 16577667223) (lf 16577667223)) (lf 210014103650366)) (node (node (lf 1237015) (lf 1035940073541779532) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 1116987273641459756) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 10671579287) (lf 126450682626072) (lf 10671579287) (lf 10671579287)) (node (lf 972891882211819716) (lf 981894675969933376) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500754985) (lf 765703206855852070) (lf 66527500754985) (lf 66527500754985)) (lf 3391845))) (node (node (node (lf 581639) (lf 85766202163211) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 7527091322972686172188) (lf 15906218155) (lf 15906218155)) (node (lf 12396576851988690042896) (lf 9150639028225121796196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 972885284000301124) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 981884780365135883) (lf 1433735) (lf 1433735)) (node (lf 1392794) (lf 119852807749672) (lf 1392794) (lf 1392794)) (node (lf 8120901717) (lf 7453367386077380771848) (lf 8120901717) (lf 8120901717)) (lf 3195149)) (node (node (lf 1261056275853262856) (lf 1117009264881107028) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12027628456416746422278) (lf 8486457131592242069548) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 1400995) (lf 954863182198259736) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1026940568519524416) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355938164705535279146) (lf 96767761514544) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506539))) (node (node (node (lf 900799099506311300) (lf 94560953106443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 8043681221830785957916) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 7453115184498247565320) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 7969903274725300846660) (lf 974903) (lf 974903))) (node (node (lf 14026940557) (lf 119852807749643) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028284) (lf 1117004865827602472) (lf 175926223028284) (lf 175926223028284)) (node (lf 12765570287955625001034) (lf 6124985642184786214924) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424537)) (node (node (lf 33537051025421) (lf 1053967664244621323) (lf 33537051025421) (lf 33537051025421)) (node (lf 48933166964805) (lf 981884780365217846) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280644) (lf 8781541973183208931348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342667)) (node (node (lf 56628540153895) (lf 1026930672914726936) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344237589254090412032012) (lf 8043735289215570313288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742765) (lf 936856485370658884) (lf 7315742765) (lf 7315742765)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 981896874993221656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 8412697192288196706376) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941739) (lf 108862389420102) (lf 1941739) (lf 1941739))) (node (node (lf 352267) (lf 112159246352424) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 7822338307344378200092) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 8781560015069509140550) (lf 2023655) (lf 2023655))) (node (node (lf 14027071633) (lf 128651921014848) (lf 14027071633) (lf 14027071633)) (node (lf 5033730115) (lf 1117009263874179112) (lf 5033730115) (lf 5033730115)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (lf 3326235)) (node (node (lf 10478164998020038557708) (lf 1117019159478976519) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 44535120453641) (lf 7527172402059630149686) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 999880488116797460) (lf 15369789637) (lf 15369789637)) (lf 3490125))) (node (node (node (lf 1204363) (lf 85770966892568) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1117018059967332376) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8486484170782192386124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 882806693175001126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479126669) (lf 819749699509993516) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515669) (lf 8634103132980131954716) (lf 1515669) (lf 1515669)) (node (lf 972894631594852500) (lf 882793497022201864) (lf 972894631594852500) (lf 972894631594852500)) (lf 892989)) (node (node (lf 15944596496403) (lf 1053952271081603083) (lf 15944596496403) (lf 15944596496403)) (node (lf 55531042054213) (lf 8412535047308448284716) (lf 55531042054213) (lf 55531042054213)) (node (lf 761885) (lf 891800696545394700) (lf 761885) (lf 761885)) (lf 3162411)) (node (node (lf 1302559) (lf 1035913683047514136) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 8412697182392592056374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805189808295) (lf 7453367393773962166294) (lf 135805189808295) (lf 135805189808295)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 126450682494987) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 774704902110019612) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8634112170965712289876) (lf 13893198023) (lf 13893198023)) (node (lf 140753462198448) (lf 7969876238833885413418) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 647215) (lf 1053936880133685292) (lf 647215) (lf 647215)) (node (lf 855785096552431766) (lf 900819985864507432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14966907031) (lf 828759097586614280) (lf 14966907031) (lf 14966907031)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 1117004866834595916) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125908377247941) (lf 8486403088396713525292) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 747685509006147604) (lf 14967070879) (lf 14967070879)) (lf 3244351)) (node (node (lf 14966841503) (lf 900814488306286616) (lf 14966841503) (lf 14966841503)) (node (lf 972891882211803272) (lf 954875276826345536) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500509225) (lf 936839992696242214) (lf 66527500509225) (lf 66527500509225)) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 954848888546885643) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719403) (lf 9150404801462079504412) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 792710508083281932) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 111063023288394) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 1116992771199516683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 954873077803057192) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 7969885227341442498568) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 87421711769747) (lf 1035947767908483083) (lf 87421711769747) (lf 87421711769747)) (node (lf 113812943986883) (lf 8634058105779951190060) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023779) (lf 7969786154746709934100) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 1417379) (lf 109955995140120) (lf 1417379) (lf 1417379)) (node (lf 8634058123378647646346) (lf 1053967664244621376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 114361558630480) (lf 131407411962027) (lf 131407411962027)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1117004865827602456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 114359947558992) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 119852807553035) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 8633995046589074866204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 7674512142180183867400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 972886378143219782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 136347495432203) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 1117012562409111592) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867210) (lf 7969660049559096819724) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473693)) (node (node (lf 86322065875085) (lf 1117021359509012586) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852101) (lf 8486403093894271664182) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 101165808402454) (lf 61029942616135) (lf 61029942616135)) (lf 3244369))) (node (node (node (lf 1597587) (lf 100064886702104) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 774704900767809564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 8634103159368411021388) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 972878685722574886) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 918828887084204039) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437260579116744491030) (lf 9150638988642703196188) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564352199) (lf 972865489569775624) (lf 14564352199) (lf 14564352199)) (lf 2105565)) (node (node (lf 117108525670547) (lf 954875280248963148) (lf 117108525670547) (lf 117108525670547)) (node (lf 112713432342723) (lf 900814488306450476) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853205) (lf 828753600296828940) (lf 14832853205) (lf 14832853205)) (lf 3375405)) (node (node (lf 4228112407) (lf 100059182333976) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013063) (lf 8486529194683838267446) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108012517094375590) (lf 7674755344256643710998) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375457))) (node (node (node (lf 1220741) (lf 136347495104519) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057410602) (lf 8043555121041219354652) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714439) (lf 8634103167064992415834) (lf 16040714439) (lf 16040714439)) (node (lf 140753327751344) (lf 7969885249331675054128) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1302673) (lf 100064618348598) (lf 1302673) (lf 1302673)) (node (lf 1107989974220062870) (lf 1026920777309929512) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999917878626533526) (lf 891813890416492552) (lf 999917878626533526) (lf 999917878626533526)) (lf 3178761)) (node (node (lf 12282224791) (lf 1026937272333533268) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 8043699245025388494892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241853521) (lf 882793497827508244) (lf 6241853521) (lf 6241853521)) (lf 3408193)) (node (node (lf 10805821596) (lf 1026915279751708696) (lf 10805821596) (lf 10805821596)) (node (lf 99740291179273090748661770) (lf 1053954470104891456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757367775272) (lf 1071947981517602854) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3228009))) (node (node (node (lf 79791760533807327459983364) (lf 1026906483658555403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 981870486714056732) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 118757994176600) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 130854232637544) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 112155286831111) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 1053952271081603112) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 7969930263337716285448) (lf 14564368585) (lf 14564368585)) (lf 3195157)) (node (node (lf 14698127515) (lf 1117012562409111559) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 9150611975841031946284) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475619) (lf 7305793440084505690132) (lf 15772475619) (lf 15772475619)) (lf 3424585)) (node (node (lf 1876141) (lf 125351036977176) (lf 1876141) (lf 1876141)) (node (lf 44535388921869) (lf 1117021358502264896) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 130854233047150) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1053958868151468056) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 9150620998433449492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1071975469308297304) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143965709) (lf 126452897726504) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416572945) (lf 8486457122796149047324) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530389) (lf 6493929528659879837704) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 1071967769371410506) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 981894679258415176) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 1053968763756265512) (lf 15235342531) (lf 15235342531)) (node (lf 999919527894007962) (lf 720658413146783756) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559)) (node (node (lf 121506840682645) (lf 774704900767711256) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166948361) (lf 8043699250522946633782) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 999887088273571862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 872488965) (lf 109960491499544) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 918820090991149084) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 9150639015030982262860) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 7453376409769309945894) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7527046280383705464964) (lf 954857684640038923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 918828887084204072) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054487) (lf 828753600028393480) (lf 14967054487) (lf 14967054487)) (lf 210014640652382)) (node (node (lf 14295474325) (lf 1026932874287022156) (lf 14295474325) (lf 14295474325)) (node (lf 125907840311491) (lf 1026915279751872556) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832803997) (lf 7969759128750899150860) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 10805829783) (lf 116553870016536) (lf 10805829783) (lf 10805829783)) (node (lf 114912455598217) (lf 9150639002936354357302) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 909828290133966874) (lf 57731273498697) (lf 57731273498697)) (lf 3514795))) (node (node (node (lf 73735) (lf 85764591550475) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 9150359765465805717532) (lf 11879686315) (lf 11879686315)) (node (lf 5436448841) (lf 9150639022727563657306) (lf 5436448841) (lf 5436448841)) (node (lf 958515) (lf 104465953521726) (lf 958515) (lf 958515))) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 1556650) (lf 109955995140136) (lf 1556650) (lf 1556650)) (node (lf 1108007568218308758) (lf 999900281473581064) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293449)) (node (node (lf 48929945346057) (lf 1053958870097805396) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 193520355442768) (lf 999887088139354132) (lf 193520355442768) (lf 193520355442768)) (lf 3522881)) (node (node (lf 1335331) (lf 100059853537304) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1035944469373550656) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 101166882226224) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 110510650499205) (lf 1053928081825431563) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468967) (lf 1116978477548437532) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 720652915320127496) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 7969885260326791331908) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 116553870213131) (lf 9731940489) (lf 9731940489)) (node (lf 105015575691422) (lf 1026932871938015272) (lf 105015575691422) (lf 105015575691422)) (node (lf 136354006204616) (lf 5534689831825006821388) (lf 136354006204616) (lf 136354006204616)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 1035953267681312868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486430125394151096454) (lf 900819985864589366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442787) (lf 882786897804951572) (lf 15772442787) (lf 15772442787)) (lf 3195211)) (node (node (lf 1368103) (lf 918844280247222296) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 8486421118188385828936) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 999903581619077182) (lf 1941613) (lf 1941613)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 1333122667527872550) (lf 1053962166686400536) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 8117504253868195217548) (lf 8486457149184428113996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 7969786164642314584102) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 136347495235595) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 8486484144393913319452) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 747685508200841224) (lf 119311307415701) (lf 119311307415701)) (lf 1153058410315055288)) (node (node (lf 14161207443) (lf 1026930675532202056) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 7379517379178834346028) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 7969669056758351577100) (lf 6241869901) (lf 6241869901)) (lf 3326247)) (node (node (lf 990879889489084564) (lf 918820090991050776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874249) (lf 8412670160794827784246) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 7969741119849947774998) (lf 127008828350631) (lf 127008828350631)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 119855827861528) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 1035913683047612444) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 16040730801) (lf 936839988938145830) (lf 16040730801) (lf 16040730801))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 8191102041038283653128) (lf 14967005383) (lf 14967005383)) (lf 2105593)) (node (node (lf 30238650343447) (lf 1035940071326973963) (lf 30238650343447) (lf 30238650343447)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 778331) (lf 7969903243938975268876) (lf 778331) (lf 778331)) (lf 3309873)) (node (node (lf 12819095707) (lf 128649974317080) (lf 12819095707) (lf 12819095707)) (node (lf 7969930299079227113608) (lf 1026930672914726976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 57731273269289) (lf 792724804620124198) (lf 57731273269289) (lf 57731273269289)) (lf 3424613))) (node (node (node (lf 1122439) (lf 900805696441352220) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 7822239228152575868956) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 9150639029324633423974) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 107764488405060) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 1026920777309929483) (lf 1695879) (lf 1695879)) (node (lf 12752076954) (lf 125351036977192) (lf 12752076954) (lf 12752076954)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 1261056275853246472) (lf 1117009263874179083) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 98531217785703672605851654) (lf 8634031084182186917932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 7305658332095684329492) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 1859747) (lf 981884780365135896) (lf 1859747) (lf 1859747)) (node (lf 129207314768067) (lf 1035947767908483136) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355929156955920744490) (lf 104465953980478) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539307))) (node (node (node (lf 109960357789828) (lf 100059182333963) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819243183) (lf 8412616103305648078876) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 7674476113383164837896) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 7969930296323065118788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 125353386082368) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047702576) (lf 981901273039798312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625000986) (lf 6272559594774731063308) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490073)) (node (node (lf 10478164980977407000588) (lf 1053967666459263076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 1026920777310011446) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134604257418583777378) (lf 7674755343157132083220) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3375437)) (node (node (lf 88858040197222780681601030) (lf 1035937872303685656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 8412670170690432434248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 107762877792324) (lf 7315693645) (lf 7315693645)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p38168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c16940c98dd2032203cc04100be01e2772c0451dc9404e0228f0ca023042422080e6a01f0424806c44301cd1b1e36380a0a017021c7d94fed8ec21b3a371c0c91fda1b8a804cf0b0b653f9e1848fe69d6719b47594f7984de3de2803c7630eef20043bb5005811e09ec07343e581220f92801c05701921b8c3ff86cf00e200147be50018542039a7cfc0c91f3e050a1f4c09107d13ffe031827d01cd3ff6229864e9fef06ac0428ff68faf1f5c4038ffb902a1ada7fcc2ad0e393fde0898ff5855a3eca7f5cfeb07d13fce01b80a09fdf10ac02b83091fdd3fc602b8fef870e0d7a373c6e701913fb63ff878b08b93fae01280e68dcf1b9c36980708ddb1bb40644fe9893e13da7f3c5d707a13f96369878e8d8b015c3624fe38dc603227becf7d04013f8609b84a89f4f1b4c39e4f8b80ae00ec1cc806e8e3b015c7d387ad0e3a07fc00780051f153e9e02b86d70df23e9a7c8c01501923e44361472d8f5a1cb27efc2810c6d1dae3a5876a8d8f1b1c06446e58dca03227eec2810c893f6e7e483029fb303ec1514fd786663b323f3c1db0fcd3f5602b80eb013a01bc7e9c6d30dbd3dc60318f70845b021c1164fd19f7a087c7e7c7230ff13ef63368fbc9f9b0b8414a83028d931b243904f6980be010c7b446e18f261d2c3704fcb81f609841514f9d811603ec1308f9c9f931fd43a84fc784fa08327e2c6911f871aac3f9880710091c8e3f687229f83033c06d8fa48d2719b423884e50a3a1a4a365c6cb0f393dc613e8f709f7f3c642a94fbd8cea1a427ddc8150f47201c3d14f559eaa3ad23fac7f70fe91bae37580c88f2f201c3cb4fb98b6a3b027cdc0f91f353ede22280e69f6b11442a44f75819e03547ba4f7f80c2070c7bf47278ffe1c9a38cc7ef0e311b4e3f786d29f57016c10b8faa80f303dc03c4fb380b203247cf81489f63041c0e9407b808601ea7d5c03900d91b7640086dc8e771cec14c481190221aea761c66d1eb620463558ec310213e7602580b28e532004394471580b63eaa363c6e30ffe1b6a360c7150e3a1b0436386cf0ed23e723b2c6e701911b1606486e30dce1b0436286cf0eca3e767ce80709f5f1fbc3b24fad8e3a1eb43b44fab83b208027d4c30906c93e9e036800302813e9602180789f4702447d0c43f01cd1bd63f786f49f3f1bd43f786e6853703c406486eb05361cfe363873e9f3b001c1af4f9b811606547ba46f18ffe1bc27bbc06d01923ddc36747e78512018c15b820c8e0b1f9c3824f9987520d4a7c3cf870e293e5e14482cc9f2b1ffc38a470390021c0a3b0c7ff0ec13e4e06487031f2320043724f8f819e0a8a7c6c11702a11bde37b87e70e353e2e0a0806d1f131bc47c3c7ff0d9d1bbe40086ee9de302447784f858d8e1c727c1c8151f03201c3eb4f7f857205427bec71d01921b1c3754f7b877201fa7bcc1d903fd1cee064873b1eef1ffc3714f75809202ca7b9c06305123dc60ed820c80ff017c03f4f6f85a21a727b6c0630512076c1074f6b8cea1ae4757868e9da7011c7694f6981fe01e2759c6751d653d9e19d8f658a6a128a7b1c4f10d3d078e0f1866a8d27123c3ce86930d971b2c3fd4f618a4e154a7afc0a7084d3d7633b85bb0d1d1b363f886cd10223d6e33a86ba9eb30a4417d4f3b820e07422aac6ab0aaa3cec4024f578d0a0b4434f4f558cb61aea7a9c7b50d961d5417e4f518d7e1a6a7a7c1251e5d3d3677980329e971d3436688111e8d3d260ee804b03e93d0e23b84f11e853d1e33e86ba9e8b11dc29b8f43826e12927a0c74d0e87204c3a14f3f8aa23cf63cb8f3b900e1ec2364c6c90ea13ce622986449e6f19b43494f358c223cce29886b29e6314e430886b29e5f0b4415447998fee1e623d0c7a110261c22796c15f0dff1b2c37f4f2b8f2a3ca640987a09e4f04141514f25805a00bc2bc4f2383ca0a1c1224f218506091278fc5350c2a0d1c20e4f1d8c1614c41ed841c9e37154478cc7f50fee1eca78bc67d05d20ac278ac01b005e0d42789c1dd05b93c4616c82dd011e077414282449e1f131c25f81229e1b017c080807889ab0c4c26a4f0b8122111c18983e89e133c24677838519cd3c267818cf107123392783c2990e2a1ffc39d4f05819e034c2a44f0387360e0c6744f0180ca1a1c1bb407b80be03fc03d4eff8ece3bf63f386f69df7023c16e4ef981b2037c0194ef78cde161477ac6ab0f7e1fdc4044ef383be19aa778c44907d13bbe341869a9ddb191432782811dd711440734ee98cca19a42684ee78a7e1552772c0ff1dc7017c03c4ee181fe017c1dc807a83ab045c09d41cf83aa033c0e74edf81c2074276ec05f020201f226ac091088e0f82267c4d50cce133a76dc1bb03993b46048830d1da13b66220806507520c2c1bb4ed783763b5622185489da7017c08183b700f53b46202843f07c13b3e35582fb100a201c3a74ecd83e607ac0194ecb8cf213ac3494ec98a721aca763c51f079617ec27e8ec58d561e84761c81310053b0633686910afe3afe3f987bd900e1ef275ec24f1d771aac39a87ed10153ae628f83cb0a053ade09982a89d6b146c27f4eb38d223ac635c8eaf8fe23ab640988109d5704840bb4ea98cd2199c2d785a905160832753c66d0b8e139c34a4ea58cda19e43494ea388f611f40194ea183c20a0c10a4e9f83fa087a347c66d0d1d) (ReplayFast.packedGroup 6 0x43de22981250112021c26e910112ce43dc3d887971f02123c249865f063e0fcc49f85311e3a26142f085df0bfa186c2fb88c30c92098421351038f3a1fec79b5101810a022485a84710f4a1e6424750fd8cea05bc87e8f3687e70c7c044808707e60ca42ef89790c1e43fe8358984a1fb19d43f88ead0d7643ee17382d8a1ef137487b8552a1f319d479b50f78a7e259c26e867521ee1fcc79b50f788fe14f4092808501061c2c0bf887521eb14cc879c16f0a2143c63d887b30f2e1fd4247865b1e6d43be09a84a8a1db15b42b58032a183149c86050eb8f8e200a874c4530aa1439e26e848d063e109c872c4530ab1438e23c850ea1c30ca44aa5001853e400285ac51d2169437e7e482fca1bb136479b50b98bee42e286dc085011214dc2998967216a255286cc2e705f9435e11e85eea1ab21d4869c2e3120943467e1868ea19f08f416b50cd89ea3d42865c1dd048943263058615130a25e4863c089010e42da862c5f70112020c04386a90a4a24fc30c860b0c2a230c4c289790abe177c3ef873904a5430e3fa87d8a183021404190bf85c6060a85ec7a521771fd479b50b98112021c307860712f2261485bc55f0bbd42d62388502a167016c3b48faf1f0a1d940058200a163022c07c80e6a15f14c428a50ad809a02d2855c35f1fda01c2806c1bb020e403277fc059100a3bfc0a450a9807603c410e839900e1429e2b785eca14b151423f850ea147186421250a18b1e189a84fc5050a9142760de8150a13706bc1568140a13303bc01f83f50141425e31c86b2a12b06e40e9509387764052817c577205d42462cd85a10cd5423e2bc866aa11b022c0d1508b8a6e1aca18ac317062a19aa844c195039d421e3b5835c9f0f3e1c10050859faa0d42841c44106ed420623b84a2a0ff09fc7934fad88e213f2101cfad04050ece1d9807ca0fb00dc1c983f520f701bc83ccfd3013d41de0e28150a0eb182c2f950738c163b22829c60720a541c631585f0a0df3dfc836c01b1dc541ae2b4858aa0d30a04151501d80c24072320c6430c821aca833c0e508d9419627c8164a0c714d4359506185560bda807c27f038e403a775c1c71dd5417e2b785f2a0bb13bc23b8f66a0b70c141ae50598c56039a7dbc1c300c23eda82bcfd506a9415613485910c4d3bae1468eeaa0a715a42f94fad9f5a0d8a828c6070be5413e1fa809ea09b1104236504b81fa066c20c80b4a0930c2c1a8504780620d4a821c7b70dda1b3c3b59042a08b3bcc0fa504380e24106003835c9e0f09a42c88f07040140fe3698070a07b113c18583769f5303c41ce8fa8a077011477150398eae1aaa81bc28d089e039a81ac4650c9d40ce1d89014a0231c643c74ff79dea160a7f9c6151d913fc607e8417016d3f9e3558fe38eae0bf27eac311061e19aa7d4c43108b93e9614682f68d471afc3514f7d80863b8a781c8090f6a154277dc10708d9204e34582c8901f08147d6835e8d8f020c363480d80b63df2360c05d0d81202e0448fe6900f09d47fb4805886a3ea2400c0831fa91ffe0468efa8fef019480847ef885a3fc23f6c0831fe51fae1ce8f0280e3015c038406d80ae01b2039c05700e501be02b806e80eb015c03a45818cde16022c1c66f0b0507fe02d81fe8143020c050422f810e08ba0b2c08502c90d8602e836086bf01741af409d810602721e7c089079d0d7602e835c86cb01741b2436380ba0d8a101c05b0405081e02d82068403016c100420580b608120a4c0590291050e02c8142828b01640a2414780b2051a0a0c05902810f3604483cc813f020c04f44938ce2124a248c6710921123e338848e8467021c11943d181120f42348c66d0d211a563368694891b19c42464231810e08c22c2c66f0b0915f6337857c8aff19bc2bf47e380c23e923b7c7f70edd1d163fb87448e431fdc39046fd8fee1bf23dfc7f70f7d1f6e40388048f03201c3c04731900e1cc2385c8070e151f3e3f787ce8f6f1ffc7f147758ffe1f8a3acc7ff0ee91d5e3ac87568e731d6439c47258eb21c92389c7590e251ed63db87b48f531edc3d4479d8f6e1e723c3c7b70f0d1dce3db87728e231edc38847d58fda1f6a3e5c7ed0f951e163f687848ee31fb43b847c18fda1f023e3c8130fa91d2e40987c68c0b1d2c30247e98e961faa3e9c74b0fa51e4e3a587928ebf1d2c3af47ad8f5a1fa23e8c7ad0fa1005640080148ebb20043ae46ab901e1aaa404c80d0d55201640286aa9007200c35547e190161aaa361c8090d5518163f08604802b1b0c00a4f7980b63de27e3c0631f8d3d0e29b8f429ec71a0c7b14f23811e3c8a790c08f1e410f8604883e08173022c05c40b7811602da106c06304190f8e04883e287cf02441f3421580c60852108c0630421083e031820e8427018c1094245811e09121bbc06506ed05460308150816b022c05a40b3811602ca03ec05f00f93aae0468eaa82ef02340bb50318d023d4276ec0451db93b860238ee09d43018c7504fb7851a3eda7c6c1b700c23e32817c57500651cd63f687349f5703c47d5502d80c206dc0a8502b89e63bba7cdc2471f3540a62a4902788fe1452812c60d04c51d263d687488efb1d2c3be502388ca1072380c7ff0e0140860178356a03f02340e0900ea03b06dc073501b83b607d280cc37109a5405e1438636a02b017c022807c8dd3)) (q (ReplayFast.packedGroup 6 0x25e42ff841b127e0cec25548c3a18a42e44048737118543163c4852710e9230e85c8083010e19bc4bc81ef04a6230a85cc78921a939f63c488750bee183c8648979127e19bc863852d130a202430682e511851e263c4817f1316391e35f817f131640ac12f496784be183c1a084a30cd2162a3c4c78912ce136404280890a3614fc8828d3f8f461ec42a94d3d88f23d9a68fc28505ed208e23c84a28f1314cc0bf898b0f12431489e47898a6605fc4c586bf0d6617dc309860f2172230c4bc87d5225a19bc3f0441b82fe262c04480830d7e1acc2fb86130c1e42e430888c312f21f7c3ee893f0e261e1c20d90e108010ff630386b284bf05fc4c586bf04bd0d66189837684bf097c0928923010a022404183590a32436c4aa85350a6e14bc49f887512ce115c88287a70f561e1438983ff0d4e06121acc3590822230a1acc35907fa42044aa43fda25a097c092892307fa1e2419386b30c1e25e234fc6830d3d104630986b286b30d64411895504be128420888c30c3244fa482c7bf0fb1208e1ac8411118618648a089228823248c12f8359082225541fe912d10450ff686d83fc90470c7c491825f024a1e26338852309b61e0e89a849288230d1c3c189790cde180409b8875120a149c69890c086b3097c49f8359082214b441145e38c1e193a20dc125010a020c20d4411863e020c044893f04be0d6420884010f121c4c2f1441b88361e0e17288228bc72414860882288370614411441189420ff60bf898b0bee44f21acc93f04be0c7c09289230112020c4aa8529223e1e0c3cc91310925097e491912f07fa097c8a1860f0c320d3e1a7801f06b11036307913c84bf248c897895521b6097c19389790c1e44fa12fc923225e25541fe84db21b605fc4c58083010e34f4723825f22790ff6491912f12aa136c29190db02fe262c0448083010e230c8a28979064e18042068e7d1a7a391c89e8089010610442f1893f130a115c1fe8d1f218d10368a28923225e255426d80890106450c0298359081a106c69f51458c1e450e491912f12aa450686d913f82fe262c89ec6bf0d6544ee07e80b6a27301342079137861a0d4289ac79d101144c62718846a1b7146404280890106136c89890b521b6259c43a8531127e115c19183fd0f061e6424991338252211a898c5190112020c3d387852262259c298893f08ae0c8c1fe51318f4a1e6426d85190d5e1ac40bf898b08e2123418f832712f2162c332869aa25f0214044808307e6259c87b86b10a3214d449f8457220a1e9c3c283ff07fa17ec2ff831f130a41ac4bc48998a7e146c2a943f38a5e11e4252417f82fe1fcc7de83f3113225e20bfc3f312f23e040bf8985224f17e4863417fa25e0fcc4bc8601118617fc49f86a50f4605fc89889670e16449a898c08501124412897d12f0a361494293852312ce24fc43a895507b611dc0b790aea25f1e8c385866d010a02243ed910512ce44b44618905218221d4895c23d224305bc16e511d8f2e1ef42be865f091944062948329080143fe30786b2a1bb11e425443f3a1ba1fcc7c087a30f0205fc88089550c1e448418f911d127e0fcc2fd90fe87e70c7c291860f0112020c1ff858b0ab60fca88ed12b223a44b61708904a257448418f90dd0fe61e8c0bf878122022554291860f0cda1f6c89588c30bfa43fa895c08921ba1fcc3d1808502fe1e048808955216a259c385912b224a21d2895c523225302140418182a243022486e87f30f4602140bf87812202255485a89670a46183c26e87f11d5a3e043cb870b010e1234237865f224224fc88689850bbe17f44619127a24a21d48608904a24b14c4058912382de068a886c5310cea15a41ed850f221a17b2890c17f21ba1fcc3c087a322022554291808901061004301911d83de230a880c0850112020c88e9101220a259c29784a9063e0d041a38923127e447e22b83fca23b146428d852512ce24fc23c911b868e12a286ed0dd124619d42738f36a2331e043d85117851618da88ac68b09ad444e34582caa1bb19d486e817f0cea3cdc26e895522230d04887c477094d443630d853d0d6d44263f087d50bbd441e334858b00a60c3c1a850f788ee12920bfc17f21ee148c4aa48998b86226287bc13710ea149c0bf4f75847a0b726eac5690bd936ee1738d3b82de0b6269bc53107b6143a698c711101134ae1ff85df1a3f1f1c3bf48e18f6215420bfc17f0cea211c27584978ab23c6479b417f82fe13ac423417f8cea125c34787f321ee25543858125010a020c0bf8823826e21d224bd0f712aa208c0408083010e441c7ba8967221a14f424b852f08f214442878051093e0c3408c80331b7634dc69581e503c219ac69882d50d1634ec4708f8d055a347a6ddc30d00a2063c20780b501a603e41f182431ba9125e2298823010202140448083010e44246dd84970a22143c08c84ef1246115c2e0893f12f2184421383d70b1601242b68032a21b19d4885cfbf1e6d3dd633a8085011214fc85e85009b77391c73e8d3d1b76128c024818f0a1a3a8c75582391ee944260428083093a14bc29a85371a7a36ec02480b50232033c0bb5107a1ee2554229808901060c7c1c88923220e0f1c1de804308ee128c7b3852f0a6e135469f80f70169441e1c8892321ee13bc4aa51058a7e1402880c085011211bc23c850312cd) (q (ReplayFast.packedGroup 6 0x48ee2918552a157004c00290aaa47301941cf9237870e381a919c06500be32cc1c28ca89b531afc6d4522f8c1e162a90ac6010b093a3628d88109c830e1c1c98e589c331b3c3b0835c99e7185c3594cb199e62444229806500be48cc70c8cb1245e018c90a8e4099e748bc4888e1900ca017c67983871d1948d603283871c0548ce1e28884a45f32c4488839d08a6019402f922f02ae0f1441a52318d0a0b44904522f81b603340e980611c32365a658c0db019a017c0e98e19196148b6341922a9f4f3e9c14c5229a45a48ac914522d906a48ac26d883c9b97037c06d806500c2372c2a44dc980c63722915c06500c211dc269522989be13a4489521584363a6a488c9110cba386606f80db00ca01842a486831b9711fc269491189e624446e54dfd80c2352c02f8ca49a97352c0a98d8e9b8f081c37b814890e73b24439491181be036c2a484f1096a48943c486991c323cd40328063004a005c1a892291c1e38046fe8dc7242a164c4898921240e2442914c05f1959386606f80cd08da3ccc702c0df019a18442364dcb89e6489491380651b963864702838d1109489e02f8cb0a44b036c911c0cd03a5488617488e8a43f1a043c4521d85d23d1c90dc2fb24331d5c40e521783220b6290acdfd0732383a909c4130d6548469038842a41f327c10c8ca29b7f086c10e8dbe9b97018c02f8dcb1962086c70c520d84ae0a8a8c4c5330d6535a6031805f2311321e6b48c870436356a905c0651bc5482603180610599481e0328063240b159c2d752038daa1d9c1c3835d000e01ba900c5e90bd616a28ffc269216547f6134880c8d831b0410051fb860a0df41ae51df84ee080281fd03f0f1d010602091de9ef7011c7bd4ddd889e0dda6e6cddd042e37328fcc0e301a6074a8fbc6330ade16a28fac0d301a218da8f9c30d07c147c613680ed0ec91dee1e786270f5a1dea8f7c0b31d9202da8f6c4fb02c947ae02c81b10dd547a6240831b0cd5479e28584d4a3cb09bc103464d80a20d4c1ab849f0789192632486ad0c99478e0d78148a3c314c41e990a4a3bf03dc03e51dda1be1a528edc7990ea1476622585e506360f8a4a7c7d50f4d21b64a7812910d9475e031820f0052039a8eac7f30f7a15f28e9c4ff0f431e840c151d18c060fea8e7c477239b1a2c33551c78bfe471a7b3c4f51ecd472e19391c98abe15f28e3c3250b8215f28e2c1b921c11f5e3eb85d8a3870c9c88e448b8cbe122c2c151b985ca46e28e0c3db084946fe2b3858aa37b16dc2ae85ff0afa0fec8ddc7870f8544de2c58053226d46e6301809b236f1f843c28402a36b1a2c26651b38a3614fc27e51b18c3202c413151af86660d140195021803640828d6c2e9229546ae02680b8a0bf0244047905ea35332dc71383811c51469e30e85989f0f07f47194e4b9f0e01c26d0cda11c3a0ab472551a58cda139c29391949b531a0c34e469f89e61a7a68ec091011a14cc2894d199b5234741f68d189b530fbc1f88da8a34744a42a951a18f3a12328cfc539084524ee301893aa33b186c35c519b8fb6231e3f986949183024404785ff0bf6230482988c6a3331ac413151978116023429b8137034540663439018a32b42ec36151938abe15fa8c8c6c30fea43e249dc091011e17f4300893aa31f137c8c6c471091d462e048808d0a5e46128c4cd471906086c6ac51878796177a8c2c4790a29460e3098262a3031f843e0857ca1d71f542ed4945a1d6176a49dc94520a624ea8bfc79d0ff63a928bec53f09fd45ee048808d204d3f4e01b806f1fa61fb289ad1350919434633690d0a2f30a0c0f0820ea2ef09f48b55175809a02da8b9cb0115e60c9457351718bfa18743ed881522ad45be0f2866aa2db19ac0f282dca2d7076c107516988660c241b2900707a1459e21b83090b2a0d928b2c59506c5458e0898f9ea2c30f8c1f4853104bd457e04484350f6d457610e8e32a2b709d40d98764a2b303b463b51578cf61ae28aac10522a706e40735151820a06ec073514f8abe3b028a6cebf0d21452e17082fca293120426283170cd51976030865ca1e711fc87951478abe160a49bc05320ad24468a38911064e24da8a3c3290646246a8a2c3ef07da341a8a1c66d1f873a941708fc2a283343c0ab8cf68cbb019426742b5820e03e468642af855e197415a513f806e0fbc04f51338b4a0852898c4f106a144be13f82f69fcb3f9422e512d8eae1eaa894c7b51011447e079842b1f3d4386047828501cd436e30585eea1ab043c0898cf89f3f01647cf50d380a600ca864c571218f1a2433550c58876163c1af4359888e0d6285cc5230aa21ec43d987970fea124c247837f0cb61a3a73ec5db1c8f0b9c4c5c22705ad261632c86b692f303ec05b49678a7202c40d249559d5a1ada49fc1fd1c49248e2ae857e91871d2c3dd48758aa6211e3da881a8f131afc34e441b8cea1a4a12fc47f0a2105fe3c4887521a605fc12f87dc82ff42e40bf825fa18a1c44423417fa18a097c4aa867102fe42e4404417f84be25540bf898b0836391a423c789225221d220dc6a7218a1e2443a80850106106c899818488371c4c3dc870d0f321bf426c90c50f1221d40bf898b0ab213cc42389230252124c1c9815e84bf05fc4c584f1118639f412f841b0a6a24fc2ff85fb12f226142b483410b15106e12f90c512ce) (ReplayFast.packedGroup 6 0x1b443ac86dd1cb238cc6d28e69021e11b41f58405082e399c69c843306120f3c05080150ba2091c1228e449b0706c40a14d79804a005c2028ed107e60d42693d2251a4d35de8a58298900b20141c983991d1535be06d80cd0a720742693cd6f03f201946bb8dd91a4e35e4703806506f2037c066839f08da38026bcc0651af2381a6bec0dd019a0a8a693c0651a4e049492c803901ba0334151824704ae374403180651b86076413780eb045a1cac369806d0436381a6bbc1f91ade019409280631b86085c6bb4d79873e0e6470084171bf535de92c8828879b14c42114015810e076400a41f983f20f346b68d6f80be01949274d6d80be35b49128ca69adb017c1bf8ceba44a32ca661c4f70a6a11dc2544c8f80ca017c6618c8f19b5330e6448ce306f633c2647cce5072233a2646c06500c61a1c2d745b384d216ca644c38524b516ce1378cc2879b16cc1cc83cd1add320634384d6900b39d41cf8e7a8b6701940fc83cd1af916c630791be879b0e341c081f9079a0a9c6bb43cd80ca39620fcd26906f2037c0668025002e16cc0fc8351093e0f341c3838d08da360a1e6c05f06f2009400b8351093e037c066923d08da323a0fcc1f9054e32242d885b3079a0e349128d58879b017c1f5843901b6018c02a8021191e32142098405082e32341848c910b2620143b18777079a13e427d8c8102ee48940d24c898b66017c1c38385192116ce032805f19d632242d98d78991307e49348379004a005c24f8c8906a11b2e36586949ad7019403086690cca135a675c37903f249a406f80cd08da322403292251aa1333e29f883e993b1a6427b4c899fd21a6467541f986f20194031805f1ad642e49248c89199e07e435986bf0c76398c44e85ad248d322685c8379246635ac02f85b11ada322402f8025002e0d442028cd1082e0fac66c830900be018464c81b100c632dc21c80db00aa00842c988050ec61ddc1e684f909f632740bb86410312331c8ac821923fd35b61bc8025002e48cc1a892691ada33ac35f84f6a467017c9348065093e48cc64450b980be42e4936926b19a549b685c8387248142e602f8065199e39841cf8e629ad70de493480650d5e126c937926d217235aa937c05f09361abc85c8c88a4db0de4012801724d2126c1a88413070e49ae1c68e68800703c410b82690f6e3e7c367800300d949a62d892678a7a1972932c389072a336a930c06500be497c7849261070633c26bdcd7b1cee0e8473d4d7b872e35ea931c381071a0e2c741525f8716497a930c06500be3c2467a525f870e0e3474c525d83b2203238ac26f0e29494e3668fbca173009400b90b8a48f16ec44b4d8999d20df46714ceb893e362424f922a98ff33ac1f88c7ea31b14748c6522b804a005c1aa861506a142e61aa83510c2a36226c0ccd906fe33324aac68f12aa1fc26bdc3991d1d32ee34582ce9917322c1ce839f1d1d322e74483a11d1516ce645839f1af516c665d89110b6216cc9234cbb922216c406f80db00ca018c030805f09b2139c26d8d8112ba2624267922b0a921a2c1f988e5217232ec0fe889ca173244492982a72171496e1bf8cdea17316c402f90b919b1492e2af85f90afd42e61bc805f0b6216cc66a8063196e2444012801706fe164c666849f06aa21244c490b912a548464288f371eba1a5433988450b824842923c5570f661fd437e815f10523a9c42849778b7617044bb4e058cd219942694d898042005c764813a9b0f15742be4d8189ce136c2eac95d0d0e48aa2d8c5b106f2036c06680650baa35bc1d083991b02074c7014d81922201947f48d7da44a37ea6b7c065244a381a2eac381071a17549128dfe8bab0e2c1c685b106f2244406d80cd1fd2074c70a45b18b660de448880df019a018c2d88381071a0e2c6c18d651b0e35dc2368e05080a104c1f58d8108660c246af924b1b1209dc2ca877b1312174c2ea90b90d2a254c3f983470f7a15f44bb4d5f861210cc06f80db0b1a152427c924706c916c62d9837901be033403280631af2357c6bd846d1c0a0e6410d8d6f082616c46be924b8c761aca2d8c0651af6018c6af861b0b22225c2d6c5b10cca16b291ac53521ed48ce6b58d6d871a35b272cce5907320e047314e599cb20e3472f4dad8702396a0fcc06500c638a410d8e628283020c01b809f0dbe1b6c36986f50f6e01b40fc81408b6748cc1c9839d24960de448880650b66489491a8fe91bf516ce2d99233073e492c032806124b6054c6d6525ba49648cc1cf80651af5496603280611b2620e60a98d508b6748cc1c9839f073a492c22b83791222019442888390d2a1fcc3f887bd1d5a16cc92c8842a23711dc29a911aa4b33a3c73d834709ed212634392068b67212442285b30c36495e33a86b6909315742c045b380ca018c34385b30ab615bc2be85f9109149561ed85eca4a7139c2748850a4a3142c2a4524f81b603340e98ca8a49b18640588426a4970e1c919c0db019a074c9195249804a005c308860f06a5491e80383cca48b14dc7f0524386120f328b1c1a922c548fe29786b2a443184430383e29963390466749119962136448884f309e248c491f9239122648ec3d78ead24423d1a91cc0db019a074c91c524180ca017c667838519b148f6032805f247948fe06d80cd03a6234c91cd239246548f664883851915)))) (q (q (ReplayFast.packedGroup 6 0x1f6a978c2f505ad4bbe33a867b18b54bb616b81bf02ed4bae2af85f925d33bd42bf52df819e4b7a928d251099d4b9e2e385bb16214b961f4843f084d4b8e27384eb13f94b8607182f6a5bf05dc069802f07d143be29a834921dd4b7600a8928a5b7005447452d985d24a3a492c015124923863d188e0a5af187462652d5867a4932969c46701cd4b2601292c8a5a3120401952cf9fb63cda85bc5f9216d4b3633e82e90d714b2e32c868ea593037c1f450e78a721fcc3fd87970f6a439a963c79d0f8549a693486530caa177c4a78502a4d3200c8848f2924d13b1676290b4a58b0c6c186858aa17b19d426e90bd25694a2e9458816a5870cf48df52c1837a04740bb52bf8fe61a4295ec16105b14ae62b392b8a577253c95a52b98d0216a295bc68323d14ad623891b2a56700cc645c4830cd51fae64587eaa56311c485a8f2b09194abe241814d22294ab629f9252a55714fc62b52a98d5e193a953c0f50dc54a9679487aea54704a434952a189ba124a94fc0e103a54a7678c8694a5373c642ac46cd8d9a3cda94cc5610c3a178294bc053084d4a5619f8426a527137494752918faa206435c528fa1be3a92946c465067a0f02945c7f51f794a260da80e6a50f1f6c3f98fbca50b136c26e8c12a507136c26e8c18a50319d4760527f850e192293ec01510bd244e00a8912a4ef19bc93b527b850e191a93cc1fd1fa107460da81d0a4ef17e42af9108a3a714848e9477b886e1dea8dcc52d2371480e27591dca21b182c8864e9588963a52439c5b510e5373607992029b7f36fc6e651f1810647c27c3c5bd1f0d46f619291bca4c703d414e515b80b6456a84fc1c1213d3bfe0d88efea14310ec8504f0784323c1a91cc5f9247148462299210a45313649144c89871a32226bdd2631af5463e28e918ea3db06b48f651cb8bf2472a8e0c5312381459621d9164a09f03bc827515584fe455293ac51b220940d63089034a0fb03bc83e480b8866202a400c03710013b9e28d8ee6a4cf14cc933525b8a5e496a72cc1c11cb1493629c924ca28f17e48a35133851644ca939c2e91e8d49c60e38fa4a1e714cc879509d823a4272937c1bb1e751fb607587ec9d9719b47654dd58c123752916c4f12459230630188c0a09701248254f238bce3c8a936c3e507c611e418684a8a4d7165436052698cbe140a933c16f0a25498606880d3048a00c41f1525f88a20a1c073525b82de42e292cc1db041949468da8f8ca49f13bc25152498b721804491524784fa084a920d23506a548f60ed8210a15703c4360d0ab0d81479622881c70a91399e0ec91e49c8b399c73785d71c8948e61949146a467284429089a0a4571e943d487bf103615fc32c86baa4230e1c4024f098d12159c2d44c8b99163c228ffc2dd04ae3c423f5cc8b19e21fac67a4c8ba4be322a8efc68b098e0b328eac329064e2b928accc49065230d2894c1dd03e942e623c85109f5703bc21886c69eff19ac7ea8f218ae600ca4aac67512a93a562f491609cf707847904e59889249426e8c11d1efd3606305857507b217b26bcc613054535b608281d29abf1a1c2d44d4383860bda693c04d016533ae1c783f5007e10b418291fb0ec61d7426f832c993b0c1421690990dbe3ebc1ae49778bfe15f2439c6770aba475434848498aba1ec43d787bd1d5a15f42c786b6907f17fc76046ef8b2a477a00ac06100be005469386ef244a324a377c38d00c248946cc41f98a72069200ad22503f2349c1c68381002a37fa2abc535095107e669380151ad904ae0a186f30dde04aa02ac51d08e2123200ad23906f2015400a8d2703f2037c066806300be155c0a9883f109213c44399225193e32b42c9898912ee0d1c236487382a60de403280630b5a32749248872993b017c912863b195921ce0a983791092126c3594849804a005c1aa835124563274424806300be20fc4398593244a327a439c953025221ca41fc05f19d5155e02a855709e2005402a85570d2e48e418f84d900ca018441e89110a4614f426b846f091a1e5c3d885588aaf0de402a84f72472015426c849b24221fec3da85570ab214f4293851b104e43cc41f4d398d6e3abc79b4cd7a25a13fa668d1290ab1050631485ac80d30e047404055a4ce015403481f902a62444428405586f2037c0668cd108da0fac6938069071607e40a9838d070e043c092806300aa1a543fd87b524c6390c6bc8d391d2a350c21980eb0aae15640d88527028133469308d26998b018403284cf01be036c1f9854880d307e4034815500ca0184267853d1222139c4284c99860631e62ac87b50ea901a602f9225195d005600a81f9024a48946fe401580be01a400a924119a502861739252802b349c02f801500d2360200ac1f900be01840348c99021e018c65b8d2706f234e463c803d1ba20fac202841319a210cc18480150de639640d88cd70c8233646af8cc70b26086444b401580c6017c65b80dd00aa008c3bb86dd002a0f3c66285d1048a091c12b80a101da331a72cc06900be07e40308c99021e050a6e8c37901be03342364d3981be033420b846c80d334e403488289a73349c1c683871a7239a26b7c40508d934e6693838d1a7207e40318e331f5639341bc8ded01be03342368d6f0c8134e6693838d070e07e401c837901be0374066806500c6018402a80230d9e) (ReplayFast.packedGroup 6 0xb8433693a6924b37dca238f1102c250740f980290ce2183c8838a1d2506249462b93dd17c22d9c4b48fc3282e47345d5492588e23cac0f98029091a0c7c2c58925282d287685e93dd1bee511c338941d26ae136c50e8bc918564d545a74a1da88e37dca0e90bd27ba4d5c26d8f1102d6183c88386710052115ca298a1d17c62f7c7ae87f30fe23e047b5cead27c528767b5880327ca3ab43e393e314393dae0f982e116ca2da4a0085bb0c3a19ac7b5868b05d22c929abc671181a2d0c9ab8bbca17b37dca238f1102d6058401484710c1e507429f94190f4a1ea43d187f50f32206c3d89361217a136ca24848d0aa20c7c1c885b10d2a30d285ed107217a2fec5fb84dd1d4a506c5c350bd8796514c85e8c16a8a7159c3438c8d0cd651462408ecca89f3ca427f544d85c23b1aa23c1f31e2205a40b58029288e3b3401192312899511e2409446a89b00a401993fd01ba512e17b82d6a89314fc79f54478d0650043354f3f8646115c26d8f3f00a951163d2879900a9510ea119441809a068aa1fcbfd142250f622b93e49a3f0b7468f82d8a43b0a5490e4ffb8fb63feaa1dc44907c550e629e90f2a86f114c29e8550a86b159ca17542d8d0e50b2a19c28b041950c60ee93eca85f0dc46af542d86e216baa0ec5232839238647091b2a85711c41e584db0646115c24683fb0f0a1e6a881c6792206015278dcf1b1e6d50a6a1486030bf62d7aa14cc210bfa2d32a13c1611e2150962388eb4a847067c0d180f9016d50862388eb8a83f00740188350a83b149428d8c1a9e573caca0c541b8ace431a9eed3dd0bf617f45a7541988e245f2a09d4130b7616f457354178ada15ac9fb541589be502aa09cc010b8e2c0aa08c4db172550060b5816902de02342b6856b1df250049fb540f852a0beaa06c4e71775502e50184db1431502600a8834a543148c95052b18a3a4ac2a03c51b187d4ff69fe93f68053023401493b0a80b041c7af4df79fc20d3419c83470a6e04dc84681eb1bee48949fb51958cda4652a01c51b0aa24a942804e9387963a4aa00c5491ad54ffe1e593a6a7fb037412253fba7e20b649fcc1b9033d3f8629b860f0b1619a47f042db811a023c16d53f780664fd60b593b09bef42340d2819f22ea05ac06680329be737dc2a68df2a11b0234846511f8112447a9f9c1d303414fc60cf81a301f2074a9f7c5250a362e5a972d2e508494fb613d8244a7d70b5c791866aa7d30c341f153e79df203542a453e589d233429f1c5610c3a39f48ab53e1a23215429efd3df0bf617f45ab53df96ea180c61b534d844e4d32749c4571d254f765b386031851486e90d86b8a7b711dc27884a2a7b3071c16c52c38c2a4b0a9d3c51b10063ca43f087d50a7e49d48d981610cbe196c2ef8811044e4e9a9ebc1610a054f563ed93d38e9e0c0a9e8c31b0b154f3e291851b18794f362938525151d4f2e30d8646a793149c0c053c79bbe37bc35a8deaa78b149428d8c24a787146c2928c2aa7832eb41748be2a77f1a242b9866aa77b146c62853bb8a36149c55153b98a7e442a9dbc06b02bd4ed673d82d6a6974d2c08c82dca76714d40568349084d4ec616e82d9050a09129d7c4570aa14eb628d852517914eae2e08ad6a753146c53753a785ce0b6a9d2c31f09514e8e251831f22994e86186939f80a20d4a9cec09b03054e6e2938a76a32319b48c853998d0e19aa9cbc5f90bfa29429a4c5f926914e5617982d6a727149c2928a90a723112c324454b85d24b642a58f4b9e960bf2545c5250a4e2a2a9c7c5250a4e29aa9c6c6891efd4e2e29784792713014c02784a8a70f14fc3d2881724ea4e167ad938382c243ea9c0c2e91d9d4dfe14a8ecea6fb0ba48b8537b9876147c60f53218c3a4c847c19156a647183c99153798d0a19aa9bbc51b17394dd628d8b58a6e717e49ad4a938a36149c549514d8bf245348e45371a6423e0c9b0536f8c021f6a9b6c327234347248d087c29ebf14e47af536b85c24b629b4c7ad0ed14d9e26d832709194d963df8750a6c7014c1aa53618c3a19ec35b535f88e244d29aec32922394d6e2af93598d2a1fcc3de857ea6af13749aac67505c246529a9c2e110114d46232924ca69f1a2c8f4534d82c20b6a9a5c2dd25e205da9a4c5fd166d4d1e341866aa68b112c3225343844e42da983d3070f854d063a587f0a67f15747dcc6771f714cf614a8dd6a67717f48d253398bfa19d48d253258c364c927eecfdd0c9d3f7e7ef864ea66f1a2416653358eae3f32999c6831ea14cc63a886fd02bd4cbe0828edf054544d63389134a65b03ec324532b85ce0b5a8ddc4012376160a97cc67725f14ca602580b8a64f114c992c2910c914c8e35f8644a63717e498d531981ca034c98c53218ac218742ec531f82120a8a98ec7bf24713ff61488ffc96ab4c7430085ff16a94c765b68603185d4c6e2fe85fb16a14c661519300a62f3aec1295315813620243c38400a627148c2938525150d4c4602580b4a61f0ba417e530d8e261d5c17182dd05ae0584173818305fe024c1488262a61717ec2fc8c30a61317ec2fc8a8aa60f1e742495305a23a231a981c31b0af14c0621f844b0c954bfe24381750a2146f622b91bca5fb122c24652fb887e0f8a97cc5b50d214bde18c83e2a5eb0c4c22383e2877b0ef402383c49fc73f8c40e52f38bf2)) (q (ReplayFast.packedGroup 6 0x146ca2f545d97b6312c5b08b5f0cde05bc16c82dd05ce089c8a5874f28ba3e0429290b718460f2423f90aea58f4b1c02a4acb8b862b2aa2fcfc3160d51765ed82e11d9e0a54583543f8b86464a98ec66f26392d7e30085f916bd464e3478ebf232550f616982a8a0730b8481c914aa7ff4b1c91c53f585a247429d6c2e905f51e261688788a6e30dc42d6535fa76a0b22964c02d27e94ac6092816127f5476e05681f89fd702447f551198f7e1eca7c1c4f121ed21d643a86ba9edf505c7c186bc8f37008c6fb8fd70f363dbc5aa9119278a3d0c8ed92b10ce2195462183cb26ae46cc5ff87a308ae1ec477352b1a7fe4b2451251db941230748ed853f0ce2468a88cd3c516aa30947a18a1b187219c49ab943d180d3dbe9e28b5527fa3dbc1708b5116da3d0c5ad942b26ae2d127b7cf4317aa4d5c9af48bb852a093a3cdc66f00463f5c5aa8df711763dbc7a1853f256244649d683cb27fe4dc417089d1139640c426c879aa75b146c50b93571e7e280288cc53f0a3619bc96482e122322d7c9ab8f3f1691446629f851b07964dc49a68b5d26ae40c45a084d908ae0c9488c8552a59314fc28d93ff2346137c58252b18a364ac44e48a0505c24d5c23889f709b60c9c89a52b18a3619bc8ed91a30aa60b843d88b4d0f2e4d5c238848d064e2cfa8edc4df23b5474609b82a89edf22ec33780231fae2d546fb8f43283a4b247b782e90cfa47447a3881110360b843da89cd16b2137c2a94f6f9fae37dc7a1941d117619bc0118b551ede2d9c7e18b0c9edf37dc7eb802316aa19bc7a1941d259222ec9ab92b11bee1afc3418f6f16494ac617087e1287e1f0491c51d18cde4ac48e88b66a5633d0c33793572562273450889fb05c20ca4a0185c513714ac633e82e90a82150c33791d1117222f45ac8b430652137c22b85590f621ebc3dc8781223a3ab43ab84030b8a1ae418080ed0c421cea8e8c2e1207246b245dcfd71bee008c9d692b11e8614fc45d8bcf17b24d5c79f8bc2917714fc3418b5511760f2c9b891d10f3613647a851d196662f5c9ab90311776136422b832523a122ee4f48bc709be4d5c45d52b19bee3f5c0118b5517922f842af86bf20564ac45de545b8d7e1a147b754598a7e146c16b82dd05ce058440894578cb63ad2a2acf3d00a94d3626f879a9faf14e4a1349858a7e3f5a2edc53f0ce21f6c2ed881513091a8627986a08bb714fc28d87db1006205479487c70d7a50642ed82e72699514e17083029b47054c6d1544d863e160a9bbc52326ed51262919374a88f06e416c5291a522505aa13c6112279505e2af85daa2db45b49d854039dea47229e7c5230a3630e25fec5230a362ff2875c7e10abe43aa582d3cf160950060fe8598a7fb2f741708b62a5a7112c8f483e8929f117c96945d9929e17629f2d44528494f8637e8750a30b14dc0b79184a23344641fd51d1a7c247429b6c4f120614d7e2918bcb177e50ac5f3531da63a1b0a958c457064a27b456e84e90b0601ac2e287738f861dcc1d351a182de4fea45dc51b16aa46849af942b11761e6e1e5832900aa4ac43cd81610faa4d0c16e535f8ce2146c9b693e5064e17149af8ad905c22ada941cfd506a54686338851b16aa46849f2942b11772efc5a288bb15d5468623886710a364c6c9b691a109be271c4d9928313cd4f9628d8bcb15ee3f0c5a8536d8a362ee459f8fc315c94c6e26d936c96ab4c6c5aa53dd8c9e404c1e052eb8cde4baa9d3c32900aa4b1c2c251a186524682582cc4317b22d7c85e8b04a6a730e45ac8bd3217a2bfa8edcbc7169a2bcc60e90bd8cde3f0a85dc4d109a611342a44f2ba3b6124a758c5fd26a5008e0118df782de3c424c7ceb11e6d25a62748c0492af19c4291919a9297038c236492f85ce262c1274925852a3a7a464c74f1f9922ee14a90bc8047249485d88c9124a37dc0118f2b12ae323c4b440239bee507446481f3005224947958f11004600940b093fd05ae0b9c49793dd1296137445d866d26aa23ea497c53f191e3d6c497881507961e8c93a49718cda4d52464c8c9124a4e9c4c78f2a9193232449293a712e23caa9d3c92526af1afc81552c995ea2d3c7e18bc8a17b19c417090bca5070b8414a90bd90063b3c79482e7257a5082470c51b11c1232649288c9217714e419e861508ca10749648f2a9faf0b8426f91a29f870b844a3d3350d5523264928df71f8623244ae8f2a91933f0c29f89250ce211c47958947121a51344644fc38a7e24944888f2b805207cca0b8f11245e05ac7eb4f03890219aa5f8c43f07c924965f889251bee244c6104bf1a88e24945f88f2b1e06302a795cc8f131e30825f8d447124a2fc479585fd11763082795cbf10a464d5c781c01518431854788816b03e600a4a0b858b066e3b325f8c615191e2fc42fe8c211695323e29f85230cea137485d87a5102e4e14a0c4bf18c2a2fc4610c4db0a7e148c0f980291e220584a0c87a50f461e643d880550aa20c7c1c984530b16323ca0b4bf18a4619c45e28b4b05c2200c7948a1da84e5062492cdf7283a511c0148f1102c205ac492942917e2287429f8c2116be300c5ec8c4b08ae0b8433684e71e052fc661f8bd318362d6433682e1287d287650e8bf1178e308c5a6866d09ce4d525f8c53f0796115c9b8940309ce514c6244a1d97762fc45a08c050796) (q (ReplayFast.packedGroup 6 0x4dc3978ecc91d304bc397c16b27f519ce89c86730e5e096c01186291ba91cbe3079139009a414c01180b1014a07a41308351220e52fc86494868ce744e43078041011607bc0118ff10ad23754315862d0be652f47e586af0ce60aa4096818f032a13dc16c872f1bba3b343f588ab110a4cf4474472f866e3f548ba868b24d919ce7e58023227237542b48ff1009a022c153867306a2029c9148ddd008213dc3f5808b27f605a40c580e712523852339d179044e44e40118dd50c363fc4026831f00820c2c19b830f1faa45d4a1192c90ce6033c07c82d50a9213dc3f591b50e5e527c39982e91be51cce5c484dd17251cbe70a872f0e662b1c9668ad68e67205440b87970fea43e4a5b472f8126010465f94b50e5e52442de85c717811cbe1708295049a1ccc39787f50f323ab487c86b9259a2e9402a93c0a96b3a6ca5a85bd168d38863278e210c8d530657884db160d52f67f894bca97752ec76654bf8c9211b407284410b5a3c2410654bd8c9e3f747ec54bb825a0aa2914c2d3295a1a2c9148ecca973180c12a477b8bae1deaa5bcb0f00aa2c1aa5ad4b50b8e16ec55f54b596e616fc5615483825a00ca7f8c04d1fe13a76a4189689d3714fc5b44e739d3a39cc35a8e9a9c4311142364ccb888611b265fcccb1c42087465f4ccb8432086c66554b3802a2212a58c28b041d52be26e84eb13f1263e33a898e9a7319d469c400380b6000aa0ac65b0919502e29284570ab125a6a0a8969281550ae2fd942a9c9b336472682171c65059e0b3819ca95b1a2c64554ab8a7e2b32494c885124216f449454a98a6e3a8c019812f09495246a0e9490a94f14f494554a5a3ca15240e28cbaa94702c48cf5411a8222e92a4fd40d178a136c5ed540d89ba5032a48d49f292152860a79114a93f14fc5f1548d823619aa663d48d1c3a086c663549d9e7e2c1a851c5392145526e299850ea933074c0ce54979fae44f429983e0a92b07f478b54938cb613f2a48cbd117c62f6c79f8bc491c314fc470548f890e1442a46c219043a32daa45c2e928c552267dd8500a5174a2c92b548785ba0b5c0b48fa4a90b0ba47595483a906138427289c6a9072d0427689caa9030c9ca01547d88e214744bf54798d0e16aaa36d0cb05ad41de26990770999513e2af91c6a773005445552c982de1452936c0d1019e0bda7f5c44b1fd537de09b943c99af19d4a1f4bf38d1216aa4bdc32912f525fea27880292f70c9c5fd4963864a171490a479b86520c9c5f941e58a6e1292014c2e1052a4e02011c1e50f36008c0148c5d12f6258c28d8523189e335c621497b89d628924b1c1e5004600a44b18cd7189e14dc3cd8c5d12fe25ec09b92c908ee43dc25484ef00a630447bf8c591eba1fec3da93b899af14dc23c816f24b61454224813724d9258e011879b03ca00a462e8c431bee323c6274957991e284a014ccd703ca008c014946d0d521a9428d94791bee11dc9e28bdd12c6286c877867509d64b6479b8ba70fe61fc47c08ead27c6255c626547983ca008c6fb93cea8db51e423b8537004604dc254805328da473c0ef81f4a8db51e409b946ca8f3335c0f280231bee51e4a3e85fd232251fe26e84eb142551f65ad8c8f16c551e6a3c93fd05c2323c5ad547b991e2e9aa3ccbd5191e2f7266bc1e50f36008c788816f277a31440b08b6f0bfa2fa429f82e1162a3f0c14a83030caa335a75ac53f0cfa49cc174881510221e8c32a8eb4a4db14dc25481a3081e49b2a3bc6870cd63c862b88f20a047184419d9022a8eb0b9c95e84fea8e74efc01954718cf22612a37c33509514fde23b90f7095213bc9c2c05306a600c40fa4f7f8d0e3dfa9bac4710fe61fc43d18ead270a13fa4c2c55f0bf22612366c6750d9925c62918afe92af43249df93f683cb4dd40f2895712e14876170921ca32717e48c95375826e0aa429b879b00464dd4169543f8bf250fa9bac47726e951b6154879b05a551ae26c90f6a8cf451c1e587bb1e521402a2cc4ef21ed4dd6254868b26ab014c822535397c60b845b4495789ba37dc647935516ce2f8430082e112ae170c9a9535589ba19d42fc91930bf237dc64785c315764d4e29184dd1bee323c336935515b92c161e5938692e337dc5af8023160a37dc0f28675004625c428d937517a628442758f370ffa1d5c7e68afe92e32d7c336897109d6139c4e589eb142227e41708eb10a7e1f6c40187a9102a1f1ca2c93e324ae39ec50a861b26e125c65af867512e21a3c3fd87b526a64ee629f855292e32d7c33a85c315b625c49dc8b58930b170c76045db85ee0a3414485ac83cb008c3cd898517d231143388c5d16de17f429182e11d621f6c40187a9102a1f1c9f18c5b28ce314429f85db28b25064939861b1cf605845d993b10d1207942d5546782de11fc343916ca8bb1844213534d8e621d3a958c4810ae24e628c7c329260e48e250ec7b521c92616a2e85230f3626145ba89d509be37dc5b4853f269a154c5ab87b10a721e5c3d1918f256250624c2c5230f3651943378df7143a2fbc62b898514592876291879b28ca19bca338eb10f5228742918fc3161d51a624090c8a8cf1e6c5f189f509be14fc2918f1102c234fca0c54658c0217e45ba54638a4614fca0c8fbb1e8d518629f8a20a8bf05bc68f93d921e551763cd8b6117b62d7c337945d187e) (ReplayFast.packedGroup 6 0x2d4c2de85bf16ae556e9ab8b3e916322c4a2d8b56916322c445a8ab70b7a170c5a98b512ab3159ca6455578ae20dcc2d755558a6644f27fec79f0f2e1d5c3d883031ffa1562aa9c44907c14c3e171930eaaa304dc1f9554f89d613744e5554d96c2137c4ea554b8a6a109aaa4c6892a8f15bc2d555459d46128aaa1c7cb103155061ef850eaa7f120c269519b8cda14b4171919aaa7b014ca6750eb8cde43aaa9dc06105b2047401955398b2a164473150ab84d242aaa9bcc5d0bfe30daa9ac241046a008a7d0c1b5011a041c7d0553381ea1172a98c18f02ed1b9e02b86e6aa5f03d414c845d0f261d02a96c43306120d7283dc39707e241eaa95c1b1029154a607e843f081202d400f83e0aa4f15a42f750b98a5e42e2a92c0f100e1489e36a806e9b2f15bc86b4d5780c2489c6ab81531b2d548ea8c82ceaa431a0c486551f8a4a1f6a8d0c533234154761e485ecaa3717a41f1551985ce1b3208ac115021e123aa8bc61b1a7154561a0922eaa273bd44bb4fbf89ce3efc7ae510b8a46137488555118a7e4dd2a87c1531965543603180610cca0b32a85c0f106015426279865caa0f17e43de8922aa0b1a2416755038d124822a80c2e7219d435e30690d6a9b71694a5853c985c64f226e6c42d1b99498e1369262a13f110c84f548f8a66536a980c6072601428e05890a2a59314cc96454178bf2505a811c53520452a4e2918a92a39317e48e451c18c164702424c533291d208e2978822884319ec424441f88421ac420f54ff872600ec03754fd8e361b5403680050401458e0429162a9f701147a6536f8cde4dbaa7cc551108e1aeaa7bc51f0d8553d6021807ca1bf437c34854f3850245427efcfdf0c8953c629f8f46a7e7023404593f2a9df022c0488424a9db023404885149be735ec6708df319e953ae0a68e04a923053426994b709a152160a682cca88b0aec33554118c5e357a3bdc3090ef54ee62b583390b15488e9118bc90a522f4a2d1c5a30cd54a7e34485ae8e671ccca08430f83de0c3a474c53711d200ca903c0d1253d45d60dc819ca0bf00cc0b582d89e0705ac0914c218d163c0a41ac2d90372347a339d44525690c3e41a830f09b245d42d880530ce607ac09b84a5211a199c9038ea28ce70c3c4b491750ce620d418785b12772521419b8c210c1e417ca4854858d0e183c0f585b100a6159c1a8910706e6357c2d78631219208328bac30f09b220d48ba813721ed45d6187896922ea0c3c41a867300464ee42b4922f066e53943ff8ecca77313744895175861e25a418788350ce6008ca098fbd0ffa1d5ca4f856929d611fc8bd91cd0e665214174861b277245d2a75d41d0cda3a7426e82e1250e180c2758a04a93b16f45e052238a3a147c5e34d4b9a9632927bfc4771efd0c3e18788350ce604dc0d181a5036a488c41a86732939530e1bb854909ad527609b933d211a5246a728ecca67b0ce423d84a88ca33ab432886baa60318a42f74e9ba9a21922728c6030bfa2f3a187c30f0045322e3438c8a861f4cf496e830e9c9f089ca61430f906a19cca7281f3061e16c431481eb299e3752187c7ff0ce620d474d84f703e6539430786b30ad23b342c58337260253a41a8830d06160c3c8298dd5259245e431d94911c9e0a545788afd161e14fca4e4e4f9ca639447278e1f0b260e1460b4e9b83e6539446691b51d9a0cdc5b0852306a23a6c1ef830f259153a629185251845538630184570a4a334299ed33d004553560da81d2a7e7032c06a93f2a99f0244a67533da67a20d4339860f0ad2162c0f990f90fe61e5c35994e529c2414c6ea808f050e186c315863b131e108c173835105b200940b480e700fe042c0c494d4a9c315a42c5831f012244dc18683db29c23b328bad4db22ea3b32a73c5491cb24f62a72c16b025a068a9c8c4612721538e2918558a9c3244c00a80551229537e2918525178d4cf699e8022a9bb032c06b82a2a9b704b40b681a2a91f05b4a4754d988fe4732a68c0e529a14cf641a86730c1e15a498094d71e4e0a8c06580cd08d2108c1ec81a1267a0692a6bc27b050217ba99ec1191d994c062b4860f0d6618f489b8dd4906b20d429c86af0c1e535c71081070c9d252e067894a906b535c29c86af004615a498088350552064416c82dd011e4cf42f1846d019a532299ec60f24da388241ac6af29ae008c98085690a6e14cc33982d303e601fc153819d011a05a42a494c909ee01840328015267a20d2a09c4dd28255216a4287329f1f03847c75069a3ea41a2a6bc0230ad2535c13f82a301960334a64926ca9af008c2b482d7011e09ec15180cd05b20644a6ac2a929920b4aa69c0530b15534606982a2a09f00fc82753018c1e18ac9808dd4906b533441a54cf861a00caa66cd5529973654a62c153195d3a6e5ab8b6916c23a6ca6254c786320f82339c673298d1cce2738732a99351448e654c78c1e162c0f7856900455146a569450a98b3cfc5a553b9a77252cc96d940f85c2503aa61c61b0bdd52fe144820ea97b0a3431b54b7889a0ddaa5ac1b703a5521e8fa8648a67b136426752298cda466a8dac60f20d545d61ef8dd4a27313dc8da4ff18a7e2df26f9c37f19cd1cbe299872e9253120c091472f890e05b4397943b0a291cbe299949b0a220f8c0b68ef88ce719cc19c83470a6e022c0f79175019a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b9467d400dabfe163c1c2826d01ea10b402e8c6305320b84006835f0ed23ebc3e887ad0f1e172c2e790a12ac654cc292936f100620543e391270eca0bb42a18f5a801b09b407a95ff05320b842c78385085a017400683630ed23ebc3e887ad0f1e1d942e795632a660bb42a185251d8557fe2c78385085a1cf47d78362a05b33ec816811d19f206ac682926d212957f635a8d10abf71654182843b06c952bea578ce1070e39faa57c37b070233ba4b4c96909ce52baafcc9a109ba26aaafbc2a92beb013c09d55f3939e57c63018a08abdf17fc4e455ed89ba2f5225cc4b9095e19aaaf5c4bf098a078aaf4cde92bcf32940ab8d8e9a8b055c0ac8d44abcb2ccc26e8b3caa9b553caa655e3899619aaaf0c14f2bbf1a2c26855dd8a7210726b9d1451ae535feaee8d7f07e23432aeec3f507da342aaedc4df189540fe079903f2261431618290c4a8230dbca0855d580a60d5a7e9c0eb1fa51e3622e878d0eee0f3a898c3ed2261570613b821b2005551e26e8ae6a48f06fc09146e18dc2117264cc2e30a4e3262907c2e32b8139363408dbf8c52551a1aec01106b9356e923956d2601331e16e81bf05ad1e266638e4c8bcf36fc9078cb28a0b19ac2f382dc8427084c221850527b21522282c6bf0426181c341878908861acc28285312baa11b2648c5230a4e28e2643c54922f6039a642cc87190a324410b8d64990b356c10c8c84abb3040ca7a555d8d7e2ff634184f10d35245630182528d2f181ca6b862d0c8d084e35f82131ddd12b62ff8b3e8427181c26c86970d7e1914314861b1fba14f434184f1095a12dc34e891523ca084c5fe49158ffe151c30386bf0d0619143158fdd122a039caae87892bab49b416c55d185c20b8c524555d8c0e141489e4bfdaaba2ff435b555d8cf619f41678b8e97fb206c3da8bfd0aa51a5e9ec8696900b070416c46978d7e181c32288050d2e193cae895d52bb218ac7ee891509e2039c07d86832ab9575635f88050d2e575464495d71d020e0467855d7870e0dec67155d18fd6040403e80472ba20e241bf83851cfd5746ae88e8106fa3a62ae8c37b07063a0a402c4b3098a1a6a34bd5d1122a181c35f86450c563f7432795d50fd633a440295d71cc613c4aec80e701f61a5caaec0532bb615a4aae8fb4abb70d3c1aa830d079a1522aecc019005656ac2788354abaf57440dd8e06abab181c35f8edd0c9d574630386bf0c9e3b7448a86070d7e19143158fdd0c9e1ffc8a895d11951574e89b834eaba3245430386bf0c8a18ac7ee864f0ffe45441cf8e00922b1a0c488853d00ca018400a853f09ae11fc48a55cf88ee4e62ae6c8471dcd25b6ad5896cab971854ae548698a4e148c43455cb8a6a0d1ca7755c98682493a49ac5250a3624d2ae3c08b011e40922ecc3cb0bf6176427e53f38d5e4fca6adc21b043a356aae2c6191d91100e04d8402ab870e3440251838116023c8c155c18a4e3342adfc091011e4142a26c46f0cbe5134ac455bd8c2a162aaddc613227956e62fd852d0fb556de2938a6cab6b148c54d55b38a4e148c54a53a98a4e4ea2ad8c23905ad56be019817505b156b62b4802f047a435c82982dd089605d41f055ab811e024482955a98552013ca0055a785ca149c3ed4ebf9d7e1602ad2cfff0b554da69b483629fdb3fb4a96406d8d9e01b2ad1cfed00e542b620b90acab4315748c054ff81e653faacfc1dd2a79500e2fc9402ab3b19e486f5285a50a2ffa50ac4eb1429566e2b785eea80308f412181f48cff19fca00555d8b16014c0f5866b1faa121c0194e57aaba491c3234da59c6636941568e56ab330f248535597863214241f4559584720b72823c01d208d564e29a834709455646a568032a9e71144a79558f87b6499a9ecc1c127b1388e23f94c684e709cc13782671c4555c6078821d2ae1563629f9256aa8b14dcaa2513b809644ea881c4dd2205562e02884a2a60315bc98055898a6e12a2927c477249d561e31490a69cab39542c98e24ab0b040c3f154578b2609d4407526b887649aa74bc0eb00e13a1e29f8ead1e52515c35b4e858a6a12aa71ec32512ed38ee9669219235938de338852b0fb536ce6d98e3b1d0a165474b4db39b6638dc2c78e3c9b67164c2c88e8682f705ec6d95583843a01d2109c213041e0afc0f15581806e0272a33c51f28cd044e0898142aaff11248f9557d89f205daabdc31106a555e601b806ea7d310fc9f4557781362752ab9c01b2ae555d6017801b0c1618241a95573805e0d4aab8c2670539424e0819092aadf03fca5a4a7d8a7e29f276ac1c51da955b60f08283041955ae08b8fc102a155a692c804501a23b8a9f8d3f1036e067aab3d0b306be559600680131019558e2fe8626aac30c34a1d5369a6d2189aa93c6092a4d557e1ed90aeaabb0a2c109555b81e23e9c038513188561172350c6830d4122c629581290925205e90c92cc874b5574343955d156e22c459083a516ae170c2e38b51167e159c2d88341063e2d344e484e50a463b2c3f987970edf1234237866a874b557455b88b1074a2d442e2955a874b40c426c89c916621afc55b8b210ace16c430781f3063e557c59f806b2262191c327861b0c62114c92c867d05d21ae42d7881706b61dbc1d251319ee216bc1859130aabf183c2d8856720621afc1da83ab0c9e3dc42d7555d956e) (ReplayFast.packedGroup 6 0x16c06487050b4634543b28faf01a6043400d8d0b23da344422684431a1234342ca83091fde0d7c832cc7506f201f22d1c10d08a2112c2d18d10820301b410c821b1a02040463a503787d20f8c29885109e033c04af150038042009c03680e90e4e039c2228d0c9e1f047421e843b1a223c3c6844f77823a43ea13cd60b04f1169e2cf85a70cd51b161e88d15087616340428d13071a40b4362477d805a083a383c02d22661794a564279805a0832137c26f04ca00b413c820c8b4747b4685427984de168c68a827921a9168e132826f005a120c10783d18b3a168a137ccfd04ea34141348d01004e09bc010915519f509be67e82771a2a112c685844f1a120c242288d1104de33fc1348d0104ea3414063810d05aa33e427d91ed0e0e1df41e885d123fd3c0622585e522c13a562eb8cfe8fef10c421d84371a1a342468580910fed374621882790ec91e4610b95248df70a3403682f6834f3e14733406d80da31d40d383791ba101b60d3806d1a1a0e7c68941bd8966343a0d3c06d1a1a069c2178790834f33ec0368d0d0e4e06f437d8cfd034e3b940da81b918ea33e4682808504ea400c403c21b1a251c9e0798ec2837b3b0c2c688071a1201b468686fb19fa016c0d380e30e4e06f41bb83590616342c04491450dc51c9e37d872719f906f62c686fb19fa3c04687962d1a26086c74a800103793c064038d090df633f40d380e301c20eac6898d070436392c01d8d150dce021c0448cff2c1a342a403c8072bfa33da403ccfb00da343421686fb19fa3b940da81b918ea33e468280f3100d01b60368ec29ba3033c80a406d9a2601b40788d01206e18fc68a41c5855a086c2c9838d28ae004c101406d838a1bec67e821b034e01b46848593071a559c393c27520c901b637d8cfd043658cc68881c5034e3744685808900da58b4a6d8d0522b61c6439384bb19ed1c9e13a82ad03fe003c7d9406d9ba2342c04486fb19fa086cb198d11038a069c0368d151d2a343c3938f8b1a0e3b6434384af0b3619aa393c6fb19fa016c0d386cf0e4e457a74ac6fb19fa086cb198d11074201d436786d30de2456cb038d049ba31bec67e821b038a069c74a8379075e0ea4683803b1c9634540de872784d237420ded62d0df633f402d81a71eee021467c81bd037e1c9a725c21b04ee392a74ac3130df633f410d963301c60d64780858d1d2a341c01d839900e21b3c7ca871519fe1c04785817322c11c062b785e90b55071637d8cfd043658cc68884351a1607141bc83992c6d07160e28d15017e58cc68884391a121c0436784351a1601d4038962d00760ebcb1bcd071d2b10144a541c5817e031c37d8cfd034e10f48fe8d11038a071c393cff91a091c067ca8701018e1bec67e87270b1a1c54100820519fe003c74a8cf7055a4196a6d8d049d2b069c07181bd038a33e468884351a160c4c2f4906507d11c9e39394db1a0a1e4405f80c70df633f40d380e30a7a10d4685835906260ebc7fc81bd22c23a542e88cff03b208cab1ac0f11d85581e0d381c3037e58dc67b54db837233ea37dd6350df54356b038d048df71bec81b8d148df733dc06780e103b60834155903b18ea33ec0da81bb21aa3444a9586fb0ed6076c10794db0b1a34246898439071a0d8ab1bd0d5028558d60708d03057a4962b19c1bb19f558c60e181c7099d58be7c48142ac5b4504afec1b719f547f621d843d1a1212cc688503799f606e468281bb2bf9374631f8d00901b0aac106406d80ae09dc2c8880d0f6e0014036429d80ca1ffc07390e104ca0a2413f8cff19fa340404381d9206e080407891fd0e3e0a743f4839f20aa34342eb8dd11a1558ae7718c74ac531e4c37d501d820a40721e7c42b060e0f3ab13d5fd1a29589635a8d14a06f1ffc2c985911a1240dc68a4dc7835e016415680090eca3ecc38c800f040d0026004800b1b8d588e0a88cf6ac430a2401696210cd652b43438214ac4300b4144859d2c0e0852b0fc363071a344ab0ec7e71a05586e2c88d129adf10fc6b7561982064052080c05f0202039a869cfd521a5585e25b8d0eac2b164c6895613837235b2b08c0f300e1583e0da94469dc30e1c1c1837b18ea343c7708d06ac1b17a431b560b857a340ab04c4492b2d581e15b8d02a4bb021c92e56058432344a9f4c59508763ebc38c835f00261bba8a5c0f504ee085c1c3926a9e0f10149f4479199f606ec688473d8a163c2a14ec0bd0b22086438a871f0fd20a742eb87911a150a7617387ff20aa10ec218843d1a1234346888065053a076467f82850b9f403467d429d8b2208641348f0704021c7c3e985cf1eb620743ab87190e7a452c14e56038b220864ab19601810e0214affccff05aa33e2ae0c5d10c4d558e134805b101a1bac39d81d703b21eb41238cff0c4e0b542e893b09c97164472595c08f23069c062879108a63744819c2b519f5374622380650b22086413490e119fe1c5438f8f950fd21b3c31385d125ea101468390a9206631d23c8c0c51a1a003468487912ac637446825563836606ac688850b19f11e46189844709aa0fa41f585d108ba41543d687909ba334340068d091ba233e40d481ad19ee498e2638d109ba3142c68881b119ee37446814e4b8002002c7254ff999ee45047fc50a19a260036aff800d2142498a006c00d21430874761cc750fa3)) (q (ReplayFast.packedGroup 6 0x10d468682f100de016c67b8021004e01b414e8d01086f403c0848d051ffe0ab467e429d805e0bc41bb84351a1a0ec463a8d1300b633dc010802700da58d410e8001035e33ec68282b51dd60a7468a4435805e0bc41bb805b19ee09bc0108027086e344425987d118ea450421a80c5035e06a467d8d0519f2455468082d50a9e33fa377c03b0e4e40fc22e8d0b07d6479a2a7cc751a1e1c9c1bc8c631a26560c10e86d70db21cfc3c9957105321174301854f207110d601782f1086e3444259805b0fa231d48a0872706ee0de467b826f021a050c000911f1dfa342c36a843500ea1b9e4038cfc886f1c9c02d8cf7036210bc7618001805e0bc41bb837900b633dc137810d086e050c7cf8efd0002489a21bc02f05e20ddc1bc848300de0aac02d8cf704de45041d58d071a2600ec21b8cfd055a086c68286e7010e048c375c2d519fd10de016821085e301bc155805b19ee00b407280d3042a33f41568d05212a33ea037c06f089a344402d8cf7085206c42208d0d0e4e043413784471a1602247d9406f80de08ce686814580da3ec467d406f805e0bc41bb858d00b609bc39384371a2212cc68787d118ea1bac0a29141073a340437c8efd04663e1436a8cfd00de001410346eb886e34442598d0f00b6051477e9141073a1b5436244378e4e00bc17883770b1a120c02d8cf704de04340d8842f1f6600242d38cfc85e3016c1bc82f11dfa1b543e88c75086e33f41198d010d8a45041d580c98192341a362d6352b06344a360c3af075245046898f8b1a0d10d602d8431085e345468887070e7a565c0914233805a01b4119827d086910de3e88c7505e23bf436a86f91f0a0de413785a3086e340405f8232886f0de41378807086e01c22d1c2170f2210de00281fe85e3016c67b82f10362344467d8ee518ea051602d8cf7021a12cc8a0814485e3016c67b810d029108ce02d8cf700b209bc086802f04660a0413e827f04f6345467e8d0519fe06bc04385a30eca1c9c68682f1075e344c2c88e671f0a0ec437c8c752282426a178c3770b1a478c16fc6f71ccd08ce010802700da0bc2116c02700da08b4680823319fa0b7c13c8ffe886b1fdc68a85a5041d08ce16f805b19ee0ab40ec822d1a0206bc043805904de0434010802700da168c39587650466187c68a828105e3039c13cc10519f508b602d8cf7035e021c02c826f021a081467c822d1a1609e467e82ad0b461d94215843519f63434688926f02da3b5a13cc27905bf1134227962684f3081467c81210b4e08b46858087005e00b41bb82df06f210dc1788d15055644ca116c20519f20484043802f005a111c1168cfd0b4e0ddc16f837904f20bc602d8cf7035e09bc08691e30de61be477e87290e921b541788cfb1dca31d436082330462001414a80708d83174430f91171a2908b602d8cf7035e09bc08681d9055a168c3958747045a0bc414a8f790e363bf48f145a38dea0522102c16104090b7e02d8cf7035e09bc162c10d005a3ecc13cc2ab0421081602d8928823f31d4064d0a91a25016e137810d005e047408f8cf9010a032410282791a2a0a041458d0119fa58d402d82c51a12131c6888f011a1647b421a8f92858b032413c8d15051633f4162828719fe0764137801b01a20a0468082df2c2a080216fc2172c550b1606482791a2a0a2c67e805b023a33e41438cff03b20a046809635040a0394042826f021a00bc38b87190e521c0c3b2823302ca10cc2e882c484f3032413c8d01023a09fc13d82de858b13e41f48d0a84f3047c016827919fa0b1468485a7029a0842162c27919fa58d41628c750a0a340c08e8cf9023e09bc01682bd0d8a0842282c21d1a250b1606480d120d909e6b02963504f2344421e8ec3040a016c08e8cf9010a09bc3b28faf0dd63e141628d090b2a141437742c5840a0b1468984bb06bf0e8468742c59c96344a13ccf0f2c6a3b0c102805b023a33e4042826f0eca131c684827927d1081606480e501a2047467c826f0042009c05e80c5035a06ac6888cfb1a0a3bac77291550512345463a8d0119fa085c1028d0924d609e61c59616840b01b414e8d128193047467c82c51a1203240d692628193009c010806d0192039c67d82b5040a345480e8d0108620d7c0748f771a0a09e467e811d19f20214ab182051a2a09e4b0d8cfc858b081468a835f004e008403680c901ce09e467e826f058a33ea282c01306c90b160748ee5056a3b849358c74840b047408f82050a0a01b47bb8d05058a0bda102c35f004e008403680c901ce03a47bb8d0504f233f408f811d04de00bca5e858d2122342468985a31a1640dc1f183eb08d249c468682ab085a0e1422e90110409168e1af8027004201b406480e701d209e467e826f086633ec77282b51dc21b0463a435f804e032413c8cfd0203040468940c9823a0d7c06482dc86bf034c7bb8d0504f233f408e811f0e4e400c6868443087e145c1af8cf90e4e343421f8d0b0886344427d84411a2a16b467e87271a1a1104684859516150d7e4038c7520de340a064cf771a0a032468182b920590326214827919fa016c08e8cf9010a09bc00d80c90dd61d943828f850f5a3ebc2d18d151fde111c21f8d091a1a16541af80130dde581468095c1005a095c122435f8852034c1af87ef20c93fbe08e8cf9010a09bc214827919fa) (q (ReplayFast.packedGroup 6 0x78492c8cfc83c30ab40ff411f84de03443e88c75042e083467e40c984de1f4463a82df206501c6682826f019a00040388cfd0192021c0448cff1a16078408f953d1a0d047e137811f028b09e4680411f81920224685808719fe09bc819829104de03a406987d118ea114c1c9810b1a060afc08f86d70db21cfc3c98d13043a117414c83eb048e073c93091a10bd6531c335411f8fa2047a064c00719ee06bc13780e90fa231d402b87b70d9e07640a280c91a01051613780cd0196000468182bf034d01c600381f71975001e1378279000e34242638d110976343c0a2854d1a19001e680835f19fa09a43e88c75042e001c36787611f2a01c4b0a820100260d82038c0070d9e0d7c67e87d118ea0e2c6879615096e0bc46884007800201b40a887d118ea34041af8cfd042e09bc07480cd01960004155868b000e344426084b71a1e0e2c038803b1de6434c683400784d21f4463a821704de10e467d82b51dc208442d18007210e1c7a116c26f01d208b21afc00100da582c0a842f188721d8413787d118ea0d8c1c3903285bf00ec1c99610827f0aac000806d027e588a162c05720850a766618cca84df01b40e98cfa842b09ec9064211870e5842102c1e3041d07660368d6d19f5069e0ed90d2808f011c771414786160c4c6838d0b072244c205ec06d089a02f413e827923ad02f62598d0f073a340426395eb19ee450436286cf0de2084410782ab0512051c0d78d0480b733dc0d78ff8801b0e644d94009a4e23412000c0011a12081467c8009087210cc6888e591a150026010802700da0024688805b017a345422880e7206633ec0008d09001a33f47708027004202f468a80091a2253cc68081a71dca31d4b0a90aa834f02f468a800d19fa00246888021004e33ec77294f318ea085c68040bd99f6016c0048d110042081467c80bd1a02407c686800d19fa09bc0008d090b2a009c8a88ee1089253448b28d0b0ed21eb412b8e950c4d02f60008d09001a33f40048d1100b600840138cfb1dca403463a914b1a19016e0068cfd0002342402d8cf704de076405e82151a2a16546e38d0504fe0a146808cff2c0a428438a8d0d0e3e1dac8b395fb1a163b4468340bd81ca003467e80091a220004684805b19ee043405e87272c6a3434680829d050209ec0a48d1519fe1be42ca81a6842b003467e805b19ee09bc086828d050e341467f81af055a402a0ecc00d19fa0024688820519f2016c67b826f021a142c685808903b2085468a828d1a0a06bc7fa421583b2081467c80091a22142c68584f9001a33f40008d0900b633dc13785951b8e45a468285d7050a33fa0ecc0e50012344402d8cf7021a02f439396351a1a340414e828104f6052468a8cff0de61ddc0ec400d99f63b9463a82150b1a016c67b8059001a09f4680963504de0a0c67f8087051234140d787651f5e0004b0f8d08842b00341418cff010e09bc13e8d012c6a016c67b82891a0a06bc16241d9840a33e40008d0909f2142c4058d0a801b0024688820519f2048402d8cf704de043401681d9001a34541e882f1042a0aac7d981af2c423412006c2df0002342402d8cf7021a00b40068c75070e1df42c683630ece3bf410682ab23c64352006c0011a12344c809800d1a010b7e0048d110042009c2e78d0c83b30084013806d01d21c9c07384431a190026016800919fa0b7c144880d001233f416f828900b633dc0d8820519f209bc08681d91f66021c37541d9805a076216fc00919fa00b416f835f2c6a340413e81d983b21634107435f9a0a043402d8cf705be06c41378fb305e2589216fc00919fa0aac02d80010a7a081467c8121005a3204108400980b633dc00482ad08523412004c35f1a02000468483651a2a165416f805b19ee06c4137810d03b200247d9442986be34040008d0906ca34542ca82df00da418216fc05b19ee043413d827f19fe341415682df2a550d961b282f1840a33e40178087011233fc1788d0a86cb0d7c68082812006016c67b81b104de04347d982ab055a1bec682435f9d8658d402d8cf703620004684826f042e08b6b0a822c85e3112c2f4817507d108b6859956506c907660008d0900b633dc0868021004e01b4074872701ce3434221843f1a223bfc685406f8cd2048a000c42918ea00042c6806f00b633dc1378021004e08b467e82ad1a0a0bc405e81b1035204fc6888cfb19f2113416a915519fe34040ec821704023e54367807509660d7c68942f180b633dc037822d19fa0ab4682842918ea0bc4000858d055609bc03682f704fe0a146808cff2c6a085c92e422d80de0aac0168fc72ada08346808cff051258d41168d04885300041b8801b00fd0bc6761800100b600bc00d8021004e00b421482f1228247f468a85a10b364aca214c42900de0aac013802d00da10d40688d13043a086c6808fff19f910d610686e685e30bc405f80c50002163402d8cf704de043403a81431dfa53f467e85a51a2a344c8fe835e85e3031402d8cf7021a58ba14ec05b19ee0084013806d086d000602d8cf7021a00bc1788377086a34341d783b118ea450400080c5017e050c7c486c0800300bc1788377086a34341d88c750752341c01d83af00b64504689837919ee0434010802700da0a7468881b10286000477e80e901e21b540738d0100e609f410d8cfc853b) (ReplayFast.packedGroup 6 0x400e28e94189fff14948de4ff98b824b9a7fac4411df53fbe1d4904c9e9b013c7a641138352044a7e3c2492b013e660df90e09de3142c7784e77850e17a4865480f84ee203a73ac37f2189398633382cc886f10dca57838b07060df466f4437886e39841cb838f19c9398673a839d19b510de21b8e76996332c47304f95826a04bc7904f9386163e627c5c4eb253a3d827c4c4e719761ec43d987bd0fea4b2c8e34f858cee3cda7bcc12527913dde309908a9ecf3d9c33390cc908f211c7b0477388ae1dca7b1c537249d1dce71e83250ee53d0634092b9240a0a2e14592589e1f02940854f01a4924d947e64eff89be48ea77ac52926b93b961b8868708ee1332770c66d250d3b7e2ae867e9aeb0d3c6ba4ed78cde16dc2ae85ff1dea38f2761c3470b613aee2df81fd1c713a269399219261d10de21b8e889d2b11e49c590449d0b1a1c2694e6790260542407c43b0b2a203a70cc561234d371e172809b0a5a3aec12a4da78cde19c45ff4d3f8d06388c3354d158c06569a689c569061e344619e922e9a1f159c9cc4d0d89a6045c83b428985960b3414482049a171464a134d09aada0b5c16e8289037e0bda683c55d0dcd34162758d038a7e3d82680cf8327b6014494142b19e820ac267fc527149933f623f8d3699f7156c32c919d0bdd33e602c805702b933de27590f899bb207435d406d80da16aa661d02f20a132ee29293ae8c7b18f484b4c818bf252020a3c569037a47040ee804b04b6051a2d0c4490b411e0e338878298eb337c1f78cdc92ef34646d3480d901a25dc57b4c63803a00b409d4a1581a23b7a4bbd173101a0c8c5754929826604b4790480da3aa45ca405c04d20ad201ea0a8f368fef109c29883e9083d1fbe21f83e0842308442168e188fa30684024819e8f23013c02581a28237046c968478ba02e52f416b477da19251ca3bbc6bf1ec51d2608c81768e8f04640da8176816b012405a473d890e121476647278c0617fc5b1471d9856180c5b4471b8aa64a9427e44ff8a3614fc69f84fe8e33182c92a471789ba434238ac02d003607d2383c04500fd1c06785870126010c6e18d83e68e0b14d4a1346fb8bfe17e461446f98bf243aa37bd2d7189d1bbe30395872602135490046eb8c5a4162373c32912ed1b5635784268d8b444c0f6814d00651b0626c92348baf0bf43ab852d0d55173e34a815b0dfe1fea1b9c57106e616a22d1c3712409168618683e88b37137450a454f940a137450745058cce0b2a21bd4af0726339a21ac6071baa55ec2f641a780c6069a214c4772b250ece172860326290d961728603013614b498b436186763a121afc16b05ba096c0ce42f18c12090c8d7906a85bf0ba4a0742bf8cce04dcac482b5863e161213ec31f26a109e611e930084df14dc25283b52b1108ce2e08584845b0b849b7420f9da6404c3274201803604b4a1141ff8c1a08f42f941f785760bda0f0c03303b315dc12181bd87b641d20a3c0b301a203f478e8244828b149cada413f80663a8c19a9588823f0334a0281072a7a108a080c60b0c32008a064c523280d031635786ad083a109405ec0fd016501d6338947c80e31864a51406d8cca0b2202dc28d22a5010e08c9530801f010c1d9400b8d5e0692004c1bf22e9001e13e82a2800333ec13781051a0200041358d0504d2587467e4001800e09bc07487d118ea00040078d0900da002c67d82b5085e10c40388d111a2a33f4259805b0011002e0ec8d010fa231d410b8cfd00160002036c26f04f20004155806d19fa08cc2178d11001e3424062800719ee09bc07487d118ea340410b871d09664502038c00f1a121f4463a842f0862344468a85a5017901b613780d1001e3424689800b03b6001c3e88c75041e169468a843123fa34346879141074211ac4d9400f84de10b4819400b83b609bc06887d118ea083c00585051a01002e13780d100da04243fb8d0d1a2a10b42d28d088003000467e961d00150006007826f019a1f4463a800100e233ec15a80750d9e0b7c68380c90e3e3e143b58101010e022467f959f1a1504063e88c7504de001c67b8cfb056a450407491eb1a2212cc684838720820842064c00f04de001c3e88c7500e233ec15a80750d9e0b7c683805301921e2c0828d0100164504074820103fe163409f822d1a263424b0181470756377468a40c98fa231d416f8d0704de0334065800103ae001401982110616342203ac00b0fa231d40038cf700e2003c13780e900ae3e54b0087b7027e06a47bc95fe80e30764680800f0016001c67b826f0fa231d4b008071035206c467c8d1119f60ad403a86cf0db23e543c980c91a12452c68a927105563de437540c984de001c67b8cfb056a06c468881a919f2003c06680cb0fa231d400084bf019204043778d068203014c1858033098a3bca064c26f000e33dc67d82b5036234443e88c75073a06f203ac26f000e33dc67d82b50362344407487d118ea01d4770839d037a3422038c1d91a02001c67b87d1000631d2007c26f01a603440658100801709bc0a280710fa231d40058217023e076c67e400b84de03a43e88c7500ae001c67b8d05035e002c3b287190dea032467e82ad03c2003c8f140c980e209bc0689258801701c4682800719ee09bc06880cd0002021c044800b19fe342c0ee953d1a0e047c06486cf1f2a)))) (q (q (ReplayFast.packedGroup 6 0x1ef418f8580828301940318140822b13748bf92a0804317fc2ae951280070084001883d11021ba4032806109de11dc662865d1c0a473409b853d105a3a24413400380421a744288c8d09ba1ba401080db019a0194031806100be207c0e9882d1b1e378c6e08ca50cf23a94156910b0ffa10e40d8875700060c02010c6e901ba036c031806100be22ac91295e91b82482c26c82690042045435088d6822b018c03082c72a060b9c2ca89528043489402f8061022a09a401088ab002e37f409d81252bd2136437486cd00c6018417382c708360ba469d88da822b14f408a806500c601847309114822b017c91280612bd2329429184d904d237f409290f10ab203cc6c781b1241610e40318dc101ba036c17b8ddf04ea0ab40e288210d2a3ecc3f98797022909a69128dfd024a018402f95e909b2482c0318dc1115622041bc869d0dd2037406d895d0a46363c65288cf0a7a10e40d88d6b04d2473447282f7055a377a134c82500c601842378e61091e23943cf82ad0eae0c04a858269042e0b12467c06100be57a46f58eff096a1ebc9048ead24e62392455c0db019a074c440806100be13bcaf448818d3a1ba4031806100be005496e92251156474493e940905c637046c795e71102234c156928e91575024030805f09ee57a22cac595131d220600a806300c20b1ca8682e711021a9c17088ab2a0607bc490933f1235220600a806500c60bf43a887f5253e3cdc33b89208d430bdc1748dde8d3b48c435080dd01b60bdc374806500c6005446982e90d7e243434e86811caa2482374c881119e240c031806525b616b4314890711f619d4374805f0f1235f431f81ef078a23fc26c943e919f01843748063127e0b9c16388cf11f63e1c440493f927e233c3748c8daa1a01840318e61239924fe15580dd01b60bdc3748063127e2202486c06300c2369247dc90d0d7e1ba4a90869c91eb1c643348d3691e30b9c03180611063541416946e9a5b6019403093570dd214f429f88fb08fe4d9a374d2db26ae2434478911309b2489436682e7106212d403180610dd120c641882a71aad23c696d846511e214942298675273223d426e8f371e361fcc29e865d1ad60ed4646922f120623fc2da8ef4a73319d496d93991e3614f4277865ca73313ac4185367a22a0b4a889c05f22254d966d7935d84860b72908c0512881447e88f921118b6171460b52118b7e16e4609511f95e22c542db8b1880d3447c67880691d15447e908911f19d14d462308469190d4c762dc8e9ea63714dc2554fdd8c8a191c98f80d101ca11b47ee531587de1fb2944c08d25114b9e29f8c509c47111c71152d7a36a5002691c0830112348a284c5090892531a1b1c43b06c54b46337867118894b2e75184a8a5733084ac852918cd636be24384850065346e68d95692522011477180d122d6032c0ed805f0552045c6d74d1b808a3b8c081805f202655a406580d122d6346c0ed92b9024236ba8afc3192191346eab480451dc603448b580cb03b6017c68d8dafa8d200ca68dc0451dc603448b580cb00be55a496582a7295a3466334915e92ef34644bb8daf1a354b2e0228ee301a245ac06581db00be4b2c1e8811b055136be1fa8daea597011477181032026192295cc3d10c914a9e17482e31fcd001e1308006a54b01140658ee2a5230af4ab4528783fe112c86b528387560d62937c60d0aee08ec2f75025847a40927e2c66d1f8949ae225951aa4c705d4930c4870245497e7749478a153023c92f4fa781e208747d390a8a4bb0e1c85552559e3a50dc69b4eaf9d4a3abc9665243a486290c2da8a3ea48716e42e18aaca2e745cc77452278a5a14a453d4e6f9cde54e4719522188624a9a86ac56f0971416e1c0905a8ecb021c1338764a0b7416c01d95a2a00f4354803952ca2cf185c8b381e9235d34c69e485271a61349e2118d2708394866058861925c948169028c310c062dba902c6010bfe2d5a900d46516de17f462e4e3d8b6e157471e4f3f8a7e3cfa8fec67b0a7e1aea158c2b105f947b63379402a3cf13a49db51e389ba46328ebc0330aee473a8eac6770b7a1a42365c5c10d9644c28e3ca810b7a28d28b2c0ef22c946f622583e0a3770bf47e4cfc91f79459e8b3858aa34f19a48c7c14d024545d68ba85c30b8e2efa8bad3ab15bd45cea5b8e04a2cf07c4876511380ca0f1496d4f4b85d23d2a7cbc68b1f2e444a8b2c3ef08561b1a8b0c5271fcd457e0918f20a2bb38dc3d8845709b615628adcead22ad454e6ac914baa1e36628a2c5232b6d45065eb861d17b1211e4239272a26755cc254427184ea09c470d4ef58bfe3bd270cc67b1c3144c62919366a23f0e14aeb511781e2560a87dc1bb03a543ae21895328e5f00b439750bf8a4e42fa871c21722b9435621992429feb0ebc7fa50d187da0f3a862c6191e650dce34383729e93096c7a450b3836e3ec2856c53528dd428607595789d2f00dc74b509b8d0e555a84bc4ef2221425629790e2a10f0eecaec474783121d1a837c6072b0d41b607e90aca0d7017ca7d4eb58a363ad264ec37b1939419622494e6a0c317e49485059a442525a821c45129493dbe2fc8f6ea083148c98d503f8bfe4c72819c6a925b140b6170939ca03f17fc8dd472f80361cba808c5ff274d403e294918e9e7f148c79f500d82aa5312805c51d2855) (q (ReplayFast.packedGroup 6 0x18cc8fb8447214d3bb696082ce9d533ddc7544eeb8a4e3f12766c51907f93aa629b80da981f16f46074ea385ce480a730c7bb0f8e505a72ac55f1785382e23b8cc49c0b233c2524e03a5c6304a6fec52714b5376e293852514f131fe254847d08f631f60f683ed83ce00ca101c20318fe0fb41fa8c7c827f14dc05881a302d642340f681e7027d37360df93f89b971c540bb4dc9a4920a543e287252639000e00192ca9b5f000c8544da580064a226d1c00326a1366600192909b2b000c6d74d19800634626c5c0032571361e00191d69afb000c7a64d6b8006459a6b4c0031f29359e0018f989987000c66142f180060bc26abc0032ab11cf6001873c8d8b000c362411b8006046a667c0031e41331600194769253000c494477d80061df2375c0030dd5327e0018fa2991b000c8694c87800654f202dc00300b504fe001813e98f7000cad74c79800643b263ac003190d2fce00192b29313000caa2497b800653ca4aec00320bd254e0018f7e91d3000c474494f8006533a49fc00328a124f600194ba924b000ca644921800652a248dc003129d244e001938c9223000c8d7490d80064712483c0032009240e001915091ff000c87048fb80064552478c0032001239600190b091b7000c77548d780063bb2469c0031d99039e00180e68067000c01948cf80063a8a463c0031d5122ae3e4867e913b0b8c18145d785c6175a44bc6e921ad224eae88a6905ca2cba445c32914f112b630084ac910f17fc2fc8bf8910b000c0588967249a428c7d081a2910311bc2874879a26a196c8ca486d8162428c0d183c927ad217e30085f91691214633c8fc4908b170c2da8aec900f137440348439dea231a41ec0030ad20f6c83a8243107a36bc1a591b4907b000c1ed856920ea090c051883906960cdcad741e18692078241cc0032abe05cc69b83db0a62181c78e846926a21bac12085f08147000caaf81751a6e0f6c30382d5198617c4775846901460f3205cc24305ad012605c91ab009212a2416c4512051207e299800302de207c87a813326c920a629883db037a0b5428948278b7a2492412cc0512f6304a410c0031b5e5504019481f82de563c3c88f752845078600183532abe05d40f047b38cd61ba6001902e8d430d24251469d83da0b1232ec32917751756052902488b3182c799441b9ea61562162c003224243d411c8dae839706d40c481ca85470cd47b24275800604cca41421184122fca101cc7518f50716182832c814314f40504141824a478a06fcefd1b99037622c8f9081b70ff401140cda1e614f487e40658cea018e2968fc480c31c440c3405f8b72361a012c61d20c1005e29790dc802b1d5ca0740059b46359a001c0dd019a000c15180628007037c031800501b635b42ea8d69004a000c0f78017002a21b42e188790252257200ac01700c6036c6b681ef00c2037c02f85d504ea533400a806509de246a032c0df00c6001406d8d6d0baa35a4012806100be09d4a6685c309de4b72012c06100be452a00bd22d00c6001406d8d6d0baa000c6b493570281000e06e806301b6175406682150006005c168944a802f1ba406e806301b635b4148861301be0334032806100be009400b827512ce07bca668fcb042a002c359908b0a320d5c27b82d707820b9c2298c790601050606f801510be04a44894063800a036c066806300be074c2f341158bf24f8a06fc0032812037c169885100c6018434582cf05ce045429e8dcb09b21b3208ac0032812037c169806300c21a2c16782e710a219746b584d929b2333c36640df922214f4a84400590521a7420d82c52966050406f84d901b603340e9800508a613bc08a8125038a15643d990f10fea3e144a941c58a46222a08ac05f040604542ac852312a6164c0e241158f661fd408a86948407019402f883919510716a878d58800b036c06681d30d3a0504032805f000a32a465981158b26225a002c41b02a6036c06681d30006005440f81150026001410882a71aa5045634e80db019a074c350841b02a6207c00182a71aa610b40e280df296613bc1628141002a080c08a8952903f000c03282a71aa11a86a59806500be0c7c1e0469d8836036c066806300be074c64f81531a8e175615380028b2b13e41f0441b80c6018420d80db019a074c6c5441b8282225c06d80cd00ca018420d81d31b25106e06d80cd0b26074c0308d98858b2274a5984f301bd09a63009038838b164c6ac4141802a22140a080df09e622720a0c0030d1a23c403180650b5a186c06f84d9131d037e13482c504d2005406d80cd00ca018c030805f03a6037c96e9409124213ac2d68dc91c2a36546578e030c3634e44c784390389037e13480df00ca018c02f8025078a114c232841b028216b41f1863f1052036c06681d304d200542ca84eb09be17522cac06500be37246578e031c16376c21990aa883721144c4893d09d633dc292929a858b00548189357124109a69998269113909d6030805f1a8a324c0aa8c8284d309a433b806500be09d43f98f3729660f0c26e84eb10860d0441e4275802a1e5c13a888500ca017c1e1427584d220a4a5988930682222c18f84e501b60334030805f03a6532c9504269a5f21fec3da882904d209d2156c137263509d6032805f29660efc2298465110e13ac292855884d316d42ae92f90fe6) (ReplayFast.packedGroup 6 0x13ac79b87fd0eae1fec3da87f30e161fd4336852705c63d842ac92cf05fa10bc07a81b304d61cec37186e50c06026c816870329ee061c088816499f3430467c4df5a1b234ea6b4c88705ad2116198892082bb17fca8f4007800e2c0c1558d69108a303c67b87fb0ffa1bfc3da8757113237d42de817f189a049c5528d3b23420b9c0928301043a057a093ccf70ffa1d5c3fd87b50dfe0b8c7b0889d1e5a150c2a0821d05260a5c0938fb302b937d60038d69160621146078cf70ff61ed444c8ff9112a2c2467c80cd147933e667b87fb0dfe33e43fe87570f6a19d429382e31ec246542ac92cf05fa150c2a080f505d61b8c301873a9ad3001c5818ff90d1a16d42e189bd15c233dc3fd87b511322c2c6b480cd248535a667b87fd0eae1fec3da87f30cea149c1718f611ea646542ac92cf05fa15042ff8d5f85d654ba581cb030b6a170c27589bc960713ac4224805900a16d42e184dd1605303e5f285bd15bd244e018801f03e921164dd85bd144520162da85c31e362c2a2d4c47709ad16762cd85bd0b6a42c22b8cff9108a3fe46078aea80ef181c3148644800f01dc00387ff027204c466786890ae1001e03b8689000e15c623b866a800f01dc00386690ae2129e27784a68ae301dc00386690ffe0d0c489837109de53aa1dec4790cd50dbe3348d6904dd0b0e231846b01cd01de00386890ffe01dc231862f06de452c88986490b5219a42b882c3056e0aa48ff81191af90b0ea68825705ad01de003837105861a2403b85a929b24794402854880ef0ef403b82c30d121ffc33485710b3a19246af82b7038e0aa447887151af9357e1de80770b3a1924161856f0ffe4f6416b88f11cf50ef6003807704160b0c3ff846b27b2039a03bc2c30d12001c3ff83710b5a4a7c318904322a215cc073846b077a0b3403b8ccf02ea0a9c93040778ffe006c03b8c8d07810ef61b887ff029a12dc1de8cce910f0bcc912480b82e61a8617a82d88587001c34487ff0d42118ca08862f229619242b985712412534416182bd0d891a861b892af0ffe51a4405820900661a84314927d056e37d2350c3710d12357c35082bd2411202e1b892af0ffe16b494f86310cd2333ca5080e708d601dc02983c08d43082c1b886890ffe357c334856f2412528416180e708d61924478935e8c6704e487e40fba3ee221c608406d883a202c2114007800e186c31984770d421a2469c898f0a7a0b9c905806d0b4a490426b406d88ee1a243ff82cf029a47343be81ed1e460b5a003c6a100da14f4a8c863306e63f7403684b30b5a082c6af856f08ee1ffc6fa877d0262469c0e08ef11c2e12a41a986111b46192421180fb000d385e35886af213e19126fac1ed276901b631984770d1201b46fa82bd241247326fad1750c663f7435090f90ffa1d5c3fd87b50b5a12eca8282e705fa0c04354829121ca1922036c63306e601b410484770d121ffc6fa8e17255e135c01982c31c46073c9e34e238a6e04d402984a89c2f167c25c4df58b4e1332036c4770d1216b48ef91e3059a57840a6806c8c671a84319853d2a2e1a843198e2304121a2470b83730d1a1ffc27b8df5057a384c742c2750551388e344917e9c2f19a425f85a89beb471474246338d421ffc3198df5041216942ce8d8b0d1a13dc26782bd1d6e384e0e78de89beb186c346898f05ce54148b391388c671a8434487ff06e637d4303856f0c6641bc6df85a9042219ac6c594ad1c46082c70982750a7202b48ed8791023e36926fac6a10d1a37d47748e138d1a13dc0e78de91c2e384c15b8fa29dd308241b987ff04ea13dc15482bd1dd24a146c54df58d421a34a3c866909ee475c92f9285039e385c70986b51bd20ae46fa528583da008a93eceb72bed490625883d0a46b35f415452318e2a57da916c2750349489617a80e6a41319a42cf84d6a3c71a242d684bb059945fe8bf85ac8d431ffc26c91af241211dc90591e3208614bc1f994d90d4204c4667520b88ee1a2484884cca41346bc26c8fdd86e61ffc7ee92090262333c1088032a41311dc92084a6a3af1a243ff95df099a053466791d70b553f7623b813903da1a8491a86b10d5e3f728fbc8870bf62fd28f1c5a50b3a3a140a794d91f69477e8ef85aca3af1a248e2c59f0cd501b61ba84770ffe51e4667806d01ce1a8435886af23560a8429a8fdc8d43562c252406d81a201b432491ab0d4241328d7c68d235e4a142e19546a35f171c2e084e116013c6e33a851b0a7e3c6a8d5c6b10d5e191a8bfc53d098e548a8b3c66909864a7a89cd091227145566be84a8a2a3151c821514b8c5e0dbc2d651138c0e18ca6e3c6031b8d43f6098803280db1a2413f828100d943c6104929ea1db04bc01950e1825e000a86ec5250a463072796c4eb0cea33dc96787fb043a3cb286bcccf1b31434e6ca877ca16313ac4dd4a7d85c6296c96692730c3614f453e90b908f205d444b8cc515064f8c54050ab85c638da854c4811989423629f925b16854186154905f823204ea81cc3d9018933ee1738cfaa05f148c2938a7aa00b2a041728b46a0030f7c0ff4fa38d6a37d2442c53911093e861708ee09f3307b47ba816b112d3e560b78d3b0d3a071c68f4f8583da00ca7bfd4f116853d4e172936e9e9b0f7c2f64f33816214e40d04e8d8a7e3a32790d56d28f121b629c886c8c67))) (q (ReplayFast.packedGroup 6 0x1fcc3f886a71f023ab452985bd27c646bc5204a53a272294c1708a72a2730b8c1728b38a067410c4a9800708ca44e48e38abf181e3ba48a14abf800e16d42e18ad1157e4dac5704ba189ba2e8267cc17527612b068c88cf90b7a45cc8198afb0c062b028b9ca370bf6290289cd1731ee7012c89c459ba086166a67cccf91ee640cc61951f78a6e478e343837109de11dc6869458972b14942918b9482cf07ac469827502cd477e3248f710b59410e011904299cb149c672454b8d52152a8e3c6a9228a3a942918a7ca32b2a2c2e191558a4a149c51b5043800e410c4a985b1068a183c0f591df0d1a3c4408c943ca2873a945d891909d4b3a943fe87571d5e4c949d64bb197622c9c2fc8b2a976317f43008bb0a087001c34682d324621ffc1548715205f04e4705500589ba46426fec0071bfa170c5d39257256a13ec8014dfda956495a672c52514b92d7e1618648962f2d7c5ad85fd1885168e34385a29597001c2938a6294fb001c5658b9e92a7254c3468dfd162e33944a992dd0cda471c53e91f7200a16f455a8d150fe63b2c821500592a62c5c53e8ce523ee471c96e866d168e34543f98ecb13fd3396003895325ba2c5c6729155200a19dc2de902f156a471c8a1941305ca4902802d02f171e478c8028c010cf213748ca531b902a1f1c9f14b1792a64b7458b868d1bf94b760f78570a38b2a942968c2ca2ab14d43088347223604c48aa4f738c0617ec5b84b178b76171c4a98b17157e0b9451f4b179ee619e44a98b169ee716ec2e389531ee545d60b5895d03460b740cf80a523f224328a1c95315de16f460a50338cda3cdc8e287f2962f16ec2e38b17157e4cec51f4f73800e2b426fec30f0ae133964a9857094fb001c56385bd171d254e3ff8f731bfa07bc0f68a7d0a6e04dc09f8c7f2ae6254a53ecdfd1ee633940f781ed228645d481980070ffe3a9496e87f30fe21a9c7c08ead14f9450e0f79142a5bb40cc96c9174894b14dc09b933d094a11f44694dfd9ee64ae46fe5291a5222cfc2fd8b48a52317f43018bf8a5130ba47f35033800e40ca6fecdfd19ca450e3468e030b8613ac4d95033971a170c9444dfd99ca001c011885f112637f433c8f37232a1fcc8198b2f0cda569c534485f90be2d142fe8c109bfb008c4498b8d1bfa217c8c84ce5a28607bc672515184c24542672d1430b82171c7b987ff03da079c467929122ea0ba427386cd0a7a14fc6628b090a5e4bfa644d5c31912336c1c88ce4a5b703f49885143a2863dcc95cc5672b9d450e0038f7322864ace3468df6a287139c00385c12566450c96d85c1000e4acc8a1867925b24ae2959cb2714c60b94959514394a22a9c53893972066450a96dcee925970b9459b52b997ce4d248d252b3964e2ec499c8a62a53f19d435c51af85ca0b8c5594f739ee616c434380530ace1ffc0f58fd517e53dce8d78007253e3dcc5c68ea5177e1fc41748ead0d9a14f496c82e314fe43cca788c069ee74a7c94885c71ee6001c34687ff22ea0b4c75782a90c36079c1b992d904ea0b8c51e529f800e1a342e08f7321f21fcc3ff85c3158e2b9c577917505a617e475790ab0552186c51a81e706e609d294dd4f115d14a460038acf0b8e2e327b9d2910d0e46bc17380070ffe263c30d929b05521c547b9804f199e16aa94dc68d000e0b4a948c68d000e0b5c894804f28794a3631783750b594a260038ac70b822b3a24ac58709290cde19b95bca50b012c02781a4a2e7183c688833d0ad645ca7d9c4831f6549fe1a395bca4c3233c251525f9b2a143a920c5fd2329425e84b813121f9489600d834d22a9482e31984a8a3ef2b942de8bf6a3c730542fe8b46a2ab4ee43ff858b0cd219948aa51c58fb656e42fe83a4a22704bcac44e238ad252b2093cbc70c062cca003c0070c1e049c71195150ada1ffc9dc8633212d388e00387ff1c463f762b489249e5b091413d927e9c47001c0f78023000e183c09381f303d6477c241814d0ffe3cb43458fdd054e048c0f7911324c647140b882e705e60b0c2cd8e2321f2263c36687fd0c361d5c324829123c614fc1808b3505ca29ba8f1d0f90ffa1d5c8c882fb285239446478b34a3bf1ffc4888c790b15476e31591f29c47388c29185250b7a2bca2cdc59b0b7a475e26e84eb136d4716167917905ad405e80b8648a34f0a84324517f8d1218c410585aaa22734442b6856b0cd20cf48da846525861ffc30788d303e607bc8b9807922720f1c94695dd04ea3c2c889816d024545ce20f87f729a24e4289cc0b31f3a521a889cd110ad61994334814d097641ac9464fb38d16524253cca490c0629e267cca530c062a3224ac4950cd5049e7d98f2d0d1a001c1878675208613ac79b87fb0f6a45cc89c86751e6e1ff43ab87f30e16001c15581ef222633e48608126a2e7171c2dd940b15f13cee4a58f3aa2cf4c441315151a0da192289cd49d15ad444e5348a491f9a28d2821d0430b7a171c4ff5043936616ec4de4fb3a0863cb400387ff1f66053487ec8d30ad624927d9c7ff1f662492872c7f7213f4d1420f50438d1a001c30787ff09ee4ee41a3911b0b163fe62b686329fbb0b347b682ca9f6715ac8b94fa388d211840734f2d800e159c3ff89249dd30b841718a509d6f2694504809b139d39ee30d82912355388e2918525183d385e79294ac8223) (q (ReplayFast.packedGroup 6 0x184c0a081a70cf21a3c34682d30e2e17fc5e780b11bee2f64873890b08e23e545f04717834e474438b8bd884fb069c33c868f0fe61a9c35491d117b23bd48e1911d179e09f45e14141834e263c0a089d7135e1a543fe8757105e3f344e1482f834e263c0a089d7105e266417188a703de2782453c9990bf24d42417c98f028220bc34681a7114e4dcc4f090e1172a48a42fd8b9f13b5229e4c78141034e1a9c0f7935b13c105060d393ad0d2a1ff43ab898f02824eac96a8fcd034e263c0a093ab275a1a341698bb125aa1a543fd86ff0fe64c343368a452b722c849cb88a70a6a0d1c0f981eb000618cc092856b02be54540358b1ea5ab069c9868ab10bfa4b525d8c1a70d2a1ff43ab8bb1274a4ebc14a93a7113a298a9d7d30d202e48a29d6c1a7131e05049d58a5923be2c742fe9350a757050401153a78bfa4d6a9d2d35b159d4b569a88a3082831a3416981a7232607bc0a04b95972a2e7e187846525a905060d393a5131e1a3416991d102821a9c2fc8b9f24060b9c69d947a82831a543fd87b50fe61e5c9ad8b9f1dfe14f434e82a902822e9a9d2c98f034e4dcc0f78b7ea73b07ac4ee53998ffa1d5c9874e1983fa38624c7c68d05a6263c0d39192a72f0aa478881f320bd263e4c7938d83de008a870c537061e35ac1a081e903e243828eec2e323b9263e0d3898f26d71a349b2c2d32327073c6f6498f8046464c0d393652566263a9b3d24d129e01c24c7c1ed0d1a0b4c3ff81e71d0a0aa409681250cf21a3c3f9879709023314a2f9367231a263c6265367931e31029b2d1930d1a0b4c0d386790d1e1fcc3cb91d117aa0aa4092918d28be2f728c9c1a70cf2464a9afc7f30f7a492a9a8c52724514d267ca889918794cee2fd8b30a67357641c08cd8a64b180c294832310f1293617182e114994c7641189dea61b0b8c1708a44a5bb17f4ad352098a362a2283dc0eb20f505c601381709f331ffc7cc413f826e04fa68ec66524110b1668e82c4903f347440f469d9a3a1a7288fc4dd108515c62b8911e9f1317047c44fc781d63f1a252d197094908462b98210a24714cc89152d1820e43ea397c02f0e5d0cde2b583369a47021469152cb8cda4b42856c47b2159439e29190e6823f19bc36140a7814e047a92bc527261934063418d008e37146c38d43b38a5a0eca38bc5230e2d48861369220a0f700fc83d493f8cd224fa178c08f05e1176628f85d898f70b6c63d524185b654ea820c5f9208140fe294903ea05b149c81652259cbe398c1bd8e68a3c7266c17289c4a3bf29641728b1ca38f2ccc1728a6ca32b465453582e51661465617082e3149529d68ca8b3b05ca29d28cac2e105c6295283bc68706e211dc27790769b63054c6d85143a2f611fc66250338a4e2a62785c2a7274a16122d0cf0b0b42135a80bc52714893e960d38ee09dcb0dc434384771a1a443a436c31f10d9384e3549510957f14dc55f4b038a4e269254bc5230a4a2bca4eec5a3286650d24c7c61d1d5d25e6130897892a713bc772480589ba13ac4ee456d8a46149c54b447d934a14b4504420d93c20ba44f741a7800e1a341068df7041a254c0d380070ada07bc277868d05a62c0c709436b89de443a0d3c9530ada08340d3836b0c5e1ffc46380070ada254c1068613034e193c35791e286d7001c34687ff03ce477c1b58ac086df06fc7d241a7841a15b44a987ff100a14dc1b7813718fe09bc1d4866708fa069c2d748058ada254c231846b08ca184c00387ff118e459c11a8ba9058512ae1a1804f0955125e0f39032841b125c2b6820d100a07bc2ce800715961ffc33a8f951e6e1fc4756898f0c36192478dc29f04ae29f616b8cc705ed263e7578a7c900b254c2b681ef08c611ac229820d092e1ffc6fe82e70b3a001c3ff8f95100a263c78d86f6841b254c0039017041940ce1698e84841b15b424b8953000e1ffc0f6903301a249b40f3820d21362572830c68d05a540ce00387ff03da079c6fe90330bb6347c1b5816b006540ce0038ba89bfb0b6416b81692a6a039a5d4c371228529f6003958d175216d45d34497892e15b406780d1000e0bdc34681ed05b20b4c83044978ada07bc0038953092e405c2ce856d12a6125c003901701c6039417b8a7d042a0b5a53ec4630c2619d479b87f11d5a1fcc3d18acb0c9e1924357861b08963abc53e90a51bf9405e231862f22963dc43244c6382e64f6428948c791e2095c663417185ae0b6411a817101cd08360f3820c892f15b40f7856d000e1a344638675160640cc16984970552114c0f6813b02320b748ff9016918f15b44a980070d1a1a1c1b882d30552318c0f688c70276046408b84d722e74f6468f414b8906052c0b88122a2871a1c9ec8cc70472231c26b81c32227427416c511189a20eac26b47f78c1e119419e8d11206a3e742b587f6a087148c5ea5033ab66170c6484ff98c1e1ffc774c5372a2a0d049128669222631e2607c911245d2afe09b94588adb008c2b6459b9dd24b2c538456d8b36410c4a9856d09b22afc5814acb981e16d42e18ae0957f1ffc307951527723fe4888456d8b36001c4a9868d0ffe2afc3079515277215b4560c63328792afe821867512a62afc6078ee9159611948ca8ac095973ba40038ea51596450a2cdc59b206544e68d78a3305c228ba819d0430cea40cc9898f371582) (ReplayFast.packedGroup 6 0xcecaa552478a4e26aa922c0e1048a331a8b9cc1917f60f2c6064cf18a7a186c47a481f82de45cc40f41c3a13a347c0e182d892ef432c53e420399e2080c0a98976a46f0cc43195231893e48c2919c359207a17b253dcbef05c62aba445ca7b111629fa918cb031729420626c9080a3c704e493050e1994a43846f04ebd85c23af28efc16f0a6612141ef8514a38f0394970513589024d1a18ec6670cca0c72245c7e10f0644d43e0848aa29f0b8c52b49d785d2527a256c4ad17ea180c5a2493ba29e471c62248c193ae30fc2908a9a916b24ec46088b4a38f0c8c1938c30a29f0c941938c22949b29348e350378c0257c2203c5110a2e1ac42039345206d453617282e114ed447633495bf119d439eadf86eb176143861c08de2a0c719bc974484d909a478a81cd2e3144d17d619a903920c5111e22784470be942a6919852b0a3a268a819d5bf1b153ede1ec90749e3f28ac26f8c489e330c542694ee589620b3274cc1e71d091fae81e87ea9d030a34a3c4e7f91a64ee4358933c9cd3332c2674e658a7e27ea6d8c02305b206441fe4d859b0a36c467a4e5b88ee4912720cd73004537ce8418ddd0c8936b63378dc69af70b9404d94b893c7278c58d4ba3a46e383a1d0c64f0c8e11a4230828d1f6e491c073438f871e2e8c1d083950736337a512cdf31af649945124da18ade322a2d7c4b90b5d367e0f981eb0ace322a6bfc20317f535ce303864e99a715bc6694c8b991635c685480328257043c0954cf19afe35cc6b84ccd956a33343018ae4873b15bcae7438f97460e741cb838f19e10e76671839d1d01362601783549ac713a427389c097472e8c6b18391072633d26b1ccef07323a62679c5370a720d3a66cc30f069d334e3148f21260133365728ab515e228d429682e51dc132c629a842482af38bc0ab8d9a991332242c885931cc93226714858f1c6932068948bb18bde17c404886e897473a0c73f839f19c12e560288354800b2e5410b8004972b358c0a98d9e9707096c16e4b2ba72e48c2203c40725f52c0e017801f02752b4e3ff8d9894cb095ca184069991201a2512cd7b1b11269e4d38a25073e0e446664a2599b20e4c72f49c9996227246d68cd293e718cc15449e395fa0f2c58749db8a5604a419393072395275e295851d15452726720837b199927160458091083d270e3378c8093530aa402781d4934f39a466983991cb515f633887e10f820c9c2be865f226926862998cf293374d043484999ab960d1c29a8615267a4b94025800303d202cc06980fd07d23c7a4c7ca3b0a3a28e2417c4eb105d24d6273940b1e323a9a485d30d23bd238e2919032823f1a443fa811e864305d416e40dd86420372436d18d00aa049443648a782c2347a32ec3250cb9201629795c88d272f1c02a8bc88d1f503c584447da31624d213ec347002d050616e8cc70e91019619b88d280c70504031806509d6278a032c06302821a4c03284dd142d019603186930d1a37dc4f989a90cf2069c9cc869080c70504031880500c61a4c4eb814109b2069c13e842913b617ec959899905c6019213ec0630d26275c0a084d9034e2784959899905c619d42fc914d1f8a0c7c290931c80c705040d3868d0cda19e413e80630d2611f4347884d0d221fccaa785fd1f8a229c29595f8914f17f4ad389a08d1f1a4c0318141281a09f44e285fd034e3ef43f987f11f023ab49f189f113624e74a3889ee88fb09f4011406384fa050426c81a70d2611f43478063109a10a438b88518a96214238bc5fd0bf62722031c68f08fa1a4c13e86790282069c4e2899b23c617f426c842900c627a2347c47d02821364252447d8d2609f433c814109b2069c34786910fe61ef423b871708fa41747b2831f23924b8a23ec84d0cf2069c5aa847d10a1213617182e1132d1c5e26c8f4488fb1a443fa87f30cda11f48a6831f10461c5cadc8521140d1c5e4d194f7133d1a3e349871684fb07bc347869304fa05040d3868d2bf251fc2fc882f05c6149c428482f89ba27aa38bc9ef0abe17e433c81a71d811a3e0f7869304fa19e40a084d9034e1c5c23b868f105e0b8c42688510bf24b8a426c51927462c0a417c4e713391a3e33c905d0d1e20bc82e868f0cf21a443f88ead0fe63e044d2914d063e3b949f189a6905f0b8c775471789b227bc27389e70bf219e4348914d0fe61fc418f8f811d5a3b949f189f08d2713ac0a0468f8bf217ec504427d8cf2069c34681411bee07bca3f85f9229d05060d3868d05a6050413e8ad317061a543f987fd0f2e1d5c3478b2b052a503c44e82e714ca47445d182a91a7604948c68baa8d1f069c34682d32326069c0a0827d0d2a1fcc3cb88e30d1a0b4c15491d1024a2e8c8c68f95175509f60a0868d05a6069c33c868f0ffa1d5c13e89f3137e1a4c4e98295281e0b9c684946d05ae0b6413d909d1b411a4e0d3868d05a6050413e9365109a069c33c868f0fe61e5c8e88a17055207bc0f381251d0a28948c68ef5143e2834299816f090a0f5c28a427d834e4dac01181ef04fa4b6434682d30282069c33c868f0ff61ed43f987bd0d4e1aa495987ff055204949a48f950e2e1a4c2bf8c4e8e2f1fec3da87f30f2e050432f848f269109f633c81410d1a0b4c13e82a91e22049409b816f17b21a4c5f0427d828209f40f78be684fb050434682d304fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d434887f11d5a349c067888119e2088482e86750d221fec3da87f30f2e4514453887314a6047a453c22100c61a3482e91450c022cccaf2848d08de23bc2a548818cea1a443f9870b0f7a242c5628b81148a229c85f485180c60884298933d0146018c11083db20de19d434887f30f7a22045238851227249245294a479102018c11086750d221fc47568cf11102018c11083db0af641bc33a86910ff61ed43fc87cb165e291c59c8ab328ee3b7c29384e70c3611fc6c0936324a921461ed906f0d221fcc3de860110a218045919249178246945394b23a30228ca440c06304420f6c2bd906f0cea1a443f987970f7a14c44858ac517022ca458f901728ee2c8c7df91310a7a22025c0c6750d221ff43ab86011f9a46045184ac597022c749248ac499e34b346789272a8f708f453e54778a6a018c8bd847920ba152c2ba81e183c220e2a39c53d11e94d0e1e49342a71f0584aaf51b38a6245ec05151818a4e3b8284cc3c9270d365e99f8b6495f3563499d91b281470f6c0ff90cf0cd2028a477c6690aea15dc92a80a3067e31ea445c51b0a4e293a2a5c7191a6e186ca5342218af6222c11085c10b6a170c0d38ae5260e2be2110c54b00c619d47de87f11d5a088414dccfb1d810886031854b2a023acc30d8d970d4e3ef43fc87230af6222c031854b2a023acc929843d048e150c8dd8ad911de23cc5bc8bcd03fa189410f829b04412a3637090988a9715ec445854b0b6a170c0d38cd315f1152e2bd888b232a2a341fd8ce50a964e3a546c57b151a222e2ff888b0b6a17042e191808c6b08f46cb863514f9222e445943f00c5222e44585ff267e018c29283fb14a64c04894938b285d222e031888b287f19d441f86910fe23ab467d488b8bfe4c4c1fd933f00c6294c983888a99f71834867823d19f550de2758558a44f0c9ca1f4a8da32a453ca1b82e92b39282e5468a0b2546307a51fcacb05c628fa8c0c06328e651eca3b488b8bfe3ef43f987bd0b0a0ca4192865d1116489c8c08b88a2d308f47ba9169198e00bc0bb549d855256a40a054999246456e8ad87baa92f0f2411385f2a63b17dc35387f10ffa3ab43ab86b9263a0beaa48c68b0ffe1eca248c3290921520e0b090bea903001c770547d8ade431aa3dc52d28f551dea3b918128f728fc9838a34a8ef2b1c9838ad0a8e72b2c9838ad6a30319b4953411f8cda047c32c9180a4bb181c070828526e520f6ad5883c9dbf16e476f52098a4a48227d9c02f1f653ede10b925c88f715d47db42a388f60a8a8bac02d22e94dd628e9374a2bb14a48ae4d3185c634c20b3c0d502cd3e563ff8f94814f14e405354718ffe231aa37c027118d2086a368820a4bb10b492e46cb89ba1b2aa27c53f169d494623b9250a68b1ba40b58f74a2d307fc94383e081431a740508d3a87f74d147e243a38bfe38f429284e71976115c192944f0a7e0fec8b483a2a8670ca42c24ab7956e50caa36c08d0122144aa32c607004540deaf990372bdd497e4a7925ea1771a2c0a684832175515e0a682889b27054c6c9533b8c365472728ce5126762cea8edc5690c1217cc8ed9526a8a308241674345868a0ccc4ae49218a6e2484019849f22e9512e12188e8a8832ae43018af29ddb3bb416c543f89c20152a1bc5ff0c022c8255bc5ff0c022adaa1ac53f1f1550ce55e860315ed50c67e2859d232150be314930120de55b426a85aca85704b40f38275191a457c8514e1f8436387aa0cc0d5011a022c0659498a82f3f5484754159236109aa08cc791b310f167b483c4a81b01e48098262a8130f44a58540794420f2c507435986b237742f8540594862bf404d8ac29cbb209472e540385c645829fcc3d501cd4d36170824f269a503a730ce6124954f6e16e8cc71b95423e779908ea7af1e44a11416d8a6605b410053cba32e04dc63f834306620fb29e3c5250a462d324bcc04b12f13f869e38ade894b129424a8fe0a78f2b6488f8ada97432e84914530ba61654da5d0cba11f894ede3de805ea76b0a5496744198c26034414f828522ce098c20c864aa46f462c411923707e522ae2dc855f2a0e22aa9d7c6690bd9008619480209333079c4f9427d84fa2662807d00f18694eb60f58c0ea757146c2928af4931f263c290852b15fd4e9e084846c981f31e46074c818e2a32029d2d1b5034d486629c9218a7473e8c324539d847a050299ccc4b0a562aba912c52714ad398e2938aa89cbf398c72f9339244924ee556852d1869209649d88249fef19bc7fb5269879649a2899c47728b244ca68bcb611846026c54d47ef8fde191263bc00118ee054c68b539989be3112823d0471faa15e29cbc5ef0be215d41f04d8da91a00ca651cd491946054c6c6537b867218ca9b9c6eb0bdd4d6e3748d8aa67b4cf4adf535180660f7c6614f4d9762023c3748f4d0065478e098813900663f548f153498e96200a959d18b25654d1e9bd851d0a52309a9a2c65920c54d0605e841ca67b19a4a764ba18cee19e45d045f58ffe04e4319860b0be9265e2938996a63b0a449e5530d8bfe1aaa983c6290ade50ba972c60329ed40e65f78aaf14f634c2701ce0309da40e2971c09b18c94b863938c24a29f17fc3008b30a29b45348a78b3ca5ab19bcad04749a76249143a452b38dd20ef28a7d14d229d49965e28b93254e2a12930c61108ca) (ReplayFast.packedGroup 6 0xff49168425034618ec2f581b510590be630881dd1e5a2c8c689912884f707742458f2d05f218b413d864885f307742458f2d08421abc034830f22524a149c28f270c9239dc72d82f8891710843578069061e44a464a9284884301a40118ea919b246d496b89131e92013c89182f90c0e17a43f742f98e0e13dc4b491b520de15c48bc8e8319ea390c40682171ca63e3c6b68e1480d31afc034860f1e62008c8458569236a07cc89a83508407326c1bf8399195101a6894804b009e0114029801f00361afc1138f2f2ada0be421080d1019e034c865905920e60ff47268ea9224614641bb815109160a44082819d02c201a42568da70aa2454c10183a51d7a2ee22a8c55113cd122e1fe810b031a20d2210c2150d7e390217cc2f9042a1afc0118f310c0e388217cc4532252013c797956d00960114029801f0d7e077404780d108d2042408390cb033a48b43038e4d2116448c0b082d50a32420c8898f05099e136421085e7156e203417c8b09159e522c58042f98916454c6518df105f2326c904455193f22764a4589fa8843179c55b94a115ba2b8456f853f0aa2108473c44cb87921402262d5a727a50c1626084c91de508663f987f10f463ab457c420781da1d92009cda915e237b40d38013000e334a009cda915e22bb400381a70ae248f400991b51b8240f42c98de2802746d42e8857b1bda37bca938dd5060a378c21d858f0432001c1038ca500260e346eb826d0c4e13142e44305a36a3754a9381dd00a615a43ff8305236a549c6f786090ad215ec6f68f210ba23a849198ed91b820de41d68de704ee164465284310c4e086c2e584c58f9e1f92009d1b51baa0c34a9381dd1bde014c30485691bda1ffc0098de3060a3dc46e085cd24663b645f983791bce131426580f3086237ac6c781b11c9517362b49478860b0c34a56803280273754a938def236a17442bd8ded06b60e3410c82ab1e1245dc6e080130436203a10ccded060a55b46e0821b043232948098dd6860b10ec6f68305194a346c6e090131bae41543f293e906f20e146f381031add0c162c7838d0b961f343ba858f087655b46e082770c4d081e6f6858f0af6001c10385c90f9a1d841b14207870a0dfc6f38ed31bc1004e2bd82771bda001c155858f00260c141038de10e3e1f4c2e68ca50b920e147698de68b9b086c1c685cc86bb1bc43b0843906ba360a649d4cd1a8a33248068c929993351464145db8bb64fac2d64cbd852a4d3264dcdfb071a329a64bc747106932568fc8efa990b14dc63f4005990a326c002815502b2325c10c8c94800b001465e82191991326e6c2815502b2326a6c4c01b1b11544e8f483e0aa230b5c13f8a7caa1f265429589b6a943528456f550d8d5e1a6aa85c9c713b248744f35509a48a05dc9d8506781a2419a82bc01b20ad540e0038eb2a8af0aa402781eb28ae2492a7ecbc517f653ee5428b4b29e70a546e354eda2f252fc16b54578cd215ac8c6c68b28ae00ca79ec8991e7a4632a42c68b290953ae16a8122a9cf012c05954db8c3a17f47fd54cf9f46108a8aec60322b9532e33d8874a9933a946c354c78a7e301aa62cfa328b952eea588b1b160e2bc42fc855f064e3fdaa5cc31f1fed52dea5794b125d62c6aa59ca1900d63012800c575200152c657182e3148540be098902ea00340049ce53438792330a0aec66f02b9409e299816f05ba4d0c81354af8a4e290aa54c523160d529e23884fe8ce74934038831f079219ca4b8c51b12e1529677a87b12815528e054810aa9432b6c1938ad6891726b4170866f136e26cc2918327091551de4da8329136d4ffe30e86a72932391c7304d7592d213dc6ba4505829e06ec28291149aeb20946ba53f9a3d20f9a9a0c4ef25fa2112908c537026a4844ac4533d87aa577297ec13506865622950c52518694a5e30e8ffa89234ffc24840218cde14a40105295a1de23a292ac14d1b0d15f626d857c817b012c05e52098cde1f843e0848b0b0615746004cb18a6a4d04658518f932a14844dc4cff8a4633fa8c0c527241122062918880a2bf47047a481bca263190421150db8906463a853c08f0116098a7b6c48100652c0e306915f214d1b1634581e705522c0c4d486c51eda0b3222ed62908b932061938325178d262607080e30c6d2116422898887b3047c640853900c61a341ec95c50c8218ecae38d81092d0f6608f8c8100c61a3403883d90122125a80bccd30ae1320608f8063202e15ec346860b1e6218ec16982a90266320280bc0630c16047c2bd8b23280232043168a7c9f7f182c9d98ea501713d7e30583d9065e5772752c60b066a0f64aee4b818aee436a591c539015a4a5a562c539015a4a52523c16b05b928fe1ec80329103146c5e9459d910219a42ce48a786524bf4950446788ce3d7a440c3db259120b630590db0bda54d49fc459d8a720f6c38c958f02de318c416454f8d1a13ac2a740b981722572110c60120c5047e08f822100c615ec2ce88a700c615bc314868d0e3222022cec5c30b6a1a34110857b159615c451f8ad108ca3a9482e859c91df0c0c9108ee6823f018c110811f114f182c867823d28f6471ca38862d204a192420485f0823f047c031868d0af622069ed885185a656a208fc063044214c41ed933d20de214423280a30442018c3058f1d0a620f6c2118093063e)) (q (ReplayFast.packedGroup 6 0x1c4348fbd0fe23ab40a388e304aa15b42d8856703d20d2c6ca90c6828f051c2b481bd047644341a58d9484ab4c4c28c9427028a001c7de87f31f021a942b0861d1cfa540a127c5392b762e7a0d1c57d01db316c0d18aad01da31242958bed05c6095461a84c518be093c2b889c3182d093e5f681a3155a03b4624852b04aa30d42628c5f0bf20b8c2af94b9049d09565f681a3155a03b4624852b0ce20b8c2ff91610d560b9c38982d902c23af49e4424f97da068c55680ed189214ac338824f05c609542628c5f0bf2458440182e71e520b640b09003218a3152262c24f0c3203b462481a3155a2fb44c6823d0146315492b8f750f56131212ac24f0c32068c5568bed131a1abc232841d28ba0f24054825518be028c86783d518aa221c29f8e89176909565f681a3155a03b4624852b0ce2093c17185f924ee1aac113925681db15f462d866f18b6093c04c8bed03462ab4171898d01da17e462f823d0146433c62a82e70a7e0bf47448755176a1ed49a586c1113103b65f681a3155a149c12780990c320fac12382e3130e1f6c35591610e9e1c4c17382eb05da0c0c16c90cf02c2317c92b93c9217e157c113803d01da251430f86c68133093c1238bed03462ab41718987186a24ec30982550afa316c2ff86ab22c21c4c17382eb05da0b64867816124ae317c85f8227013249dc37c91650d6a15522bec1ef049d0956127866f03de316a127cb7318fe30d4301825518b62fb458c829503462ab4171824f18be15a42be81a3155a2fb414a9515182e115c5158c9898ff2dcc12a8c5b1632068c5568bed049e317c2b4883d1a2231547e68c170a7e1d543da8f61145713a4515457d989238dc3a7889c84ab2fb40d18aad0cde180412a448b8a6e04dc63f41a38346122c2be82dd02c205bc62a853f157e3b6462449219a26476c8da45d5a3ca41942f8457d8afa2dcc5f6830f18b61754300866f1f862c622eac1a32542146c2ce8c548afb15f462485370ba915f660b89210a460c3c62d8bed0ae217545b982e10c0215f2490c5390a6630d479f8c548bab068c4c68311847a181c0f68b831f32331c37490e70c7a17520d1c98d18be008c75486af03de316c5c181a3182e15c418889211892472c77487bb18aa1f1c8134921847204dc6428c8d0d1637da188c1ed131a0b740b78c551dd2312409b8c8508ee079c4908311239a37da774c4712081068e0118ea90d5e2e0c9e58c4903460b740b0816f18aa14fc76cced92005068e0118ea90d5e07bc62f82392a6a26345c193cb18b63d240d1816102de05a462a8e790a7e30d48ac9466834708e4a9a898d17064f2c62482d90346068409281b91e3e39e48074b8382d62e0ca724ea98046184c62f8ea91892148c7989189186a315429f8471079613f476cc7a30f623bfc5154ebf8472090c0114ebd825228aa741c23504c539e630c891b158a4d9a725c17526a13906774830e894f0d04a8a81eb0cd215ac31984a69be305d40324061901204a40304def8a7e4ad499d8ffa9b1f01a416e44c582c2400a13ec2911ae5093e5b985fd0ba22fb41278c5b0cde09540118aac84ab2c6414a82e10989093e58c8b7317da0a542fe85d100462ab46c7874f0e161cc48558c49155a0b842fe85d1049e0954113809b05ba30d40b08f7904f9363e0118aad16322dcc5f6829511391fde3078465067a1fdca73909e9b1b51ec867828d1f3135be03493009adb11dc92a95de8e370f2438d4d4585d22b1a3f5c7eb071d33662859552995b149c2ac47d38fa633641c6838519593366700839f195133260d38eb299370f347824ba3805e00c401195089647071c47f4b038a7e21d257cc4df1e7920663e487cb1f0220649f14a798c3a17e4a4c482d834e4a02407c2d10ade1a24154926f1606013c6c646678cce51423f2ca791dc10f863078765258a1f941f383e1236a0394069844b23b6483432447ef83e207a401947e585b2141c72c860f258a024497f88d28fa72e8c65942c1822e0aa4160935705a51f3ea6c81508ecb1f4c30787cf236a1d940f583a9076a321c16c811d099d1f4e0f5860f0f9e15a48da843f23e6574c3b290b902ea321a3e7d2fb1e0e4f423e6c5690c1e17bc0ee937a8ecb10fc8da91f30a160b6238fcc170c3a306236ac6d5245e15ac2b492fb07811bbe081903a8dab46d497a45cd8d5a1b522e5c2e126fd15462e58551034d172e2a880630d1215440118137232e079c64281ed119e0c7c0f284d90cd6156c2c945c98ffe1df22c9cebf0d29163e96990088117022c04884228aa34c04245c23d00d11086029834122510d1600383fa85f31bbc344942e80d3077403481670c22119459191291a2215a4796427b98aa2eb40fe8b0e840348745d9416782ce09eca9a9129008a014c0348f2723f20be42358201078d0be6047890d1bf908061e082010c9109ee01186072a6a059c894804f009601140298069011e002c0ce816905864f741e3864504033c8c25c416780d207740478023236a0ccc100913b08d6118ca9a8345058624340b3420180d2008c8da81dd011e0d1401180690c1e023c0ee91b506660b5413d862b04021abc327897911f609d40ce4201a36a0804488427b8c8a192435789792c2606820dac47111c101a6011827b00d20be423485390c220774047830f2252244c7a48053009e) (q (ReplayFast.packedGroup 6 0x1ee6e08079031606546ae8199008e38b402083bb1c5e05549f88d9a80f3370402b81cd00f232dc6e081b71b36054c8448d5c808f37040e780471b82015c0ca8d5d00f632dc0a994b51b3501ee03c80479b82583c0828d9b008e03247138d2f1b8205440be8e2f02ae055465b8d5d00f638cc1bc83ad01de44bc71240ef9c521ffc02c80ef010606bc2a68e3112f638d46448dd11f5e0d8a0bec0c91c4e011c0828d9b1b82015c7bd8cb702a63574b0981cb05b105466e09613058d041608280471b82427416c81b702a2009c8e388fa820b011c6e09613290a37040db8e66808f015c0648e27008e32dc082839f1c6504160be81791a5e015c0648e27008e32dc70e81051c56024418687ab0da21b747e381a91c3504160be81791a5e015c0648e27008e32dc01b83ef085604120d4c1dd1d0905f60e78dc0820b03bc370809e8193015c06483790726405465b40c99a5e370406481052c260b6a082cdc101d20fd40778105048e2a32082cdc101d20fd4077810502f21b848274105a65e3702064c0c9196e3874697886907ea1b7c3bc878f0fda43ac12382491c6a386c0ee8e77050e091471585d1079d032602280c881d310c42178e3512f638c2064cee300af015c1038d2e80af15f465b81a91c5e04140648e2d01d2389c02b815719d615b202bc0e91c4e015c06580d3020a03446e089031c3a15f465b81a91c5e1a740648e2d21423f4c36786d9048e09243ac87931c363ea48658e350ba217a48688e2a81d3015c06580d3020a03446e089031c3a15f465b81a91c5e1a740648e2d01d242847e986d9048e09243c98e1b1f52432c71a85e903ae10ac71540e9819604142be8cb7035238bc0ab81591aba045c26484c11faa35f202bc0cb01a604140688dc1120638742be8cb70106015c29e869d019238b40748c7107d60fbc1fb83f907ea38ac713830d2ac255fc66c85d11b6a08bc71a843104da06b485086cf0eea1edc31381ab0cf62044125817d100106b62be8cb7035238bc065815702b2357402881ad022e1ba2117c3eb020a032471683ef1c560fd471395610ba2032c06980d11b82240c70e857d196e1a744148e1b04ce092411888690e5506b606781170f9d06a62be82071a5e032471681ad1c5210b408280d301a2032c65b8dc1120638740eb80cb01a6041406882071b82240c70e8cb71a5e1a7443483eb020a081c69780c91c5a0fbc71583f51c4e0c3466c8db52ac2142406580d301a206b47148dc112063874216805d096a12dc3358d9b0bca06a48f88e34840f03e46e041ad896604160648e2d01a6033c0688e31085e370407f88e5020a32dc6978e1d035a075e34e80c91c5a03a47f287aa835b06b471480cf01a2034c0648e2d1c6237044728d2f0a9a38bc1f583ef07ea38ac71392f521aa4a0a0d6c0cf01a2034c0648e311b822394697810503ae38ac10381ad0c91081e0eb8e2b019e034406980c91c5a37044728d2f010603fc65b8057020a387434e8207048e092470d8e771c6a150c9104207819e034406980c91c5a37044728d2f01fe32dc217869d01d21b843f641d7819238b46e081051c3a033c06880d311ca34bc07f8cb7085e1a7418481d7262a1b7c7d7952c83af032471683ef0d3a03a406882470492386c86585d10f1906b60828e1d01fe32dc041805d019238b4217869d01d2034c06783eb07ea20a48ec8e271c360c348f9826707c617440eb87290e5a1b948f581ad1b3636d408e87ce83af0924133805d045e075c6438869040e06b40d88db5023a366a434c6d30f5520a61f583f524d60c3471347aba1c63a5a34ec0c91c5a38cc1cf8cb70afb03fc6e0456d898e38a211dcfd3048e092473b8e1a828b39646da40c9820e3702050cf951a761a74173853d0695013602680a1048e008c0a2823b05560284123804d0a3209542b693cf07b2509c064456d809a0514262cfd71a2508ee11d804d028a0284123825526ed08ee11d804d028a028412382548477516c4b8823b01923ef43fe87570fe61cc444080a10d4a1aa414a892f281d08ee003945b0191051605094df152e507402686a5047632f4113912081db1a1416882a9009e11fc3d940a1809a051426280ed0ada53a4050941c8adb0514262856d0f560f642be47ab898a013428c86c18ffe02c4a7281ed0d82079c9b346c188c211a44438dfc8adb07bc07690430d8201340f793cf0d5234ec17391ba81db15b40f780ed0d83148c62240ed809a15b4a7480b103de03243ff86c1291e52a42dc80ed0d1207b40f390d68d8315b42bec0c91f2a01322b6c0070ada50740f783d9279d15b62b6857d03de43722bec56d0b862a5a2b6c1a70b3a0132262c04d289209549e3434b800e494a12ac59d004508ee6dd804c828f07a40f89410828b146435f95bb009a3cc49e3404d809a08ecad9811f028e051211dc04d26262a4c0a38145107a018a0a3cd0b262501369898519284e051433a80071f7a1fc4756804d0a7a1aec17387f30e62051c67f86a50d520b5c1138c9111764512026ca9326261464a1381450cea013447192ff26261464a13814510d232444c280652b65013654993130a3218441ed8d3711ea19a424286b320a220a431d8423083a090c0268c7a828f2a4c98988690146051cad988e30abe4c4c28c9427028a1a94416414795264c4c28c9427028a) (ReplayFast.packedGroup 6 0x48f400640dfa37e3d040299048819305ac68c40c78c360b9ca8140bf9f1e534408489072a21027e170829505d2486a04ec4df15cd026699a87fc80f7008c8b08a4280f30aa44698119276101ce03985a30ffe515a039c7ff00e6159c0ed892513b901ce91e916b01ae515a037c0d701b256ac31b405780ae011495293ac80b73c14267405780ae0ee41d685870b120cf424180451dc6083c06780d30d5e52b493683e100b6133c16084cc80b715240ba902880af346c2d180451dc6404c08191b5290d01465168c4b02522aba023c0d5038201bc019403b81a20a04ad2400d801a0aa2008cedd0bc5003e1518998801b011c02b80ef06f2003c0288e27007600440bc800d07d61024697803f00b632dc1d887e31c52366c039809f0dbe1b6c37a835d02260514718407381de003c0238379002205e400683eb0076102469780511c4e00fc02d8cb7076238a48438e2f00ae1f8c6cd80bf23f637043b381891dfa01e202dd0a101d641e2006c00f0076016c697801100a2389c077800d008e37040c4819700e63da46da8379008e32dc1e190a109aa1b3c12f84c70de20262039c641210e1b543c4809c80b701ec008c03b001e015c00884090169004602b80111a5e01cc02d409da8ee26ea039c1191b6a03bc1bc804721421b3c37881170131016e00695f48077003402d81172bea0144713805700b61f8c65b803b1c5603bc1bc804702f201ec69790a101d60fc483c405b9b3638ac02d8e2f009e01ca02dc0511c4e003c0778379008e421c1d78cb71c5210cc02d952d20b634bc3b387891dfa031c7ce40739b3638ac00780ef06f2011c03983b11c5254b43b38efd022636d404e81891b81027602380ef06f2003c1d88e292a5a1d9c77e81131b6a003482f40739b3638ac0288e2701de0de40068047196e00ec04e80730d9e1bc4089905f1b6901ce65b804700e642843c48f9d1a5d02760288e27008e05e483d8d2f00f706546e04051801e03bc1bc800d008e01441da83b7075232dc714809d1b3601ec715805b2a5a34bc3b3906d1dfa031e0c7807880f732dc7148e2f00f638cc783830d087e0d5c3b296310191027602b94b51b81003e006809d1c4e01440868e311b8206ec007811703aa3e340c481970d160c147ea8c871df240a2007c7ff1b36037c00780ef078a3702007c0ef1c5a02747138dc1001e0de402380c7017e10c4216842b08aa03a471a8e291c5638741d68e330f1232dc88b86d70e7e08ec14c8f9b1a5d003e0868e31037602747138e2d01de011c02b83ad089a32dc3ff80f301ce0994007410d9c5a037c2a68e2e813b037c7178e2d013a37047b480571b8206ec7168cb702a2073206fcdc11c5a03bc1bc800d008e015c0aa8e2700a20ee41d58cb71c52055c76d813b03aa38c40868d9b01be360a0abc7ff1c5a32dc079804702f20654697803721421b4436e809f227e0fac715830d127a19320aac1551ed232da0aac1cf02a3011c0bc819502a103be6d480ee82a341f469740ef81de003427b410583a220d2077ce2f001a1a8c4b4407b808e105c2028d2f00f638aa04ec54d1c61003e8b181cb1b6900360078e2f001a38b402b854d1b8243ec71840998226366a007c4ef001d00467be8cb6801f0034716800f07d60262007c00d1c5a127c713800f0912011c02b94f5196e00eca7f86cf0da21bc43ae81c5065a38a400884b3097638c42a181431b35003e02b837b072638a40078cb68133127c713805707ea34bc09b80b4801b011c02b800d01320274077904d199638c484a8105210e46a47324105a4a23702077c099013a38ac1bc8e27060e1224023924f209634bc01f83f1065a1d6c3af87610db254b48508e29076232da04ec00d00ae10fc236809d09de38ba04ec00d00ae10fc236809909b2208c26a84d907863da46e04099801a015c7f7809906f238cc04e8ed11e0e10fc06480e10a8e42e46d28dc0819317443ff8e2900ae039c37582651c6a322421d9368813b026471983b7196e0de400680571fde38a42508e2b008e54b43b586d9222e03ba04cc00d00ae3fbc24f80511296419c2368c9f088a10d471986a30b5a32240d3809880f70e2c02d4079822636d202dcfed214100366e0905d0a6a011c006849f080a38bc71592d10932143c71887471b6a13ec4fd84e70eee2882006d5d9196e011c71386411c661e2400640479b8201ec65b804700ae52d40ab40479b82073c02d8dc1008e38b403d8cb71c6601e41cc838d1c4e38a47fa84bb0a7218446cd81531aba127c89e84f680f3016c0bc8dc1008e38b403c8d2f00f632dc01b80eb013a03247fa83eb0a72027c36f86d30f5603be3208e1c819338d4719807b008e38b46e085ad19122bb43c496131c4a1ad49688e30813b01e4697807b196e00dc07580471c5a370431f84451c3a3bec3d583eb20f1016e03c8d2f00f632dc01b80471c5a370402b8379075e0ed43ff846508c6027431f805b1c3a1e24712826b2ab6091c12481671c3502760238e2d08ca389c7148e3306f205e403c8d2f00f632dc01b80eb1b8238d4644843b1cea1d8c3b4876b0dba1eb436c809f013a1eac1f882471c3a38ac83f80690daa389413889130c4e174497d407b808e38b48498dc100f63da46ae407b9c5e37040aa956f1b3501e66e08079032a357403d8cb702a6366c02390b31c59)))) (q (q (ReplayFast.packedGroup 6 0x2efc1708bf5095a14947e2426d977e09b4309891f053e304c0318279047a51ec7ba8cc701a20394316820f26e649bc02586690cca15d444b8e4b023a530a14fc26d05060a7c5fa86bf04da2e34174861318220b0453f95552116301c5ff83cb29e23eec95a42c1853e03ecadd826d171a0a8e17494031d12369c29794c6853f09b45c680151fae29fc143d4c71d110a0eadd86bf1b1a433ca3d862d083109b65df945b18260a0ca80826c850730446098675000e1a4413687f30fe21fec17387a31d5a1ed416c8161050e0a0c35482e314fe09c47018552850719d400386910fea1fcc33682831dc22fd428d8299802a301a143cc110d4a03ec00a8c07298e14042e9958c850756e4a7b8a7f1a76301a140c68505a23d5c797813320363b9482242718a7a43cca63426d800e0d2c5df853d0cea531c8798a7f05c6437a133c2912049099644390ce84bf1e5c3d1811284b301ac2e28cb283bf17ec8c340778ade1afc303807703be191a125c3790b7e01ac3838cc0849316e492488c31c3108fe3078e4084770d94a4b83b28463132c6ea422f88ee4d0210ac3470a6a233c905420f853e3a0a103d153057237e20f8c1370be90786a3494ec83bf535c98f407d85ca01f20ecc685126d075e35f86070c5239346ad864683ab381c6ff8381196507360988139275907165c193ca83570d049d24199868246d20cbc479220d065630e8e192a864b32082c9fb14020f2c4fb40c5a80e28b205ed31f0c8902ce33d921a80fb14b430186c280cb2fec5a58a85178a026c14a8c6729f5010650795771355005600a819500823cd412a853122f602f403280c507b60f5c0e5803311a602cca2e807d08d20412059c0b301a225da03ec6bf25960134031914d24021f6c3a78d0928ba1194234863b0c8601f40ef94790ae206640cb4065817a00540ca80411e6a0954298917b0d7e00740d5806510724914025945d298a11943218a1525960134031914d24021f6c3a78d09008a065c2f394ba8333179ca5b419796de2fa48d68bb2817b00540ca80411e6a0954298917b1016066400e81ab10724ec403280bd0792142c0cb4065803601920cbc01d2762058435f804b28ba5314232863b272a0a0c14284f712d2089c73992cb009a069c2b8914d240251e42ad910900a2065a0d5c01d002a065402082550a6245ec39e80bd07b614349d840bd803e184405e841c833306540208f3504aa03141ed81ab00823cd4298917b04aa065406283db03960f5c0198015039a2cac0ef90cb288a0b5a00ac19500820954298917b0c2211e400b88390396066400a938b10161df465883d307ae1e2c31981cd1f4653147ec864883330104298917b032a11e441c81c4802b3cd4298917b032a11e441c86bf00c63d9426c8017024a010412a920127163c440fa89771de6058406880b3032e498400a86870ae1065e62e866f20710056031920104aa45340e58197002a4e6c975401580c645349c59129296e4bac92582d7244a1f141738014832f14c45548be91766211c174853d212a4e2c1e491432642068a0cac0410a6245ec0ca8479068e0cd41a4833b03c2072c0cb8ccf0efa342489489771d020b5a0cbc53122f606541a48335008211e41a3833b03c2072c0198197212a0f4c783878b0c9206640e8c1df239d06668949510832f065419d83471e6a1afc2b8853122f60d2419a804108f207840e58033032e4f640cc863b0c863b4c7d1823f272a0b4c0318d090f12391458d41cd847e4e520ccc04104aa14c43088d270a1e47d40cc41cb805a33e20e2cdf11e2106be6448e6e835b275c39941ab8a1a3c420cac05300820654018833703e90656020819508fe14c48bd8197215e05d401981d90a6245ec3088041032a11fc0cb90af02ea450c8f082550f1606646938465035301941aa41998c2211a49968c9a832f11fc2a383db07ae3bc48b6868b1a3d065667e853125fe11fc8f0850f1e0e0654643847f003a450c3c586492a22077c8e6419599fa14c423f850f1e0e01040ee8f2c80f701ec57140af83ba02ba05ec61108ca4d8c05e8424815f09149f6927a808346cc0d581950a6245ec0cc80a918c6065c0d78c75272a018c05781a911e205d429e942709f20fb40f782d71a12450c8a482e711b6068c33d81ad009a068c05883eb0c9245446d9845308ca15c402081c5144a1364a7c41c58e3e401c74841ada04642b419a857100820a9c72f8789035906be0ca8531214906b69298af083570654298917b0332065c63180a9046a09646d793a2835342bcaca8d94832b06a41eb81970a1602440ca41a983520f6c0cb960907ae0f4c28580910a6200b400d8c7b27b20b7447f88f1046a02a423494c51a3e073ca6c868b029a436c0858587211e0a9c68d93368353065c1eb850b012244947898274832f14c4a3681970a62143c242946d033202bc97f83ec833314c46318611079a44c47418fa2832f14c497f83d718f9065616e82391f0906261b8868709ae19a4645417d81c6034c07280d91af2235a049c5310a463c741ed831f08461234049846f271e42fa0b3d4e301ea0c0a0abc56903fe07a40f895ad07be00ca0aac31f274905466ca854a828b014c1a984f52ba900467698010827753447c78906822711c4436410d8cee266c2cc40f3862a1332077c6e924b903ae10a951081d3) (q (ReplayFast.packedGroup 6 0x1fe43b887f30f021ef46b183a311320d1c4da42b5aaba2702007c00f056a270416889b1135e265404989bb0cde3d9c4da85ff05d2500a15ac2b503e2024c4dd811f000e3b842ff905d1369003e04989bb0806270408f8007001d100e27786a2801f0ad4277800e856b13bc4ca852d231e34f44da400f9f7a1fcc33a81f1012626ec4158fc526de17fc4d6800f136907c604989bb0d4e07c420389b709de100c4e084091f7a1fcc3de82b5132a0b8c4d842b5856a0ab2203c1f1080e10249ab89c08813024c4dd882b0d1a10240d380070b6a047c1ec82d3137a3a6483783df05f1101e24486a7012626ec20189c1080e51dc7de83f70fe510264d682e11361101e20189c1012626ec1ec82a3002a384c4dc4403a6ae07c620189b105c626540f88f43136e0b844d68013012626ec2db89bd1fae184caaa8279136a26e480589be8807024c4dd801313620b8c4ca81f11e8626dc19382e1135a1aa435383f7102a16143e1879d08063cbc4d78f9505d253c44dc4403812626ec193812509b6124a1fbc7bd0b0907c64d882e1135a0b8c4ca80130d4e024c4dd89c10b8202847de89b90fe61ef43cb9227136e14dc8e884771e15024e04986bf2056183c3838013080646fc2c5856b1be607c4204820283e3101c04986bf0c1e100c8df83f72056162c2b58df30e0e004c0f884d9009a26dc2468323136a3fcc101440781261afc3078403237e40ac2c5856b1be619a48da89bf137a1a0c0f889b70ce2013441587950f3a3ab49b0853d0a7e135c4dc8407023a1fbc4d88eb11359100e18f8587080510260f889b708e226e404986bf0c1e4622201c09307ee1a0c26c81f1009a26dc3b780930f3e1d5c201899528b626bc98789b088071e5c3d880930c1e0fdc35f902b002613640f88403136a441c89b8cbb0a7a14fca4d89b888073f5c04943f7a666024a0f8d55d012720ac04981f11ac6129c00941f1938243e40f887f2868f00544dc41f181262704336882b03de07ac0f989ad119e08fc4ca8d1525ba26d44df834703e2155a049c9c10126475c4da83f703de26b21fbc9c121f21fcc336882b048e34544ca830f00d2291c182409387ee27048eb90f90ff61ed43f987970e16185402689b70cda100c187899503de26b44d8855925ba226422989bf012626e2201c33d08ca0f1e02b83c687ef27048eb90f90ff21f2c33a84f725860cf44de93a51a2211948da80570782156c4df835b0c3a165a1fac56924fd080e0e781d5840607521ebc53708f2461487a816f07ae0c34a1d8f7528850f5e892825487a7355ca2b43cf88ee3bcc8f143cd85ae0b6415481dd22f205d402790d280ef18a403b4157ab56055a04fc67d013d0f160dc850481af035c92e43bb8a6e4f2a196c52d06590ede274940a876714747d643b18ae643c21d7c47d0099037622a80dc8743009c8ba439f804e0e821c5c08f28950d8e270932486bb53bca0a435789023c6219dd46d24bd0cb6301840286130b8c0c0430583e64eb2164c4eb27310a7e8408968850f138c4ed428189be1b9c19492c683d3159c30b81e929a6322a0f0c2c90596076c0f092408027027456b8013050e1afc14f82e71a8a0a04797921708210a7e143945b013a09b41828ae50bfe0a7c56b8013050e2b1c33e830915de181c1419555156a2ba41708e8c86132b1c14380131e862b9c1828ae515ae0274136903f24720b843dd8ab51d5a3e5494d4305850e1afc7988012813b2b5c0f78ab505c20a1c0098f4315ce26cc026809d0d7e183c8c48ffd15d2015418f91b500450a7e00982870ce23d0c5734013853e17dc51a8287060a2b9c00982d1054e26cc04e8129039e355434c86b3025217dc56b8d4515f23534574926d0a620c1e0758e20860b0a1c1638013839e004a163c2a71f061abc5fe429f850e1afc7778ad7146a0a1c2788ae7039e19c4009940305a23512143caf1050e2b9456b829f15de17ec1638a3505c614b47d242c7853e2bbc57882c1834e018c15187f30f7a492c187826c853f2bc41438ae5053e09b42ff933f15da09e45788ad7053e09b41438ae50bfe4cfc576856f156a0b8416083450d1214a428f866b15ce11e457442c184da35bc08f429f95e20a1c572866d03de15a43048ab5053e4e9418f823b061e28d214fc1ef050e0c3c666428793662bc42758cf70ff61ed444c801515d109c63ea8f6a84db2efc1438bff04e22e341368015053e301c1608c1326ea0a8a160c26d002a301c1438bff0d7e3cc453f89fd053304a457c426d84da2d141708299050e369c25687db0e9e3f3457542a3800e3ef214fc015298d0a661438bff0a52147414c8bf484e30ba41368b4505c20a1c6d3829f04e2531c53f8015095a458214fc26d168a4874575428784da2d145df82e1053e2e341438a7f04e23d2a143c2a3002a0a7c5c68287177d0a8e5df829f171a09b425682c114fe0b1c60982a31a010b1e1608a7f04da12b45df829f171a0ba43369402858309b42568bf5177e0a7c5c682e90cfa2d141708f43182619b4138852510210a7e5df826d168a0a7c60986bf15d60b045fa82c7050229fa163c29505c214b404d889d0e9e1c2c7a7818685830a7c3828c12853f09b45a28bbf05c2246448e8675000e3ef43f887fb0ffa3ab43da8757053e0fac00a8c072b1a531c35d82ed11dd0a7e33a826d168a) (ReplayFast.packedGroup 6 0x47342ba85770ffe18ca1d5c477239a15d42b4839d03da18341d58027255e35b42778359a8020d621d5c47703da52421d4c7b325664f9a144c28921b607042a2844308a2112485d82370036009c016868b075213c421d9056875308dc85d828921b613dc24d83a9089a372a1d4c01b046e00bc1d481ef06a50ea630c9151084508de14490db0906053401780270d1644440e0844d046e13bc1d59021075203942248451075a186415483b905aa0adc2f885ad082d0ee616b825716bd0ea600d83a9089a1a2c241904487530534013828921b61a2c241911103820ee41d480e6877308dc22684ef20420ed4345814d0512436c2419111075a18640548e5919350eb622684830d16006c82243a985e605c211bc14d09060a2486d868b2222070411b83f3217508de0a6848320320a2486d844d1c2e006c01680270d1654fc1d48431075a44448109045039e0704478860b0382528c0738887046e0b3c1319409081e17c21d6c3ad077254fa226c01b004e00b421d4289889a0534345847d09064064153828889172b8ca018a4288fb11341da8483029a04641538f97290a45ac1e8947d23fe1922234c2a708a91136017844d02622e5222ac4830b4e5212226c483029a1a2c2268f97290a343c102444d89061134a0d8fb2889b0b447f4443b8b0e362a21ad5b100450ec61d88c8a886710cc61f42218aba16e4110443389be2882218c36d2a7e3db4269442d919e0792215c47f1d55109627484df180110662dc9498882f00b400d8f2517e510262ff815d1fce1d3c35a8303264e1552203c1cf06a31f4c00942c78d923a7a0a2c0531faa0b1c7a890cd076a05140f781eb0b0e1034358864f0a7653746cc42c780a60b1c1a844038c1e184c6e543739b22329c0a98d4e8623465c24542c182d61ba430582d706de17ba0ebd45b03ad04162778844813317fc3de943280ef001c348403b813217e42e881a70582005401d81ef06e500ee3ff82c1002a093c04c85f9020a01dc33685d1139e00ec5d18c8f03d607cc10a89ca85830c4404c424f813217ec2fc85d1034e1a34011824f141220ec187823f058228147de8a07074714fc9ba424f8ba2008c04c85f9034e00541278373943614fc7de928b0fea0d1e2e99386862317ec2fc871703de28220dac9a305c627b204cc1050f7a17440d3924b0ba206d4011810500ee06d4336899701310b064d0872f27e635aa0dac1b503de282416085d1034e07bc7de87f501422c1450d42c183de041433681b5141214943ed82c1134906d633a85d1034e07bc0da89a51dd60b0617189ee836b07bc00a813f12ae286a082c6750ba2069c95f40778cda4b742fe82470ba2008c03b8099909a1f6a03bc5d1004619b4292851b133e005401dc9a325ba2732007c00f140200ec13680771406279c010809913b20c3c4ce82e905c656742de8cd313fd02660078a01007609b42b48837124901de010800f140200ec13681f30ad2516c0f781eb2a1614fc4fd868315a500ee4f3800f140220dc01d8a0300ee02644ff81d70c52203a04cc077004200ec501800f1402181c2ae85b901321a9c171857f133a1eec86795551d5a0b9c8fe89fa813300842dc855d0076280c35f800f140201dc20885190af6418c2ff89f71fae43144fd853f1e962764168949c80ef008401d8a030d7e003c50089c700ee0b8430089ff0aba16e47669062807700ec2e1802080773ef40108099138e1fc475687f30f7a19d40078a01219e33ec173857f0d4e437a007c00f0ba21afc160861b0076184c188826d0cde17e430e89ff2062191426c89e708a6483c4ce95552b8a422c4fd8105036a27e2188c1ef00770b0430d800f0d7e20dc188826d0c1e4c8c323861d13fe4c7c7c794d10d02159c01d42c193ce0d1c30982c104da157c00786bf06e60b8c4ce8f431e6255544fc89f713f611c429f85d886e70d1c00786bf0822146416089e70c2609b42fc866f0df2200c355822705ba495c0b0899d1d0e55544fd4347858209b4188c66f0042279c4e385d10046267496e88c88583003c01081ef138e279c04f945b13b1003e00785d10582280a15ac5f90abe20b20f8c5f91f49003e4ce85d11406069c00789e705c63ef433a87fd0eae0c0c4f382e30ba2069c14a89c703de09b42fc8eea83b32b6c2e1943e812719d467d883e804307641a380211382024c4dd83d905461fd43f9800f0a7207c4337882b0a361b0c9b785f9135a0c444df41d9804227040f88093137619bc4da85ff0a4a05743f982a3135e4a244d8402183b226d4292802083b31afc798800e804326c400781f1012626ec33789b5004217fc0ae89bd102a516c0eb89af0cfa0ba49c09273259a3a34148853d0c3626e4324837325f6499a010c093137626d40f88ed726ae004a007c093137619bc4ca800f2a1e00840ec945b135e075c4d889bf0bf24a9a0ecc021001e543c0f880931376270408f80071dc218042fc89ad04f226fa010c00f2a1e26dc0f88093137626f40ec89c10cee16d401091d7012626ec08f82a30ffa1d5c3fd87b503e23b84300899513620e8c2ac8f6121be0c0c2a08d5e83b326f400789b7012626ec9ab8013064e0ad416881d9039e378215ac093137616dc00789b7064e543c0f892d523da18044df82831359003e0078013056a0e8e04989bb0b821a347de87fb0f6a))) (q (ReplayFast.packedGroup 6 0xcd629e811f211a170427386910ff61ed4a054289816a047c11983d9063a0a2429e925b289d0a2605a83d9063a2c841d286790d221fc47569273166108ce0ec82330512447c2e185c100250a260ec83d9016a0a2418e8b3e851308cc19386cb0cbe170426e859284670f64031811f016a0a2419a85c104650cd60ec8063016a2d0419a8279180108ce2ff84e7064a1a543f987bd04650a266c68b4c83b3018c1448335260e076219ac5ff267d076618e833503b20a2408f80b516ba2ca426e832905d2440c366943916c90cd655f811e83b30a242ff811f016a07640988f6323ee0c7c4398b3883b302d419a8b33051207640314335809a0a242ff84dd21f21fcc3de8797114d0a261ec8063023e02d41448b3100b62f1c26e90f922560e8c5e44289823e2afc05a811f07b20a2418ec11f06273634031428996422d3417484dd0d9a14f429f90f3169d02d6144811f000e19d405a8601239e156c7604289816a091c2bd868d0ffe008c13bcabf23a2396c1699385066a0d2438a8d8684e754d47d141bf87ae005a05ac1bf04e60b8441781bf04e60b84003857b016a2b6c7f08c8f0433005456e40b5843206fc13980070d2a1fcc3de82e1016a1804123924926b2156ca6c8277149a384c537427780464c1c5eb8e1317bd08660df8007009a180434682191f42527a10cc1bf000e013430086950fe61ef413982e104ee335c90a93590ab6197ca6c8219177a384c5dd42198fe6013430091c319022f645e9860b043109de00991c315b509ce0038272837f018c66981be84e701343008ee0837f0f640df8675009a18042bd9430837f1804170933f0af62f5c5e68acb223d040e29c860b2bba109c05683b8816b05e408f800705ca180429383fa8123024408f80070bfe19d4292911f107e3f14526855b239d02461f5859b151602445288abd166e19d449a826d016a4c3c17e8b2705ce0a8c00382d90fe61fec7e281610e161ed485f8eb707f250da05ac66d0e9e1d44adc87f516da47549838b6a8123180c1f58a8b0b3619b440486ab0fb61c443ab87f3016a026c6e38091020606fc14a9005160106feaf691908207166c0818125030d040e29793f6816b29c451e82df0546298a048c66d06ca089c9ed403f876e446471e4037806e04c40e74037808e0b4c0df80b50262016c0238c6b006e00fc1368ddb04ee047c2ff9264807f016c9d080911a4a04c4123803f087e11b408190e103ce0c4c319403f807e379a01bc0b51a4a06fc098805b008e091c6f280371bce0fbc13b803f807e378c1c18c9d1bd248c46f0403f9bce00fc6f083911bd900fe185939e806f06fc02d8047048e00dc6f1904d021249b40818dd71bbe3294135804f1f2637847d38dec806f379405a8d25037e04c402d8047048e0d6c139803f006e37846529585093e0a22139c94b20ce0bdc6ef95d904e50a260818e6884e70d6c65282730942378487083f104ef09b408f8bfa84e719046eb8ded04d60e3410e955a83c72a145c98e89178902d60988047037e02d4936825b05ad06fe023943c826304dc02385371f0637da02dc7ff008e079c02d83310c660aa409882d280b713bc82e804708ee493c1b588230d621abc0f190a7037e0b4c4cc83691a1a0c7402d83bf209640945f8405ba07655ac02d41e386d63d8c277882304ae05020dfc2a70d3d04c634190cc81e705dc045d5950065011e1d481ef008e022c34584771de613bca0b9019029a32348c5805306623be44a9814f0a91022e277868b08ee0dac411804f1de6022c847836901e60d5c7828ed520760efa045c4ef08ee40644a990c9029a053c77c8548808f011c0f783a90d1611dca0b8311008e07bc1e7808b039e15c46f6408b88ee1a2c1d481ef008e0f3ca0b81cf239e423c18b8ef32606156c38382a7215a443c00b84d90ae20754706826d01f64d648b9404783da011c0458131054e5212098d1cf0d1611dc86481310116011c0a682cf0a6a078c3838027075212a468c840f02ea06fc0e7814d004e18641f5858d0d1616849ca8fa308463e74054888706ea18bc144827307420d4c7088dd31c12380413b877a874332d46558ca9194216cc3bd435386a6328c6ec8387001d09ce6de8dc51b86373c139877a86a73edc10b8d9300410a266a38d511a92320c7db8d5283c714d409783a0811704c430c85351c16022c32090a6826311dc864868b03de0ea41a981e3095204c4309828883c711dc86483a90d161ac40f18131051335f404691ff214d078e29b86af0d6211dc02381e30b92009c2079199251a231a0f1c97925b6193a023c477239e011c29a852f03c61abc35883d105520af468e8f05199619120f1c04f02621722023c477008e12a43ff902e808f1a2c23b8ef303de4e2414483d10752473c0f190c906a61864023849f205e134c266918b1daa022a023c4772712082c15482bd1a3a011c6d191a718e90a2634584771de607bc9c491cf0752078c86480d901a6038c77c902f03a64abc254913312ce0a22207c68b029a436c16a82ce87e71a2c82391ce83c70c540f185a70af10f3e1f98f8309e21a2c3ff83ce87e713c4345950c8773024451f43ad8bde46f42f943ab8036014c9c5958902ed0ea6306868b08ee07b48e685770ad215d41d683ab0752053486d80471cb20ee4a0085f0877305d47da43ad88ee) (q (ReplayFast.packedGroup 6 0x3ab40d241e98cde4c320d2c60d047a1afc208827902fe19ec7ba90cf0a0e0b9c8ce85f0832700240c680810146218c0ab886f01da022413c817f1ffe4d5c430418d832606340768009034a21dc4a190c10e261ee44259357076e249a0d2c0090102022404381a50bf617e4431893921821c3c0f487d5253205fa0d2c47f01da1a0c0448087034a177c2ad866a834b002416680ed0112020c3ef87dd0e261e1c860935710c6218422b83fe8327063407680090112020c043885d121223cc2fd852d0d0611fc9ab866b11d6156c22b8d2a831b03b4298942681db243c004887b21821c2479480ed06ea25ca076c00910f6243c860870f0faa1c4c29382e30112021c00a894901da26040c689910bf6064a0c6c9490e1e1cd4487800910f60b8c041808702ae245446540ed801221ec48790c1002a2524388852705c619bc2ff8808801300240c688cb01da239c04081a512e6022e299816f224207b45c182391b2a022c9a792c8834b0024429818d1196021404492750a7e1e8c3d881311dfe257a0c6c009121e0214044818d12e6227c14a9275225a514a0c6c009121e0b840418087113e0a54181874f0e6209443018015129103b6004890f113e0ba4021897301da232ca1c921c81db002448782e9008625cc1558f94816f0ba4021c085011249d47dd94f080170ba446e400981da020c04380090d0a3cbc168813303c20bd400582dd008634ca005c68505a23cbc09981e1010a022416a831b1b6d00263418275001203b40c680230016481c0348a7c801705ac040800b034a012c37481f905ae41d493680b683f3090c7a48c8d2369069604480831a51002e040835303f2069400595130d624c621a9c16b23d2234c0258f4901720b048e3951284eb00240b5816901da063401180810112020c043813300861a0c3d982751a6a090c08d4275826605ac37491e904ea02e412191c7058234fa004c18d0046020416c82dd1a3e49b41218009025a04cc13a86e9226900266e680090d621abc02591ee81db0634011808101da207a18dc685010202140418f2f025a0b4469091e911a63d220cdc089010e17f40c9c5df0ca61aaa0c6cfd7031a0c6c0cd819306a600241c183e52a264094342912e87073cbc8e343538336063486792b707cd06360c980830112348cadd818d1a510c6e0c9831b0742348a18dc19b03260d4c1c1831b07ce0c649bc91c705b20e860c895ba8707112c7cc43538106021c1f2823d054e34ca0cdc5332b75064e0c980b1010a022435f86131eee56ecaaa819b03de0d4c49c893324ea1e9c3ea91271eea250a1a9c3530bf617fc7ba897c86a70d4c026808901060e0c4a6832908021dfc3e391271eea25aa1c1c0850112020c93a87a70f0a1f54200912706523dd44ac435392023cbc1a940ed9e5e04b40764375810a022493a4353810a237c4a8948b12c9064e0c995ba85e3020c04382e504a50b36293852510c50a26178912084cf028447e4027804e00bc4cc8714845b08b4a2d81a2845b099c144822d05ce0b32116c267045a0a24a81861b004601a4a9342cd80d20b5a144c2a304ce08b40f594ed0ffa1d5c52982cd0ffe1a2c87e814d21b20b3a133c0070ffe099c0f381ed06ea19d434882890fe61ef49258353066a30ca1a9c00706ea19d41448353107d0a261ba828904ce07b40f380070ffe011c6c5855b107e282c61343758512099c0f681e703de0b34003868d0ffe4bbc55291c5185a0b8c77085fb008e31646208a23047a3dd472592a31899099e14481ef0cea099c5118aa5008e310495180151899099e15187fd0eae1fc475686750c320b3400387ff06ea08f467d90cf25e24e5417395030c3617c476083d50d4e039c17d80a904cd0dd6144867506b62aac5148047188e4a8c00a8c5286b7001c9af82a285130a241abc5390d810a260f782470d1a0d5c1448047191e31021abc00705461fc475687f30fea02840238357184e323c60f4357813230ec0498b05188d08b6151822d0fe61ef433a82cd000e0d5c5b5924b0d1611fca6c8b71208a156c029804b107e47045a9435785461ff43ab83571f9a2c421abc675000e180476083538ab65362116c22d059a0a8c1a9835713a20d6c6478b5c86b70a8c3fd87b520ba2d1c276889886af0b3415187fd0eae02d45888fcd16d508b616682a306a61fd4336822d16d630b417092e4845b0b3415187f3000e1a341168357016a02445a9422da68e08b45a9809916b90d5e3ff8e5b157e09dc1f943538ffa1d5c3f9873116ca2c2c626829505c2503c300892e866b08f47258f74859b0d4c0f78be5059a0b4419a81a2859b0d4c0f687ff03ce362c33494ed03de2f940238bd70d160aa4a42918d059a26a409287b3191a47a45f590a325922f349118bdf08e212421a9cb390ffe0d4c0d182a3016a1fec5f287b5124a43f44f88569039613ac44c8bde86a71ffc16883d31e5e013c342904508fe3cbc02791290d0a0b4480d82cd208a4f6c5ef93f50a7e2f5c4f884b10982137c7354335816a2ce41a9853f066a2f7a1a9c34b05ce0cd415187f30f460b640b08bdf008e400c5eb43498d163bb219ac007008e2f5c88f801517990a260d18b6b01423132119c57b0d1a0f64119803703b30a2405a823303b20d2458f8f890cea0cd21a4c11f0cf20cd47c48b2f0aa20ba45a385b524a5) (ReplayFast.packedGroup 6 0x1dc02188150fe60124004800b0d1a19e434882e9259a186c041858d0b220204a938ea1010b0b4c00640838086002c3a780490ba202ec06180c10c4e1fa43a08d770601020600480430fe64be444a407780861fcc0c6404380ee01240218d8d0101010e02181848103002403b81ef0086012431a811f032501de04080430e62020c03b819b02a1020e0248009116e21f48ea82a321f205fc68484e10ade50b445640438126010c040c7a30e621c2c00580850112020c043808101460b8403b824d052a49d40a340a382ae002a040c0490c0e00243468081014609da049c04303ce069415480490752024a0d2c049010204dc80086328147002434680811c81024e83080088087012404080430126069449880a3034a1e8c042808924ea25320d2c04301261e8c0428089216a069412881f912ca012400580090102079c0f6888f0b86433c11e82e71eea11ec019816b108221ac27291dc84a3022404287a3216a24cc02480810423079c0f6833483f3012404080a2834b07bc049c7a3010a02240a890b50126066e04480850f4642d4398800b0106021c170824d052a051a0a8c7310016020c04388b705c2093414a888c828f222400a888e812722cc00a88bc80871fc475680430126051c3988077117e022404287a3216a1cc403b88bd07d61c2c005815102af430442c4151809202040764147811202143d18093216a0124004808103de07b4a808965253e186c44b823d0641024e398895100ee07bc45b40778016020c04382e11229010e1f587f11d5a1e04398800b0012020c04385ff02ae01dc08f88d9259a186c02188b705c2094a021c0490c1a08f4867912b008501de00480070f02055c2ff87fd0eae002c03b80931dc214b46fa88668127012400582e105c622dc895886680ef002400385ff0fe23ab43fa8049001619b44a694f705c2024c45b404980ee054402489430bfe002400581a70112020c05a88c5223e14940a389590d2a1fcc38587812182100443b831f0621012603b80090092018a0a8c0770012018c0248150828f002403184dd008e256203bc14700ee0546042800900c60a8c3f987a30112005493a896a828f0024005806300ee021415187f30f461c2c4be81a70102022493a90c112d621dc0b78d3b0e5e008c6dc82bb028d01de004806300ee1f643fa82a280ef00240058063033605fc344866d010a0224043807702a224e415185fb0fe6177c3d1855b0cbe3ae44b283bd12a242ac294886f0fb60b8405088be82a300240318689034e022404180870ace45fc0a893f91c92350412d90ca82a3002403180810e7a506a03bc00900c6066c0bf8081010a022404381510ab6196432f80770fe61e8c0fc8ec3034a013430d8503218e17742fe873d03de22f20fcc085011200544b290b5239e25420a8c00900c6066c0bf8089010e178430d81a502a21fcc1514151810a02243d1801502a10696308800900c602042b385b129a6084421d419b8112021c94c419382fe475444a418d801219d415180090d2247540d38cd302fd0616151800882af022404185ff2201054693a896481db05b405bd1df11a5012615190c3224d002e005885d0012012448481a7016e4e3448040b7a49624148934049801201244808233016a22a4005885d0012021404482a30fe61e8c93a82668093002c42e80090d1a020426281ef061e07ac0f98069181e05b4490400b9106002c0048081010a0224024890103de07ac0f988a905ca149c05b85fd121215a468888eb1d4e171c3f987a324ea054447e40b7801219b40418087262d0126024800902f2047c15187f30e16021404186a70d4a060a024c00902f2047c15187f31f02449c4848731267e0bc40bf82791151002e4798009009222a400588f709ba00240f788831202170c421400b91e6002c4194049801223cc336808706c9002e004852d010a020c275800b0fe61fec38587b50306502c17288eb00b622a2005c00909d63b2c34a800711a1002604280890106002400580b702ae22a417280ed11ee06140e7852703061c3c38487130faa3ca4355819b24ea31b46348c65121223f428383db0a1a01220c2c15701da23dc00588a90bfa1804301890912020fd447940ed82ae03b40c2935711d506160ab80b7001622a41728085010620cc094852b030a1c3437e91e71105055e0ab800b016e0634452930f0e9e1c2c860418d8016055c07682d1016e0b8c04080850112430438487111e521d5493a82fd117a0b9c1e6881282af02dc86087110eaa06340ab887f261e02da0c6c0b705c602140418087052a063412886a503061c443aa8fcc831b1cd43a98fcc816f00240ab80b710b5055ea2d80ec816f002442e800b10b2215c14a82e10106021c16f874f0e620932021d1c7272d002e0ab8009010a0224005885d10d649d405b87a710b61f540ab80ed001207bc168886f293a449c43b400b82ae03b400480850112002c17188fd24ea1e9c3ea818d1212433c9ce82e71e5e010c468418da24e07bc480400b8a4e055c04280890106002c47e87a124e9002e293815701da00240428089010e430438487111e521d5493a800b03de0b444b2949d24ee25aa005c00b05f9055e0c980ed031a1afc22c88f30c1a48fc47b800910ba149c044808302ae09e4480817f0652157480f4193831a03b40c990c10e12))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c2b7856906b1032e34580cb01c200ac92293b1039604840b5866b0b0e372a070c7ff06160744016801d0352507a06ac01d0ffe0c2c1bb93bf08ee355c1aa40cb8ffe1a2c0f781e7191a011c6c4402b8ffe323200bc017006200ac00f83171b15005e06a816301c20adc3ff82d10d16032c06780d306ee12bc8488d0f2a9213dc72d8047205e005c6e5916c819703843ff8887089e03540b180cb05a213dc0238e9a81cb35bc01140e18d16035425d84af059e04241bb80e5040903560658707071d032e2209083019604cc09d810901aa082ca8284c328364244147846d046a0384a9a82d9002a372a084c4bb0972167ca8240d58196110406a87ff01cd03560b190830196110409980d5029e5414104859f0b4a169cae78c8b097e0a9c025814d039204240e7414d85a258646d28c930082001c4b48e7282771ffc065814d263e04ec9ca414d8266420c0a691cd295a130c3338f84829b420c220859f2a0a053c47841338882032c3ff8886821304cc3c8819d0a723bea07ecc8b0ace07d2065c109020e03f4067908302fe032c016801b09060534a0d846903ea103c86d926304c60d7c20140cb8196420c0b181850efa12bc26182d1054e064a0c2c16303da0a9c00e80cf01a2420c168868b030a064c25c84af0ade45b41d584f68327041cb0c910f19260104003818d92d238520c2c2b909860b5c8e6856f048905fe065908302c608242cf94ad1916536415b81ed019e0b5c16c806902ed058e0b1817f21061ffc22a82090b3e00ccae7927c82ff1a2c84187ff08aa4cdc261923482c71c1c4d34157a4da03aa0a8d3d517c5051e5ac80b5187104160fe82ab247a092a06ec0dd042e087472140dd9c3e394a062c25d225103060b590da81771ffc25340a78a72007400d8791250a029c0b481d2812705bc6c740418082024c51380bb0182131401140c193ea02ec4ea8093144e010400a8a210a7e00844d58fcd0eaa1ed47b08ee709b2114c2148969067a0f1a05dc09303de289a049c041002a288429f81470cde024c06089d5017609e44d58a2d0bf227d4a0182e31d120b9c40189e505b23ca40b08047284a2862060c147004227d430090bc8127051c01081a313ea024c4ea80a385c20882049c9f5034619ec3378041002a288429f81470c2202ec4d582e3010628b42fc92968107433c11e82e724ae3372040c2e50441010604989d50106289c5078041143214a401089f501020b840f4405f8b72017c1fb931b0f75024e0498613141e020c51385ff00822864010885503ce07b405180c1145a433c11e8f7504f20b9c72592c1034628848b485b920221994a4c84d90862186c9cb40c1814626ac5078083144e010450c903f05c627d2051ca0f0106289c2ff8021018a433c13c8f9905ce0372049c0411432283c0418a27065217fc2948021001e17144fa8ef705c626ac06295010209020e0f78a0f00822864338885513aa020c510809313560b948ae8a0301460b740ba83048147089c1b24093804605b4144830e810713e404189ab0113008c043c0691241020e0208a19141e27543388093004101065078083135614b40438a2101120b9c16c8161014651840f789d50082180c17292b90346030432a91d2818319ec40194db1ff63ca4516861b0461028e01b8a270106028c4d54089810e28840a880c1102a47f40d18037073a0222060c08702a2289c5078083135614b47a980c082a328840418151103a1d5c4d589f505c60bf20a8d1fd02ad021e04189ab141e215429781630c36021c0a88a2713ea0b8c17e87550f6a4ae4ae481a3001e1874a058a2d053e1f34a354087a716215417382d902ea05fc17382d7141e020c4d5852d0042289c4fa82e303d202044ea823d010d058e9c580831356058c17382d902ea06144fa885505c60ba404389e50dd253620c2c2e705b205d49c5885502ff31e44fa82e929b227920b1c0831356054451389f505c63f8c8ab8157a572068a0a8ca0f0cde17fc0a840a3814627520a8c0831356500c4fa4147a48e020c026412d90323862082c02103de03145138f9904f2037630d8419034503160f78a270176283c42a8a2d018a0b9c06e802d005e04b40b5835f1d0a1f9c16e840f10690316516808314320b5c69d82271442031495d90b681bb020c50c83290bfe008406e81a300be18748ad40dd83da215466781e7191502ee42a80bb08ca4934038830d1d320d5c16940bb810628640268969002a2884a30825f0ce61ec48744083826e020c15482d306ae04dc04180bb13ea215411f8a270042003c2e289d501021f149259249145a030e6b781a28107215411f8a270042283c2ff8083001e0c942e280c30a4a3bda061c9f510aa08fc17080c1806e2752041c855047e14dc2778083095601a4aa880890e2a244c3748607075902ee277836081470084507866f012753cc4fa408993aa021c17280231355021e0048021141e14945138a2d0abe17e4337884f0fc2200c3e087850faa3ca481f8a19010e27544b18ff714060c7c19584ef10460ab451080c528c226ac0208ec703be49d41ff8475045208ac0b180dc810f289c5168a0f207e00dc50c408383da079c08240818c020b8414a87570e7224bc17d4077a9662c1a024c5410c464a2a021c5270a86154a005c6750a86442a004c00900861fcc151807710fe) (ReplayFast.packedGroup 6 0x255400a94aa828b139c757413b904e3f3c8ea40bf8c1e01dc2b48697017a186c8da831f2466001472b806f034602fc037830f229a0014307813b295e2b545218ac305d24b3440a881d10361e043ab87b505fe0a4432784530ab20cb426c94c108522bf209dc06f229a02cc52b8b2d01bf205c98740b380de0a5404f80b314ce0b9c16c8fcd02c21d3c3a6870b1d0e40b49e08015173502fe8da831f0ad20044307806f061e001453b8b3d178a2b8c5c285bf1d7607f46398cc104760e1c3598bd1082638fa03bc06f061e001403181a300ee19c405f8a77167a2f145718b8517de16fc96e87c91c3102fe03b8489009a19c4037830f000a018c8a681a3017e2c6c56a937d158502fe03780bf165a2dd45a585bf032902fe0378295017e1f8440193810faa3ab49f18bb6817f01bc9ef85fd002a2edc955921c80ef183c002806300de0c3c0028707039e0b4c65287ff055201dc0f593b90c6501bea2d806f03de3e3c89786bf0c1e02fc8da80af05ad02fe03781ef017e01bc0f78f8f225e04eca6e86bf01be07cc16c81eb1b624dec82f413ba062159c25c8f4081bf01bc0f794dd1f1e1afc991912f20d215a40f9813b03d60aa406f814d0d0605120a6c3370d062fca09dc6bf07c2102c87f40df80d2414c011406fa666183c35f86b30c1e1afc323945b0c9e13cc278868300de037c20991be80df1114037813b08263c54a0f8c8c827746d43c54133888605f2093c1b100d9044697f833a8213139c26d8c3e820b13c4aa840e184ae01a206ec69919e9035656d811117a614fc0828bdb01c2037408480d517ae16f48ea928b24a61fcc30d82e70f4637541e492bd24e904460828bdb01c2037408485690c1e2ccc336804d01aa00540498bc7024e29b45268d1504761fcc18f82a3274a2e82084c0e1166604145ed804d01aa2f648a081a70bfa4a2c7d2853d0a7e29348798bd281c303840f78bd4820b2b6c06a8bd728b62dec4f5810526ae2eea070c0d517ae03842dc8ada81c303545eb80e102221574353857f0f761f14392874b02122f641198bdb0d7e0ff45bd8adb03fa19fc73d821e822303841198bdb02122f6406a8bd70aba0134831860105062cca084c5f90cde013492587bf0d8603549ff8bd681c303545eb855d01c22f642fc945b1f722f6a070c0e128b62f6a070c0d517ae15742bd86770b6a0374151883f0fe62f1c3de8581063e00142328f1d249a2f4c536853f1f1627aa06ecbd51666180406a933f17ad035647c8adb01aa1afc81881d709b22f644f580dd177601ac6cf8bd50abe17143b98bc70c223cc40e78cb31dba586432740dda6ae035647c80d517aa355c5ed8cd300c503565ed8233000a0a8c3f987bd15b6170c925930717b102f605e864680130024088408d80123e42036c0091f3d019600486e280570024376401780121cea006cd4b0081001600b800d03de09b433781ed03ce0014a2d8707001e004c0e7802b00ca001c2b88bc5150a1a240368c1905c6149c2fc855f1fce1f6c7fb82e70e9e0c7c0f08303054e08740708cae80db15c43ff8da080cb37b46598e15054e05646ac402b808e13da006c00528b6005c0078065001a001c015826d016a00545a194351491003600b8005001a516c009892b178a2a145a58fcd0e9e005c2938f531fba09b2032c00528b6005c0099329011a0194997806c811b005c002945b000e4ca44498707001e073c6ed9193196634b43f282a722a635640ac817b1c2a48a4046811d09ee39fc256400d802e0014449945b0026073c00693292522376ca40806d978a2a145fd8b4b25c653ca006c017000a00340e781eb03e6516c009833700561ffc0038215178a2d2c60c84f712d201342fe8c6f1f8500ae0e79193054e446c27b818c801b0014a2d801704da217c006802b105a395400b8013054620b43fe855f0eae3f345a4402b9126004c5e28a8516960a5444e80150e9e4eec9b7400d802e09b4337885f1126004c006834529f9003600b8dda800b516c383802b002e004ca2d80dd0e0e003c003800d0f120a9c0368c0d01aa001429f85e7197e47e40db854880db003406e801700261c1c3c482a723410036a2d830f0ae21a2406e8dbf14ca4484a2d830f0ae21a2406e8dbf14ca001c00b8013001e04cc084821b001a0a9c03691731ac2054c6ce82b905ad01b6344945b061e01b2099cdbf25a61c042d64109a8b60c3c2b881090ffe24a43348689026601b63088ec90a72190c06a90f700d904cea2d830f0ae21a2406e8dbf000e005c8b9870701aa07944b48cec8213516c18785710d1203746df8007002e1c1c8bf85ab0b1e3f2c31e86390c7e467c6798d7e81bb516c1878707005615c407287ff01aa076c0f680dd026e10b206ec707005615c41058689000e1ffc06a8017001e24dc4b480dd055222146ba82bd104a33840a98daa81bb1a2449b82a728563972015c017001e004c06a802b1e8a25a206ac4f70d1611dc0238e5b094a4d52015ccf51cda0a9ca0c8d851c2a0af490391f9203a037200bc02b002e03543838a2481c3443c4b440d581aa0b44015801709ee1c1c72d820281ab00ac00b8707139243841e28fb080571a2c01585870cd600ac3ff893e805724dc029802b019711dc822402b808e24da00bc017019600ac2bb80d50486111a015c0cb0d1600aca5695750036)) (q (ReplayFast.packedGroup 6 0xba4337807728060532082c2e90cde19f40558077168e0b8430094031d1a2a040828c08829f01340558b8f17820ba4087826d0cde19f40098145168e053ca018a811f2a003c60484251605053e05580770bf20a0c60a41458cde18042e540ab82c601dc00281450f9201bc13680130b72053c70c80ab14b60b8c5bb414f828a1d3c0028163029e2e44541930f178502ae03b806f04da004c2dc80ab25d505160b1814f00ee01bc1368145002616e4a838a8305c62f0a0a2c07700de09b433786bf000a053c0a280ab0fb603ec2fc8b91178605ee862817a82c7001401480772aaa05fc5c5853f00ee00a4aaa817f171605f430e806f04da15740b186a70cf61f5c1e58fd7170d05fe0be861d00ee004c03788ab04d905f603b8145029e004c037826d0b72157401495550d7e302c7eb8f7717f2300c140800e82c7004c0b1814f172202ac03b806f04da16e497541638052053c03b8163178655540bdcf4b0a7e302a0b1c1450026053c05580770c3a04c40378fd704da03ec6d393491dbd053e03b814f0289054e2a08064829f0014141414580ee01bc0078077002602ac13681450146001458f82e90d7e16e40ca8b490aba19bc014814f095a2cfc2eb8a49211655545a082811685053e03b86bf000a2c7c17480291d922924987874d1d5a33c47bf4145821e09b42ae8b2f015600a403b8013010216e453495551e861afc7988bbd001e03541408bb8821f01bc03b40f58d7e2ff402640ab8a3200a489e8076805301dc358806f284e181c13680f528b6004c0558029028a2e1c5fc824917ed00a6009807728b603d4037826d0cde17dc055810f178200a45c7410f8156004c03b945b00de09b408780a316ed02ae009807728b603d430986070bee2c7c5a38b49015604b20a2c6130d6201dca13806f0a5214b40a2814f021e34045a0410f802601dc037826d0c0e37240878bc2829f03d403b8c01029b3d0c540414580ee516c5c48f4314b5043e009807728b603d4037826d16ee09245e0410da8b6342207ac0770c26181c011945b1a121a0481886130c0e1ac4a13945b251a4ac41f185af0cd215cc8b692450806143c25985da81571ac403b85b9081a09b2052c0a50156433c4438f75250e05ac374409d8a7a0b12046c00500c501de002808d00c60274046800500ed03c613580f500c902fe16c82d71f7e05a4139408583fa021204ec08d005707bc0028cd300550236002808d181a2e4c04e826d017e2f14174853f29e2078c40a8d8d0f7a1e8c60c9147063e03c418883b3180903c61e490a322e502fe5c9809d0cfa09b4337808d181a2d2c3008bc505c20ba4746409d811a3034187853f03c5023604e8a85011a2d2c009800517262f1416f874f0e620a5400a8d7b17f50276002945e811b00545fd8005178a2e4c0468a8505c64c3c3a7815d03de09b2046c0051f2901de119826c80bb4a742a94049809a1f6a021d5cd23f9004656a82e91142183c0d181ef1586004417080bb009a2c1c3389171163615a48da8d11060a0c7c57e823b148605b4043401183de0c3c0d1801115861abc5218ad50c1e3a2471d853d0a7e18745878b1b0ad246d4a6981eb022100e614a82c705bd00ae00886af00de0c3c002860f0af619d491e803900ba01dc79b87fd0eae3f3400286751e6e1ff43ab814f011a021479b87fd0eae1fec3da80630ba202744858b29148a010c02481fb0055027617481fd14a646ea046cb1f261e292203bc1f303d600143ff84d900ee06b474e94131f92503a03bd3b90c66381202ec06f013a358c037830f227200e40028063236a0c7c0f981eb0ad2183c3ff8675028a186ca9385ed258a321c02e95d307c20904319911d1a8653aa02ec60f000a018c2b485ed236a10143248291259d00e60028063236a0c7c2b4860f0cda01bc1878039013a28cc5598ae10476139c56c8f5d24fe1fcc06a879700aa20f456e403980de0c3c0028063236a15a4307831f0cda00e45e08b2f14d2475411d87f317721e5c00a927f177a0354a4f8054807301bc2e38fbd0fe61e8c187800500c646d42b4860f063e19b401c8b3914e6054c11d861b179a1c642f6927f17be0f2495a80d480730014037830f0b8e3ef43f9879709ce00e403191b5063e15a4336860f163a296411d8b7924fe035402a883d16f900e60378005247a0b4c7c34011829a02fc336860f00ee15a434b80bd0c3646d418f8011000a395c037830f007202745198ab315c208ec27385bb15b2255429f8218807319b48da831f0ad201bc18780050c1e00e45bb8b1d14b2139c11d8d3916f220f47f840398cea46d418f85690c1e48cc0a985bd23aa3e1c0fe928b1d661fc4153810d1fa238e46608d6503660bbc3a186610ac6159402e8439007203c4159810f0119054e336856900de0c3c3078bc1167229cc2e3823b25162f3429f801517bd053605f860f00ee15a434b80bd0c3646d418f8005028a053404f82e91d66053e2de85c7168d0536002867500de0c3c485814d171e2ca427393b4829b00142e885bd25163acc03791d50ffa1d5c3fd87b505d606cc2de830f009214fc0a68fcd163d0536485860f0af600ac5308a450d6600542978a5d06c6297a015c4e70a4e4694a0585591f9a4b3c30280f5114600aa0a2c66d0ad201bc187860f013a05145588ad1146208ec2dd84e71592) (q (ReplayFast.packedGroup 6 0x1d5c3fd87b5000a0de43f9800701f63b849b785ff149e2aec45c8b35139a22741498297237613ac7c582ed02a61562095c07d023e0a8c3fe87570fe61ef4003812b24962d9c5868fcd17c104ae03e811f05461fc475687f31f021ff400380fb025608b408a8aa117c2184c92b9179028646ea095c07d023e001c07d816723760b9c095416781f62f849d481f0825701f408f86891dda073c03e811f05b24b0415187f30f7a001c0958d1b2496454c50f412b85b24b0434482a7059501f6095807d189e069c5848fbd0fe619b454e896101f602341bc95b9184a11943fe875717ba286c0e783032376383c7c58293052e0596176815282870b9c1a4412b80fa023407d81ef03d61d24788814302562d9c08392c308ca2d94796861d05ae0b9c664414383de023407d812b1f4a17f43018c2925860cf42328f73083e173496f87f68257013488d918080fb01f4002802b00122e9a03ec12b0ffe15a430481ef0cda48bc1828d11063e476c17c822700fa28ec55d823b15e901f6336807d0b7a2d9454f8bdf29e6309a03ed1810cda03ec7de8ee10ffa1fd43ab8e23028601f45278603151101f603e930f166901f6336807d05be2f220a1ca61164a0d945cb412b81f62a74584800917ba2e9c00382a30ffa1d5c44e8295237654045b140fb825605941718bdd01f6050c0b282e317c503ee08f82a30fe23ab4003816505c60b943538b3502c603ec5f0416594de0b845278143154604ac54e811f05461fc47568a3b0b861a9c0b180fb1541058e33a829a828704ac0b2814302c62a7481881cf036a13cc007870704b1058ea2d82e30286058c31a8be102560b8c5ee814302ca40c427881b501aa13cc00785c5050d050e0a18a9f05c62f7a0a1c16502561aa4353814314de2a7405185b9149e516c530812d05062a820a1c16502561a9c171814317ba16e4a2d8b7d025a0a0c5f0416595ba0b8c51d412b82ca07bc095416583de050a0b1c12b02870b941718b348257293c1708a6e821f01ac3b941078ba2069c77085fb169e07bc61240fb8ba20ad2064c5fb0bf21a94353874f0ea21c2c3fa82a3186201045549261030204a46224035806a07b43ff85f70192433c11e8f7505ce0d2ca81853d0c3617c444b817509aa4aba064c2a30fe61ef4003924b0bfe180433a8a8f179e437c9c1894115f619d415187fd0eae1fcc385800721be0c0c17682eb217e4f2414b803d0d8e28342a08f8a806b17fc30086a50cea0a8c3fe87570ff61ed43f9870b000e2adc52588af229e437c18182ed05d60b9c14b82d705b244a40b08035030640dc36384eb1f1610bc2ac409581224652042d2e10e4e18045a740598d1a00dc23b868b009f41149aa804f06d60012004c2ab00c6181c02c8009023e2f2c04890cf047a020e936815722cd016600a82ab00c61a3402c406d8aee00b4121935d037a4bb202cc2d32939002615580630012016498787510fea0aac08f806d19ee288a036c2ab19a5016608f8cd3154900261558679023e01642de80091479016608f858d0cf21a3434887fd0eae4c3c51e923d0109002617182e90b7a16ec0418f4b261e1d3c3a8874d0e161d1475686b90b22189431182b1055e0a9402c81b10012137429f806d02861bcc3818165217e4f2404a812a81070b8c96c407b80f62b5430982dd02c20b5c173951114fa49b4131828d01064c447cc9121161e278c9d594f10a7e5222041c07b2a222b8c56a861305ae0b9c00a91b1161e290ca789257103901ee16b82e700f607bc0418b1480f72b8c07d8ac305c2032458d85fd00f5032656182dd01f64c040d180c9161e00540b78afd0c06122a064c67b15c60b84746851b0c02032458a408385ba2b8c45081ed03ce184c0838b1b066a09e458781a30cf6228429f8083148605ac9ad410785ba058400280fb0bf2122c890835702d62c3c57e83bb0a7e2c1c194946681f719bc3388b15160e03d605d800481931634571801115c60b8433d800501762c1c33880c9163618242b480f510063ca46f794d9161d03d63018d1115f90326583867115c60b842fe85610c3a45c47238944815700140088ae280ef55b4acd4049838e359c68f4029820e2432009d47f016a553a007c005005202ac0248a69021e09b4009852700ee40c40eb936d09b22f0c00780d50bf20a640948783177a197400a8bb8802702ac024889302c6004a024c0ab005223b468481c300ee1a0481881d7004616bc0f680c8805303d417480ab00520bf407d874f00ee01bc9b68da7009100a600780f50cfa0ba403b86a905c200a444980231e86207c5a08b4309be2c0a014c0ab002600a40b1c1cf1a121c1c946814fa8e2179a014c6a901ea19f4174807701561a0401490312aaa136443a853f122e07b408681c3020b16bc064c9290192333a07ac0fb00ee01bc136866f020a2c7c00980f51f85053617682eb085e059c032410580ee02ac03780f504da075c5c8855f0cde487c46a80fb03da079c15381050c3618c492c909b006605344a28e471fcd05361718a5b02d620d41af410580ee1afc0148f1b0c8d03ee055807701f601bc0eb826d0bf22e4207dc0ab01f601dc03781d710bd03ee05581ef0d4e01dc13685f90d7e075c0bd80fa815702ac03b8b8f021e09b45e0814f020a05342ff8bf70a6a56ea0a6c0ab171e043c1368bc1029e) (ReplayFast.packedGroup 6 0x4ff404f82df0dee1d443ab83fd0e8a3cc428c8f17010a195c355403f8052516c01f802900ca030c6c68bab13be1afc7eb8f77172e2e7426f802924721f0c9ab87b52816003a061c03f005219bc0568acd164a0b8430089470a32509c9f740ada8b600a2044c23d0c1a0b5c53e91c7051a4e5a01fc08900ca00a435f95c5015a2bd41558891021a07b401081c30d064d5c007803f1616041481840ad811201940618029015a1afc084810f1eee30f2087c029018602b4084808903fa0aac2c68a1f00ca48f42bd9357001e56ec6798707064e01ac65c410981120aac08340c380ca0aac0448d8d0185036e28c95ba818700a434180c300521afc032869b09b213c461d93571e62003c06d8c268187022401480652062136406184f12b7630f429c8c2926ae003c06dc5c52949030e2af802920621364044861305d20aac2bd806509e256ec29c9357001e33cc2e280c31422043c60d40c380521afc3cd8e7124da0c1a056c5b903290226044851900521afc06d8064811300a435f82e900ca4d5c0078089028a17144e68f4309d22d64a528f31169d022655d866f04d100a605680650052022403180c3048e021c5ee8ba727fa04246269307001e139c96c410980ca00a404480630186091c04380ad174e2f7409d8b088187030c014808900c6041e6c68064818702b4014808900c601940438b62815b00a41198089811202b41238126815b02b4032808900520a8c3fe87570ff61ed400381ef01861a9c35285f90bf6041c5ee8961000a04fc127947f06f230e477f9203029a1562063c6130162083c29c87ff299e05a435040c380520a8c3f88ead0fe63e0404493e3045a01943ff800503da0dc406083b0815b049c044c0c700ca008c0328089018e00a415187f30cda01340438147015a02d49fe87db010a001401480650c0e02d45ee87ff05461ff43ab8465158a3d7c05c82e70d1d02b6032808716c600a4032860709ba1ffc003911f169e02b417381090d4e4c14002831f018502b603286070ffe00a415187f30f2e0b5c16c95351d7e05ac0b48fa302060c7c246846f0d1619ac3d985eb015a467a084cb350052001c8dd4089818e00a4003867500ca054408487ff011202d459a81530d4e021405f82e721bd054e01480650aa202d46cb415180ca25b411f410980ca031c014866d0ffe08fc5b18c4f27fa473c23b85770aea286c117929509d6003ca708c24818f01940638537038a0012063c0c706ae0192063c1ef005201940848c4f02a2031c7cc410980520a8c3f9800702120be4614809918790426014800703de042415187f11d5a1fcc3de8163045a30a46838c3c821300a4084861b1d660b9c0a890cf0df505468678c4e821301940848f99189d04260328f990df50226011806480530424044802918a22c3c5b48c2b0bfe19bc5f193532786251a093c0650ba2008a084c08918a200a46158109187e0ca403281ed0bfe25d40f381271b16156c2c180c10f76068c75687c7022a4d1462b40c1999e24a40604127811231440148c2b021230fc19480650bfe25d46c68c57228e1eec75687c727c6068c9588496821304c4032408983de022403240c38212119c093402980ca050c628802900e22da45f18b0f1e02030a038c3571b1900a603280fb12ea01c40118143005248640299219027e0d52014c0230c2202c41078031005e007c9b3864308c23e8c8d881691e6600a416c4071804611949268071065e0fa49c8835701a603aa0a1cd132719049e44382d705b209040b480e68213117c99e40fb9e620192074c327001d01f62ff92a680cb01949ab810880cb01f45f1807d161e01945b4829501d23144300866f01f64eec0a8406580fa2c3c0748c510cde25bc084837901f6049c2dc81a304f2315c2af85f902860b9c17682eb05ae089c9dd8151128a0a5c30d86b50c3e10240328554828701f40748c5115462c3c09385b9034609e462b85f90cde500a093c07d008201f40748c510cde03ec093875105fa0b9c8678c570bf24eec36141278212016c03e8b0f0f321d143df8aa301d231444ba8109118230fc0948433039e123c331924b18ae4c1c0d19495175a1b141538d58821301f4007800502122c3c169804100d61c1c6528c9705510426aae8005001e03a40938109153a2e9c5ee8a1b187201ac271812902be4f849874109828603ecaae8a11024e0424854800f13da270c50f800513be0ba40a282831399050e007955d024e01ac0848707039e32ca093c005001e03a451d8b0915ba2bfc4c78acd00420c9c27181291e564c3a084c005001e03a407d85c5153a2e9c5ee8a1b18720ba4271812900d64cc417e40e983de01f40378b6915462c3c0a1800f000a2eb49e08be3013e487416f8295087a1d3c3a887550e421d143da815301d230fc084867129c64b7422d8c5719a6068c13d85bf292a18941578223054a01ac09340e980fa01bc761911b054e09ec07441538e622da414a8d7b1855050e03e806f161e4eec5b480fb017630fc338812b0e3a2f8c14a81508257183c2328d1125860cf419b85691ee61734872408d8056023203ec67501f61ffc03e857b023e001c15180050fe23ab409581430c1a433c11e8cfb05ce0bd41799503281a186c76085f1039e00d448d83d501ce0a84a51414380fa050c05a888a828701f408f82a30ffa)))) (q (q (ReplayFast.packedGroup 6 0x6fc09781350d164aca02cc0ff1495004e2bd80950466045405f80130052005401a401385461fec3da88990026139c007905d00b102fe08a8127005208cc3ff81110546001c05a857b027240dc29f92ad26ea0b9c05f89ca82730454093802904660a8c3fd87b509d62262093c233000e02542bd82551a76453c7519036822b08cc00380951dc1044611982a30ffa1d5c3f88ead0fe6001c2bd80b5012a19b408892f3004629544e98b3b05fa3e2c35a958d1dc200a400a8b548223008c02680ff04660a8c3f987bd000e492c9e6410f82520c2207fd05d00c902660b0816b05aa4d0c85a409583b20a8c3f987bd000e0254353857b01fe293404c83f7232a0c7c925857f14ea156c8af810d991e00a207fc02303b21a9c079c065267e4c1c11640958d521a9c2bd806520ba08cc00382a30fe61ef43d18095026e0afc29b8e95289a00a49eb816122f9024e2ff9432810f024c04340c1999e5364079409b89ba154a030d473005100065f4800101822aa2000c04101fe05e4000802925ce0a64622803720ba00145f48e891765000658a804116de043400092e700c24174002820117d1000608693db044e2aa4014852116de0b940208c31240a4ca404d810f000244a412980450e6e1cd43da87e11a060564630410f8082018408693db027244a2086cbe901ff04341748bb305ce1a2c23f80ff1552260c08482d705b200148b781610082043c69892cb09de48da087c00501fe2aa44c18129188a4e2c042410d81fe398c55482e313060bf43a7870b0212500c08a92cb0a7a14bc85c81cf02c20604635812505a651640024109802a4c2c10892048117022c7ca40ff97d2030608780c1021a260c0848111026203fc965804d05fa3f9c3a7874d26161e8c7568015018e1aec01483c92925044608480c1021a008c0888c31240a149408ac2fd1fce19443a641118212030408681010b3a00a49de82fd0e9e1d343d18ead0d7a1aec30d865b25de566427e40ffa2563dd4052802902c2409407f8f58821f03045d981091e95030651382e116de04c40f681090d5204344c182c910ea19f49778bb30182079c6c5410d85ce0ba45d982d902c234ec0148005144e2afc62282c9294d03fe3a7874d0f463ab47aa406181fe2aa40308c450532041e00a802881ff0b24622852325962dbc011810901fd01869028c31188a148c9658b6f020e2aa404d82e500c1041e08492050592311429192cb16de04340838aa8821b0b948d141098a7a43cc973410780460b24622852325962dbc07fcbe924760b843d887db0f721d5c3538be905fa54045b78fcd162903ee0f690d281974c1c00240c983de18641319511000a4174965829105ba058416b82e701f6032c5f48aa9188a0b8c29582fb01923b3a07dcbef189629ec17d874f0f4600548018028819718641319511000a0b5c13f87ff198e246c14882e705ba032c3e280fb0eae0c0453b40fb8bf207bc30c82632a22001482e92cb05ae09fc3ff8cc705ba05840f387bb1d5a1f1c08a81a30d1203ec1ae8237191903ee3dd8f290f82146429887e100520b8c06dd00301a9032e30c9147063e109c2e6841f0a624b7c7f58644818710dc1df800e815b3fe4032c00500c9027e82e8004811b0b4c0e78dea810b1a2c84b805b019501de298802880cb023403240739f9a2c82032c23300c901ae44c802880cb018c346901700d61a346fb806480d700247de87fd0eae19d45318b7f05c62b3c03190df1f9a5404593406580ee003c27390f90fe23ab4031806513c227bc966800905c2186c7cc89ce80cb01dc00784e700c61a340358b7f05c20b8c0328a6280d701dc346800f09ce0b4c031800900e60b84032c2d3001e1c1c032806b1b1a2af203bc00f09ce01dc4f0820d251e27ba03bc00f09ce1a3487c87f90e46018c03b8b7f159e405c0358085164e54049014085852a089203bc00f09ce4b6400784e70d1a0b4c039cadf0e0e01ac032c4f719a900fe174809f1c9e32f2015c029007e46d401586090ad201942f781dd2b5624442b4860929a61abc8da811102ea4f647118d1e80cb019401586af0ad21824a6991b500e60dbc9388f13022101968da802b066620f42b4860929a60f8482981dd18f500ae0f58609107a065c032800f00de1abc2b494d3236a56ac019894f10423d3419c90530a2a186c31d81c1061e1bac16a81ff27d6308425a87eb01fe00ac6f4914d034602ac74e80b3293d019641e91b52b5600b401789f31e2900fe014803f0c1256ac41e80652772234c01689f280cb15a4304913720dd00fe03985a30c120a2c03b4029805201bc032803f010a003c0568457179102b601486bf01f5019601f8bdd00521afc56e89ed01b60214007806b0b8a00fc03280d5064e138c1d3876d0f7a1e5c77a91c90d2641cc5f04085a6ae00a201fc02926ae00a40328f43007e030c61c8671015a2e9c584810716c60ba40428029009a172c2fe81d7189d041e007803f01862c24014806501b630e4add87070a7233cc50d8c2500d6115c1918cdf020b325465340db80ca3d0c01440c380de00a2042c02900de02b401f802900ca286c5d382e90d7e021430980db01860c0408382910dee422c9668c391036137c50e864e8187021401f80ad174e1d3475692cd020e1bda042c029007e313458480ad174e1afc0fe806516c6) (q (ReplayFast.packedGroup 6 0x2445a88fcd179500be00480032b563f72010c02f060a244a003c00900060084005806520ba04aca3f82a30ff61ed4003803f14262a547c58d0300cd00fe005806520ba04aca3f804d05461fec3da809b1132019a010c009000654040304009801207bc01d802114a6000c2b4860900ca004c336922f02560664026831f00d601c44a3803f0c062e6201fc04d0076000c009803f05be180c3a78751183e1e5c3fa880680d701ac594407194e608ec5e6406b94a62ce45ae82e9252500860358291002600ec0018009247a07ac0f985692b560194346922f06660082035c00903de004c035890b0b7a47543fe87570cea01940958ce51f8a01c43018303163901c60398b7880d716f493c4009802600242de936a8013002c01d8009175d018e69d8028808b182c5628f5f017100ee001930700c90086169803305521e2408c8fc11a3d000e010860f00c600840f581f303de0a8c3f88ead0fe63e0400186af0a3200ec05780452902008c035404580c60a8c728867526564c7201dc1ef00ca14e40954003804207bc032803b025600ec031802103d607cc0f7806505461fc475687f31f02000c02286a700d729d43ff93e301fa294a022c06503e607bc0319481116a0c1445a806505461fcc3d18f11039605840149003010a50a2001c3af000500ee9c6802180ca0084035803b20ba2d54022800b034e2a2c7704045804201ac005859a80770084035803b009a002c336806305461fcc2cd87da8077008458b8b55002a0432010c00b004200ec621804700c500ee035800b00422a9c647802909ba069c7de87fb0f6a1fcc3858015185e2f9c171919b29c646ec1fc82e729060b62010c071034e0084014853f1f1600ea010c04500e2018c00a87ff034e3ef43fd87b50dfe002c01d8f8b09d614f465680470d1611fca6c84531de6024c17391dd19922f2c5ea861d08ae04a45f2800f02b604f401040938ffe184c16c82d702ea299432586af0a1e03ec981404580e2018c0d38fbd0ff61ed43f88ead0016186cac6804728fe01142298cac808b069c30d8eb305ce0b5c03580291e92299411a823905b205d40b987ff0026073c022903b01ce18bca7685e6808b042c8fa804521a501c603181a71f7a1fc475687f500d601c4984801500520d1cac6407180d6069c7de87f11d5a1fcc7c0800b27c62a9433a800b00e2442c0238a9480e3002c438853d0a7e00a49588065101607b41b892af018101ae031802300d60a8c3ff8071011600a2038c7f5001614fc9c393750262310c1e58c1c80d7005403180290546031c3fa909880bb0a84787402183ce07b40c44013802607bc02e810700ba0084009868d191e0274273800f20ba050c51c405d80e2137487c87fb0f6a01ac03884dd0a46004c0108093145e28dc301913900b9024e011816d2b5602da038c0130ffe01c4014809301da008a049c071005201940098021100a28e2038c0650042004c29f8071146e28e40d58fbd25161fd430d938707920f2c6ea8a4080e3004c3468035810e008a010c0650026024c01a86a7004201c4a204021815a3ef43f987970142004c01a8093116a137418281cb236a0c7c01040ad806a024c00993a503560c7ca2084dd21f21fcc3cb802191620082050c0350126004c01480ad03560282056c0290a7e3e2c01040a1991e510201ac035012705e4009812b00c900d68d780130a4e19d43368ee11f4a46448d293a50c1215a426e800f063e0d0455c823b15e5004e0058675012628f40098af70a4a2b7c00482e3159e001c77090df156e17ec01a40938126028406680288143024c04ed0f90ff61ed444c4093801642c2009c01321f21fec3da8013002a01aa009c00b09ce1374009800e80e3019482e80ad22aa06ac0f78ee1116a129a033c53d19fa00a202ed22902aa21e201ad5011625000e02681cd0682000a009d05d1601002e00580130262047c00580470025002e009831d05461fc475687f30f7a1fd400380130cda492c02e800b01aa00d42ff804d0d860b8c0b18a98806b002c06a807100ba2a1c1718675000e15ec01a8eea8017017403283790026079c0f6800705461fcc3de924b00e2024c00580670142219464783350051019e54789410139002e26e852300e2001c15187f30f7a0174049806506f21fec3da86ff0f2e0aac2bd8fe114d6002c4f48129195a3e2c247815f0b9e10bc239806708ba0522050c2a30fe60b8c71b82e300e215ec01a409d85c61ff43ab87fb0f6a13747b094e305fa0c0c21781b301e1017600382a30fe61ef402e8093002607b492587fb0f6a01c40508a0d191e3bfc04e80288143004c02e8c8f225600a202ec00705461fcc3de924b0ff61ed4009805d0d4e03cc50b80a109d601aa02ec0d500ca0de400382a30fe61fec3da8071009a05747ed892d0a9e2bcc502829705261564901816500b902561ea907080e301c41ad83d880e30f64009835700e20f64032905d002a00a404a82a30ff61ed46478d05142d02566478a9880e301942328071138a004c1ec809507aa02d40f3846503da40cc2f28648816b0a841324095802601942328071249a186420e841f1f3a1abc81a407180ca004c1ec87ff065e0cfc038823707d9018615187f11d5a001ca818f5b255a186c03040598a1e00a2009c233016a0444009804d0a4a146c293802900b2) (ReplayFast.packedGroup 6 0x546037860f0ad2162c18f80b3012603540798671047500ae037860f0d660b4c015414fa7722b0202cc00700b1003e1bd800e82870e1400741418702003a09fc393001d04ee1c6800e826b0e5c007412f8736003a094c389001d046e2df800e822b171400741138722003a086c37f001d042e1cc800e82130df400740fb872a003a07cc4f90a9100a6288802881af144c01440cd8a2a00a2064c5170051031e1ed802881830f7401440bf87be00a2054c175005102860b78028812b1214014408f890e00a2046c5330051022e23f80288113184c1074083802a050a03dc611073d017e28f9268806f03cc077803702c234c202ec129008100de16c82e7007500560868015021500be01290ce804f07540074011802201ca012c02f03de009401b801520ba001409f8cc705ba05dc1698026806f00bc0f78036805f023401282e70ffe01ec16e81ef03da079c000805f011605ac019802f0112000c02e92b1028d01762dc8a78805f00940f387ff03da0b7402f816b006607bc000807b005e0b9c3098041281a12042e4805d028e098c2dc818f01050176012800503ce1ffc0f682dd00be05ac0198cc705e60b0c0178613281a017444383670b92051ca5f808f03220a9c31e81ae811f00940f7800100f607b416e805f02d617240a385b90c265034020802f05ce020e10382a880bf00940f681ef05ba331c03d87ff011a00bc173861301060bcc00282c300be05040bb82a920421f9c0478f0d28de0db41e0408fa2ce098c07b85e680bf07bc965800103ce07b403d82dd0ffe392c0848321000600ec02a90d30652017c0a3408d804a184c00a87ff198e0b740f7808d028205dc75582a90fce023c13180a9012a028444382d28143471c002944522963c9204ac0250c26023c13180a9198e005404687ff0dd617c4a948648811f005466382dd011a05dc309826128de0254064408da3620d5ca884025804a08f4532403b81e6500c0774025811a0094007823d05aa0a140178613000a0bdc8e381c712960284014808f04b600ea050c64f0d5e144c97b8510811f000c27c853f07ca3a4c07981031d1203ba046c02505aa0a140178f33002a00a400282f7038e14fc046405581aa500c032403ba5520682012c23d00060b54142808f044e0b9c309803b03de000402a846b0586118c44380251752051a012c67b0049015632482270c363dbc29e864f0d5e01542898511063249aa02ac53f005100ee0f780150052119400180010c92186c29f8f6e805f584c01781cf0372184c01d82f7106a062c107403b8372184c00281d308d603e413182a705aa4aa49fd402f839e481c0dc81d323f203e4812800303ce460c173926d03de001415481ed1d320004345811b06d24ac41028147297a322453c400b80ce41740484003801607bc001802f01f6002c01d80d700aa011c060403b805e03ec005813f000500be001800b07d600da005c02301ae002c0638002801700ec01180d7014203ec017800b001d00ee01180d7014202fc07d852d0076003c017c003019a02ec0178001052a36b205fc00320ba008c05f80d6818f417405fc0bf00ab03347448015022900ee06682e10006538422b866f0836000417480f50181000e02a8029000600ec00a8110817f0014060403b8006015401d80288007031c33880bf025e04ec3558713019a035ca0182e7000502fe05f80a100aa00a40638671019a013469d82e70b9600ba05fc055005202fc0454055818e13e428e811500820a6409a8eff01ae1ec43cb87a3004607bc02a811300020ca407d405185320102001c0d7019a0b640b080510611000600180008213000c08440c98006032203dc00300f502ae00180aa8167000c0594011800600420a6c0031a2d0036001800c8083000c02041498006122a028c00300a1051e00181a2828b000ca024143800652ea09ec003296104ee00193388273000c8a641358006576a097c00314f5049e0019200823f000c902411580064aaa088c00327bd043600193ba8217000c9c941078006308a081c003173503fe0018b5681f7000c61b40f380062f42078c003148503be0018a9081db000c52b40d780062aba066c00317dd031e0018c4a8183000c5db40bf8006264a05bc003170902d60018ba4815f000c44d40ad80062d82052c003167902860018b74813b000c466409b80062cb2049c00314ed02460018afc810b000c561407380062b8a038c00315a901ae0018a6680cf000c583406580062a6a030c00312b500fe7948ead28ea3d1a01dc00303de0054985402f80062c6a005c00309d20102004c8490051001e23c802880071a340038003001207bc04340098016002403280070006004e3ff8607103e1c5403482d714fa471c936828d01ae03bc9cb857700a61194081400b80120c4c00340098006181c03280070006002c15187f30f46002403482a30ffa1d5c3f987a30016000c032800700260b7416b816102d605bc17380292a06186c2f785f1176219a41e492fd216a2d6ca0780d480131ffc895823d014a3dd4014939525e240940b0816b11e218ac93785f11cf20f249e29104800f00fc003802f03ce07bc00186070012019401d8013219e08f48b4949d29da0ae42ea8669039e503488a836d029d00fe01781e703da000c3ff8334805f001c00482a30ffa1d5c009800b005e))) (q (ReplayFast.packedGroup 6 0x4ba2006c11f028e00042ae80150b72019c009809106523fda005c0030ffe002c6cf80010abe049c00492cb25621a1c09c80150e2a0074975831f001a022c835800f06e20f041e1845309b23342007c115010500367888031248a55f2005c13900061ffc00481470016003402b812b02224ca47888305004207ac08e811929da01e4169868b046e0b3c02081cf05ce0dcc63b814d0ce24c841f8803a801b04e40a3800b000600140558077001a17f404d81950149003600281390016000c30e812d0055002e00180152596049c3f0827110050026004955d05a6002c00c800d0ae21ffc81782a8801b557400482d323a24d92005c60f001e446c00c955d001211dc9dc800b221e16c491791b5095200cc33286af01b2034c0718df31c4200342d4909d23fd003614e88d680170064aae800900160d34187807f0019002e00584bd0929002e00c955d0012002a019c6af1fbe419c9d386372355002e18782d30015003e00c955d001211dc019830f001e127c153800b839e37b46f4800b025e00d2007c60f27720c3c25185b105a6073c0078de11bda420c0898034801f0b4c0e78de11bc6003c0a08035210e329201ac2d3039e379a019c0330012070a019d55d0032127429b82a70e0e073c0214031805a3c4c0ee8cc72af9006605d80190012016c38a9076803355742778f4500b604e400c40138026021200ec0151fed0066aae84ef1e8a005400081470aba417402d811f297255742778f45002a00040a3855d0cde417402d811f221e049435590630e2616e49218145030d004e17280f0801303d4345804708ee013a003c017006a0234004801900e211c40228007002e008c00980010c0219bc0348d6f05ae0b740a382e702c20074170801f8a7e25fa00ec0730a7e400c2dc922a803300c4025808d0012007c00c801d008a005c0118537271248b4334806923f20122018c045002e008c89487ff03ea0b740508607005a00c42bb8032808b005c0268063028e01140fa404d8202029a022c101009a01c400480170ffe008c00980010c0219bc00e802d00624d741218cc3017205841e48099008a1e9417087bf249201ca026cf310202005c3ff802308ee43bc026863b012e3a94a64802d252901368778d81252a0e2c5c04007809a005c011851b075e001a024c5950be5011628e8ec4806700cc1218bb10be6112c2ca40078142001c9088537014201249ae90ed2845004e00b8023011e021c00086ad001214fc00980ff008a01c419480412a9a515477f4045802e0274011808704ed004e009809f0026023c3568009002e008c03e804505ce47f40658146808b023c3568071012a114c00b809d0046021c00080090a7e0b6402281611d3a03a49f2407d811e1ab403880090a7e206c3da807c8027005c04786ad001214fc01180a50136004c3538f4a812f4ecc75288e907160b049ae4095802e023c35680090a7e029404a809b2b9a49ca04ac017011e1ab4004853f0a36008c0028ee70f621e8c55f930700e255340a390032706532a009c017010e0004052809b24e620543de80131ade01dc4918146811f023c30d801700463cc404a808d211601c4004853f01fe021c3148001028e0ca433d86b7010a4edc40a408f811a3ce40474095802e021c08f408f811a0024845807108e2005c011808f079201a42f8408faa9a2382046c01728c901c600b80ad00ce008c0438063009a00040a380a301a9018e00b80e4801302843ff8008808757a40204009811a005c01180630012030402180cd08a24eba031d53505b900260468017004601249ae80630342067c3e8895d00660b74004808f022e2c8c0e380cd008203dc2f5948d096a07dcaf44063811a018c02181bb2051018e00b8023011a01249ae80630f222574019926d05ba023c2f591cc80c7511c0734049812a02fc0664017802e028402c401780b205ac0b0801700c603cc29f8049020601c40838089a84a1e8c3d8807d9dfe0102038c3bb0009012617494630091018e031802f0005018e0f78001004a157c03187a70faa262c0ef4063879649d202cc02505b1012609881068087028404680d6802f571405885390d7e009404487ff219e10d45c181ed05b24d9c0b48fa2801b01040e782d32bd2127c006400b8ffe010c1a1833108c611ac00581e7006600940b8400b8016005c0218343009215cc80d942c80930d0c0fa4043802e000400581150086000404885ff1296419c292831f000a01c466982f70006157c03982e9228e3fdc3dd813d1d5a53c4031404380e6000418f8535080a41bc001800500e20ba48a387bb1d5a49cca78853d00b1005e95c800baaba01dc1a0800b2aba051c00085b900e5002e021955d028e114c3ff831f091201dc1da8343068200042dc846308d601c40058017108a079c2108d68802f17fc29280af0cde03c40a4813d23720bb417591b702ba155404b874f0a82005c1814043aaba051c244804300ee41741a080010cde16e40249155001601f40784077828e15c408d80aa80870ba4aae814708a6010c0034049826e09ba015c06f0272026c05980b6805315a404591cd2b56183c2c5802b067a0ccc18280a905b20b7493691c702ae0124064802924d646aa015c06f061e183c2b481472b5607bc0f580ab0272053c01586af00ee1a5c05e861b02a203b405280df0135) (q (ReplayFast.packedGroup 5 0x1a0c0028d0903861c1c0e785e700020034002815701d6544416c80cf14ca10ac10984d6800f133c26993d9000d00360008683062a1ffc0068c7d001e004484884af1ea1004600080051a1251e42b7897701a203ac32491ab284e419a007c0010d060c543ff800d18fa0ddc6ee90831d350036002800d01a6110422780eb0c910036000800b0d0600b418a87ff00362fcc153814b000a070c241812301520ddc07c90910ace03f42688699001a19240078a7d05ae01ec833400f80360314323400d800a3c6a005cda90001001e2158d1e800300040034003996637fc0a08e06800307bc017800b004a0b6405482d7044e000400182db002e022c00a81ed198a051c30e800d0df1002e0078011013e002a007c011004a002c16b8227002e00540f78001005e000c2fc805902c2004c37c86210cde20243da86ab0e26200c79483eb048e036c00c806500c2003c02a90bf05da00f47d58ee680330044012800b05ae089c00b801503de000401780030bf201640b080130df219bc03a86b51fcd004e002905d0026024c02880d480270b8c032853f0111004601282d7044e01640b081ef000200bc001855f002e004c00882e301de077c3ee87a928420062009c02505ae089c02c816103de000401780030026000433785f9002e03bc004803700ba041a009c5f900bd004607981df0fba1ea4a10800901a9002e684805902c2002c0f78001005e000c2fc80170022004c00e853f0012035423894250f4e1ea43ea881b27c6051c9b8949f09fd007617182e928c600660048064802701ac17180b6802307bc000866f00b2058400b8015005e000c2fc801f08e2002406a8eb50169003e0328d3101a9002e01282d90c3600bc001802503de000400b8015001655f401681210232047416b82270df20034a0482a91062051a005c0cf01c6002a006c13d0b723982005c02f004a005c0b8957d1312005c018802505b607b46b84007800e1ffc005800d1b3e4c1c980800510a10036007800b001a00a42b481470ffe002409c8925002604ac01080191baa186c0a8801080330f848e385948027051c0558077002a004c06a949f016e226429f8471007e1eba009c039016602d4399861b08e214fc38d8dd4801f002c0068029001203b402880ac801b04e40008147002a0034078822101d900360058009001a01b49658001028e07d4029804b001e004c0008601028e157400a90630fb602042b8874f00e6119418185cd04f9004e05680e908ca107c02880c6801f157400a801d0c02021405685b90b021f0c3e287110eae029417e82e705b201040b0810e801b051c00a800d0272047c000855d2596) (ReplayFast.packedGroup 4 0x126ae00040048003001e0034002868303861c1c0e7800700161a640138351082a484a004c0090006003c0068707080d00260008003001e003400480111e7601bc377880d1bfe37ec09d8ca680070004007800d1e861c1c00580030026006400a8017192a37fc09d8dfa80333f5c00040178002003400281c30e0e002c341801501861a6400b848109ae4f6468f80a101f211440998648802f00140e187ff002e07b400c83ed09063c0a00cc2a70015005e0008023002a002c383800d01861a640078351240e3c9c6b9401580021a0c7a1801480270004006800f1e861c1c0058003002e004c6714017800200340078f430e0e002c00180190252005c0098ce10d323cc40824017800200640948143001a003c7a187070016000c3418cdf002e33ba00cc001001a003c7a187070016000c0098cda802f1a647988015869e07cc842401380023d0c7eb801180260002001c0030002005407d810d19ce1a640084015800233a408480dd00233cc4037880c8007000418f810b026a04fc0a08e8b1d1e1a647988c950005003e00280112a220384007401380de0d3a008c707000a342400885e7000a535441a40118002003c0028683038600343ff80d1019e034c53e8d1f02d6028407c84d7090231f4034400f8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38168 : (runProg 6 (evenMask 217) (s38168,get4 s38168 0) p38168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z4845 u76 76),Z940,Z940⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨(R u62 Z2790 62),(R Z7469 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z194,(R (R Z4138 u84 84) u96 96),Z194,Z194⟩,⟨(R u71 Z1165 71),Z4997,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6732,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7810 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5151 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z6890,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3441⟩,⟨⟨(R Z675 u16 16),Z4687,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1822,(R Z5438 u96 96),Z1822,Z1822⟩,⟨(R Z2584 u18 18),(R Z7161 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4881 u76 76),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1973,Z5713,Z1973,Z1973⟩,⟨(R u63 Z2840 63),Z7585,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z270,(R Z4184 u84 84),Z270,Z270⟩,⟨(R u120 Z1224 120),Z5032,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,(R Z6781 u16 16),Z2180,Z2180⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1718,Z5211,Z1718,Z1718⟩,⟨(R u62 Z2358 62),(R Z6922 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3510⟩,⟨⟨(R Z702 u94 94),(R Z4741 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1838,Z5468,Z1838,Z1838⟩,⟨Z2656,(R Z7238 u28 28),Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4019 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),(R Z4917 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2010 71),Z5774,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2920 120),Z7627,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4232,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1377,(R Z5069 u84 84),Z1377,Z1377⟩,⟨(R u107 Z2228 107),(R Z6816 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318⟩,⟨⟨Z514,Z4537,Z514,Z514⟩,⟨Z1752,Z5248,Z1752,Z1752⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7025 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3551⟩,⟨⟨(R u71 Z746 71),(R (R Z4766 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1867 u116 116),(R Z5593 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2680,(R (R Z7413 u16 16) u28 28),Z2680,Z2680⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4075,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1114 82),Z4958,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u120 Z2059 120),Z5953,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2946 57),(R Z7749 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4351,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),(R (R Z5122 u84 84) u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2256,Z6859,Z2256,Z2256⟩,Z3380⟩,⟨⟨Z599,Z4625,Z599,Z599⟩,⟨(R Z1789 u43 43),Z5275,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2518 57),Z7101,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z4807 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z5628 u96 96),Z1919,Z1919⟩,⟨(R Z2745 u61 61),(R (R Z7445 u16 16) u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z4853 u76 76),Z958,Z958⟩,⟨Z1954,Z5682,Z1954,Z1954⟩,⟨(R u126 Z2803 126),(R Z7474 u16 16),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7823,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4455 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),(R Z5166 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,Z3451⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨Z1826,Z5444,Z1826,Z1826⟩,⟨(R u82 Z2605 82),(R Z7172 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z4894 u76 76),Z1027,Z1027⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨(R u120 Z2852 120),(R Z7590 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z289,(R Z4203 u96 96),Z289,Z289⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5045,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z6786 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z453,Z4506,Z453,Z453⟩,⟨Z1729,Z5217,Z1729,Z1729⟩,⟨(R u62 Z2365 62),(R Z6940 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z4747 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,Z5483,Z1845,Z1845⟩,⟨(R Z2660 u116 116),Z7267,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4034 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z4925,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7676 u116 116),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4246,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1389 u89 89),(R Z5091 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2234 107),Z6835,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3333⟩,⟨⟨(R Z519 u43 43),Z4547,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1756,Z5254,Z1756,Z1756⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7071 u16 16),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3611⟩,⟨⟨Z754,(R Z4773 u76 76),Z754,Z754⟩,⟨Z1871,(R Z5600 u96 96),Z1871,Z1871⟩,⟨(R Z2687 u56 56),(R Z7419 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3786⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z4979 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2072 120),(R Z6233 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2961 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4422 u96 96),Z334,Z334⟩,⟨(R u63 Z1560 63),(R Z5130 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u48 Z2260 48),(R Z6867 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3386⟩,⟨⟨(R u93 Z628 93),Z4634,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u107 Z1793 107),Z5290,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2538 121),(R Z7126 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩,⟨⟨(R u82 Z897 82),(R (R Z4827 u76 76) u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1923,(R Z5641 u96 96),Z1923,Z1923⟩,⟨Z2761,(R (R Z7449 u16 16) u28 28),Z2761,Z2761⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z4860 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,Z5694,Z1960,Z1960⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7482 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5010,Z1182,Z1182⟩,⟨Z2161,(R Z6746 u116 116),Z2161,Z2161⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7832 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4470,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R Z5178 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3456⟩,⟨⟨Z685,Z4715,Z685,Z685⟩,⟨Z1830,Z5450,Z1830,Z1830⟩,⟨Z2620,(R Z7194 u16 16),Z2620,Z2620⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3998 u76 76) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1047 u29 29),(R Z4906 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),(R Z7594 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z293,Z4210,Z293,Z293⟩,⟨(R Z1363 u28 28),(R Z5058 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),(R Z6790 u16 16),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z476 90),Z4515,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1740,(R Z5236 u96 96),Z1740,Z1740⟩,⟨(R u126 Z2382 126),Z6967,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3528⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,Z5495,Z1851,Z1851⟩,⟨(R Z2664 u116 116),(R Z7288 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z4931,Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2933 57),Z7723,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4319 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1424 90),(R Z5097 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2238 107),(R Z6842 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3352⟩,⟨⟨(R Z540 u76 76),Z4567,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1760,Z5262,Z1760,Z1760⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7075 u16 16),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3616⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4779 u76 76),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1897,(R Z5606 u96 96),Z1897,Z1897⟩,⟨Z2719,(R Z7427 u16 16),Z2719,Z2719⟩,Z3799⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,⟨(R u7 Z1143 7),(R Z4985 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6409 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7774 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4426 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u29 29),(R Z5136 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2271 107),(R Z6876 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3422⟩,⟨⟨(R u93 Z637 93),Z4642,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u107 Z1799 107),Z5303,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2547 121),Z7146,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨(R u82 Z909 82),(R (R Z4833 u76 76) u96 96),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨(R Z2769 u125 125),(R Z7453 u16 16),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z4866 u76 76),Z977,Z977⟩,⟨Z1965,Z5703,Z1965,Z1965⟩,⟨(R u126 Z2818 126),(R (R Z7486 u16 16) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z265,(R Z4171 u84 84),Z265,Z265⟩,⟨(R Z1205 u56 56),Z5017,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,(R Z6754 u28 28),Z2171,Z2171⟩,⟨Z3116,(R Z7844 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z418 65),Z4489,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z5185 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2348,Z6909,Z2348,Z2348⟩,Z3501⟩,⟨⟨Z693,(R Z4736 u76 76),Z693,Z693⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨Z2635,(R (R Z7200 u16 16) u116 116),Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1054 93),(R Z4911 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),Z5762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2908 120),(R Z7616 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z298,Z4221,Z298,Z298⟩,⟨Z1373,(R Z5063 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2223 107),Z6810,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z486 90),Z4531,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1746,(R Z5242 u96 96),Z1746,Z1746⟩,⟨(R u126 Z2394 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩,⟨⟨(R u71 Z739 71),(R (R Z4760 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1859,(R Z5587 u96 96),Z1859,Z1859⟩,⟨Z2670,(R (R Z7360 u28 28) u116 116),Z2670,Z2670⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z4953 u96 96),Z1105,Z1105⟩,⟨(R u48 Z2045 48),Z5853,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2939 57),(R Z7741 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4331,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5116 u84 84) u96 96),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2242,(R (R Z6846 u28 28) u116 116),Z2242,Z2242⟩,Z3359⟩,⟨⟨Z561,Z4575,Z561,Z561⟩,⟨Z1764,Z5269,Z1764,Z1764⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R Z7080 u16 16) u116 116),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R Z4801 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z5613 u96 96),Z1903,Z1903⟩,⟨(R Z2740 u61 61),(R Z7437 u16 16),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4114,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z4991,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z6721 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7800,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4432 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1608,(R Z5143 u84 84),Z1608,Z1608⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3428⟩,⟨⟨Z652,Z4675,Z652,Z652⟩,⟨Z1818,(R Z5432 u96 96),Z1818,Z1818⟩,⟨Z2556,Z7153,Z2556,Z2556⟩,Z3665⟩,⟨⟨Z922,(R Z4839 u76 76),Z922,Z922⟩,⟨Z1940,Z5659,Z1940,Z1940⟩,⟨(R u62 Z2777 62),(R (R Z7459 u16 16) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z4847 u76 76),Z941,Z941⟩,⟨Z1950,Z5668,Z1950,Z1950⟩,⟨(R u62 Z2792 62),(R Z7470 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4139 u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z4998,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6733 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7813 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4450 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5152 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2320 u61 61),(R Z6891 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3443⟩,⟨⟨(R Z676 u16 16),Z4688,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1823,(R Z5439 u96 96),Z1823,Z1823⟩,⟨(R Z2585 u18 18),(R Z7165 u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z995 u28 28),(R Z4889 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u63 Z2842 63),Z7587,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z286,Z4193,Z286,Z286⟩,⟨(R (R Z1229 u84 84) u96 96),Z5034,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2183 u122 122),(R Z6782 u16 16),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z436 u89 89),Z4495,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6926,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3512⟩,⟨⟨(R Z703 u94 94),(R Z4743 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1839,Z5469,Z1839,Z1839⟩,⟨Z2657,Z7244,Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R Z4919 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2012 71),Z5775,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2924 120),(R Z7628 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4235,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1384,(R Z5071 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z6818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R Z515 u43 43),Z4539,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1753,Z5250,Z1753,Z1753⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7032 u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),(R Z4769 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u116 116),(R Z5594 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2681,(R Z7416 u16 16),Z2681,Z2681⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z4960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2062 120),Z6029,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2947 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4356,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),(R (R Z5125 u84 84) u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2257,(R Z6861 u116 116),Z2257,Z2257⟩,Z3382⟩,⟨⟨Z603,Z4626,Z603,Z603⟩,⟨(R Z1790 u43 43),Z5286,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2521 57),Z7103,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R Z4809 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,(R Z5630 u96 96),Z1920,Z1920⟩,⟨Z2755,(R (R Z7446 u16 16) u28 28),Z2755,Z2755⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z4854 u76 76),Z961,Z961⟩,⟨Z1955,Z5683,Z1955,Z1955⟩,⟨(R u126 Z2806 126),(R Z7475 u16 16),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7825 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z386,(R Z4456 u96 96),Z386,Z386⟩,⟨(R u65 Z1689 65),(R Z5167 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3452⟩,⟨⟨Z680,Z4703,Z680,Z680⟩,⟨Z1827,Z5446,Z1827,Z1827⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7189 u16 16),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3980 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,(R Z4896 u76 76),Z1030,Z1030⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2854 120),(R Z7591 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨Z1341,Z5047,Z1341,Z1341⟩,⟨(R Z2188 u122 122),(R Z6787 u16 16),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z464 u26 26),Z4508,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1731,Z5218,Z1731,Z1731⟩,⟨(R u62 Z2367 62),(R Z6942 u16 16),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z4749 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1846,Z5484,Z1846,Z1846⟩,⟨(R Z2661 u116 116),Z7268,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4035 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1090,Z4926,Z1090,Z1090⟩,⟨(R u71 Z2019 71),Z5784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2928 120),(R Z7688 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1390 u89 89),(R Z5092 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u107 Z2235 107),Z6836,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨(R u107 Z532 107),Z4558,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1757,Z5256,Z1757,Z1757⟩,⟨(R u48 Z2455 48),(R (R Z7072 u16 16) u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3613⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4774 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1879,(R Z5602 u96 96),Z1879,Z1879⟩,⟨(R Z2689 u56 56),(R Z7420 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3789⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,⟨(R u7 Z1137 7),(R Z4980 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2075 120),(R (R Z6309 u16 16) u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7763 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4423 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1562 63),(R Z5132 u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u48 Z2261 48),Z6869,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3388⟩,⟨⟨(R u93 Z631 93),Z4635,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1794,Z5298,Z1794,Z1794⟩,⟨(R u121 Z2541 121),(R Z7130 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4828 u76 76) u96 96),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1924,(R Z5643 u96 96),Z1924,Z1924⟩,⟨Z2764,(R (R Z7450 u16 16) u28 28),Z2764,Z2764⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z4862 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1961,Z5696,Z1961,Z1961⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7483 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z247,(R Z4166 u84 84),Z247,Z247⟩,⟨Z1187,Z5013,Z1187,Z1187⟩,⟨Z2162,(R Z6749 u16 16),Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z7834,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R Z5179 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2345 u125 125),(R Z6899 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3458⟩,⟨⟨Z687,Z4716,Z687,Z687⟩,⟨Z1831,Z5452,Z1831,Z1831⟩,⟨Z2623,(R Z7195 u16 16),Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R (R Z4908 u84 84) u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1990 7),Z5743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,(R (R Z7595 u28 28) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z294,Z4211,Z294,Z294⟩,⟨(R Z1365 u28 28),(R (R Z5060 u84 84) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2220 107),(R (R Z6791 u16 16) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u90 Z483 90),Z4523,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1741,(R Z5237 u96 96),Z1741,Z1741⟩,⟨(R u126 Z2384 126),(R Z6972 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3530⟩,⟨⟨(R u7 Z725 7),(R (R Z4756 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1853,Z5497,Z1853,Z1853⟩,⟨Z2665,(R (R Z7305 u16 16) u116 116),Z2665,Z2665⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4043 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1101 u18 18),Z4932,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨(R u57 Z2935 57),(R Z7728 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5098 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u107 Z2239 107),(R Z6843 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3353⟩,⟨⟨Z548,Z4570,Z548,Z548⟩,⟨Z1761,Z5263,Z1761,Z1761⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z7077 u16 16),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3617⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4780 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1899,(R Z5609 u96 96),Z1899,Z1899⟩,⟨Z2722,(R Z7429 u16 16),Z2722,Z2722⟩,Z3800⟩⟩,⟨⟨⟨Z165,Z4102,Z165,Z165⟩,⟨(R u7 Z1145 7),(R Z4986 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R Z6441 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z7792 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z4427 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1590 93),(R Z5138 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2276 107),Z6878,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3424⟩,⟨⟨(R u93 Z641 93),Z4643,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u107 Z1805 107),Z5305,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2548 121),Z7147,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4834 u76 76) u96 96),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1936,Z5655,Z1936,Z1936⟩,⟨(R Z2770 u125 125),(R Z7456 u16 16),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z4877 u76 76),Z980,Z980⟩,⟨Z1969,Z5709,Z1969,Z1969⟩,⟨Z2825,(R Z7568 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z267,(R Z4181 u84 84),Z267,Z267⟩,⟨(R Z1206 u56 56),Z5019,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2173,(R Z6762 u116 116),Z2173,Z2173⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7849 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z5188 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6911,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3503⟩,⟨⟨Z696,(R (R Z4738 u76 76) u96 96),Z696,Z696⟩,⟨Z1835,Z5462,Z1835,Z1835⟩,⟨Z2651,(R Z7217 u28 28),Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R Z4913 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z5763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2912 120),(R Z7621 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4222,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1374,(R Z5065 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2224 107),Z6811,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z488 u76 76),Z4532,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1749,(R Z5243 u96 96),Z1749,Z1749⟩,⟨(R Z2396 u112 112),Z7005,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R (R Z4762 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1862,(R Z5588 u96 96),Z1862,Z1862⟩,⟨Z2674,Z7373,Z2674,Z2674⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1108 82),Z4954,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u48 Z2048 48),Z5855,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z2940 57),(R Z7743 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4338,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5117 u84 84) u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u48 Z2253 48),Z6856,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3372⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4581,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨Z2507,Z7096,Z2507,Z2507⟩,Z3632⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4802 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1905,(R Z5615 u96 96),Z1905,Z1905⟩,⟨(R Z2741 u61 61),(R Z7440 u16 16),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4115,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),Z4992,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7801 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4438 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5144 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2310,(R Z6886 u16 16),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z657,Z4678,Z657,Z657⟩,⟨Z1819,(R Z5433 u96 96),Z1819,Z1819⟩,⟨Z2560,(R Z7156 u116 116),Z2560,Z2560⟩,Z3668⟩,⟨⟨Z924,(R Z4841 u76 76),Z924,Z924⟩,⟨Z1945,Z5661,Z1945,Z1945⟩,⟨(R u62 Z2780 62),(R Z7461 u16 16),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z4849 u76 76),Z942,Z942⟩,⟨Z1951,Z5670,Z1951,Z1951⟩,⟨(R Z2795 u56 56),(R Z7471 u16 16),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5000,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z7821 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4451 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1663 1),(R Z5153 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2325,Z6892,Z2325,Z2325⟩,Z3446⟩,⟨⟨Z677,Z4695,Z677,Z677⟩,⟨Z1824,(R Z5441 u96 96),Z1824,Z1824⟩,⟨(R Z2586 u18 18),(R Z7168 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4890 u76 76),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1975,Z5726,Z1975,Z1975⟩,⟨(R u63 Z2843 63),(R Z7588 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z287,Z4195,Z287,Z287⟩,⟨(R u57 Z1251 57),Z5042,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2185 u122 122),(R (R Z6783 u16 16) u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z440,Z4498,Z440,Z440⟩,⟨Z1724,Z5214,Z1724,Z1724⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z6936 u16 16) u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3515⟩,⟨⟨(R Z704 u94 94),(R Z4745 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1840,Z5471,Z1840,Z1840⟩,⟨Z2658,(R (R Z7255 u28 28) u116 116),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4030 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1072,Z4922,Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R (R Z7650 u28 28) u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4239,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1386,(R (R Z5089 u84 84) u96 96),Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R Z6819 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3322⟩,⟨⟨(R Z517 u43 43),Z4540,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1754,Z5252,Z1754,Z1754⟩,⟨(R u107 Z2438 107),(R Z7038 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),(R (R Z4771 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u116 116),(R Z5596 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2682,(R Z7417 u16 16),Z2682,Z2682⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z6041 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),(R Z5127 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2258,Z6864,Z2258,Z2258⟩,Z3384⟩,⟨⟨(R Z625 u29 29),Z4627,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1791 u43 43),Z5287,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2522 57),(R Z7105 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩,⟨⟨(R u65 Z856 65),(R Z4811 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R Z5638 u96 96),Z1921,Z1921⟩,⟨Z2757,(R (R Z7447 u16 16) u28 28),Z2757,Z2757⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z4855 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨(R u126 Z2807 126),(R (R Z7477 u16 16) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5007,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6742,Z2157,Z2157⟩,⟨Z3071,Z7827,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4462 u96 96),Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z5168 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2339,Z6896,Z2339,Z2339⟩,Z3454⟩,⟨⟨Z682,Z4704,Z682,Z682⟩,⟨Z1828,Z5448,Z1828,Z1828⟩,⟨Z2613,(R Z7191 u16 16),Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z4899 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1984 7),Z5738,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2855 120),(R Z7592 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z291,Z4207,Z291,Z291⟩,⟨Z1358,Z5049,Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R Z6788 u16 16),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z472 90),Z4513,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨(R u62 Z2368 62),(R (R Z6944 u16 16) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R (R Z4751 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,Z5486,Z1848,Z1848⟩,⟨(R Z2662 u116 116),(R Z7276 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u18 18),Z4927,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2021 71),Z5823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R (R Z7695 u28 28) u116 116),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1391 u89 89),(R Z5094 u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u107 Z2236 107),(R Z6840 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3341⟩,⟨⟨(R u107 Z535 107),Z4559,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1758,Z5258,Z1758,Z1758⟩,⟨(R u48 Z2459 48),(R Z7073 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3614⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4776 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1893,(R Z5603 u96 96),Z1893,Z1893⟩,⟨Z2690,(R (R Z7421 u16 16) u116 116),Z2690,Z2690⟩,Z3793⟩⟩,⟨⟨⟨Z162,Z4098,Z162,Z162⟩,⟨(R u7 Z1139 7),(R Z4981 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u112 112),(R Z6325 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7764 u28 28) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4424 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1563 63),(R Z5133 u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2262,Z6870,Z2262,Z2262⟩,Z3390⟩,⟨⟨Z632,Z4636,Z632,Z632⟩,⟨(R u107 Z1796 107),Z5299,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2542 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4830 u76 76) u96 96),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1925,(R Z5645 u96 96),Z1925,Z1925⟩,⟨(R Z2766 u125 125),(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z4863 u76 76),Z969,Z969⟩,⟨Z1962,Z5698,Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R (R Z7484 u16 16) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z258,(R Z4167 u84 84),Z258,Z258⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z2164,Z6751,Z2164,Z2164⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7838 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4482,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1700 65),(R Z5181 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2346 u125 125),Z6900,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩,⟨⟨Z689,(R (R Z4733 u76 76) u84 84),Z689,Z689⟩,⟨Z1832,Z5454,Z1832,Z1832⟩,⟨Z2632,(R Z7198 u16 16),Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z4909 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1992 7),Z5745,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R Z7596 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z295,Z4212,Z295,Z295⟩,⟨(R Z1366 u28 28),(R Z5061 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2221 107),(R Z6792 u16 16),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u63 Z3231 63)⟩,⟨⟨Z484,Z4524,Z484,Z484⟩,⟨Z1743,(R Z5239 u96 96),Z1743,Z1743⟩,⟨(R u126 Z2391 126),Z6976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R u71 Z733 71),(R (R Z4757 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1855,Z5501,Z1855,Z1855⟩,⟨Z2668,(R Z7322 u28 28),Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4044 u76 76),Z88,Z88⟩,⟨(R Z1102 u18 18),Z4933,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u48 Z2032 48),Z5830,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2936 57),(R Z7734 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4324,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1487 93),(R Z5100 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2240 107),(R Z6844 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3355⟩,⟨⟨Z550,Z4571,Z550,Z550⟩,⟨Z1762,Z5264,Z1762,Z1762⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z7078 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3618⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4782 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1900,(R Z5611 u96 96),Z1900,Z1900⟩,⟨Z2731,(R Z7430 u16 16),Z2731,Z2731⟩,Z3801⟩⟩,⟨⟨⟨Z166,Z4103,Z166,Z166⟩,⟨(R u7 Z1146 7),(R Z4987 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z6713,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7798,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4430 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1591 93),(R Z5140 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2282,(R Z6879 u116 116),Z2282,Z2282⟩,Z3425⟩,⟨⟨(R u93 Z644 93),Z4644,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u107 Z1808 107),Z5308,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2550 121),Z7148,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z4836 u76 76) u96 96),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨(R Z2771 u125 125),(R Z7457 u16 16),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4878 u76 76),Z989,Z989⟩,⟨Z1971,Z5711,Z1971,Z1971⟩,⟨(R u63 Z2836 63),(R Z7578 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z268,(R Z4182 u84 84),Z268,Z268⟩,⟨(R Z1207 u56 56),Z5030,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2175,(R Z6769 u28 28),Z2175,Z2175⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7851 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4491,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1706,(R Z5209 u96 96),Z1706,Z1706⟩,⟨(R u62 Z2354 62),Z6912,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨(R Z699 u94 94),(R Z4739 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1836,Z5465,Z1836,Z1836⟩,⟨Z2652,Z7221,Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),(R Z4915 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),Z5764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2913 120),Z7622,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2225 107),Z6814,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z493,Z4534,Z493,Z493⟩,⟨Z1750,(R Z5245 u96 96),Z1750,Z1750⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R (R Z4763 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u116 116),(R Z5590 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2675,(R Z7411 u16 16),Z2675,Z2675⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1109 82),Z4955,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2053 u56 56),Z5858,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),(R Z7744 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4339,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5119 u84 84) u96 96),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2254 48),Z6857,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3373⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4582,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1787 u43 43),Z5272,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4803 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1911,(R Z5626 u96 96),Z1911,Z1911⟩,⟨(R Z2743 u61 61),(R (R Z7442 u16 16) u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4123 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z4994,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7804,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4439 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5146 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2316 u61 61),Z6888,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3434⟩,⟨⟨Z660,Z4679,Z660,Z660⟩,⟨Z1820,(R Z5435 u96 96),Z1820,Z1820⟩,⟨Z2581,Z7157,Z2581,Z2581⟩,Z3670⟩,⟨⟨Z926,(R Z4843 u76 76),Z926,Z926⟩,⟨Z1946,Z5664,Z1946,Z1946⟩,⟨(R u62 Z2781 62),(R Z7463 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z4851 u76 76),Z943,Z943⟩,⟨Z1952,Z5681,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7472 u16 16) u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7822,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4454 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1666 1),(R Z5155 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,Z3449⟩,⟨⟨(R Z678 u16 16),Z4701,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1825,Z5443,Z1825,Z1825⟩,⟨(R u82 Z2596 82),(R Z7170 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3974 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z4892 u76 76),Z1023,Z1023⟩,⟨Z1976,Z5727,Z1976,Z1976⟩,⟨(R Z2848 u56 56),(R Z7589 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z288,Z4196,Z288,Z288⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5043,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2186 u122 122),(R Z6785 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨Z441,Z4499,Z441,Z441⟩,⟨Z1726,Z5216,Z1726,Z1726⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6939 u16 16),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3517⟩,⟨⟨Z705,(R Z4746 u76 76),Z705,Z705⟩,⟨Z1844,Z5482,Z1844,Z1844⟩,⟨Z2659,Z7266,Z2659,Z2659⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z4924 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7663,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4240,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1388 u89 89),(R Z5090 u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2233 107),(R Z6829 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3326⟩,⟨⟨(R Z518 u43 43),Z4546,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u107 Z2440 107),(R Z7069 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R Z4772 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1870 u116 116),(R Z5598 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2686,(R Z7418 u16 16),Z2686,Z2686⟩,Z3784⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,⟨(R u7 Z1132 7),Z4964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z6057,Z2069,Z2069⟩,⟨(R u121 Z2956 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4363,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,(R Z5128 u84 84),Z1553,Z1553⟩,⟨(R u48 Z2259 48),Z6865,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3385⟩,⟨⟨Z626,Z4631,Z626,Z626⟩,⟨Z1792,Z5288,Z1792,Z1792⟩,⟨(R u121 Z2535 121),Z7124,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4826 u76 76) u96 96),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1922,(R Z5639 u96 96),Z1922,Z1922⟩,⟨Z2758,(R (R Z7448 u16 16) u28 28),Z2758,Z2758⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4857 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7481 u16 16) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z5008,Z1177,Z1177⟩,⟨Z2159,Z6743,Z2159,Z2159⟩,⟨(R Z3092 u64 64),(R Z7828 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4463 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R Z5170 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2342 u125 125),Z6897,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3455⟩,⟨⟨Z683,Z4714,Z683,Z683⟩,⟨Z1829,Z5449,Z1829,Z1829⟩,⟨Z2619,(R (R Z7192 u16 16) u28 28),Z2619,Z2619⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3992 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z4904 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2857 120),(R Z7593 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,Z4209,Z292,Z292⟩,⟨(R Z1362 u28 28),Z5052,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2217 107),(R Z6789 u16 16),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z473,Z4514,Z473,Z473⟩,⟨Z1739,(R Z5235 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2380 126),(R Z6961 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3527⟩,⟨⟨(R u7 Z722 7),(R (R Z4753 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R Z2663 u116 116),Z7278,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4041 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1098 u18 18),Z4929,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2022 71),Z5824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7714,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4318 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1393 u89 89),(R Z5096 u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u107 Z2237 107),(R Z6841 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3351⟩,⟨⟨(R u107 Z538 107),Z4566,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1759,Z5260,Z1759,Z1759⟩,⟨(R u48 Z2465 48),(R Z7074 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3615⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4778 u76 76),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1894,(R Z5604 u96 96),Z1894,Z1894⟩,⟨(R Z2691 u56 56),(R Z7422 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z4983 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6333 u16 16),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7768 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4425 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1571 63),(R Z5134 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2270 107),Z6874,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3413⟩,⟨⟨(R u93 Z635 93),Z4641,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1797,Z5301,Z1797,Z1797⟩,⟨(R u121 Z2544 121),Z7145,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3654⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4832 u76 76) u96 96),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1928,(R Z5648 u96 96),Z1928,Z1928⟩,⟨(R Z2767 u125 125),(R (R Z7452 u16 16) u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R Z4864 u76 76),Z976,Z976⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u126 Z2816 126),(R Z7485 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z262,(R Z4170 u84 84),Z262,Z262⟩,⟨Z1199,Z5016,Z1199,Z1199⟩,⟨Z2166,Z6753,Z2166,Z2166⟩,⟨Z3107,(R Z7842 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z415 65),Z4484,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),(R Z5183 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2347 u125 125),(R Z6902 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩,⟨⟨Z691,(R Z4734 u76 76),Z691,Z691⟩,⟨Z1833,Z5456,Z1833,Z1833⟩,⟨Z2634,(R Z7199 u16 16),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4004 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R Z4910 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z5748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),Z7612,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z296,Z4215,Z296,Z296⟩,⟨Z1372,(R Z5062 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2222 107),(R Z6808 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z485 90),Z4530,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1744,(R Z5241 u96 96),Z1744,Z1744⟩,⟨(R u126 Z2393 126),Z6978,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3533⟩,⟨⟨(R u71 Z736 71),(R (R Z4758 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1857,Z5504,Z1857,Z1857⟩,⟨Z2669,(R Z7356 u28 28),Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1103 82),Z4935,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u48 Z2041 48),Z5833,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2937 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5115 u84 84) u96 96),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2241 107),(R Z6845 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3357⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z7079 u16 16),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3619⟩,⟨⟨Z811,(R (R Z4800 u76 76) u96 96),Z811,Z811⟩,⟨Z1902,(R Z5612 u96 96),Z1902,Z1902⟩,⟨Z2735,(R (R Z7434 u16 16) u28 28),Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨Z180,Z4107,Z180,Z180⟩,⟨(R u7 Z1148 7),(R Z4989 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6716 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),Z7799,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4431 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5142 u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6884,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3427⟩,⟨⟨Z647,Z4674,Z647,Z647⟩,⟨Z1814,(R Z5431 u96 96),Z1814,Z1814⟩,⟨(R u121 Z2551 121),(R Z7150 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩,⟨⟨Z917,(R Z4838 u76 76),Z917,Z917⟩,⟨Z1939,Z5658,Z1939,Z1939⟩,⟨Z2772,(R Z7458 u16 16),Z2772,Z2772⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4879 u76 76),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1972,Z5712,Z1972,Z1972⟩,⟨(R u63 Z2839 63),Z7584,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z269,(R Z4183 u84 84),Z269,Z269⟩,⟨(R u120 Z1212 120),Z5031,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,(R Z6780 u16 16),Z2177,Z2177⟩,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z428 65),Z4492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,Z5210,Z1712,Z1712⟩,⟨(R u62 Z2356 62),Z6913,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3506⟩,⟨⟨(R Z701 u94 94),(R Z4740 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1837,Z5467,Z1837,Z1837⟩,⟨Z2655,Z7223,Z2655,Z2655⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),(R Z4916 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2914 120),(R Z7625 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2226 107),Z6815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z499,Z4535,Z499,Z499⟩,⟨Z1751,Z5247,Z1751,Z1751⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7023,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R (R Z4764 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1866,(R Z5592 u96 96),Z1866,Z1866⟩,⟨Z2676,(R Z7412 u16 16),Z2676,Z2676⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z4956,Z1112,Z1112⟩,⟨Z2057,Z5864,Z2057,Z2057⟩,⟨(R u57 Z2945 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4347,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5121 u84 84) u96 96),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u48 Z2255 48),Z6858,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3375⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4583,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1788,Z5273,Z1788,Z1788⟩,⟨(R u57 Z2512 57),Z7100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4805 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1914,(R Z5627 u96 96),Z1914,Z1914⟩,⟨(R Z2744 u61 61),(R (R Z7444 u16 16) u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4131 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z4996,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6726,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z7808,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4446 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5149 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2318 u61 61),Z6889,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3437⟩,⟨⟨(R Z674 u16 16),Z4680,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1821,(R Z5437 u96 96),Z1821,Z1821⟩,⟨(R Z2582 u18 18),Z7158,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3671⟩,⟨⟨Z938,(R Z4844 u76 76),Z938,Z938⟩,⟨Z1948,Z5666,Z1948,Z1948⟩,⟨(R u62 Z2789 62),(R (R Z7466 u16 16) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38168 ok38168)
